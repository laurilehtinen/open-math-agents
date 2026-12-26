import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Frame ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] [CharZero k] {L : Line k} {A : Cover L}
  {a : A} {n : ℤ}
open LaurentSeries
lemma cancel_order {K : Type} [Field K] {s t : K⸨X⸩} (hs : s ≠ 0)
    {n m : ℤ} (h : HasOrder (s*t) n) (h' : s.order + m ≤ n) :
    HasOrder t m := by
  by_cases ht : t = 0
  · simp [ht, hasOrder_zero]
  rw [hasOrder_iff_of_ne_zero ht]
  rw [hasOrder_iff_of_ne_zero (mul_ne_zero hs ht), HahnSeries.order_mul hs ht] at h
  exact le_of_add_le_add_left (h'.trans h)
theorem reg_of_smul {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d)
    (ha : f • a ∈ A.reg) : a ∈ A.reg := by
  let ι := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,h⟩ := A.exists_unwinds ι (some y)
  refine ⟨e,h,fun p => ?_⟩
  have hz : f.eval₂ ι y ≠ 0 := by
    have hh : IsCoprime (f.eval₂ ι y) (L.d.eval₂ ι y) := hf.map (eval₂RingHom ι y)
    rw [hy, isCoprime_zero_right] at hh
    exact hh.ne_zero
  have ho := p.hasOrder_some ha
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at ho
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp hne) ho ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero (by simpa [IsRoot, eval_map] using hz)]
  simp
omit [CharZero k] in
theorem smul_W_iff {f : k[X]} (hf : f ≠ 0) (ha : a ∈ A.reg) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  constructor
  · intro h
    refine mem_W_iff.mpr ⟨ha, fun K _ ι e p => ?_⟩
    have ho := p.hasOrder_none h
    rw [Branch.smul] at ho
    exact cancel_order (mt (L.subst_poly_eq_zero ..).mp hf) ho
      (by rw [Line.order_subst_none]; exact le_of_eq (by ring))
  · intro h
    simpa using smul_mem_W ((L.algebraMap_mem_Bdd (p := f)).mpr (fun _ => le_rfl)) h
theorem smul_coprime_W_iff {f : k[X]} (hne : f ≠ 0) (hf : IsCoprime f L.d) :
    f • a ∈ A.W n ↔ a ∈ A.W (n - f.natDegree) :=
  ⟨fun h => (smul_W_iff hne (reg_of_smul hne hf h.1)).mp h,
   fun h => (smul_W_iff hne h.1).mpr h⟩
theorem X_sub_C_W_iff {x : k} (hx : L.d.eval x ≠ 0) :
    (X - C x) • a ∈ A.W n ↔ a ∈ A.W (n-1) := by
  rw [smul_coprime_W_iff (X_sub_C_ne_zero _)
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hx)),
    natDegree_X_sub_C, Int.ofNat_one]
variable {I : Type}
section
variable (b : Basis I L.R A) (wt : I → ℕ)
  (hb : ∀ i, b i ∈ A.W (wt i))
  (h : ∀ n (a : A), a ∈ A.W n → ∀ i, b.repr a i ∈ L.Bdd (n-wt i))
public def Frame.ofBasis : A.Frame I where
  toBasis := b
  wt := wt
  mem_reg_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a
    constructor
    · intro ha i
      obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
      exact ⟨_,L.algebraMap_poly (h _ a hn i)⟩
    · intro ha
      rw [← b.sum_repr a]
      refine A.reg.sum_mem fun i _ => ?_
      obtain ⟨p,hp⟩ := ha i
      rw [← hp, IsScalarTower.algebraMap_smul]
      exact A.reg.smul_mem (hb i).1 _
  mem_W_iff := by
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite I
    intro a n
    refine ⟨h _ _, fun ha => ?_⟩
    rw [← b.sum_repr a]
    exact (A.W n).sum_mem fun i _ => by simpa using smul_mem_W (ha i) (hb i)
@[simp] theorem Frame.ofBasis_toBasis : (Frame.ofBasis b wt hb h).toBasis = b := rfl
@[simp] theorem Frame.ofBasis_wt : (Frame.ofBasis b wt hb h).wt = wt := rfl
end
variable [Fintype I]
theorem frame_of_generation (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ n (a : A), a ∈ A.W n →
      ∃ c : I → L.R, (∀ i, c i ∈ L.Bdd (n-wt i)) ∧ ∑ i, c i • g i = a) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  have hs : ⊤ ≤ Submodule.span L.R (Set.range g) := by
    intro a _
    obtain ⟨m,ha⟩ := exists_d_pow_smul_reg a
    obtain ⟨n,hn⟩ := reg_iff_exists_W.mp ha
    obtain ⟨c,_,hc⟩ := h _ _ hn
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, _root_.map_pow] at hc
    rw [← Submodule.smul_mem_iff_of_isUnit _ (L.d_unit.pow m), ← hc]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let b := basisOfTopLeSpanOfCardEqFinrank g hs hcard
  have hb : ⇑b = g := coe_basisOfTopLeSpanOfCardEqFinrank ..
  rw [← hb] at hg h ⊢
  refine ⟨Frame.ofBasis b wt hg ?_, fun _ => rfl, rfl⟩
  intro n a ha i
  obtain ⟨c,hc,rfl⟩ := h n a ha
  classical
  simpa [Finsupp.single_apply] using hc i
theorem frame_of_specialization {x : k} (hx : L.d.eval x ≠ 0)
    (g : I → A) (wt : I → ℕ)
    (hcard : Fintype.card I = A.deg)
    (hg : ∀ i, g i ∈ A.W (wt i))
    (h : ∀ (n : ℕ) (a : A), a ∈ A.W n →
      ∃ c : I → k, (∀ i, n < wt i → c i = 0) ∧
        ∃ b : A, a - ∑ i, c i • g i = (X - C x) • b) :
    ∃ F : A.Frame I, (∀ i, F i = g i) ∧ F.wt = wt := by
  refine frame_of_generation g wt hcard hg ?_
  intro n
  induction n using (measure (fun n : ℤ => (n+1).toNat)).wf.induction with
  | h n ih =>
    intro a ha
    rcases lt_or_ge n 0 with hn|hn
    · rw [A.W_neg hn, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
    lift n to ℕ using hn
    obtain ⟨c,hc,b,hb⟩ := h n a ha
    have hb' : b ∈ A.W ((n:ℤ)-1) := by
      rw [← X_sub_C_W_iff hx, ← hb]
      refine (A.W n).sub_mem ha ((A.W n).sum_mem fun i _ => ?_)
      rcases le_or_gt (wt i) n with hi|hi
      · exact (A.W n).smul_mem _ (A.W_mono (Int.ofNat_le.mpr hi) (hg i))
      · simp [hc i hi]
    have lt : ((n:ℤ)-1+1).toNat < ((n:ℤ)+1).toNat := by omega
    obtain ⟨d,hd,hd'⟩ := ih ((n:ℤ)-1) lt b hb'
    refine ⟨fun i => algebraMap k[X] L.R (X-C x) * d i + algebraMap k L.R (c i), fun i => ?_, ?_⟩
    · apply Submodule.add_mem
      · have hf : algebraMap k[X] L.R (X-C x) ∈ L.Bdd 1 := by simp [-map_sub]
        convert L.mul_mem_Bdd hf (hd i) using 2
        omega
      · rcases le_or_gt (wt i) n with hi|hi
        · rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq]
          simp [hi]
        · simp [hc i hi]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, IsScalarTower.algebraMap_smul]
      rw [← Finset.smul_sum, hd', ← hb, sub_add_cancel]
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype I]
theorem exists_basis_weighted (s : ℕ → Set V)
    (hs : Submodule.span k (⋃ n, s n) = ⊤)
    (hI : Fintype.card I = finrank k V) :
    ∃ (b : Basis I k V) (w : I → ℕ), (∀ i, b i ∈ s (w i)) ∧
      ∀ n, ∀ x ∈ s n, ∀ i, n < w i → b.repr x i = 0 := by
  classical
  have hex : ∃ N, ∃ (b : Basis I k V) (w : I → ℕ),
      (∀ i, b i ∈ s (w i)) ∧ ∑ i, w i = N := by
    obtain ⟨t,ht,hsp,hli⟩ := exists_linearIndependent k (⋃ n, s n)
    let b := Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
    let := Module.Finite.finite_basis b
    let := Fintype.ofFinite t
    let e : I ≃ t := Fintype.equivOfCardEq (hI.trans (finrank_eq_card_basis b))
    choose w hw using fun i => Set.mem_iUnion.mp (ht (e i).property)
    exact ⟨_,b.reindex e.symm,w, by simpa [b], rfl⟩
  obtain ⟨b,w,hb,hw⟩ := Nat.find_spec hex
  refine ⟨b,w,hb,fun n x hx i hi => ?_⟩
  by_contra hne
  have : Nonempty I := ⟨i⟩
  have hli := b.linearIndependent.update i x
    ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hne, by simp⟩
  have hlt : ∑ j, Function.update w i n j < ∑ j, w j := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simpa⟩
    by_cases hj : j = i
    · simpa [hj] using hi.le
    · simp [hj]
  rw [hw] at hlt
  refine Nat.find_min hex hlt ⟨Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank hI).ge, Function.update w i n, fun j => ?_, rfl⟩
  by_cases hj : j = i
  · simpa [hj]
  · simpa [hj] using hb j
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open Polynomial Module
variable {k : Type} [Field k] {L : Line k} (A : Cover L)
namespace Eval
variable {x : k} (hx : L.d.eval x ≠ 0)
public def point : Sol (RingHom.id k) L.R :=
  L.eval _ _ hx.isUnit
theorem point_poly (f : k[X]) :
    point hx (algebraMap k[X] L.R f) = f.eval x := by
  erw [point, Line.sol_poly, Line.eval_t]
  rfl
theorem dvd_of_point {r : L.R} (h : point hx r = 0) :
    algebraMap k[X] L.R (X - C x) ∣ r := by
  obtain ⟨n,f,hf⟩ := IsLocalization.Away.surj L.d r
  have hd : X - C x ∣ f :=
    dvd_iff_isRoot.mpr (by rw [IsRoot, ← point_poly hx, ← hf, _root_.map_mul, h, zero_mul])
  rw [← (L.d_unit.pow n).dvd_mul_right, hf]
  exact _root_.map_dvd _ hd
public def eval : A →ₗ[k] (Fin A.deg → k) where
  toFun a i := point hx (A.basis.repr a i)
  map_add' a b := funext fun i => by simp
  map_smul' r a := funext fun i => by
    simp only [← IsScalarTower.algebraMap_smul (R := k) L.R r a, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    simp
theorem eval_poly_smul (f : k[X]) (a : A) :
    eval A hx (f • a) = f.eval x • eval A hx a := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R]
  funext i
  change point hx (A.basis.repr (_ • a) i) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.map_mul, point_poly]
  rfl
theorem surj : Function.Surjective (eval A hx) := by
  intro v
  exact ⟨∑ i, algebraMap k L.R (v i) • A.basis i, funext fun j => by
    change point hx (A.basis.repr (∑ i, algebraMap k L.R (v i) • A.basis i) j) = _
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp [Finsupp.single_apply, apply_ite (point hx)]⟩
theorem kernel {a : A} (h : eval A hx a = 0) :
    ∃ b : A, a = (X - C x) • b := by
  choose r hr using fun i => dvd_of_point hx (r := A.basis.repr a i) (congrFun h i)
  exact ⟨∑ i, r i • A.basis i, by
    rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Finset.smul_sum]
    simp_rw [← mul_smul, ← hr]
    rw [Basis.sum_repr]⟩
variable [CharZero k]
theorem exists_lift (v : Fin A.deg → k) :
    ∃ n : ℕ, ∃ a ∈ A.W n, eval A hx a = v := by
  obtain ⟨a,ha⟩ := surj A hx v
  obtain ⟨m,hm⟩ := exists_d_pow_smul_reg a
  obtain ⟨n,hn⟩ := reg_iff_exists_W.mp hm
  exact ⟨n,_, (A.W n).smul_mem ((L.d.eval x)^m)⁻¹ hn, by
    rw [map_smul, eval_poly_smul, ha, eval_pow, inv_smul_smul₀ (pow_ne_zero _ hx)]⟩
end Eval
variable [CharZero k]
theorem exists_frame_mem (s : ℕ → Set A)
    (hs : ∀ n : ℕ, Submodule.span k (s n) = A.W n) :
    ∃ F : A.Frame (Fin A.deg), ∀ i, F i ∈ s (F.wt i) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    have : Infinite k := Infinite.of_injective _ Nat.cast_injective
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n, E '' s n) = ⊤ := by
    refine top_unique fun v _ => ?_
    obtain ⟨n,a,ha,rfl⟩ := Eval.exists_lift A hx v
    apply Submodule.span_mono (Set.subset_iUnion _ n)
    rw [← Submodule.map_span, hs]
    exact ⟨a,ha,rfl⟩
  obtain ⟨b,w,hb,hmin⟩ := exists_basis_weighted (I := Fin A.deg) _ hall (by simp)
  choose g hg hg' using hb
  have hw (i) : g i ∈ A.W (w i) := by
    rw [← hs]
    exact Submodule.subset_span (hg i)
  obtain ⟨F,hF,hwt⟩ := frame_of_specialization hx g w (by simp) hw (by
    intro n a ha
    refine ⟨b.repr (E a), fun i hi => ?_, Eval.kernel A hx ?_⟩
    · have hk : A.W n ≤ LinearMap.ker (b.coord i ∘ₗ E) := by
        rw [← hs, Submodule.span_le]
        exact fun y hy => hmin n (E y) ⟨y,hy,rfl⟩ i hi
      exact hk ha
    · change E _ = _
      simp [hg'])
  exact ⟨F,by simpa only [hF,hwt]⟩
theorem exists_frame : Nonempty (A.Frame (Fin A.deg)) :=
  (A.exists_frame_mem (fun n => A.W n) (by simp)).nonempty
public def frame : A.Frame (Fin A.deg) := A.exists_frame.some
theorem finite_W (n : ℤ) : Module.Finite k (A.W n) :=
  A.frame.finite_W n
theorem finrank_W_le (n : ℤ) :
    finrank k (A.W n) ≤ (n+1).toNat * A.deg := by
  rw [A.frame.finrank_W n, mul_comm]
  exact (Finset.sum_le_sum (g := fun _ => (n+1).toNat) fun i _ => by omega).trans_eq
    (by simp)
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace OAI.NumberTheory.Transcendence
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}
theorem exists_basis_pivot (f : I → Dual K V)
    (h : ∀ x : V, (∀ i, f i x = 0) → x = 0) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (p : Fin (finrank K V) → I),
      ∀ x j, b.repr x j = f (p j) x := by
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨d,w,hd,-⟩ := exists_basis_weighted (k := K) (I := Fin (finrank K V))
    (fun _ => Set.range f) (by simpa [Set.iUnion_const]) (by simp [Subspace.dual_finrank_eq])
  choose p hp using hd
  refine ⟨d.dualBasis.map (evalEquiv K V).symm,p,fun x j => ?_⟩
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr, hp]
  rfl
theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  obtain ⟨b,p,hp⟩ := exists_basis_pivot f h
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩ s i
  obtain ⟨y,hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    rw [hp y, ← hy, ← hp]
    simp [Finsupp.single_apply]
  rw [hy,this]
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence
open scoped TensorProduct
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra S B] {σ : R →+* S} {f : A →+* B}
theorem IsChange.isBC (h : IsChange σ f) : IsBC σ f := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  exact .of_equiv h.tensorEquiv.toLinearEquiv (by simp)
theorem IsBC.isChange (h : IsBC σ f) : IsChange σ f := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have hm (x y : S ⊗[R] A) : h.equiv (x*y) = h.equiv x * h.equiv y := by
    induction x with
    | zero => simp
    | add => simp [add_mul, *]
    | tmul s a =>
      induction y with
      | zero => simp
      | add => simp [mul_add, *]
      | tmul => simp [Algebra.smul_def, mul_mul_mul_comm]
  let e : S ⊗[R] A ≃ₐ[S] B := AlgEquiv.ofLinearEquiv h.equiv
    (show h.equiv (1 ⊗ₜ[R] 1) = 1 by simp) hm
  exact .of_tensorEquiv e h.equiv_apply
end OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Transcendence.Curves
open Module Polynomial
variable {k K E : Type} [Field k] [Field K] [Field E]
  {L : Line k} {M : Line K} {N : Line E}
  {σ : k →+* K} {τ : k →+* E}
theorem Line.Change.of_factor
    (u : Change σ L M) (v : Change τ L N)
    (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ M N :=
  ⟨by rw [u.d, Polynomial.map_map, h, v.d]⟩
namespace Cover.Change
variable {A : Cover L} {B : Cover M} {D : Cover N}
  (u : Change σ A B)
public def ofFactor (v : Change τ A D) (ρ : K →+* E) (h : ρ.comp σ = τ) :
    Change ρ B D :=
  let g := B.changeTo (u.line.of_factor v.line ρ h)
  (ofEquiv (((g.comp u).ofEq h).compare v)).comp g
@[simp] theorem ofFactor_apply (v : Change τ A D) (ρ : K →+* E) (h) (a : A) :
    u.ofFactor v ρ h (u a) = v a :=
  compare_apply ..
public def kBasis {I : Type*} (b : Basis I k A) : Basis I K B := u.isChange.basis b
@[simp] theorem kBasis_apply {I : Type*} (b : Basis I k A) (i : I) :
    u.kBasis b i = u (b i) := u.isChange.basis_apply ..
theorem kBasis_repr {I : Type*} (b : Basis I k A) (a : A) (i : I) :
    (u.kBasis b).repr (u a) i = σ (b.repr a i) := u.isChange.basis_repr ..
theorem ofFactor_repr {I : Type*} (b : Basis I k A)
    (v : Change τ A D) (ρ : K →+* E) (h) (z : B) (i : I) :
    (v.kBasis b).repr (u.ofFactor v ρ h z) i = ρ ((u.kBasis b).repr z i) := by
  have he : (u.ofFactor v ρ h).kBasis (u.kBasis b) = v.kBasis b :=
    DFunLike.ext _ _ (by simp)
  rw [← he, kBasis_repr]
theorem mem_range_iff {I : Type*} (b : Basis I k A) (z : B) :
    z ∈ Set.range u ↔ ∀ i, (u.kBasis b).repr z i ∈ Set.range σ := by
  constructor
  · rintro ⟨a,rfl⟩ i; exact ⟨_,(u.kBasis_repr b a i).symm⟩
  · intro h
    choose c hc using h
    let d := (u.kBasis b).repr z
    refine ⟨∑ i ∈ d.support, c i • b i, ?_⟩
    simp only [map_sum, u.smul, hc, ← u.kBasis_apply]
    exact (u.kBasis b).linearCombination_repr z
variable [CharZero k] (n : ℤ)
theorem span_W_of_closed [IsAlgClosed K] :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let := σ.toAlgebra
  have := charZero_of_injective_ringHom σ.injective
  have := B.finite_W n
  let b := Basis.ofVectorSpace k A
  let c := u.kBasis b
  let g (s : K ≃ₐ[k] K) : K →+* K := s.toAlgHom.toRingHom
  let f := fun i => (c.coord i) ∘ₗ (B.W n).subtype
  have h := span_fixed_coordinates g f (fun x hx =>
    Subtype.ext (c.repr.injective (by ext i; simpa [f] using hx i))) (by
      intro s x
      let v := u.ofFactor u (g s) (DFunLike.ext _ _ s.commutes)
      exact ⟨⟨v x.val, v.W_iff.mpr x.property⟩, fun i => (u.ofFactor_repr ..).symm⟩)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact u.W_iff.mpr hx
  rw [← Submodule.map_subtype_top (B.W n), ← h, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := (u.mem_range_iff b x).mpr
    fun i => (Fields.fixed_iff k _).mp fun s => hx s i
  exact ⟨a, u.W_iff.mp (ha.symm ▸ x.property), ha⟩
omit [CharZero k] in
theorem isBC : IsBC σ u := u.isChange.isBC
theorem span_W :
    Submodule.span K (u '' (A.W n : Set A)) = B.W n := by
  let v := B.change (algebraMap K (AlgebraicClosure K))
  have := charZero_of_injective_ringHom σ.injective
  ext b
  rw [← v.isBC.apply_mem_span_image_iff, ← Set.image_comp]
  change _ ∈ Submodule.span _ ((v.comp u) '' _) ↔ _
  rw [(v.comp u).span_W_of_closed, v.W_iff]
public def WMap : A.W n →ₛₗ[σ] B.W n :=
  u.isBC.linearMap.restrict fun _ h => u.W_iff.mpr h
@[simp] theorem WMap_apply (a : A.W n) : (u.WMap n a : B) = u a := rfl
theorem isBC_W : IsBC σ (u.WMap n) :=
  ((show IsBC σ u.isBC.linearMap from u.isBC).restrict_iff_spanMap
    (fun _ h => u.W_iff.mpr h)).mpr (u.span_W n)
public def frame {I : Type} (F : A.Frame I) : B.Frame I :=
  haveI := charZero_of_injective_ringHom σ.injective
  .ofBasis (u.basis F.toBasis) F.wt
    (fun i => by rw [u.basis_apply, u.W_iff]; exact F.mem_W _)
    (by
      intro m z hz i
      rw [← u.span_W m] at hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a,ha,rfl⟩ := hx
        rw [u.basis_repr]
        obtain ⟨p,hp,he⟩ := L.mem_Bdd.mp (F.mem_W_iff.mp ha i)
        rw [← he, u.line.hom_poly, M.algebraMap_mem_Bdd, natDegree_map]
        exact fun h => hp fun hz => h (by simp [hz])
      | zero => simp
      | add => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul c x _ ih =>
        rw [← IsScalarTower.algebraMap_smul M.R c x, map_smul, Finsupp.smul_apply,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ _ ih)
variable {I : Type} (F : A.Frame I)
@[simp] theorem frame_toBasis : (u.frame F).toBasis = u.basis F.toBasis := rfl
@[simp] theorem frame_apply (i : I) : u.frame F i = u (F i) := u.basis_apply ..
@[simp] theorem frame_wt : (u.frame F).wt = F.wt := rfl
theorem frame_repr (a : A) (i : I) :
    (u.frame F).repr (u a) i = u.line.hom (F.repr a i) :=
  u.basis_repr ..
theorem frame_coordPoly {a : A} (ha : a ∈ A.reg) (i : I) :
    (u.frame F).coordPoly i (u a) = (F.coordPoly i a).map σ := by
  apply M.injective
  rw [(u.frame F).algebraMap_coordPoly (u.reg_iff.mpr ha), u.frame_repr, ← u.line.hom_poly,
    F.algebraMap_coordPoly ha]
theorem WBasis_frame (s : F.WIdx n) :
    (u.frame F).WBasis n s = u.WMap n (F.WBasis n s) := by
  apply Subtype.ext
  erw [Frame.WBasis_apply, WMap_apply, Frame.WBasis_apply]
  simp
theorem WBasis_frame_repr (a : A.W n) (s : F.WIdx n) :
    ((u.frame F).WBasis n).repr (u.WMap n a) s = σ ((F.WBasis n).repr a s) := by
  calc
    _ = ((u.frame F).coordPoly s.1 (u (a : A))).coeff s.2 :=
      (u.frame F).WBasis_repr n (u.WMap n a) s
    _ = ((F.coordPoly s.1 a).map σ).coeff s.2 :=
      congrArg (fun q : Polynomial K => q.coeff s.2) (u.frame_coordPoly F a.property.1 s.1)
    _ = _ := by rw [Polynomial.coeff_map, F.WBasis_repr]
include u in
theorem finrank_W :
    finrank K (B.W n) = finrank k (A.W n) := by
  rw [(u.frame A.frame).finrank_W, A.frame.finrank_W, frame_wt]
public def regHom : A.reg →+* B.reg where
  toFun a := ⟨u a,u.reg_iff.mpr a.2⟩
  map_zero' := Subtype.ext (map_zero u)
  map_one' := Subtype.ext (map_one u)
  map_add' _ _ := Subtype.ext (map_add u _ _)
  map_mul' _ _ := Subtype.ext (map_mul u _ _)
@[simp] theorem regHom_apply (a : A.reg) :
    (u.regHom a : B) = u a := rfl
theorem isChange_reg_poly :
    IsChange (mapRingHom σ) u.regHom :=
  IsChange.of_basis A.frame.regBasis (u.frame A.frame).regBasis
    (fun p => Subtype.ext (u.map_poly p))
    (fun _ => Subtype.ext (by simp))
theorem isChange_reg : IsChange σ u.regHom := by
  have h : IsChange σ (mapRingHom σ) :=
    .of_basis (Polynomial.basisMonomials k) (Polynomial.basisMonomials K) (by simp) (by simp)
  exact h.vertical u.isChange_reg_poly
end Cover.Change
namespace Cover
open LaurentSeries
variable {A : Cover L} {a : A}
theorem divide_reg {f : k[X]} (hf : IsUnit (algebraMap k[X] L.R f))
    (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (f.map σ) : ℤ) * e)) :
    ∃ b ∈ A.reg, f • b = a := by
  have hu : IsUnit (algebraMap k[X] A f) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    exact hf.map _
  obtain ⟨b,hb⟩ := hu.dvd (a := a)
  refine ⟨b, reg_of_branch hd (fun y hy => ?_), (Algebra.smul_def ..).trans hb.symm⟩
  obtain ⟨e,he,ho⟩ := h y hy
  refine ⟨e,he,fun p => ?_⟩
  specialize ho p
  rw [hb, IsScalarTower.algebraMap_apply k[X] L.R A, _root_.map_mul,
    p.algebraMap_apply] at ho
  exact cancel_order (hf.map _ |>.ne_zero) ho (by rw [Line.order_subst_some, add_zero])
variable [CharZero k]
theorem divide_d {n : ℤ} (hd : (L.d.map σ).Splits)
    (h : ∀ y, L.d.eval₂ σ y = 0 → ∃ e, A.Unwinds σ (some y) e ∧
      ∀ p : A.Branch σ (some y) e,
        HasOrder (p.val a) ((rootMultiplicity y (L.d.map σ) : ℤ) * e))
    {e : ℕ+} (he : A.Unwinds σ none e)
    (hi : ∀ p : A.Branch σ none e, HasOrder (p.val a) (-n * e)) :
    ∃ b ∈ A.W (n - L.d.natDegree), L.d • b = a := by
  obtain ⟨b,hb,rfl⟩ := divide_reg L.d_unit hd h
  exact ⟨b,(smul_W_iff L.ne hb).mp (he.mem_W_iff.mpr ⟨A.reg.smul_mem hb _, hi⟩),rfl⟩
variable [IsAlgClosed k] {x : k} {e : ℕ+}
theorem divide_at_puncture (hx : L.d.eval x = 0) (he : A.Unwinds (.id k) (some x) e)
    (ha : a ∈ A.reg) (h : ∀ p : A.Branch (.id k) (some x) e, HasOrder (p.val a) e) :
    ∃ b ∈ A.reg, (X-C x) • b = a := by
  have hu : IsUnit (algebraMap k[X] L.R (X-C x)) :=
    isUnit_of_dvd_unit (_root_.map_dvd _ (dvd_iff_isRoot.mpr hx)) L.d_unit
  refine divide_reg (σ := RingHom.id k) hu (IsAlgClosed.splits _) fun y hy => ?_
  classical
  rw [Polynomial.map_id, rootMultiplicity_X_sub_C]
  split
  · subst y
    exact ⟨e,he,by simpa using h⟩
  · obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) (some y)
    exact ⟨d,hd,fun p => by simpa using p.hasOrder_some ha⟩
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Descent ===
section
section
noncomputable section
open Module
namespace OAI.NumberTheory.Transcendence.Curves
variable {K F V : Type*} [Field K] [Field F] [Algebra F K]
theorem li_invariants [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    {S I : Type*} (g : S → K →+* K)
    (hg : ∀ x, (∀ s, g s x = x) → x ∈ Set.range (algebraMap F K))
    (f : ∀ s, V →ₛₗ[g s] V)
    (v : I → V) (hv : ∀ s i, f s (v i) = v i)
    (h : LinearIndependent F v) : LinearIndependent K v := by
  rw [linearIndependent_iff_finset_linearIndependent] at h ⊢
  intro t
  let P : Submodule K (t → K) := {
    carrier := {a | ∑ i : t, a i • v i = 0}
    zero_mem' := by simp
    add_mem' := by simp [add_smul, Finset.sum_add_distrib]; intros; simp [*]
    smul_mem' := by simp [mul_smul, ← Finset.smul_sum]; intros; simp [*] }
  have hs := span_fixed_coordinates g
    (fun i => (LinearMap.proj i).comp P.subtype)
    (fun x hx => Subtype.ext (funext hx)) (by
      rintro s ⟨a,ha⟩
      refine ⟨⟨fun i => g s (a i), ?_⟩, fun _ => rfl⟩
      change ∑ i : t, a i • v i = 0 at ha
      simpa [map_sum,hv] using! congrArg (f s) ha)
  have h0 : (⊤ : Submodule K P) ≤ ⊥ := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    rintro ⟨a,ha⟩ hfix
    choose b hb using fun i => hg (a i) (fun s => hfix s i)
    have hu : ∑ i : t, b i • v i = 0 := by
      simp_rw [← IsScalarTower.algebraMap_smul K (b _), hb]
      exact ha
    refine Submodule.mem_bot _ |>.mpr (Subtype.ext (funext fun i => ?_))
    show a i = 0
    rw [← hb, Fintype.linearIndependent_iff.mp (h t) b hu i, map_zero]
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  have he : (⟨a,ha⟩ : P) = 0 := (Submodule.mem_bot _).mp (h0 trivial)
  exact congrArg (fun x => x.val i) he
variable {k : Type} [Field k] [Algebra k ℂ]
theorem finite_field_keys {I : Type} [Finite I] (key : (ℂ ≃ₐ[k] ℂ) → I)
    (E : IntermediateField k ℂ)
    (h : ∀ σ τ, key σ = key τ → ∀ x ∈ E, σ x = τ x) : FiniteDimensional k E := by
  let G := ℂ ≃ₐ[k] ℂ
  let g (σ : G) : ℂ →+* ℂ := σ.toAlgHom.toRingHom
  have : CharZero k := CharZero.of_module ℂ
  let f (σ : G) : (G → ℂ) →ₛₗ[g σ] (G → ℂ) := {
    toFun v τ := σ (v (σ⁻¹ * τ))
    map_add' _ _ := funext fun _ => map_add σ _ _
    map_smul' _ _ := funext fun _ => map_mul σ _ _ }
  let b := Free.chooseBasis k E
  let v : E →ₗ[k] (G → ℂ) :=
    LinearMap.pi fun σ => σ.toLinearMap.comp E.val.toLinearMap
  have hv σ x : f σ (v x) = v x := funext fun τ => σ.apply_symm_apply (τ x)
  have vi : Function.Injective v := fun _ _ e => Subtype.ext (congrFun e 1)
  have ht := li_invariants g (fun x => (Fields.fixed_iff k x).mp) f
    _ (fun σ i => hv σ (b i)) (b.linearIndependent.map' v (LinearMap.ker_eq_bot.mpr vi))
  let u (x : E) (i : I) : ℂ := Function.invFun key i x
  let T : (I → ℂ) →ₗ[ℂ] G → ℂ := LinearMap.pi fun σ => LinearMap.proj (key σ)
  have hu (x : E) : T (u x) = v x :=
    funext fun σ => h _ σ (Function.invFun_eq ⟨σ,rfl⟩) _ x.property
  simp_rw [← hu] at ht
  have : LinearIndependent ℂ (fun i => u (b i)) := .of_comp T ht
  have := this.finite
  exact Module.Finite.of_basis b
namespace Cover
variable {L : Line k} {M : Line ℂ}
open scoped TensorProduct in
lemma descend_algebra (e : Line.Change (algebraMap k ℂ) L M)
    {D : Type} [CommRing D] [Algebra L.R D] [Algebra k D] [IsScalarTower k L.R D]
    {A : Cover M} (f : D →+* A) (hf : IsChange (algebraMap k ℂ) f)
    (he : ∀ r, f (algebraMap L.R D r) = algebraMap M.R A (e.hom r)) :
    ∃ B : Cover L, Nonempty (Change (algebraMap k ℂ) B A) := by
  let := e.hom.toAlgebra
  have hc : IsChange (algebraMap L.R M.R) f := e.isChange.of_vertical hf he
  have hb : IsChange (algebraMap k L.R) (algebraMap ℂ M.R) := isChange_base e
  have : Module.Free L.R M.R := Module.Free.of_basis (hb.basis (Free.chooseBasis k ℂ))
  have : Module.Finite M.R (M.R ⊗[L.R] D) :=
    .equiv hc.tensorEquiv.symm.toLinearEquiv
  have : Algebra.Etale M.R (M.R ⊗[L.R] D) := .of_equiv hc.tensorEquiv.symm
  have : Module.Finite L.R D := .of_finite_tensorProduct_of_faithfullyFlat M.R
  have : Algebra.Etale L.R D := .of_etale_tensorProduct_of_faithfullyFlat M.R
  exact ⟨Cover.ofRing L D, ⟨⟨f,e,hc⟩⟩⟩
lemma descend_invariants (e : Line.Change (algebraMap k ℂ) L M)
    (A : Cover M) {S : Type*} (g : S → ℂ →+* ℂ)
    (hg : ∀ x, (∀ s, g s x = x) ↔ x ∈ Set.range (algebraMap k ℂ))
    (t : ∀ s, Change (g s) A A)
    (hs : Submodule.span M.R {x | ∀ s, t s x = x} = ⊤) :
    ∃ B : Cover L, Nonempty (Change (algebraMap k ℂ) B A) := by
  let := Algebra.compHom A e.hom
  let := Algebra.compHom A (algebraMap k ℂ)
  have : IsScalarTower k ℂ A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L.R A :=
    .of_algebraMap_eq fun x => by
      change algebraMap ℂ A _ = algebraMap M.R A (e.hom _)
      rw [e.hom_base, ← IsScalarTower.algebraMap_apply ℂ M.R]
  let D : Subalgebra L.R A := {
    carrier := {x | ∀ s, t s x = x}
    add_mem' := fun hx hy s => by rw [map_add,hx s,hy s]
    mul_mem' := fun hx hy s => by rw [map_mul,hx s,hy s]
    algebraMap_mem' := fun r s => by
      have h : (t s).line.hom.comp e.hom = e.hom :=
        L.hom_ext (fun x => by simp [(hg _).mpr ⟨x,rfl⟩]) (by simp)
      exact ((t s).map_L _).trans (congrArg _ (DFunLike.congr_fun h r)) }
  let b := Free.chooseBasis k D
  let v := D.val.toLinearMap.restrictScalars k
  have hi : LinearIndependent ℂ (v ∘ b) :=
    li_invariants g (fun x => (hg x).mp) (fun s => (t s).isBC.linearMap)
      _ (fun s i => (b i).property s) (b.linearIndependent.map' v
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  let P := Submodule.span ℂ (Set.range (v ∘ b))
  have hD : ∀ x : D, v x ∈ P := by
    have h : (⊤ : Submodule k D) ≤ Submodule.comap v (P.restrictScalars k) := by
      rw [← b.span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨i,rfl⟩)
    exact fun _ => h trivial
  have hp : ⊤ ≤ P := by
    intro x hx; clear hx
    have hx := hs.ge (Set.mem_univ x)
    suffices ∀ r : M.R, r • x ∈ P by simpa using this 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => exact fun r => by rw [smul_add]; exact P.add_mem (hx r) (hy r)
    | smul _ _ _ hx => exact fun r => by rw [smul_smul]; exact hx _
    | mem x hx =>
      intro r
      induction r using e.isChange.induction with
      | add _ _ hr hs => rw [add_smul]; exact P.add_mem hr hs
      | smul c r =>
        rw [smul_assoc]
        apply P.smul_mem
        have he : v (r • (⟨x,hx⟩ : D)) = e.hom r • x := by
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl
        exact he ▸ hD _
  let w : D →ₛₗ[algebraMap k ℂ] A :=
    { toFun := v
      map_add' := map_add v
      map_smul' := fun c x => by rw [map_smul, IsScalarTower.algebraMap_smul] }
  refine descend_algebra e D.val.toRingHom (IsBC.isChange ?_) (fun _ => rfl)
  exact IsBC.of_basis b (.mk hi hp) w fun i => by rw [Basis.coe_mk]; rfl
end Cover
lemma finite_marked_keys [FreeLine] {S : Finset ℂ} {G J : Type} [Finite J]
    {X : G → Type} [∀ i, TopologicalSpace (X i)]
    (p : ∀ i, X i → U S) (hp : ∀ i, FinCovering (p i))
    (d : ℕ) (hd : ∀ i x, Nat.card (Pfiber (p i) x) = d)
    (y : J → U S) (q : ∀ i, J → X i) (hq : ∀ i j, p i (q i j) = y j) :
    ∃ I : Type, Finite I ∧ ∃ key : G → I, ∀ i k, key i = key k →
      ∃ f : X i ≃ₜ X k, (∀ x, p k (f x) = p i x) ∧ ∀ j, f (q i j) = q k j := by
  classical
  obtain ⟨b⟩ := FreeLine.basis_U S
  let x := toU S 0
  let t i := Covering.action (hp i).covering
  let e i : Pfiber (p i) x ≃ Fin d :=
    have := (hp i).finite x
    letI := Fintype.ofFinite (Pfiber (p i) x)
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hd])
  let ρ i := (Equiv.permCongrHom (e i)).toMonoidHom.comp ((t i).loops x)
  let m i j : Pfiber (p i) (y j) := ⟨q i j,hq i j⟩
  let label i j := e i ((t i).act (direct _ _) (m i j))
  refine ⟨_, ?_, fun i => (fun s => ρ i (b.gen x s), label i), ?_⟩
  · infer_instance
  intro i k hik
  have he : ρ i = ρ k := b.hom_ext (congrFun (congrArg Prod.fst hik))
  let w := (e i).trans (e k).symm
  obtain ⟨a,ha⟩ := (t i).isoOfLoops (t k) w (by
    intro γ z
    have h := DFunLike.congr_fun (DFunLike.congr_fun he γ) (e i z)
    change e i ((t i).act γ ((e i).symm (e i z))) = e k ((t k).act γ (w z)) at h
    rw [(e i).symm_apply_apply] at h
    exact ((e k).eq_symm_apply).mpr h.symm)
  obtain ⟨f, hf, hf'⟩ := Covering.exists_homeo (hp i).covering (hp k).covering a
  refine ⟨f,hf, fun j => (hf' _ (m i j)).trans (congrArg Subtype.val (show _ = m k j from ?_))⟩
  change a.e _ (m i j) = m k j
  apply ((t k).act (direct _ x)).injective
  rw [a.commutes, ha]
  exact (e k).symm_apply_eq.mpr (congrFun (congrArg Prod.snd hik) j)
namespace Cover
public abbrev AutHom (σ : (ℂ ≃ₐ[k] ℂ)) : ℂ →+* ℂ := σ.toAlgHom.toRingHom
variable {M : Line ℂ}
lemma twist_point {A B : Cover M} {σ : (ℂ ≃ₐ[k] ℂ)} (t : Change (AutHom σ) A B) (x : A.Pt (RingHom.id ℂ)) :
    ∃ y : B.Pt (RingHom.id ℂ), ∀ a, y (t a) = σ (x a) :=
  ⟨(t.pt (RingHom.id ℂ)).symm (x.map (AutHom σ)), t.pt_symm_apply (RingHom.id ℂ) _⟩
lemma twist_keys [FreeLine] (L : Line k) (e : Line.Change (algebraMap k ℂ) L M)
    (A : Cover M) {J : Type} [Finite J] (x : J → A.Pt (RingHom.id ℂ))
    (hx : ∀ j, A.z (x j) ∈ Set.range (algebraMap k ℂ)) :
    ∃ I : Type, Finite I ∧ ∃ key : (ℂ ≃ₐ[k] ℂ) → I, ∀ σ τ, key σ = key τ →
      ∃ t : Change (AutHom (τ⁻¹ * σ)) A A, ∀ j a, x j (t a) = (τ⁻¹ * σ) (x j a) := by
  let d (σ : (ℂ ≃ₐ[k] ℂ)) := e.of_factor e (AutHom σ) (DFunLike.ext _ _ σ.commutes)
  let B σ := A.mapTo (d σ)
  let u σ : Change _ A (B σ) := A.changeTo (d σ)
  choose q hq using fun σ j => twist_point (u σ) (x j)
  obtain ⟨I,hI,key,h⟩ := finite_marked_keys (fun σ => (B σ).proj (RingHom.id ℂ))
    (fun σ => (B σ).proj_finCovering (RingHom.id ℂ)) A.deg
    (fun σ z => ((B σ).card_fiber_proj ..).trans (u σ).deg)
    (fun j => A.proj (RingHom.id ℂ) (x j)) q (by
      intro σ j
      apply Subtype.ext
      change q σ j (B σ).t = x j A.t
      obtain ⟨a,ha : _ = x j A.t⟩ := hx j
      rw [← (u σ).map_t, hq, ← ha, AlgEquiv.commutes])
  refine ⟨I,hI,key,fun σ τ hστ => ?_⟩
  obtain ⟨f,hz,hq'⟩ := h τ σ hστ.symm
  obtain ⟨v,hv⟩ := exists_equiv_of_full f (fun z => congrArg Subtype.val (hz z))
    fun g hg hg' => (existsUnique_pull g hg hg').exists
  let w := (u τ).ofFactor (Change.id A) (AutHom τ⁻¹)
    (DFunLike.ext _ _ τ.symm_apply_apply)
  refine ⟨w.comp ((Change.ofEquiv v).comp (u σ)), fun j a => ?_⟩
  change x j (w (v (u σ a))) = τ.symm (σ (x j a))
  have hw b : x j (w b) = τ.symm (q τ j b) := by
    obtain ⟨r,rfl⟩ := (u τ).surjective τ.surjective b
    unfold w
    rw [Change.ofFactor_apply, hq τ j r, τ.symm_apply_apply]; rfl
  rw [hw, ← hq, ← hq', ← hv]
  rfl
theorem descend_finite [FreeLine] (L : Line k)
    (e : Line.Change (algebraMap k ℂ) L M) (A : Cover M) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧
      ∃ B : Cover (L.map (algebraMap k E)), Nonempty (Change (algebraMap E ℂ) B A) := by
  classical
  have : CharZero k := CharZero.of_module ℂ
  let n : ℤ := (Finset.univ.sup A.frame.wt : ℕ)
  let X := {p : A.Pt (RingHom.id ℂ) // A.z p ∈ Set.range (algebraMap k ℂ)}
  let f (p : X) : Module.Dual ℂ (A.W n) := {
    toFun a := p.val a.val
    map_add' _ _ := map_add _ _ _
    map_smul' c a := by
      change p.val (c • a.val) = c * _
      rw [Algebra.smul_def, map_mul, Sol.commutes]; rfl }
  have := A.finite_W n
  obtain ⟨b,x,hb⟩ := exists_basis_pivot f (fun a h => Subtype.ext (by
    refine A.eq_of_eval (RingHom.id ℂ) (Set.infinite_range_of_injective (algebraMap k ℂ).injective) ?_
    intro p hp
    exact (h ⟨p,hp⟩).trans (map_zero p).symm))
  change ∀ a i, b.repr a i = (x i).val a.val at hb
  obtain ⟨I,hI,key,h⟩ := twist_keys L e A (fun j => (x j).val) (fun j => (x j).property)
  let S := {p : ((ℂ ≃ₐ[k] ℂ)) × ((ℂ ≃ₐ[k] ℂ)) // key p.1 = key p.2}
  let g (s : S) := s.val.2⁻¹ * s.val.1
  choose t ht using (fun s : S => h _ _ s.property)
  let E : IntermediateField k ℂ := {
    carrier := {z | ∀ s, g s z = z}
    add_mem' := fun ha hb s => by rw [map_add,ha s,hb s]
    mul_mem' := fun ha hb s => by rw [map_mul,ha s,hb s]
    algebraMap_mem' := fun x s => (g s).commutes x
    inv_mem' := fun _ ha s => by rw [map_inv₀,ha s] }
  refine ⟨E,finite_field_keys key E (fun σ τ he z hz => ?_), ?_⟩
  · have h : τ.symm (σ z) = z := hz ⟨⟨σ,τ⟩,he⟩
    rw [← τ.apply_symm_apply (σ z), h]
  refine descend_invariants ((L.change _).of_factor e (algebraMap E ℂ) rfl)
    A (fun s => AutHom (g s)) (fun z => ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by
      rintro ⟨z,rfl⟩; exact z.property⟩) t ?_
  have inv i s : t s (b i).val = (b i).val := by
    have he : (⟨_, (t s).W_iff.mpr (b i).property⟩ : A.W n) = b i := by
      apply b.repr.injective
      ext j
      rw [hb, ht, ← hb]
      simp [Finsupp.single_apply]
    exact congrArg Subtype.val he
  let P := Submodule.span M.R {a | ∀ s, t s a = a}
  have hsub : (⊤ : Submodule ℂ (A.W n)) ≤
      Submodule.comap (A.W n).subtype (P.restrictScalars ℂ) := by
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact show (b i).val ∈ P from Submodule.subset_span (inv i)
  apply top_unique
  rw [← A.frame.toBasis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have hw : (A.frame.wt i : ℤ) ≤ n :=
    Int.ofNat_le.mpr (Finset.le_sup (f := A.frame.wt) (Finset.mem_univ i))
  exact hsub (show (⟨_,A.W_mono hw (A.frame.mem_W i)⟩ : A.W n) ∈ (⊤ : Submodule ℂ _) from trivial)
end Cover
theorem Cover.RET.assemblyStep [FreeLine] (hs : Kernel.SeparatorClaim.{0}) : Cover.RET where
  full := Cover.existsUnique_pull
  ess_surj_finite {F} _ _ L {X} _ p hp hf := by
    let M := L.map (algebraMap F ℂ)
    have h : L.poles (algebraMap F ℂ) = M.poles (RingHom.id ℂ) := (L.poles_map (algebraMap F ℂ) (RingHom.id ℂ)).symm
    revert p
    rw [h]
    intro p hp hf
    obtain ⟨A,f,hf⟩ := Realization.exists_cover_complex M hs p ⟨hp,hf⟩
    obtain ⟨E,hE,B,⟨t⟩⟩ := A.descend_finite L (L.change _)
    exact ⟨E,hE,B,f.trans (t.homeo rfl),fun x => (t.z_homeo rfl _).trans (hf x)⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp ===
section
section
noncomputable section
open scoped LaurentSeries Polynomial
open Module TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public instance cuspAlgebra : Algebra L.R k⸨X⸩ :=
  let h : IsUnit (algebraMap k[X] k⸨X⸩ L.d) :=
    ((map_ne_zero_iff _ (Polynomial.algebraMap_hahnSeries_injective ℤ)).mpr L.ne).isUnit
  (IsLocalization.Away.lift L.d h).toAlgebra
theorem cusp_poly (f : k[X]) :
    algebraMap L.R k⸨X⸩ (algebraMap k[X] L.R f) = algebraMap k[X] k⸨X⸩ f :=
  IsLocalization.Away.lift_eq ..
theorem cusp_t :
    algebraMap L.R k⸨X⸩ L.t = HahnSeries.single 1 (1:k) := by
  rw [t, cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X]
theorem cusp_const (a : k) :
    algebraMap L.R k⸨X⸩ (algebraMap k L.R a) = HahnSeries.C a := by
  rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq,
    cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C,
    HahnSeries.ofPowerSeries_C]
theorem cusp_injective : Function.Injective (algebraMap L.R k⸨X⸩) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  obtain ⟨⟨f,s⟩, h⟩ := IsLocalization.surj (Submonoid.powers L.d) a
  change a * algebraMap _ _ s.val = algebraMap _ _ f at h
  have : algebraMap k[X] k⸨X⸩ f = 0 := by
    rw [← cusp_poly L, ← h, map_mul, ha, zero_mul]
  have hf : f = 0 := Polynomial.algebraMap_hahnSeries_injective ℤ (by simpa using this)
  rw [hf, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (IsLocalization.map_units L.R s).ne_zero
end Line
namespace Cover
variable {L : Line k}
public abbrev Cusp (A : Cover L) := k⸨X⸩ ⊗[L.R] A
variable (A : Cover L)
public def cusp : A →ₐ[L.R] A.Cusp := Algebra.TensorProduct.includeRight
variable {A}
variable {ι : Type*}
namespace Cusp
public def coord (s : A.Cusp) (b : Basis ι L.R A) (i : ι) : k⸨X⸩ :=
  (b.baseChange k⸨X⸩).repr s i
theorem sum_tmul_coord [Fintype ι] (s : A.Cusp) (b : Basis ι L.R A) :
    ∑ i, s.coord b i ⊗ₜ[L.R] b i = s := by
  simpa [coord, TensorProduct.smul_tmul'] using (b.baseChange k⸨X⸩).sum_repr s
public def mulMat [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A) :
    A.Cusp →ₐ[k⸨X⸩] Matrix ι ι k⸨X⸩ :=
  Algebra.leftMulMatrix (b.baseChange k⸨X⸩)
theorem mulMat_apply [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A)
    (s : A.Cusp) (i j : ι) :
    mulMat b s i j = coord (s * A.cusp (b j)) b i := by
  rw [mulMat, Algebra.leftMulMatrix_eq_repr_mul, Basis.baseChange_apply]
  rfl
section
variable {R : Type*} [CommRing R] (f : k⸨X⸩ →+* R) (g : A →+* R)
public def eval
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k))) :
    A.Cusp →+* R :=
  let sol : Sol (f.comp HahnSeries.C) A := ⟨g, hc⟩
  let rel : Sol (f.comp (algebraMap L.R k⸨X⸩)) A :=
    ⟨g, by
      let y : Sol (f.comp HahnSeries.C) L.R :=
        ⟨f.comp (algebraMap L.R k⸨X⸩), fun c => by simp [Line.cusp_const]⟩
      have : A.res sol = y := by
        refine L.sol_ext ?_
        change g A.t = f _
        rw [L.cusp_t, ht]
      intro r
      exact DFunLike.congr_fun this r⟩
  Sol.extendTensor rel |>.toRingHom
@[simp] theorem eval_tmul
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k)))
    (s : k⸨X⸩) (a : A) :
    eval f g hc ht (s ⊗ₜ[L.R] a) = f s * g a := by
  simp only [eval, Sol.coe_toRingHom, Sol.extendTensor_tmul]
  rfl
end
end Cusp
end Cover
end OAI.NumberTheory.Transcendence.Curves
namespace LaurentSeries
public def HasDenom {k : Type} [Field k] (s : k⸨X⸩) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d:k) * s.coeff i)
end LaurentSeries
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Different ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}
private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]
variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred
theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)
theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero
end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}
theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame
variable (F : A.Frame I) {x : Option K} {e : ℕ+}
public def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i
public def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)
theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)
theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp
public def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)
theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]
private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed
variable [CharZero k] [IsAlgClosed k] [Fintype I]
private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [_root_.map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _
omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))
private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh
end Closed
variable [CharZero k]
theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]
theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i
theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))
theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega
theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))
theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩
theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))
variable [Fintype I]
omit [CharZero k] [Fintype I] in
theorem local_inner [DecidableEq I] (he : A.Unwinds ι x e) (i j : I) :
    ∑ p : A.Branch ι x e, F.localEntry p i * F.localDual p j =
      if i = j then 1 else 0 := by
  simp only [localEntry,localDual]
  simp_rw [mul_mul_mul_comm (single _ _) _ (single _ _)]
  rw [← Finset.mul_sum, he.isSplitting.coord]
  split
  · subst j
    rw [single_mul_single, add_neg_cancel,mul_one,mul_one]
    rfl
  · rw [mul_zero]
omit [CharZero k] in
theorem recover_local_coordinates (he : A.Unwinds ι x e)
    (v : I → K⸨X⸩) (j : I) :
    ∑ p : A.Branch ι x e, (∑ i, v i * F.localEntry p i) * F.localDual p j =
      v j := by
  classical
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, F.local_inner he]
  simp
theorem local_order_iff (he : A.Unwinds ι x e) (v : I → K⸨X⸩) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (∑ i, expand e (v i) * F.localEntry p i) (e*n)) ↔
      (∀ i, HasOrder (v i) n) := by
  refine ⟨fun h i => ?_, fun h p => ?_⟩
  · rw [← sub_add_cancel n 1]
    apply hasOrder_of_expand_strict (d := e)
    rw [← F.recover_local_coordinates he (fun j => expand e (v j)) i]
    exact hasOrder_sum fun p _ =>
      ((h p).mul (F.bound_localDual p i)).mono (le_of_eq (by ring))
  · exact hasOrder_sum fun i _ =>
      (((h i).expand e).mul (F.regular_localEntry p i)).mono (by simp)
theorem branch_order_iff (he : A.Unwinds ι x e) (a : A) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) (e*n)) ↔
      (∀ i, HasOrder (L.subst ι x 1 (F.repr a i)) (n + F.shift x i)) := by
  let v (i) := single (-(F.shift x i)) 1 * L.subst ι x 1 (F.repr a i)
  have h (p : A.Branch ι x e) :
      ∑ i, expand e (v i) * F.localEntry p i = p.val a := by
    conv_rhs => rw [← F.toBasis.sum_repr a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localEntry, Branch.smul]
    dsimp [v]
    rw [map_mul, expand_single, L.expand_subst, mul_one,
      mul_mul_mul_comm, single_mul_single, mul_neg, mul_comm (e:ℤ),
      neg_add_cancel, mul_one,
      show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul]
  simp_rw [← h]
  rw [F.local_order_iff he]
  simp only [v, hasOrder_single_one_mul_iff, sub_neg_eq_add]
end Frame
open TensorProduct Module
variable {e : ℕ+}
namespace Cusp
public def overfield (ι : k →+* K) (e : ℕ+) : k⸨X⸩ →+* K⸨X⸩ :=
  (expand e).toRingHom.comp (mapHom ι)
@[simp] theorem overfield_apply (v : k⸨X⸩) :
    overfield ι e v = expand e (mapHom ι v) := rfl
public def evalBranch (p : A.Branch ι (some 0) e) : Sol (overfield ι e) A.Cusp :=
  ⟨eval (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]), fun v => by
    rw [Algebra.TensorProduct.algebraMap_apply, eval_tmul]
    simp⟩
theorem evalBranch_tmul (p : A.Branch ι (some 0) e) (v : k⸨X⸩) (a : A) :
    evalBranch p (v ⊗ₜ[L.R] a) = overfield ι e v * p.val a :=
  eval_tmul (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]) v a
@[simp] theorem evalBranch_cusp (p : A.Branch ι (some 0) e) (a : A) :
    evalBranch p (A.cusp a) = p.val a := by
  change evalBranch p (1 ⊗ₜ[L.R] a) = _
  rw [evalBranch_tmul, map_one, one_mul]
theorem splitting (he : A.Unwinds ι (some 0) e) :
    Sol.IsSplitting (fun p : A.Branch ι (some 0) e => evalBranch p) :=
  .of_basis (A.basis.baseChange k⸨X⸩) (he.isSplitting.basis A.basis)
    (fun i p => by
      simp [evalBranch_tmul]
      exact he.isSplitting.basis_apply A.basis i p)
theorem evalBranch_coord [Fintype I] (b : Basis I L.R A)
    (p : A.Branch ι (some 0) e) (v : A.Cusp) :
    evalBranch p v =
      ∑ i, expand e (mapHom ι (v.coord b i)) * p.val (b i) := by
  conv_lhs => rw [← v.sum_tmul_coord b, map_sum]
  simp [evalBranch_tmul]
end Cusp
namespace Frame
variable [CharZero k] (F : A.Frame I)
theorem order_cusp_iff (he : A.Unwinds ι (some 0) e) (v : A.Cusp) (n : ℤ) :
    (∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n)) ↔
      ∀ i, HasOrder (v.coord F.toBasis i) n := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  simp_rw [Cusp.evalBranch_coord F.toBasis]
  simpa [localEntry, shift, hasOrder_mapHom_iff ι.injective] using
    F.local_order_iff he (fun i => mapHom ι (v.coord F.toBasis i)) (n := n)
theorem mulMat_order [Fintype I] [DecidableEq I]
    (he : A.Unwinds ι (some 0) e) {v : A.Cusp} {n : ℤ}
    (h : ∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n))
    (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) n := by
  rw [Cusp.mulMat_apply]
  refine (F.order_cusp_iff he _ n).mp (fun p => ?_) i
  rw [map_mul, Cusp.evalBranch_cusp]
  exact ((h p).mul (p.hasOrder_some (F.mem_reg j))).mono (by omega)
theorem mulMat_idempotent [Fintype I] [DecidableEq I]
    {v : A.Cusp} (h : IsIdempotentElem v) (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) (some 0)
  refine F.mulMat_order he (fun p => ?_) i j
  rw [mul_zero]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map (Cusp.evalBranch p)) with h|h
  · rw [h]; exact hasOrder_zero _
  · rw [h]; exact hasOrder_one
end Frame
end OAI.NumberTheory.Transcendence.Curves.Cover
namespace LaurentSeries
open HahnSeries
variable {R : Type*} [CommRing R]
public def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R
theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl
@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]
@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]
@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp
theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]
theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'
theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring
theorem derivative_leibniz (s t : R⸨X⸩) :
    derivative R (s*t) = derivative R s*t + s*derivative R t := by
  apply (isUnit_single_one 1).mul_right_inj.mp
  rw [mul_add, ← mul_assoc, mul_left_comm _ s]
  exact euler_mul s t
end LaurentSeries
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}
theorem Branch.euler_apply (p : A.Branch ι x e) (a : A) :
    euler (p.val a) = p.val (A.δ a) * euler (Line.coord x e) := by
  simpa only [p.t] using A.derivation_at p.val (fun b => euler (p.val b)) (by simp)
    (by intros; simp only [map_mul, euler_mul]; ring)
    (by simp) a
private theorem order_mul_iff {s t : K⸨X⸩} (hs : s ≠ 0) (n : ℤ) :
    HasOrder (s*t) n ↔ HasOrder t (n-s.order) := by
  refine ⟨fun h => cancel_order hs h (by omega), fun h => ?_⟩
  exact ((hasOrder_order s).mul h).mono (by omega)
variable [CharZero K] {a : A} {q : k[X]}
private theorem coord_euler (x : Option K) (e : ℕ+) :
    euler (Line.coord x e) ≠ 0 ∧
      (euler (Line.coord x e)).order = x.elim (-(e:ℤ)) (fun _ => e) := by
  cases x <;> simp [order_single]
theorem Branch.order_smul_delta_some {y : K} (p : A.Branch ι (some y) e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a))
      (n + ((rootMultiplicity y (q.map ι) : ℤ)-1)*e) ↔
        HasOrder (euler (p.val a)) n := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_some, Option.elim_some]
  ring_nf
theorem Branch.order_smul_delta_none (p : A.Branch ι none e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a)) (-(n+q.natDegree-1)*e) ↔
      HasOrder (euler (p.val a)) (-n*e) := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_none, Option.elim_none]
  ring_nf
variable {n : ℤ}
theorem smul_delta_mem [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → q.eval₂ ι y = 0)
    (ha : a ∈ A.W n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) := by
  have := ι.charZero
  obtain ⟨e,he⟩ := A.exists_unwinds ι none
  refine he.mem_W_iff.mpr ⟨?_,
    fun p => (p.order_smul_delta_none hq _).mpr (p.hasOrder_none ha).euler⟩
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  have m := (rootMultiplicity_pos (p := q.map ι) (Polynomial.map_ne_zero hq)).mpr
    (by rw [IsRoot, eval_map]; exact hz y hy)
  exact ⟨e,he,fun p =>
    ((p.order_smul_delta_some hq _).mpr (p.hasOrder_some ha.1).euler).mono (by
      rw [zero_add]; exact mul_nonneg (by omega) (by positivity))⟩
theorem d_delta_mem [CharZero k] (ha : a ∈ A.W n) :
    L.d • A.δ a ∈ A.W (n+L.d.natDegree-1) :=
  smul_delta_mem (ι := algebraMap k (AlgebraicClosure k)) L.ne (by simp) ha
theorem smul_delta_mem_iff [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → rootMultiplicity y (q.map ι) = 1)
    (hn : 0 ≤ n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) ↔ a ∈ A.W n := by
  have := ι.charZero
  constructor
  · intro h
    obtain ⟨e,he⟩ := A.exists_unwinds ι none
    refine he.mem_W_iff.mpr ⟨?_,fun p =>
      (hasOrder_euler_iff (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))).mp
        ((p.order_smul_delta_none hq n).mp (p.hasOrder_none h))⟩
    refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
    obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
    refine ⟨e,he,fun p =>
      (hasOrder_euler_iff le_rfl).mp ((p.order_smul_delta_some hq 0).mp ?_)⟩
    simpa [hz y hy] using p.hasOrder_some h.1
  · refine smul_delta_mem (ι := ι) hq fun y hy => ?_
    rw [← eval_map]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hz y hy]; decide)
variable [CharZero k] (A)
open Module
theorem finrank_W_sub {m n : ℤ} (hm : L.d.natDegree ≤ m+1) (hn : L.d.natDegree ≤ n+1) :
    (finrank k (A.W m) : ℤ) - finrank k (A.W n) = A.deg * (m-n) := by
  rw [A.frame.finrank_W m, A.frame.finrank_W n, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have he : (A.deg : ℤ) * (m-n) = ∑ _ : Fin A.deg, (m-n) := by simp [mul_sub]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.frame.wt_le i
  omega
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
theorem irregularity_le (S : Finset k) (hS : ∀ y, y ∈ S ↔ L.d.eval y = 0)
    (f : A →ₗ[k] V) (hf : ∀ a, f a = 0 → ∃ b, A.δ b = a) :
    1 + A.deg * ((S.card : ℤ) - 1) ≤ finrank k V := by
  classical
  let q := ∏ y ∈ S, (X - Polynomial.C y)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hc : q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hu : IsUnit (algebraMap k[X] A q) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    refine IsUnit.map _ ?_
    unfold q
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun y hy => isUnit_of_dvd_unit
      (_root_.map_dvd _ (dvd_iff_isRoot.mpr ((hS y).mp hy))) L.d_unit
  have hz : ∀ y, L.d.eval₂ (.id k) y = 0 → rootMultiplicity y (q.map (.id k)) = 1 := by
    intro y hy
    rw [Polynomial.map_id, ← count_roots, roots_prod_X_sub_C]
    exact Multiset.count_eq_one_of_mem S.2 ((hS y).mpr hy)
  let n : ℤ := L.d.natDegree
  let m := n + q.natDegree - 1
  have hn : 0 ≤ n := by omega
  let d : A.W n →ₗ[k] A.W m :=
    (LinearMap.mulLeft k (algebraMap k[X] A q) ∘ₗ A.δ.toLinearMap).restrict
      (fun a ha => by
        change algebraMap k[X] A q * A.δ a ∈ _
        rw [← Algebra.smul_def]
        exact (smul_delta_mem_iff hq hz hn).mpr ha)
  have hker : d.ker ≠ ⊥ := by
    let x : A.W n := ⟨1,A.W_mono hn A.one_mem_W⟩
    have hx : x ∈ d.ker := LinearMap.mem_ker.mpr (Subtype.ext (by
      change _ * A.δ 1 = 0
      simp))
    intro he
    rw [he, Submodule.mem_bot] at hx
    exact one_ne_zero (congrArg (fun x : A.W n => (x:A)) hx)
  let g := (hu.unit⁻¹ : Aˣ)
  let p : A.W m →ₗ[k] V := f ∘ₗ LinearMap.mulLeft k (g:A) ∘ₗ (A.W m).subtype
  have hp : p.ker ≤ d.range := by
    intro a ha
    obtain ⟨b,hb⟩ := hf ((g:A) * a) ha
    have he : algebraMap k[X] A q * A.δ b = a := by
      rw [hb, ← mul_assoc, ← hu.unit_spec]
      simp [g]
    exact ⟨⟨b,(smul_delta_mem_iff hq hz hn).mp (by rw [Algebra.smul_def, he]; exact a.2)⟩,
      Subtype.ext he⟩
  have := A.finite_W n
  have := A.finite_W m
  rw [show (S.card : ℤ)-1 = m-n by omega, ← A.finrank_W_sub (by omega) (by omega),
    ← p.finrank_range_add_finrank_ker, ← d.finrank_range_add_finrank_ker]
  have h1 := Submodule.finrank_mono hp
  have h2 := p.range.finrank_le
  have h3 : finrank k d.ker ≠ 0 := fun h => hker (Submodule.finrank_eq_zero.mp h)
  omega
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Perfect ===
section
section
noncomputable section
open Filter Topology Asymptotics OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.MumfordTate.M.RH
namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH
variable {S : Finset ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
lemma moderate_branch_of_moderate_deriv
    {a : ℂ} {x : U S} {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}
    {g : ℂ → ℝ} (hg : Moderate g a)
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ g z) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  obtain ⟨n,hn⟩ := hg
  obtain ⟨C,hC⟩ := hn.bound
  let t : ℤ := -n
  refine (moderate_branch (K := max C ‖(t : ℂ)‖)
    (f := fun z p => (f z p, (z - a) ^ t)) (a := a) ?_).imp (fun _ hp =>
    hp.of_isBigO (.of_bound 1 (.of_forall fun z => by
      rw [one_mul, Prod.norm_def]; exact le_max_left ..)))
  filter_upwards [h, hC, self_mem_nhdsWithin] with z hh hc hz
  refine ⟨hh.1, fun p => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hh.2 p
  have hnz := sub_ne_zero.mpr hz
  have hD := (hasDerivAt_zpow t _ (.inl hnz)).comp (h := fun z => z - a) z
    ((hasDerivAt_id' z).sub_const a)
  rw [mul_one] at hD
  refine ⟨_, hd.prodMk hD, ?_⟩
  rw [Prod.norm_def, mul_max_of_nonneg _ _ (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show ‖(z - a) ^ t‖ ≤ _ from le_max_right ..)
    ((norm_nonneg _).trans (le_max_right ..)))
  apply max_le
  · rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hc
    exact hd'.trans ((le_abs_self _).trans (hc.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))
  change ‖z - a‖ * ‖(t : ℂ) * (z - a) ^ (t - 1)‖ ≤ _
  rw [← norm_mul, mul_left_comm, ← zpow_one_add₀ hnz, add_sub_cancel, norm_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
namespace OAI.NumberTheory.Transcendence.Curves
lemma TameFn.of_deriv {S : Finset ℂ} {X : Type} [TopologicalSpace X]
    {p : X → U S} (hp : FinCovering p) {f g : X → ℂ}
    (hg : TameFn (Subtype.val ∘ p) g)
    (hd : ∀ (s : ℂ → X) (z : ℂ), ContinuousAt s z →
      AnalyticAt ℂ ((Subtype.val ∘ p) ∘ s) z →
      AnalyticAt ℂ (f ∘ s) z ∧ HasDerivAt (f ∘ s)
        (g (s z) * deriv ((Subtype.val ∘ p) ∘ s) z) z) :
    TameFn (Subtype.val ∘ p) f := by
  refine ⟨fun hs h => (hd _ _ hs h).1, fun {s a} hy => ?_⟩
  let y := p ∘ s
  let b := Subtype.val ∘ y
  change MeromorphicAt b a at hy
  have hne (z) : Nonempty (Pfiber p (y z)) := ⟨⟨s z, rfl⟩⟩
  have := hp.finite
  choose x hx using fun z => Finite.exists_max fun i : Pfiber p (y z) => ‖g i‖
  have mg : Moderate (fun z => g (x z)) a := hg.growth (s := fun z => (x z).val) <| by
    convert! hy using 1; exact funext fun z => congrArg Subtype.val (x z).property
  have m := (Moderate.of_continuousAt (a := a)
    ((continuousAt_id.sub_const a).norm)).mul
    (mg.norm.mul (Moderate.of_meromorphicAt hy.deriv).norm)
  let T := Covering.action hp.covering
  let := Fintype.ofFinite (Pfiber p (y a))
  let F (z) (q : πpath (y a) (y z)) (i) := f (T.act q i)
  suffices ∃ q : ∀ z, πpath (y a) (y z), Moderate (fun z => F z (q z)) a by
    obtain ⟨q,hq⟩ := this
    refine hq.of_isBigO (.of_bound 1 (.of_forall fun z => ?_))
    rw [one_mul]
    simpa only [F, Equiv.apply_symm_apply] using!
      norm_le_pi_norm (F z (q z)) ((T.act (q z)).symm ⟨s z, rfl⟩)
  apply moderate_branch_of_moderate_deriv m
  filter_upwards [hy.eventually_analyticAt] with z hz
  have cy : ContinuousAt y z := tendsto_subtype_rng.mpr hz.continuousAt
  refine ⟨cy, fun q => ⟨fun i => g (T.act q i) * deriv b z, hasDerivAt_pi.mpr (fun i => ?_), ?_⟩⟩
  · simp_rw [F, T.act_trans]
    let r w := (T.act (direct (y z) (y w)) (T.act q i)).val
    have rz : r z = T.act q i := by simp [r]
    have cr : ContinuousAt r z := by
      rw [ContinuousAt, rz]
      exact (hp.covering.tendsto_monodromy_direct _).comp cy
    have he := hd r z cr
    rw [rz, show (Subtype.val ∘ p) ∘ r = b from
      funext fun w => congrArg Subtype.val (T.act (direct _ (y w)) (T.act q i)).property] at he
    exact (he hz).2
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hx ..) (norm_nonneg _)
namespace Cover
open Analytic KaehlerDifferential
variable {L : Line ℂ} (A : Cover L)
lemma primitive_tame (a : A) {f : A.Pt (RingHom.id ℂ) → ℂ} {hf : ∀ p, HolAt f p}
    (h : OneForm.d f hf = oneForm (RingHom.id ℂ) (A.ω a)) : TameFn A.z f := by
  refine TameFn.of_deriv (A.proj_finCovering (RingHom.id ℂ)) (A.tame_eval (RingHom.id ℂ) a) fun s z hs hz => ?_
  have h2 : HolAt s z := (A.regAt_z_iff hs).mp (holAt_iff.mpr hz)
  have han := ((hf _).comp h2).analyticAt
  refine ⟨han, ?_⟩
  have hd := han.differentiableAt.hasDerivAt
  rw [← OneForm.d_eval f hf h2, h, ω_apply, oneForm_eval_smul, oneForm_eval_D _ h2] at hd
  exact hd
section
variable {k : Type} [Field k] {M : Line k} (B : Cover M) (σ : k →+* ℂ)
theorem oneForm_ω_eval (a : B) (x : B.Pt σ) :
    (oneForm σ (B.ω a)).eval (B.chart σ x).symm (B.z x) = x a := by
  have hz := B.z_mem_chart_target σ x
  rw [ω_apply, oneForm_eval_smul, oneForm_eval_D _ ((B.chart σ x).symm.regAt hz),
    chart_symm_z]
  have h : (fun t => (B.chart σ x).symm t B.t) =ᶠ[𝓝 (B.z x)] id :=
    ((B.chart σ x).open_target.eventually_mem hz).mono fun _ ht => B.z_chart_symm σ x ht
  rw [h.deriv_eq, deriv_id, mul_one]
theorem oneForm_injective : Function.Injective (oneForm σ (A := B)) := by
  rintro s t h
  obtain ⟨a,rfl⟩ := B.ω.surjective s
  obtain ⟨b,rfl⟩ := B.ω.surjective t
  exact congrArg B.ω (B.pt_ext σ fun p => by rw [← oneForm_ω_eval, h, oneForm_ω_eval])
end
variable [IsAnalyticCurve (A.Pt (RingHom.id ℂ))] [ConnectedSpace (A.Pt (RingHom.id ℂ))] (x : A.Pt (RingHom.id ℂ))
theorem integral_injective : Function.Injective (HdR.integral x) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨s, rfl⟩ := classOf_surjective _ _ c
  obtain ⟨a, rfl⟩ := A.ω.surjective s
  obtain ⟨f, hf, he⟩ := exists_primitive x (oneForm (RingHom.id ℂ) (A.ω a))
    (fun γ => DFunLike.congr_fun hc γ)
  obtain ⟨b, hb⟩ := A.algebraize (A.primitive_tame _ he)
  obtain rfl := funext hb
  rw [classOf_eq_zero]
  exact ⟨b, A.oneForm_injective (RingHom.id ℂ) (by rw [oneForm_D]; exact he)⟩
theorem integral_bijective [FreeCover] : Function.Bijective (HdR.integral x) := by
  obtain ⟨hf, he⟩ := FreeCover.loopChar A (RingHom.id ℂ) x
  have := Module.Finite.of_injective _ (A.integral_injective x)
  refine ⟨A.integral_injective x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective (A.integral_injective x)) ?_)
    ).mp (A.integral_injective x)⟩
  have := x.toRingHom.domain_nontrivial
  let f := (classOf ℂ A).comp (A.ω.toLinearMap.restrictScalars ℂ)
  have h := A.irregularity_le _ (L.mem_poles (RingHom.id ℂ)) f fun a ha => by
    obtain ⟨b,hb⟩ := (classOf_eq_zero (A.ω a)).mp ha
    exact ⟨b, A.ω.injective (by rw [ω_δ, hb])⟩
  rw [mul_sub, mul_one, ← Nat.cast_mul] at h
  omega
end Cover
theorem PerfectCover.assemblyStep [FreeCover] : PerfectCover where
  bijective := fun B _ _ x => B.integral_bijective x
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Carrier ===
section
noncomputable section
open Set Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
variable {A : Finset ℂ}
variable {x y z : U A} {p : πpath x y}
variable {n m : ℕ} {R : ℝ}
section
namespace GridPoint
variable {D H : ℕ}
lemma exists_near (z : ℂ) (hD : 0 < D) (hH : ‖z‖ * D + 1 ≤ (H : ℝ)) :
    ∃ w, GridPoint D H w ∧ dist z w ≤ 1 / D := by
  let t := z * D
  have ht : ‖t‖ + 1 ≤ (H : ℝ) := by simpa [t] using hH
  have hr (a : ℝ) (ha : |a| ≤ ‖t‖) : |round a| ≤ (H : ℤ) := by
    have h := abs_sub_abs_le_abs_sub (round a : ℝ) a
    rw [abs_sub_comm (round a : ℝ)] at h
    have : |(round a : ℝ)| ≤ (H : ℝ) := by linarith [abs_sub_round a]
    exact_mod_cast this
  let w : ℂ := ↑(round t.re) + ↑(round t.im) * Complex.I
  refine ⟨w / D, ⟨_, _, hr _ (Complex.abs_re_le_norm t),
    hr _ (Complex.abs_im_le_norm t), rfl⟩, ?_⟩
  have hne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : z - w / D = (t - w) / D := by rw [sub_div, mul_div_cancel_right₀ z hne]
  rw [dist_eq_norm, he, norm_div, Complex.norm_natCast]
  gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (abs_sub_round t.re) (abs_sub_round t.im)
  rw [add_halves] at h
  simpa [w] using h
public def points (D H : ℕ) : Finset ℂ :=
  let s := Finset.Icc (-(H : ℤ)) (H : ℤ)
  (s ×ˢ s).image fun p => (↑p.1 + ↑p.2 * Complex.I) / ↑D
@[simp] lemma mem_points (z : ℂ) : z ∈ points D H ↔ GridPoint D H z := by
  simp only [points, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_Icc, ← abs_le, GridPoint, and_assoc]
  simp_rw [eq_comm (b := z)]
lemma card_points (D H : ℕ) :
    (points D H).card ≤ (2 * H + 1) ^ 2 := by
  have h : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    have h := Int.card_Icc_of_le (-(H : ℤ)) (H : ℤ) (by omega)
    omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, h, pow_two]
end GridPoint
variable {V : U A → Prop} {E : U A → U A → Prop}
lemma Link.subdivide (hn : 0 < n) (hd : segment ℝ (x : ℂ) y ⊆ U A)
    (hv : ∀ u : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y → V u)
    (he : ∀ u v : U A, (u : ℂ) ∈ segment ℝ (x : ℂ) y →
      (v : ℂ) ∈ segment ℝ (x : ℂ) y → dist u v ≤ dist x y / n → E u v) :
    Link V E n (direct x y) := by
  let γ := segPathRep x y hd
  have hγ (a) : (γ a : ℂ) ∈ segment ℝ (x : ℂ) y := segPathRep_mem ..
  have h : Link V E n (direct x (γ 1)) := by
    refine iterate_unit (fun k t => Link V E k (direct x (γ t))) hn ?_ ?_
    · rw [γ.source, direct_refl]
      exact Link.refl
    · intro k _ a b _ hab hk
      have h : dist (γ a) (γ b) ≤ dist x y / n := by
        rw [Subtype.dist_eq, segPathRep_apply, segPathRep_apply, Path.segment_apply,
          Path.segment_apply, dist_lineMap_lineMap]
        change dist a b * dist x y ≤ dist x y / n
        exact (mul_le_mul_of_nonneg_right hab dist_nonneg).trans_eq (by ring)
      rw [← direct_trans (convex_segment ..) hd (left_mem_segment ..) (hγ a) (hγ b)]
      exact hk.step (fun _ => hv _ (hγ a)) (he _ _ (hγ a) (hγ b) h)
  rwa [γ.target] at h
lemma Link.snap (hp : Link V E n p) (hx : V x) (hy : V y)
    {W : U A → Prop} {F : U A → U A → Prop} (f : U A → U A)
    (hv : ∀ x, V x → W (f x))
    (he : ∀ x y, E x y →
      F (f x) (f y) ∧ (direct x y).trans (direct y (f y)) =
        (direct x (f x)).trans (direct (f x) (f y)))
    (hx' : F x (f x)) (hy' : F (f y) y) :
    Link W F (n + 2) p := by
  have h : Link W F (n + 1) (p.trans (direct y (f y))) := by
    clear hy hy'
    induction hp with
    | refl => rw [refl_trans]; exact .one hx'
    | @step n y z p hp hy e ih =>
      obtain ⟨h, heq⟩ := he _ _ e
      have hy : V y := by
        cases hp with
        | refl => exact hx
        | step => exact hy (Nat.zero_lt_succ _)
      rw [trans_assoc, heq, ← trans_assoc]
      exact ih.step (fun _ => hv _ hy) h
  have h' := h.step (fun _ => hv _ hy) hy'
  rwa [trans_assoc, ← direct_symm y (f y), trans_symm, trans_refl] at h'
variable {ε : ℝ}
private def narrow (A : Finset ℂ) (R ε : ℝ) (x y : U A) : Prop :=
  InCore (2 * R) x ∧ InCore (2 * R) y ∧ dist x y ≤ ε / 50
private lemma Short.narrowLink (hp : Short R n p) (hR : 0 < R) (hε : 0 < ε) :
    Link (InCore (2 * R)) (narrow A R ε) (n * ⌈100 * R / ε⌉₊) p := by
  let m := ⌈100 * R / ε⌉₊
  have hm : 0 < m := by unfold m; positivity
  have hm' : 100 * R ≤ ε * (m : ℝ) := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  induction hp with
  | refl => rw [zero_mul]; exact .refl
  | @step n y z _ _ e ih =>
    rw [Nat.succ_mul]
    have hd : dist y z ≤ 2 * R := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith [e.source.norm_le, e.target.norm_le])
    have hd' : dist y z / m ≤ ε / 50 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
      linarith
    refine ih.trans (Link.subdivide hm e.segment_subset (fun _ => e.segment_core) ?_)
      (e.segment_core (left_mem_segment ..))
    exact fun _ _ hu hv huv => ⟨e.segment_core hu, e.segment_core hv, huv.trans hd'⟩
lemma Short.refine_net (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R)
    (h : ∀ x : U A, InCore (2 * R) x → ∃ y, V y ∧ dist x y ≤ ε / 100) :
    Link V (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  choose! f hf hfd using h
  have hr : 0 < R := by linarith
  have he (u) (hu : InCore (2 * R) u) : Edge (4 * R) u (f u) := by
    rw [show 4 * R = 2 * (2 * R) by ring]
    apply Edge.of_close hu (by linarith)
    rw [mul_comm 2 R, ← div_div]
    linarith [hfd u hu]
  have hx := hp.source.mono hr (show R ≤ 2 * R by linarith)
  have hy := hp.target.mono hr (show R ≤ 2 * R by linarith)
  refine (hp.narrowLink hr hε).snap hx hy f hf ?_ ⟨he _ hx, by linarith [hfd x hx]⟩
    ⟨(he _ hy).symm, by rw [dist_comm]; linarith [hfd y hy]⟩
  rintro u v ⟨hu, hv, hd⟩
  have hd' : dist (f u) (f v) ≤ ε / 25 := by
    linarith [dist_triangle (f u) u (f v), dist_triangle u v (f v),
      hfd u hu, hfd v hv, dist_comm u (f u)]
  have e : Edge (2 * R) u v := .of_dist hu hv (by
    rw [mul_comm 2 R, ← div_div]; linarith)
  have e' : Edge (4 * R) (f u) (f v) :=
    .of_dist (he _ hu).target (he _ hv).target (by
      rw [mul_comm 4 R, ← div_div]; linarith)
  exact ⟨⟨e', by linarith⟩,
    (e.direct_trans (he _ hv)).trans ((he _ hu).direct_trans e').symm⟩
lemma Short.refine (hp : Short R n p) (hR : 1 ≤ R)
    (hε : 0 < ε) (hεR : ε ≤ 1 / R) :
    Link (fun x => GridPoint ⌈100 / ε⌉₊ ⌈500 * R / ε⌉₊ x)
      (fun x y => Edge (4 * R) x y ∧ dist x y ≤ ε) (n * ⌈100 * R / ε⌉₊ + 2) p := by
  refine hp.refine_net hR hε hεR ?_
  intro z hz
  let D := ⌈100 / ε⌉₊
  have hD : 0 < D := by unfold D; positivity
  have hε' : ε ≤ 1 := hεR.trans (one_div_le_one_div_of_le one_pos hR |>.trans (by norm_num))
  have hlo : 100 ≤ ε * D := (div_le_iff₀' hε).mp (Nat.le_ceil _)
  have hhi : (D : ℝ) ≤ 200 / ε := calc
    _ ≤ 100 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']; linarith
  have hz' : ‖(z : ℂ)‖ * D + 1 ≤ 500 * R / ε := calc
    _ ≤ 2 * R * (200 / ε) + 1 := by gcongr; exact hz.norm_le
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
      linarith
  obtain ⟨w, hw, hd⟩ := GridPoint.exists_near z hD (hz'.trans (Nat.le_ceil _))
  have hd' : dist (z : ℂ) w ≤ ε / 100 :=
    hd.trans ((div_le_iff₀ (Nat.cast_pos.mpr hD)).mpr (by linarith))
  have hw' : w ∈ U A := by
    apply hz.ball_subset
    rw [Metric.mem_ball', mul_comm 2 R, ← div_div]
    linarith
  exact ⟨⟨w, hw'⟩, hw, hd'⟩
end
namespace CarrierProof
open AffineMap
private def rad (s : ℝ) (a z : ℂ) : ℂ :=
  lineMap a z (s / dist z a)
variable {s : ℝ} {a u v : ℂ}
private lemma rad_dist (hs : 0 ≤ s) (hu : 0 < dist u a) :
    dist (rad s a u) a = s := by
  rw [rad, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    dist_comm a, div_mul_cancel₀ _ hu.ne']
private lemma abs_mul_of_nonneg_right (b : ℝ) (hs : 0 ≤ s) :
    |b * s| = |b| * s := by rw [abs_mul, abs_of_nonneg hs]
private lemma rad_move (s) (hu : 0 < dist u a) :
    dist u (rad s a u) = |dist u a - s| := by
  rw [rad, dist_right_lineMap, Real.norm_eq_abs, dist_comm a,
    ← abs_mul_of_nonneg_right _ hu.le, sub_mul, one_mul, div_mul_cancel₀ _ hu.ne']
private lemma rad_pair (hs : 0 ≤ s) (hu : 0 < dist u a)
    (h : dist u v ≤ dist u a / 20) :
    dist (rad s a u) (rad s a v) ≤ s / 10 := by
  have hv : 0 < dist v a := by linarith [dist_triangle u v a]
  let t := s / dist u a
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * dist u a = s := div_mul_cancel₀ _ hu.ne'
  have huv : t * dist u v ≤ s / 20 := by
    simpa only [← mul_div_assoc, ht'] using mul_le_mul_of_nonneg_left h ht
  have h₁ : dist (lineMap a u t) (lineMap a v t) = t * dist u v := by
    rw [lineMap_apply_module, lineMap_apply_module, dist_add_left,
      dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht]
  have h₂ : dist (lineMap a v t) (rad s a v) = t * |dist v a - dist u a| := by
    rw [rad, dist_lineMap_lineMap, Real.dist_eq, dist_comm a,
      ← abs_mul_of_nonneg_right _ hv.le, sub_mul, div_mul_cancel₀ _ hv.ne',
      ← ht', ← mul_sub, abs_mul, abs_of_nonneg ht]
  refine (dist_triangle _ (lineMap a v t) _).trans ?_
  rw [show rad s a u = lineMap a u t from rfl, h₁, h₂, abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (abs_dist_sub_le u v a) ht]
private lemma tr (u v w : ℂ) : dist u w ≤ dist u v + dist v w := dist_triangle u v w
private lemma tl (u v w : ℂ) : dist u w ≤ dist v u + dist v w := dist_triangle_left u w v
private lemma tt (u v w : ℂ) : dist u w ≤ dist u v + dist w v := dist_triangle_right u w v
private lemma gap (u v : ℂ) : ‖u‖ ≤ dist u v + ‖v‖ := by simpa using tr u v 0
private lemma gap' (u v : ℂ) : ‖v‖ ≤ dist u v + ‖u‖ := by rw [dist_comm]; exact gap v u
private structure Clip (R : ℝ) (x : U A) (u : ℂ) : Prop where
  norm : ‖u‖ ≤ ((R) * 19 / 20)
  dist_ge (a : ℂ) : a ∈ A → (1 / (R) * 21 / 20) ≤ dist u a
  hole (a : ℂ) : a ∈ A → dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) →
    u = rad (1 / (R) * 21 / 20) a x
  far : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ → u = rad ((R) * 19 / 20) 0 x
  close : InCore R x → ∀ a ∈ A, dist (x : ℂ) u ≤ dist (x : ℂ) a / 10
private lemma exists_clip (g : Geometry A R) (x : U A) :
    ∃ u, Clip R x u := by
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  by_cases hf : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖
  · have h0 : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
    let u := rad ((R) * 19 / 20) 0 x
    have hu : ‖u‖ = ((R) * 19 / 20) := by rw [← dist_zero_right]; exact rad_dist (by linarith) h0
    refine ⟨u, hu.le, ?_, ?_, fun _ => rfl, ?_⟩
    · intro a ha
      linarith [gap u a, g.norm_le ha]
    · intro a ha hd
      exfalso
      linarith [gap x a, g.norm_le ha]
    · intro hx a ha
      unfold u
      rw [rad_move _ h0, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hf)]
      linarith [gap x a, g.norm_le ha, hx.norm_le]
  by_cases h : ∃ a ∈ A, dist (x : ℂ) a ≤ (1 / (R) * 21 / 20)
  · obtain ⟨a, ha, hd⟩ := h
    have hp := dist_pos_puncture x ha
    let u := rad (1 / (R) * 21 / 20) a x
    have hu : dist u a = (1 / (R) * 21 / 20) := rad_dist (by linarith) hp
    have hu' : ‖u‖ ≤ ((R) * 19 / 20) := by linarith [gap u a, g.norm_le ha]
    have hs (b) (hb : b ∈ A) (hne : a ≠ b) : 4 * (1 / R) ≤ dist a b := by
      rw [← mul_div_assoc, mul_one]
      exact g.sep ha hb hne
    refine ⟨u, hu', ?_, ?_, fun h => (hf h).elim, ?_⟩
    · intro b hb
      by_cases h : a = b
      · subst b; exact hu.ge
      · linarith [hs b hb h, tl a u b]
    · intro b hb hd'
      have he : a = b := by
        by_contra h
        linarith [hs b hb h, tl a x b]
      rw [← he]
    · intro hx b hb
      unfold u
      rw [rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith [hx.le_dist ha, hx.le_dist hb]
  · push Not at h
    refine ⟨x, le_of_not_ge hf, fun a ha => (h a ha).le, ?_, fun h => (hf h).elim, ?_⟩
    · exact fun a ha hd => ((h a ha).not_ge hd).elim
    · intro hx a ha; rw [dist_self]; positivity
private structure Mark (R : ℝ) (x : U A) where
  pt : U A
  grid : GridPoint ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊ pt
  c : ℂ
  clip : Clip R x c
  snap : dist c (pt : ℂ) ≤ 1 / R / 100
  core : InCore R pt
private lemma exists_mark (g : Geometry A R) (x : U A) :
    Nonempty (Mark R x) := by
  obtain ⟨c, hc⟩ := exists_clip g x
  have hr := g.large
  have hi := one_div_pos.mpr g.pos
  have hi' := one_div_le_one_div_of_le one_pos g.one_le
  have h2 : 100 ≤ R ^ 2 := hr.trans (le_self_pow₀ g.one_le (by decide))
  have h3 : (⌈R ^ 3⌉₊ : ℝ) ≤ 2 * (R ^ 3) :=
    (Nat.ceil_lt_add_one (pow_nonneg g.pos.le 3)).le.trans
      (by linarith [one_le_pow₀ (n := 3) g.one_le])
  have h4 : 1 ≤ R ^ 4 := one_le_pow₀ g.one_le
  have hb : ‖c‖ * (⌈R ^ 3⌉₊ : ℝ) + 1 ≤ R ^ 5 := calc
    _ ≤ R * (2 * (R ^ 3)) + 1 := by gcongr; linarith [hc.norm]
    _ ≤ R ^ 4 * 3 := by linarith
    _ ≤ _ := by rw [pow_succ _ 4]; gcongr; linarith
  have hr' := g.pos
  obtain ⟨z, hz, hd⟩ := GridPoint.exists_near c (by positivity) (hb.trans (Nat.le_ceil _))
  have hd' : dist c z ≤ 1 / R / 100 := by
    rw [div_div]
    have h : R * 100 ≤ R ^ 3 := by rw [pow_succ, mul_comm _ R]; gcongr
    exact hd.trans (one_div_le_one_div_of_le (by positivity) (h.trans (Nat.le_ceil _)))
  have hn : ‖z‖ ≤ R := by
    linarith only [hr, hi', gap' c z, hc.norm, hd']
  have hs (a) (ha : a ∈ A) : 1 / R ≤ dist z a := by
    linarith only [tr c z a, hc.dist_ge a ha, hd', hi]
  exact ⟨⟨⟨z, mem_U_of_separated hr' hs⟩, hz, c, hc, hd', hn, fun {_} => hs _⟩⟩
private lemma edge_of_left (hx : InCore R x) (hy : InCore R y)
    (h : ∀ a ∈ A, dist (x : ℂ) y ≤ dist (x : ℂ) a / 3) :
    Edge R x y := by
  refine ⟨hx, hy, ?_, ?_⟩
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, dist_pos_puncture x ha]
  · intro a ha; rw [Subtype.dist_eq]; linarith [h a ha, tr x y a]
private lemma Mark.close (M : Mark R x) (hx : InCore R x) (ha : a ∈ A) :
    dist (x : ℂ) M.pt ≤ dist (x : ℂ) a / 9 := by
  linarith [tr x M.c M.pt, M.clip.close hx a ha, M.snap, hx.le_dist ha, dist_pos_puncture x ha]
private lemma Mark.edge (M : Mark R x) (hx : InCore R x) :
    Edge R x M.pt :=
  edge_of_left hx M.core fun _ ha => by linarith [M.close hx ha, dist_pos_puncture x ha]
private structure Tiny (x y : U A) : Prop where
  left {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (x : ℂ) a / 32
  right {a : ℂ} : a ∈ A → dist (x : ℂ) y ≤ dist (y : ℂ) a / 32
private lemma Tiny.symm (h : Tiny x y) : Tiny y x :=
  ⟨fun ha => (dist_comm ..).trans_le (h.right ha),
    fun ha => (dist_comm ..).trans_le (h.left ha)⟩
private structure Square (M : Mark R x) (N : Mark R y) : Prop where
  edge : Edge R M.pt N.pt
  hull : ∃ s : Set ℂ, Convex ℝ s ∧ s ⊆ U A ∧
    (x : ℂ) ∈ s ∧ (y : ℂ) ∈ s ∧ (M.pt : ℂ) ∈ s ∧ (N.pt : ℂ) ∈ s
private lemma Square.symm {M : Mark R x} {N : Mark R y} (h : Square M N) :
    Square N M := by
  obtain ⟨s, hs, hU, hx, hy, hM, hN⟩ := h.hull
  exact ⟨h.edge.symm, s, hs, hU, hy, hx, hN, hM⟩
private lemma Tiny.mem (h : Tiny x y) : (y : ℂ) ∈ bubble x :=
  mem_bubble.mpr fun _ ha => by linarith [h.left ha, dist_pos_puncture x ha]
private lemma square_core (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (hx : InCore R x) (hy : InCore R y) : Square M N := by
  have hN (a) (ha : a ∈ A) : dist (x : ℂ) N.pt ≤ dist (x : ℂ) a / 6 := by
    linarith [tr x y N.pt, h.left ha, N.close hy ha, tl y x a, dist_pos_puncture x ha]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, (M.edge hx).mem_bubble, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith [tl M.pt x N.pt, M.close hx ha, hN a ha, tr x M.pt a, dist_pos_puncture x ha]
  · intro a ha; linarith [hN a ha, dist_pos_puncture x ha]
private lemma square_hole (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (ha : a ∈ A) (hx : dist (x : ℂ) a < 1 / R) : Square M N := by
  have hp := dist_pos_puncture x ha
  have hx' : dist (x : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith
  have hy' : dist (y : ℂ) a ≤ (1 / (R) * 21 / 20) := by linarith [h.left ha, tl y x a]
  have hd : dist M.c N.c ≤ (1 / (R) * 21 / 20) / 10 := by
    rw [M.clip.hole a ha hx', N.clip.hole a ha hy']
    exact rad_pair (by linarith) hp (by linarith [h.left ha])
  have hxmov : dist (x : ℂ) M.c = (1 / (R) * 21 / 20) - dist (x : ℂ) a := by
    rw [M.clip.hole a ha hx', rad_move _ hp, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  have hp' := hp.trans hx
  have hN : dist M.c N.pt ≤ (1 / R) / 8 := by
    linarith only [hp', hd, N.snap, tr M.c N.c N.pt]
  have e : Edge R M.pt N.pt := .of_dist M.core N.core (by
    rw [Subtype.dist_eq]
    linarith only [hp', tl M.pt M.c N.pt, M.snap, hN])
  refine ⟨e, _, convex_ball M.c (1 / (R) * 21 / 20), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz h => (M.clip.dist_ge z h).not_gt (Metric.mem_ball'.mp hz)
  · rw [Metric.mem_ball, hxmov]; linarith only [hp]
  · rw [Metric.mem_ball]
    linarith only [tl y x M.c, hxmov, hp, h.left ha]
  · rw [Metric.mem_ball']; linarith only [M.snap, hp']
  · rw [Metric.mem_ball']; linarith only [hN, hp']
private lemma square_far (M : Mark R x) (N : Mark R y) (h : Tiny x y)
    (g : Geometry A R) (hne : A.Nonempty) (hx : R < ‖(x : ℂ)‖) :
    Square M N := by
  have hr := g.large
  have hs : (1 / R) / 100 ≤ R / 100 := by
    linarith [one_div_le_one_div_of_le one_pos g.one_le]
  have hp : 0 < dist (x : ℂ) 0 := by rw [dist_zero_right]; linarith
  have hxy : dist (x : ℂ) y ≤ ‖(x : ℂ)‖ / 20 := by
    obtain ⟨a, ha⟩ := hne
    have ht := tt x 0 a
    rw [dist_zero_right, dist_zero_right] at ht
    linarith [h.left ha, g.norm_le ha]
  have hx' : ((R) * 19 / 20) ≤ ‖(x : ℂ)‖ := by linarith
  have hy' : ((R) * 19 / 20) ≤ ‖(y : ℂ)‖ := by linarith [gap x y]
  have hd : dist M.c N.c ≤ ((R) * 19 / 20) / 10 := by
    rw [M.clip.far hx', N.clip.far hy']
    exact rad_pair (by linarith) hp (by rwa [dist_zero_right])
  have hxmov : dist (x : ℂ) M.c = ‖(x : ℂ)‖ - ((R) * 19 / 20) := by
    rw [M.clip.far hx', rad_move _ hp, dist_zero_right, abs_of_nonneg (sub_nonneg.mpr hx')]
  have he : dist (M.pt : ℂ) N.pt ≤ R / 8 := by
    linarith only [tl M.pt M.c N.pt, tr M.c N.c N.pt, M.snap, N.snap, hr, hs, hd]
  have hM (a) (ha : a ∈ A) : dist (x : ℂ) M.pt ≤ dist (x : ℂ) a - R / 2 := by
    linarith only [tr x M.c M.pt, M.snap, hxmov, gap x a, g.norm_le ha, hr, hs]
  refine ⟨edge_of_left M.core N.core ?_, _, convex_bubble x, bubble_subset x,
    self_mem_bubble x, h.mem, mem_bubble.mpr ?_, mem_bubble.mpr ?_⟩
  · intro a ha
    linarith only [he, tr x M.pt a, hM a ha, hr]
  · intro a ha; linarith only [hM a ha, hr]
  · intro a ha; linarith only [tr x M.pt N.pt, hM a ha, he, hr]
private lemma square (g : Geometry A R) (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
    Square M N := by
  by_cases hne : A.Nonempty
  · have half {x y : U A} (M : Mark R x) (N : Mark R y) (h : Tiny x y) :
        InCore R x ∨ Square M N := by
      by_cases hf : R < ‖(x : ℂ)‖
      · exact .inr (square_far M N h g hne hf)
      by_cases hh : ∃ a ∈ A, dist (x : ℂ) a < 1 / R
      · obtain ⟨_, ha, hx⟩ := hh
        exact .inr (square_hole M N h ha hx)
      exact .inl ⟨not_lt.mp hf, fun ha => not_lt.mp fun hx => hh ⟨_, ha, hx⟩⟩
    exact (half M N h).elim (fun hx =>
      (half N M h.symm).elim (square_core M N h hx) Square.symm) id
  · exact ⟨edge_of_left M.core N.core (fun a ha => (hne ⟨a, ha⟩).elim),
      univ, convex_univ, fun z _ hz => hne ⟨z, hz⟩, trivial, trivial, trivial, trivial⟩
private lemma Square.eq_direct {M : Mark R x} {N : Mark R y} (h : Square M N) :
    (direct M.pt x).trans ((direct x y).trans (direct y N.pt)) = direct M.pt N.pt := by
  obtain ⟨_, hs, hU, hx, hy, hM, hN⟩ := h.hull
  rw [direct_trans hs hU hx hy hN, direct_trans hs hU hM hx hN]
private lemma tiny_link (e : Edge R x y) :
    Link (fun _ => True) Tiny 32 (direct x y) := by
  have hmargin (u : U A) (hu : (u : ℂ) ∈ segment ℝ (x : ℂ) y)
      (a) (ha : a ∈ A) : dist x y ≤ dist (u : ℂ) a := by
    have hd : dist (x : ℂ) u ≤ dist x y :=
      Metric.mem_closedBall'.mp ((convex_closedBall (x : ℂ) (dist x y)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall'.mpr le_rfl) hu)
    linarith [e.left ha, tr x u a]
  refine Link.subdivide (by decide) e.segment_subset (by simp) ?_
  intro u v hu hv hd
  norm_num at hd
  exact ⟨fun ha => hd.trans (by gcongr; exact hmargin u hu _ ha),
    fun ha => hd.trans (by gcongr; exact hmargin v hv _ ha)⟩
private lemma stable {X : Type*} (s : Finset X) (P : ℕ → X → Prop)
    (hstep : ∀ n, ∀ x ∈ s, P n x → P (n + 1) x) :
    ∃ n ≤ s.card, ∀ x ∈ s, P (n + 1) x → P n x := by
  classical
  by_contra! h
  have hlo (n : ℕ) (hn : n ≤ s.card + 1) : n ≤ (s.filter (P n)).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨x, hx, hx', hx''⟩ := h n (by omega)
      refine Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card ⟨?_, ?_⟩)
      · intro y hy
        obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hy, hstep n y hy hy'⟩
      · exact fun hh => hx'' (Finset.mem_filter.mp (hh (Finset.mem_filter.mpr ⟨hx, hx'⟩))).2
  exact Nat.not_succ_le_self _ ((hlo _ le_rfl).trans (Finset.card_filter_le ..))
private lemma tiny_induction (P : U A → Prop) (hx : P x)
    (hstep : ∀ x y, Tiny x y → P x → P y) :
    ∀ y, P y := by
  have hlink {x y : U A} {n : ℕ} {p : πpath x y}
      (h : Link (fun _ => True) Tiny n p) (h₀ : P x) : P y := by
    induction h with
    | refl => exact h₀
    | step _ _ h ih => exact hstep _ _ h ih
  have hshort {y : U A} {p : πpath x y} {R : ℝ} {n : ℕ} (h : Short R n p) : P y := by
    induction h with
    | refl => exact hx
    | step _ e ih => exact hlink (tiny_link e) ih
  intro y
  obtain ⟨_, _, _, h⟩ := exists_short (direct x y)
  exact hshort h
variable {b : U A}
private lemma marker_nodes (g : Geometry A R) (M : ∀ x : U A, Mark R x) :
    ∃ s : Finset (U A), (s.card : ℝ) ≤ R ^ 12 ∧
      ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y := by
  classical
  let t := GridPoint.points ⌈R ^ 3⌉₊ ⌈R ^ 5⌉₊
  let s := (t.image (toU A)).filter fun y => ∃ x, (M x).pt = y
  refine ⟨s, ?_, ?_⟩
  · have h : s.card ≤ (2 * ⌈R ^ 5⌉₊ + 1) ^ 2 :=
      (Finset.card_filter_le ..).trans
        (Finset.card_image_le.trans (GridPoint.card_points ..))
    have h' : 2 * (⌈R ^ 5⌉₊ : ℝ) + 1 ≤ R ^ 6 := calc
      _ ≤ R ^ 5 * 5 := by
        linarith [Nat.ceil_lt_add_one (pow_nonneg g.pos.le 5),
          one_le_pow₀ (n := 5) g.one_le]
      _ ≤ _ := by
        rw [pow_succ _ 5]
        exact mul_le_mul_of_nonneg_left (by linarith [g.large]) (pow_nonneg g.pos.le _)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
    push_cast
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (pow_mul R 6 2).symm
  · intro y
    rw [Finset.mem_filter]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, rfl⟩ := h
    exact Finset.mem_image.mpr ⟨_, (GridPoint.mem_points _).mpr (M x).grid, toU_coe _⟩
private lemma stems (g : Geometry A R) (hb : InCore R b) (M : ∀ x : U A, Mark R x)
    (s : Finset (U A)) (hs : ∀ y, y ∈ s ↔ ∃ x, (M x).pt = y) :
    ∃ n ≤ s.card + 1, ∃ j : ∀ y, πpath b y,
      j (M b).pt = direct b (M b).pt ∧ ∀ y ∈ s, Link (Vertex R b) (Edge R) n (j y) := by
  classical
  let P (n : ℕ) (y : U A) :=
    ∃ p : πpath b y, Link (Vertex R b) (Edge R) (n + 1) p
  have hstep : ∀ n, ∀ y ∈ s, P n y → P (n + 1) y := by
    intro n y hy
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    rintro ⟨_, hp⟩
    exact ⟨_, hp.step (fun _ => .inr (M x).grid) (.refl (M x).core)⟩
  obtain ⟨n, hn, hstab⟩ := stable s P hstep
  have hbase : Link (Vertex R b) (Edge R) (n + 1) (direct b (M b).pt) :=
    (Link.one ((M b).edge hb)).mono_length (Nat.succ_pos n) (.inr (M b).grid) (.refl (M b).core)
  have hreach : ∀ x, P n (M x).pt := by
    refine tiny_induction _ (x := b) ⟨_, hbase⟩ ?_
    rintro x y h ⟨_, hp⟩
    exact hstab _ ((hs _).mpr ⟨y, rfl⟩)
      ⟨_, hp.step (fun _ => .inr (M x).grid) (square g (M x) (M y) h).edge⟩
  have hj (y : U A) : ∃ p : πpath b y, (y = (M b).pt → p = direct b y) ∧
      (y ∈ s → Link (Vertex R b) (Edge R) (n + 1) p) := by
    by_cases he : y = (M b).pt
    · subst y; exact ⟨_, fun _ => rfl, fun _ => hbase⟩
    by_cases hy : y ∈ s
    · obtain ⟨x, rfl⟩ := (hs y).mp hy
      obtain ⟨p, hp⟩ := hreach x
      exact ⟨p, fun h => (he h).elim, fun _ => hp⟩
    exact ⟨direct b y, fun _ => rfl, fun h => (hy h).elim⟩
  choose j h₁ h₂ using hj
  exact ⟨n + 1, by omega, j, h₁ _ rfl, h₂⟩
private lemma reverse {x y : U A} {p : πpath x y}
    (h : Link (Vertex R b) (Edge R) n p) :
    Link (Vertex R b) (Edge R) n p.symm :=
  h.symm (fun _ _ => Edge.symm)
private lemma pad {x : U A} {p : πpath b x}
    (h : Link (Vertex R b) (Edge R) n p) (hb : InCore R b) (hn : n ≤ m) :
    Link (Vertex R b) (Edge R) m p := by
  rw [← πpath.symm_symm p]
  exact reverse ((reverse h).mono_length hn (.inl rfl) (.refl hb))
private lemma of_alphabet (g : Geometry A R) (hb : InCore R b)
    (L : Finset (πpath b b)) (k : ∀ x, πpath b x)
    (hcard : (L.card : ℝ) ≤ R ^ 24) (hsymm : ∀ p ∈ L, p.symm ∈ L)
    (hgrid : ∀ p ∈ L, Link (Vertex R b) (Edge R) n p) (hn : 32 * n ≤ ⌈R ^ 30⌉₊)
    (hk : k b = .refl b)
    (hkgrid : ∀ x, InCore R x → Link (Vertex R b) (Edge R) ⌈R ^ 30⌉₊ (k x))
    (ht : ∀ x y, Tiny x y → rebase k (direct x y) ∈ L) :
    Nonempty (Carrier R b) := by
  obtain ⟨t, ht'⟩ : ∃ t : ℕ, t = 32 := ⟨_, rfl⟩
  rw [← ht'] at hn
  refine ⟨{
    geometry := g
    base := hb
    letters := words L t
    card_letters := ?_
    letter_grid := ?_
    symm_mem := words_symm (n := t) (L := L) hsymm
    spoke := k
    spoke_grid := hkgrid _
    spoke_base := hk
    edge := fun e =>
      (show Link (fun _ => True) Tiny t (direct _ _) from ht'.symm ▸ tiny_link e).rebase_words k ht
  }⟩
  · calc
      _ ≤ (L.card : ℝ) ^ t := by exact_mod_cast card_words L t
      _ ≤ (R ^ 24) ^ t := pow_le_pow_left₀ (by positivity) hcard t
      _ ≤ _ := by rw [← pow_mul, ht']; exact pow_le_pow_right₀ g.one_le (by decide)
  · intro p hp
    refine pad ?_ hb hn
    refine words_induction (P := fun m => Link (Vertex R b) (Edge R) (m * n)) ?_ ?_ hp
    · rw [zero_mul]; exact Link.refl
    · intro m p hp q hq
      rw [Nat.succ_mul]
      exact hp.trans (hgrid q hq) (.inl rfl)
private lemma exists_carrier (g : Geometry A R) (hb : InCore R b) :
    Nonempty (Carrier R b) := by
  classical
  let M (x) := (exists_mark g x).some
  obtain ⟨s, hcard, hs⟩ := marker_nodes g M
  have hM (x) : (M x).pt ∈ s := (hs _).mpr ⟨x, rfl⟩
  have hv (y) (hy : y ∈ s) : Vertex R b y := by
    obtain ⟨x, rfl⟩ := (hs y).mp hy
    exact .inr (M x).grid
  obtain ⟨n, hn, j, hj₀, hj⟩ := stems g hb M s hs
  have hlen : 32 * (n + 1 + n) ≤ ⌈R ^ 30⌉₊ := by
    have h₁ : (n : ℝ) ≤ s.card + 1 := by exact_mod_cast hn
    have h₂ : 160 ≤ R ^ 18 := calc
      _ ≤ (100 : ℝ) ^ 2 := by norm_num
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) g.large _
      _ ≤ _ := pow_le_pow_right₀ g.one_le (by decide)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ R ^ 12 * 160 := by linarith [one_le_pow₀ (n := 12) g.one_le]
      _ ≤ R ^ (12 + 18) := by rw [pow_add]; gcongr
      _ ≤ _ := Nat.le_ceil _
  let pairs := (s ×ˢ s).filter (fun p => Edge R p.1 p.2)
  let L := pairs.image (fun p => rebase j (direct p.1 p.2))
  have hL (p) :
      p ∈ L ↔ ∃ x y, (x ∈ s ∧ y ∈ s) ∧ Edge R x y ∧ rebase j (direct x y) = p := by
    simp [L, pairs, and_assoc]
  let k (x) := (j (M x).pt).trans (direct (M x).pt x)
  refine of_alphabet g hb L k ?_ ?_ ?_ hlen ?_ ?_ ?_
  · have h : L.card ≤ s.card * s.card :=
      Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (Finset.card_product ..))
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul, show 24 = 12 + 12 from rfl, pow_add]
    gcongr
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    refine (hL _).mpr ⟨y, x, ⟨hy, hx⟩, e.symm, ?_⟩
    rw [← rebase_symm, direct_symm]
  · intro p hp
    obtain ⟨x, y, ⟨hx, hy⟩, e, rfl⟩ := (hL _).mp hp
    rw [rebase, ← trans_assoc]
    exact ((hj x hx).step (fun _ => hv x hx) e).trans (reverse (hj y hy)) (hv y hy)
  · dsimp [k]
    rw [hj₀, ← direct_symm b _, trans_symm]
  · intro x hx
    exact pad
      ((hj _ (hM x)).step (fun _ => hv _ (hM x)) ((M x).edge hx).symm)
      hb (by omega)
  · intro x y h
    have hsq := square g (M x) (M y) h
    refine (hL _).mpr ⟨_, _, ⟨hM x, hM y⟩, hsq.edge, ?_⟩
    rw [← hsq.eq_direct]
    simp [rebase, k, direct_symm]
end CarrierProof
theorem CarrierClaim.assemblyStep : CarrierClaim :=
  ⟨CarrierProof.exists_carrier⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Schottky ===
section
open Filter Metric Set
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}
theorem exists_log (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, Complex.exp (g z) = f z) ∧ g c = Complex.log (f c) := by
  have hc := mem_ball_self (x := c) hr
  have hsc : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨_, hc⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball c r))
  obtain ⟨h, hh, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hf.continuousOn (by rintro ⟨x, hx, h0⟩; exact hn x hx h0)
  have hd : DifferentiableOn ℂ h (ball c r) := by
    intro z hz
    have hU := isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hh.continuousAt hU) (Complex.hasDerivAt_exp _)
      (hf.differentiableAt hU).hasDerivAt (Complex.exp_ne_zero _)
      (he.eventuallyEq_of_mem hU)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => h z + (Complex.log (f c) - h c), hd.add_const _, ?_, by ring⟩
  intro z hz
  simp only [EqOn, Function.comp_apply] at he
  rw [Complex.exp_add, he hz, Complex.exp_sub, he hc, Complex.exp_log (hn c hc),
    div_self (hn c hc), mul_one]
private theorem exists_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      ∀ z ∈ ball c r, g z ^ 2 = f z := by
  obtain ⟨h, hd, he, -⟩ := exists_log hr hf hn
  refine ⟨fun z => Complex.exp (h z / 2), (hd.div_const _).cexp, fun z hz => ?_⟩
  rw [sq, ← Complex.exp_add, add_halves, he z hz]
theorem exists_based_sqrt (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0)
    {x a : ℂ} (hx : x ∈ ball c r) (ha : a ^ 2 = f x) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧
      (∀ z ∈ ball c r, g z ^ 2 = f z) ∧ g x = a := by
  obtain ⟨g, hd, he⟩ := exists_sqrt (pos_of_mem_ball hx) hf hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he _ hx).trans ha.symm) with h | h
  · exact ⟨g, hd, he, h⟩
  · exact ⟨fun z => -g z, hd.neg, fun z hz => by rw [neg_sq, he z hz], neg_eq_iff_eq_neg.mpr h⟩
private theorem local_bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    {x : ℂ} {M s : ℝ} (hs : 0 < s) (hsub : closedBall x s ⊆ ball c r)
    (hx : ‖deriv f x‖ = M)
    (hM : ∀ z ∈ closedBall x s, ‖deriv f z‖ ≤ 2 * M) :
    ball (f x) (M * s / 10) ⊆ f '' ball c r := by
  intro a ha
  rw [mem_ball, dist_comm, dist_eq_norm] at ha
  have mp : 0 < M * s := by linarith [norm_nonneg (f x - a)]
  by_contra ha'
  obtain ⟨g, gd, ge⟩ := exists_sqrt hr (hf.sub_const a)
    (fun z hz => sub_ne_zero.mpr (fun e => ha' ⟨_, hz, e⟩))
  have hxc := mem_closedBall_self (x := x) hs.le
  have hU := isOpen_ball.mem_nhds (hsub hxc)
  have de : 2 * g x * deriv g x = deriv f x := by
    have hfg : (fun z => f z - a) =ᶠ[𝓝 x] g ^ 2 :=
      eventually_of_mem hU fun z hz => (ge z hz).symm
    simpa using (((gd.differentiableAt hU).hasDerivAt.pow 2).congr_of_eventuallyEq hfg).unique
      ((hf.differentiableAt hU).hasDerivAt.sub_const a)
  have hbound : ‖deriv g x‖ * s ≤ √((21 / 10) * (M * s)) := by
    rw [← le_div_iff₀ hs]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (gd.diffContOnCl_ball hsub) fun z hz => Real.le_sqrt_of_sq_le ?_
    have hz' := sphere_subset_closedBall hz
    rw [← norm_pow, ge z (hsub hz')]
    have var := (convex_closedBall x s).norm_image_sub_le_of_norm_deriv_le
      (fun z' hz' => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz'))) hM hxc hz'
    rw [← dist_eq_norm_sub z x, mem_sphere.mp hz] at var
    linarith [norm_sub_le_norm_sub_add_norm_sub (f z) (f x) a]
  have bad : (M * s)^2 ≤ 4 * (M * s / 10) * (21/10 * (M * s)) := calc
    _ = 4 * ‖g x‖ ^ 2 * (‖deriv g x‖ * s)^2 := by
        rw [← hx, ← de, norm_mul, norm_mul, Complex.norm_ofNat]
        ring
    _ ≤ _ := by
        have hxg : ‖g x‖ ^ 2 ≤ M * s / 10 := by
          rw [← norm_pow, ge x (hsub hxc)]
          exact ha.le
        gcongr
        exact (Real.le_sqrt (by positivity) (by positivity)).mp hbound
  linarith [sq_pos_of_pos mp]
theorem bloch (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r)) :
    ∃ a : ℂ, ball a (‖deriv f c‖ * r / 40) ⊆ f '' ball c r := by
  rcases (norm_nonneg (deriv f c)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have hsub := closedBall_subset_ball (x := c) (half_lt_self hr)
  have hc := mem_closedBall_self (x := c) (half_pos hr).le
  have co : ContinuousOn (fun z => ‖deriv f z‖ * (r/2 - dist z c)) (closedBall c (r/2)) :=
    (((hf.deriv isOpen_ball).continuousOn.mono hsub).norm).mul
      (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨x, _, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_, hc⟩ co
  have base : ‖deriv f c‖ * (r/2) ≤ ‖deriv f x‖ * (r/2 - dist x c) := by
    simpa using hmax hc
  let s := (r/2 - dist x c) / 2
  have hs : 0 < s := half_pos (pos_of_mul_pos_right ((mul_pos h (half_pos hr)).trans_le base)
    (norm_nonneg _))
  have hds : ∀ z ∈ closedBall x s, s ≤ r/2 - dist z c := by
    intro z hz
    rw [mem_closedBall] at hz
    unfold s at *
    linarith [dist_triangle z x c]
  have hss : closedBall x s ⊆ closedBall c (r/2) :=
    fun z hz => mem_closedBall.mpr (by linarith [hds z hz])
  refine ⟨f x, (ball_subset_ball ?_).trans (local_bloch hr hf hs (hss.trans hsub) rfl ?_)⟩
  · dsimp [s]; linarith
  · intro z hz
    refine le_of_mul_le_mul_right ?_ hs
    calc
      ‖deriv f z‖ * s ≤ ‖deriv f z‖ * (r/2 - dist z c) := by gcongr; exact hds z hz
      _ ≤ ‖deriv f x‖ * (r/2 - dist x c) := hmax (hss hz)
      _ = _ := by dsimp [s]; ring
private theorem real_cosh_net (x : ℝ) :
    ∃ y : ℝ, ∃ m : ℤ, |y - x| ≤ 4 ∧ Real.cosh y = m := by
  wlog hx : 0 ≤ x generalizing x
  · obtain ⟨y, m, hy, he⟩ := this (-x) (by linarith)
    exact ⟨-y, m, by rwa [show -y - x = -(y - -x) by ring, abs_neg], by rwa [Real.cosh_neg]⟩
  have hgap : Real.cosh x + 1 ≤ Real.cosh (x + 4) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 4) (Real.exp_pos x).le,
      Real.exp_pos (-(x+4)), Real.add_one_le_exp x,
      Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  obtain ⟨y, ⟨h₁, h₂⟩, he⟩ := intermediate_value_Icc (show x ≤ x + 4 by linarith)
    Real.continuous_cosh.continuousOn ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans hgap⟩
  exact ⟨y, _, abs_le.mpr ⟨by linarith, by linarith⟩, he⟩
private theorem cosh_net (z : ℂ) :
    ∃ w : ℂ, ∃ m : ℤ, dist w z ≤ 12 ∧ Complex.cosh w = m := by
  obtain ⟨y, m, hy, he⟩ := real_cosh_net z.re
  obtain ⟨n, ⟨hl, hr⟩⟩ := (existsUnique_add_zsmul_mem_Ico
    (by positivity : (0:ℝ) < 2 * Real.pi) 0 z.im).exists
  refine ⟨↑y + n • ((2 * Real.pi * Complex.I)), m, ?_, ?_⟩
  · rw [dist_eq_norm]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    rw [show (12:ℝ) = 4 + 8 by norm_num]
    apply add_le_add
    · simpa
    · simp [zsmul_eq_mul] at hl hr ⊢
      exact abs_le.mpr ⟨by linarith, by linarith [Real.pi_le_four]⟩
  · rw [Complex.cosh_periodic.zsmul n _, ← Complex.ofReal_cosh, he]
    push_cast
    rfl
private theorem hexp (w : ℂ) :
    ‖Complex.exp w‖ ≤ 2 * ‖Complex.cosh w‖ + 1 := by
  rcases le_total ‖Complex.exp w‖ 1 with h | h
  · exact h.trans (by linarith [norm_nonneg (Complex.cosh w)])
  calc
    ‖Complex.exp w‖ = ‖2 * Complex.cosh w - Complex.exp (-w)‖ := by
      congr 1; unfold Complex.cosh; ring
    _ ≤ _ := (norm_sub_le ..).trans (by
      rw [norm_mul, Complex.norm_ofNat, Complex.exp_neg, norm_inv]
      exact add_le_add le_rfl (inv_le_one_of_one_le₀ h))
private theorem hcosh (w v : ℂ) :
    ‖Complex.cosh v‖ ≤ Real.exp ‖v - w‖ * (2 * ‖Complex.cosh w‖ + 1) := by
  have aux (a b : ℂ) : ‖Complex.exp a‖ ≤ Real.exp ‖a - b‖ * (2 * ‖Complex.cosh b‖ + 1) := by
    calc
      ‖Complex.exp a‖ = Real.exp (a - b).re * ‖Complex.exp b‖ := by
        rw [← Complex.norm_exp, ← norm_mul, ← Complex.exp_add, sub_add_cancel]
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (hexp _)
        (norm_nonneg _) (Real.exp_pos _).le
  have h := aux (-v) (-w)
  rw [← neg_sub', norm_neg, Complex.cosh_neg] at h
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp v) (Complex.exp (-v)), aux v w]
private theorem exists_acosh (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧
      ∀ z ∈ ball c r, Complex.cosh (h z) = f z := by
  have harg : ∀ z ∈ ball c r, f z ^ 2 - 1 ≠ 0 := by
    intro z hz
    rw [← one_pow (n := 2), sq_sub_sq]
    exact mul_ne_zero
      (mt eq_neg_of_add_eq_zero_left (by simpa using hn z hz (-1)))
      (sub_ne_zero.mpr (by simpa using hn z hz 1))
  obtain ⟨w, wd, we⟩ := exists_sqrt hr ((hf.pow 2).sub_const 1) harg
  have hid (z) (hz : z ∈ ball c r) : (f z + w z) * (f z - w z) = 1 := by
    rw [← sq_sub_sq, we z hz]
    change _ - (f z ^ 2 - 1) = _
    ring
  obtain ⟨h, hd, he, -⟩ := exists_log hr (hf.add wd)
    (fun z hz => left_ne_zero_of_mul_eq_one (hid z hz))
  refine ⟨h, hd, fun z hz => ?_⟩
  rw [Complex.cosh, Complex.exp_neg, he z hz]
  change (_ + (f z + w z)⁻¹) / _ = _
  rw [inv_eq_of_mul_eq_one_right (hid z hz)]
  simp
private theorem omit_int_bound {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, ∀ m : ℤ, f z ≠ m)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    ‖f z‖ ≤ Real.exp (480 / (r - s) * s) * (2 * ‖f c‖ + 1) := by
  obtain ⟨h, hd, he⟩ := exists_acosh (hs.trans_lt hsr) hf hn
  have hs' : 0 < r - s := sub_pos.mpr hsr
  have sub := closedBall_subset_ball (x := c) hsr
  have hd' : ∀ x ∈ closedBall c s, ‖deriv h x‖ ≤ 480 / (r - s) := by
    intro x hx
    have sub' : ball x (r - s) ⊆ ball c r :=
      ball_subset_ball' (by linarith [mem_closedBall.mp hx])
    rw [le_div_iff₀ hs']
    by_contra! bad
    obtain ⟨a, ha⟩ := bloch hs' (hd.mono sub')
    obtain ⟨w, m, hw, hew⟩ := cosh_net a
    obtain ⟨y, hy, rfl⟩ := ha (mem_ball.mpr (hw.trans_lt (by linarith)))
    exact hn y (sub' hy) m ((he y (sub' hy)).symm.trans hew)
  have hc := mem_closedBall_self (x := c) hs
  have var := (convex_closedBall c s).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds (sub hx))) hd' hc hz
  rw [← he c (sub hc), ← he z (sub hz)]
  refine (hcosh (h c) (h z)).trans ?_
  gcongr
  refine var.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rwa [← dist_eq_norm]
theorem schottky {s : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (h0 : ∀ z ∈ ball c r, f z ≠ 0)
    (h1 : ∀ z ∈ ball c r, f z ≠ 1)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    |Real.log ‖f z‖| ≤ Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log (f c)‖ + 8) := by
  have ht : ((2 * Real.pi * Complex.I)) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero) Complex.I_ne_zero
  obtain ⟨g, gd, ge, gc⟩ := exists_log (hs.trans_lt hsr) hf h0
  have hn : ∀ x ∈ ball c r, ∀ m : ℤ, g x / ((2 * Real.pi * Complex.I)) ≠ m := by
    intro x hx m e
    apply h1 x hx
    rw [← ge x hx, (div_eq_iff ht).mp e, Complex.exp_int_mul_two_pi_mul_I]
  rw [← ge z (closedBall_subset_ball hsr hz), Complex.norm_exp, Real.log_exp, ← gc]
  refine (Complex.abs_re_le_norm _).trans ?_
  have bd := omit_int_bound hs hsr (gd.div_const ((2 * Real.pi * Complex.I))) hn hz
  change ‖g z / ((2 * Real.pi * Complex.I))‖ ≤ _ * (2 * ‖g c / ((2 * Real.pi * Complex.I))‖ + 1) at bd
  rw [norm_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr ht), mul_assoc,
    add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ht)] at bd
  refine bd.trans ?_
  gcongr
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  linarith [Real.pi_le_four]
private theorem schottky' {s : ℝ} {a b : ℂ} {B : ℝ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r)
    (hf : DifferentiableOn ℂ f (ball c r))
    (ha : ∀ z ∈ ball c r, f z ≠ a)
    (hb : ∀ z ∈ ball c r, f z ≠ b)
    (hB : Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((f c - a) / (b - a))‖ + 8) ≤ B)
    {z : ℂ} (hz : z ∈ closedBall c s) :
    Real.exp (-B) * ‖b - a‖ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ Real.exp B * ‖b - a‖ + ‖a‖ := by
  have hba := sub_ne_zero.mpr hab.symm
  have h0 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 0 :=
    fun x hx => div_ne_zero (sub_ne_zero.mpr (ha x hx)) hba
  have h1 : ∀ x ∈ ball c r, (f x - a) / (b - a) ≠ 1 := by
    intro x hx
    simpa [div_eq_one_iff_eq hba] using hb x hx
  obtain ⟨l, u⟩ := abs_le.mp ((schottky hs hsr
    ((hf.sub_const _).div_const _) h0 h1 hz).trans hB)
  have hp := norm_pos_iff.mpr (h0 z (closedBall_subset_ball hsr hz))
  have hpl := (Real.le_log_iff_exp_le hp).mp l
  have hpu := (Real.log_le_iff_le_exp hp).mp u
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hba)] at hpl
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hba)] at hpu
  exact ⟨hpl, (norm_le_norm_sub_add (f z) a).trans (by gcongr)⟩
theorem schottky_uniform {s : ℝ} {a b : ℂ} (hab : a ≠ b)
    (hs : 0 ≤ s) (hsr : s < r) (c w : ℂ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ ⦃f : ℂ → ℂ⦄, DifferentiableOn ℂ f (ball c r) → f c = w →
      (∀ z ∈ ball c r, f z ≠ a) →
      (∀ z ∈ ball c r, f z ≠ b) →
      ∀ z ∈ closedBall c s, δ ≤ ‖f z - a‖ ∧ ‖f z‖ ≤ C := by
  let B := Real.exp (480 / (r - s) * s) * (2 * ‖Complex.log ((w - a) / (b - a))‖ + 8)
  refine ⟨Real.exp (-B) * ‖b - a‖, mul_pos (Real.exp_pos _)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)), Real.exp B * ‖b - a‖ + ‖a‖,
    fun f hf he ha hb z hz => schottky' hab hs hsr hf ha hb ?_ hz⟩
  rw [he]
private theorem log_bound {z : ℂ} (l : 1/4 ≤ ‖z‖) (u : ‖z‖ ≤ 1) :
    ‖Complex.log z‖ ≤ 7 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) u)]
  have hl : -3 ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    exact (show (Real.exp 3)⁻¹ ≤ 1/4 by
      rw [← one_div]
      gcongr; linarith [Real.add_one_le_exp 3]).trans l
  linarith [(Complex.abs_arg_le_pi z).trans Real.pi_le_four]
theorem schottky_small {R : ℝ} (hR : 100 ≤ R)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : ‖f 0‖ ≤ R)
    (ha : ∀ z ∈ ball 0 1, f z ≠ -(2 * R : ℂ))
    (hb : ∀ z ∈ ball 0 1, f z ≠ 2 * R)
    {z : ℂ} (hz : ‖z‖ ≤ 1/1000) :
    ‖f z‖ ≤ R^20 := by
  let a := -(2 * R : ℂ)
  let b := (2 * R : ℂ)
  have hp : 0 < R := by linarith
  have ha' : ‖a‖ = 2 * R := by simp [a, abs_of_pos hp]
  have hb' : ‖b - a‖ = 4 * R := by
    rw [show b - a = 4 * R by unfold a b; ring]
    simp [abs_of_pos hp]
  have hab := sub_ne_zero.mp (norm_pos_iff.mp (show 0 < ‖b - a‖ by rw [hb']; positivity))
  have hlog : ‖Complex.log ((f 0 - a) / (b - a))‖ ≤ 7 := by
    apply log_bound
    · rw [norm_div, hb', le_div_iff₀ (by positivity), norm_sub_rev]
      linarith [norm_le_norm_sub_add a (f 0)]
    · rw [norm_div, hb', div_le_iff₀ (by positivity)]
      linarith [norm_sub_le (f 0) a]
  have half : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have B : Real.exp (480 / (1 - 1/1000) * (1/1000)) *
      (2 * ‖Complex.log ((f 0 - a) / (b - a))‖ + 8) ≤ 44 := by
    rw [show (44:ℝ) = 2 * (2 * 7 + 8) by norm_num]
    gcongr
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) half
  have be : Real.exp 44 ≤ R^15 := calc
    _ = Real.exp (1/2) ^ 88 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 88 := by gcongr
    _ ≤ 100 ^ 15 := by norm_num
    _ ≤ _ := by gcongr
  refine (schottky' hab.symm (by norm_num) (by norm_num) hf ha hb B (by simpa using hz)).2.trans ?_
  rw [ha', hb']
  have hr1 : 1 ≤ R := by linarith
  calc
    _ ≤ R^15 * (4 * R) + R^15 * (2 * R) := add_le_add
      (by gcongr)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1))
    _ = R^16 * 6 := by ring
    _ ≤ R^16 * R^4 := by
      gcongr
      exact le_trans (by linarith) (le_self_pow₀ hr1 (by decide))
    _ = _ := by ring
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set ℂ} {L : Filter ι} {F : ι → ℂ → E} {g : ℂ → E}
theorem locallyUniform_of_bounded [L.NeBot] {C : ℝ} (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    TendstoLocallyUniformlyOn F g L U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let k := (C + C) / s
  have lip : ∀ᶠ i in L, ∀ y ∈ ball x s, dist (F i y) (F i x) ≤ k * dist y x := by
    filter_upwards [hF] with i hi y hy
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hi.1.mono hsub)
      (fun z hz => mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
        (add_le_add (hi.2 z (hsub hz)) (hi.2 x hx)))) hy
  refine ⟨ball x s ∩ {y | k * dist y x < ε/3}, mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · refine inter_mem (ball_mem_nhds _ hs)
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    simpa using hε
  · filter_upwards [lip, Metric.tendsto_nhds.mp (hpt x hx) (ε/3) (by positivity)]
      with i hi hix y hy
    refine (dist_triangle4 _ (g x) (F i x) _).trans_lt ?_
    have hgy : dist (g y) (g x) ≤ k * dist y x :=
      le_of_tendsto ((hpt y (hsub hy.1)).dist (hpt x hx)) (lip.mono fun _ h => h y hy.1)
    rw [dist_comm (g x), dist_comm (F i x) (F i y)]
    linarith [hi y hy.1, (show k * dist y x < ε/3 from hy.2)]
theorem holomorphic_of_bounded [L.NeBot] [CompleteSpace E] {C : ℝ}
    (hU : IsOpen U)
    (hF : ∀ᶠ i in L, DifferentiableOn ℂ (F i) U ∧ ∀ x ∈ U, ‖F i x‖ ≤ C)
    (hpt : ∀ x ∈ U, Tendsto (fun i => F i x) L (𝓝 (g x))) :
    DifferentiableOn ℂ g U :=
  (locallyUniform_of_bounded hU hF hpt).differentiableOn (hF.mono fun _ h => h.1) hU
theorem normal_limit [ProperSpace E] (p : Ultrafilter ι)
    (hF : ∀ x ∈ U, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
      ∃ C : ℝ, ∀ᶠ i in (p : Filter ι), DifferentiableOn ℂ (F i) V ∧ ∀ y ∈ V, ‖F i y‖ ≤ C) :
    ∃ g : ℂ → E, DifferentiableOn ℂ g U ∧
      ∀ x ∈ U, ∀ a : ι → ℂ, Tendsto a p (𝓝 x) → Tendsto (fun i => F i (a i)) p (𝓝 (g x)) := by
  have hpt : ∀ x : ℂ, ∃ y : E, x ∈ U → Tendsto (fun i => F i x) p (𝓝 y) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨_, -, -, hxV, C, hb⟩ := hF x hx
      have he : ∀ᶠ i in (p : Filter ι), F i x ∈ closedBall 0 C :=
        hb.mono fun i h => mem_closedBall_zero_iff.mpr (h.2 x hxV)
      obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds
        (p.map fun i => F i x) (le_principal_iff.mpr he)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose g hg using hpt
  have gd : DifferentiableOn ℂ g U := by
    intro x hx
    obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
    exact ((holomorphic_of_bounded ho hb (fun y hy => hg y (sub hy))).differentiableAt
      (ho.mem_nhds hxV)).differentiableWithinAt
  refine ⟨g, gd, fun x hx a ha => ?_⟩
  obtain ⟨V, sub, ho, hxV, C, hb⟩ := hF x hx
  exact (locallyUniform_of_bounded ho hb (fun y hy => hg y (sub hy))).tendsto_comp
    ((gd.continuousOn x hx).mono sub) hxV (by rwa [ho.nhdsWithin_eq hxV])
end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Uniformization ===
section
open Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
public def D : Set ℂ := ball 0 1
theorem open_D : IsOpen D := isOpen_ball
theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos
theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff
public structure Branch (f : ℂ → ℂ) (V B : Set ℂ) (s : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ s B
  maps : MapsTo s B V
  rightInv : ∀ ⦃y : ℂ⦄, y ∈ B → f (s y) = y
public structure Cover (U : Set ℂ) (x : ℂ) (V : Set ℂ) (f : ℂ → ℂ) : Prop where
  open_target : IsOpen U
  open_source : IsOpen V
  sub : V ⊆ D
  zero : 0 ∈ V
  base : f 0 = x
  diff : DifferentiableOn ℂ f V
  maps : MapsTo f V U
  branch {c : ℂ} {r : ℝ} : ball c r ⊆ U →
    ∀ ⦃z : ℂ⦄, z ∈ V → f z ∈ ball c r →
    ∃ s : ℂ → ℂ, Branch f V (ball c r) s ∧ s (f z) = z
variable {U V : Set ℂ} {x z a : ℂ} {f : ℂ → ℂ}
private def T (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)
private theorem T_zero (a : ℂ) : T a 0 = a := by simp [T]
private theorem T_self (a : ℂ) : T a a = 0 := by simp [T]
private theorem gap_pos (hz : z ∈ D) : 0 < 1 - ‖z‖^2 :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_D.mp hz) (by decide))
private theorem T_den_lt (ha : a ∈ D) (hz : z ∈ D) : ‖a - z‖ < ‖1 - conj a * z‖ := by
  have h : ‖1 - conj a * z‖^2 - ‖a - z‖^2 = (1 - ‖a‖^2) * (1 - ‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
      Complex.normSq_conj, starRingEnd_self_apply, one_mul]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp (h.symm ▸ mul_pos
    (gap_pos ha) (gap_pos hz)))
private theorem T_den (ha : a ∈ D) (hz : z ∈ D) : 1 - conj a * z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (T_den_lt ha hz))
private theorem T_maps (ha : a ∈ D) : MapsTo (T a) D D := by
  intro z hz
  rw [mem_D, T, norm_div, div_lt_one (norm_pos_iff.mpr (T_den ha hz))]
  exact T_den_lt ha hz
private theorem T_twice (ha : a ∈ D) (hz : z ∈ D) : T a (T a z) = z := by
  rw [T, div_eq_iff (T_den ha (T_maps ha hz))]
  have h : a - z = T a z * (1 - conj a * z) := (div_eq_iff (T_den ha hz)).mp rfl
  linear_combination h
private theorem T_deriv (ha : a ∈ D) (hz : z ∈ D) :
    HasDerivAt (T a) ((-(1 - ‖a‖ ^ 2) : ℝ) / (1 - conj a * z)^2) z := by
  convert! ((hasDerivAt_id' z).const_sub a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (T_den ha hz) using 1
  rw [Complex.sq_norm, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.mul_conj]
  ring
private theorem T_diff (ha : a ∈ D) : DifferentiableOn ℂ (T a) D :=
  fun _ hz => (T_deriv ha hz).differentiableAt.differentiableWithinAt
private theorem T_deriv_zero (ha : a ∈ D) :
    ‖deriv (T a) 0‖ = 1 - ‖a‖^2 := by
  rw [(T_deriv ha zero_D).deriv, mul_zero, sub_zero, one_pow, div_one,
    Complex.norm_real, norm_neg, Real.norm_of_nonneg (gap_pos ha).le]
private theorem T_deriv_self (ha : a ∈ D) :
    ‖deriv (T a) a‖ = (1 - ‖a‖^2)⁻¹ := by
  have e : 1 - conj a * a = (↑(1 - ‖a‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sub, Complex.ofReal_one]
  rw [(T_deriv ha ha).deriv, norm_div, norm_pow, e, Complex.norm_real,
    norm_neg, Complex.norm_real, Real.norm_of_nonneg (gap_pos ha).le]
  field_simp [(gap_pos ha).ne']
theorem schwarz_pick {s : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (sd : DifferentiableOn ℂ s (ball z r)) (sm : MapsTo s (ball z r) D) :
    ‖deriv s z‖ * r ≤ 1 - ‖s z‖^2 := by
  have hz := mem_ball_self (x := z) hr
  have ha := sm hz
  have cd := (T_diff ha).comp sd sm
  have cm : MapsTo (T (s z) ∘ s) (ball z r) (closedBall ((T (s z) ∘ s) z) 1) := by
    rw [Function.comp_apply, T_self]
    exact ((T_maps ha).comp sm).mono_right ball_subset_closedBall
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball cd cm hr
  rw [deriv_comp z (T_deriv ha ha).differentiableAt (sd.differentiableAt (ball_mem_nhds _ hr)),
    norm_mul, T_deriv_self ha, le_div_iff₀ hr, mul_assoc, inv_mul_le_iff₀ (gap_pos ha), mul_one] at h
  exact h
theorem Cover.diffAt (h : Cover U x V f) (hz : z ∈ V) :
    DifferentiableAt ℂ f z :=
  h.diff.differentiableAt (h.open_source.mem_nhds hz)
theorem Cover.deriv_branch (h : Cover U x V f) {B : Set ℂ} (hB : IsOpen B)
    {s : ℂ → ℂ} (hs : Branch f V B s) {y : ℂ} (hy : y ∈ B) :
    deriv f (s y) * deriv s y = 1 := by
  have e : f ∘ s =ᶠ[𝓝 y] id := eventually_of_mem (hB.mem_nhds hy) fun _ h' => hs.rightInv h'
  rw [← deriv_comp y (h.diffAt (hs.maps hy)) (hs.diff.differentiableAt (hB.mem_nhds hy)),
    e.deriv_eq, deriv_id]
theorem Cover.lower_deriv_gap (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ * (1 - ‖z‖^2) := by
  have hy := mem_ball_self (x := f z) hr
  obtain ⟨s, hs, e⟩ := h.branch sub hz hy
  have d := h.deriv_branch isOpen_ball hs hy
  have b := schwarz_pick hr hs.diff (hs.maps.mono_right h.sub)
  rw [e] at b d
  calc
    r = ‖deriv f z‖ * (‖deriv s (f z)‖ * r) := by
        rw [← mul_assoc, ← norm_mul, d, norm_one, one_mul]
    _ ≤ _ := by gcongr
theorem Cover.lower_deriv (h : Cover U x V f) (hz : z ∈ V) {r : ℝ}
    (hr : 0 < r) (sub : ball (f z) r ⊆ U) :
    r ≤ ‖deriv f z‖ :=
  (h.lower_deriv_gap hz hr sub).trans (mul_le_of_le_one_right (norm_nonneg _)
    (sub_le_self _ (sq_nonneg _)))
theorem Cover.deriv_ne_zero (h : Cover U x V f) (hz : z ∈ V) : deriv f z ≠ 0 := by
  obtain ⟨_, hr, sub⟩ := Metric.isOpen_iff.mp h.open_target (f z) (h.maps hz)
  exact norm_pos_iff.mp (hr.trans_le (h.lower_deriv hz hr sub))
variable {b : ℂ}
private theorem sq_mem_D : z^2 ∈ D ↔ z ∈ D := by
  rw [mem_D, mem_D, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide)]
private def ψ (b : ℂ) : ℂ → ℂ := T (b^2) ∘ (T b ^ 2)
private theorem ψ_zero (b : ℂ) : ψ b 0 = 0 := by
  simp [ψ, T_zero, T_self]
private theorem ψ_diff (hb : b ∈ D) : DifferentiableOn ℂ (ψ b) D :=
  (T_diff (sq_mem_D.mpr hb)).comp ((T_diff hb).pow _) fun _ hz =>
    sq_mem_D.mpr (T_maps hb hz)
private theorem ψ_deriv (hb : b ∈ D) :
    ‖deriv (ψ b) 0‖ = 2 * ‖b‖ / (1 + ‖b‖^2) := by
  have ha := sq_mem_D.mpr hb
  have d := ((T_diff hb).differentiableAt (open_D.mem_nhds zero_D)).hasDerivAt.pow 2
  have e : (T b ^ 2) 0 = b^2 := by simp [T_zero]
  rw [ψ, deriv_comp _ ((T_diff ha).differentiableAt (open_D.mem_nhds (e.symm ▸ ha))) d.differentiableAt,
    d.deriv, e, T_zero, norm_mul, T_deriv_self ha, norm_pow, norm_mul, T_deriv_zero hb]
  norm_num
  rw [show 1 - (‖b‖^2)^2 = (1 - ‖b‖^2) * (1 + ‖b‖^2) by ring]
  field_simp [(gap_pos hb).ne']
private theorem ψ_lift (hb : b ∈ D) {c : ℂ} {r : ℝ} {s : ℂ → ℂ}
    (sd : DifferentiableOn ℂ s (ball c r))
    (sm : MapsTo s (ball c r) D) (sn : ∀ y ∈ ball c r, s y ≠ b^2)
    {y : ℂ} (hy : y ∈ ball c r) (hz : z ∈ D) (sy : s y = ψ b z) :
    ∃ t : ℂ → ℂ, DifferentiableOn ℂ t (ball c r) ∧ MapsTo t (ball c r) D ∧
      (∀ w ∈ ball c r, ψ b (t w) = s w) ∧ t y = z := by
  have ha := sq_mem_D.mpr hb
  have ne : ∀ w ∈ ball c r, T (b^2) (s w) ≠ 0 :=
    fun w hw => div_ne_zero (sub_ne_zero.mpr (sn w hw).symm) (T_den ha (sm hw))
  have base : T b z ^ 2 = T (b^2) (s y) := by
    rw [sy]
    exact (T_twice ha (sq_mem_D.mpr (T_maps hb hz))).symm
  obtain ⟨q, qd, qe, qy⟩ := exists_based_sqrt ((T_diff ha).comp sd sm) ne hy base
  have qm : MapsTo q (ball c r) D := by
    intro w hw
    rw [← sq_mem_D, qe w hw]
    exact T_maps ha (sm hw)
  refine ⟨T b ∘ q, (T_diff hb).comp qd qm, (T_maps hb).comp qm, fun w hw => ?_, ?_⟩
  · change T _ ((T b (T b (q w)))^2) = s w
    rw [T_twice hb (qm hw), qe w hw]
    exact T_twice ha (sm hw)
  · rw [Function.comp_apply, qy, T_twice hb hz]
private theorem ψ_cover (h : Cover U x V f) (hb : b ∈ D) (hn : b^2 ∉ V) :
    Cover U x (D ∩ ψ b ⁻¹' V) (f ∘ ψ b) where
  open_target := h.open_target
  open_source := (ψ_diff hb).continuousOn.isOpen_inter_preimage open_D h.open_source
  sub := inter_subset_left
  zero := ⟨zero_D, by rw [mem_preimage, ψ_zero]; exact h.zero⟩
  base := by rw [Function.comp_apply, ψ_zero, h.base]
  diff := h.diff.comp ((ψ_diff hb).mono inter_subset_left) (fun _ hz => hz.2)
  maps _ hz := h.maps hz.2
  branch sub z hz hy := by
    obtain ⟨s, hs, e⟩ := h.branch sub hz.2 hy
    obtain ⟨t, td, tm, te, ty⟩ := ψ_lift hb hs.diff (hs.maps.mono_right h.sub)
      (fun _ hw => ne_of_mem_of_not_mem (hs.maps hw) hn) hy hz.1 e
    refine ⟨t, ⟨td, fun w hw => ⟨tm hw, ?_⟩, fun w hw => ?_⟩, ty⟩
    · rw [mem_preimage, te w hw]; exact hs.maps hw
    · rw [Function.comp_apply, te w hw]; exact hs.rightInv hw
private theorem initial_cover (ho : IsOpen U) (hx : x ∈ U) {R : ℝ} (hR : 0 < R)
    (hbound : U ⊆ ball x R) :
    ∃ V f, Cover U x V f := by
  let F (z : ℂ) := z * R + x
  have Fd : Differentiable ℂ F := by unfold F; fun_prop
  let G (w : ℂ) := (w - x) / R
  have Gd : Differentiable ℂ G := by unfold G; fun_prop
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have F0 : F 0 = x := by simp [F]
  have FG (w : ℂ) : F (G w) = w := by simp [F, G, hr]
  have GF (z : ℂ) : G (F z) = z := by simp [F, G, hr]
  have Gm : MapsTo G U D := by
    intro w hw
    unfold G
    rw [mem_D, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR,
      ← dist_eq_norm]
    exact hbound hw
  refine ⟨F ⁻¹' U, F, ⟨ho, ho.preimage Fd.continuous, ?_, ?_, F0, Fd.differentiableOn,
    mapsTo_preimage .., ?_⟩⟩
  · exact fun z hz => GF z ▸ Gm (show F z ∈ U from hz)
  · rwa [mem_preimage, F0]
  · intro c r sub z _ _
    refine ⟨G, ⟨Gd.differentiableOn, fun w hw => ?_, fun _ _ => FG _⟩, GF z⟩
    rw [mem_preimage, FG]; exact sub hw
private theorem approximate_cover (ho : IsOpen U) (hx : x ∈ U)
    {R : ℝ} (hR : 0 < R) (hbound : U ⊆ ball x R)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ V f, Cover U x V f ∧ ball 0 s ⊆ V := by
  let S := {d : ℝ | ∃ V f, Cover U x V f ∧ ‖deriv f 0‖ = d}
  have hne : S.Nonempty := by
    obtain ⟨_, _, h⟩ := initial_cover ho hx hR hbound
    exact ⟨_, _, _, h, rfl⟩
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho x hx
  have hlr : ∀ d ∈ S, r ≤ d := by
    rintro _ ⟨_, _, h, rfl⟩
    exact h.lower_deriv h.zero hr (by rwa [h.base])
  have hpos : 0 < sInf S := hr.trans_le (le_csInf hne hlr)
  have hbb : BddBelow S := ⟨r, fun {d} => hlr d⟩
  let q := 2 * √s / (1 + √s ^ 2)
  have hs1 : √s < 1 := by simpa using Real.sqrt_lt_sqrt hs.le hs'
  have qp : 0 < q := by unfold q; positivity
  have ql : q < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [sq_pos_of_pos (sub_pos.mpr hs1)])
  obtain ⟨_, ⟨V, F, h, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hne
    ((lt_div_iff₀ qp).mpr (mul_lt_of_lt_one_right hpos ql))
  refine ⟨V, F, h, fun w hw => ?_⟩
  by_contra hn
  have hn0 : w ≠ 0 := ne_of_mem_of_not_mem h.zero hn |>.symm
  obtain ⟨b, rfl⟩ : ∃ b : ℂ, b^2 = w :=
    ⟨Complex.exp (Complex.log w / 2),
      by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hn0]⟩
  rw [mem_ball_zero_iff, norm_pow] at hw
  have hbs : ‖b‖ ≤ √s := Real.le_sqrt_of_sq_le hw.le
  have hb := mem_D.mpr (hbs.trans_lt hs1)
  apply not_lt_of_ge (csInf_le hbb ⟨_, _, ψ_cover h hb hn, rfl⟩)
  rw [deriv_comp _ (h.diffAt (by rw [ψ_zero]; exact h.zero))
    ((ψ_diff hb).differentiableAt (open_D.mem_nhds zero_D)),
    norm_mul, ψ_zero, ψ_deriv hb]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    ((lt_div_iff₀ qp).mp hsmall)
  unfold q
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖b‖ * √s ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) hs1.le).trans (mem_D.mp hb).le
  linarith [mul_nonneg (sub_nonneg.mpr hbs) (sub_nonneg.mpr this)]
private structure Approx (U : Set ℂ) (x : ℂ) (p : Ultrafilter ℕ) (W S : ℕ → Set ℂ)
    (F : ℕ → ℂ → ℂ) : Prop where
  cov (n : ℕ) : Cover (W n) x (S n) (F n)
  sub (n : ℕ) : W n ⊆ U
  source {r : ℝ} : r < 1 → ∀ᶠ n in (p : Filter ℕ), ball 0 r ⊆ S n
  target {c : ℂ} {r : ℝ} : ball c r ⊆ U → ∀ᶠ n in (p : Filter ℕ), ball c r ⊆ W n
private theorem exists_approx (ho : IsOpen U) (hx : x ∈ U) :
    ∃ p W S F, Approx U x p W S F := by
  obtain ⟨s, -, hs, ht⟩ := exists_seq_strictMono_tendsto' (by exact one_pos : (0:ℝ) < 1)
  let W (n : ℕ) := U ∩ ball x (n + 1)
  have step (n : ℕ) : ∃ V f, Cover (W n) x V f ∧ ball 0 (s n) ⊆ V :=
    approximate_cover (ho.inter isOpen_ball) ⟨hx, mem_ball_self (by positivity)⟩
      (by positivity) inter_subset_right (hs n).1 (hs n).2
  choose S F h using step
  refine ⟨Ultrafilter.of atTop, W, S, F, ⟨fun n => (h n).1, fun _ => inter_subset_left,
    ?_, ?_⟩⟩
  · intro r hr
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [ht.eventually (le_mem_nhds hr)] with n hn
    exact (ball_subset_ball hn).trans (h n).2
  · intro c r sub
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + dist c x)] with n hn
    exact subset_inter sub (ball_subset_ball' (by linarith))
variable {p : Ultrafilter ℕ} {W S : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}
private theorem Approx.bounds (h : Approx U x p W S F) (ha : a ∉ U) (hb : b ∉ U)
    (hab : a ≠ b) (hz : z ∈ D) :
    ∃ V ⊆ D, IsOpen V ∧ z ∈ V ∧ ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (F n) V ∧ ∀ y ∈ V, δ ≤ ‖F n y - a‖ ∧ ‖F n y‖ ≤ C := by
  obtain ⟨s, hs, hs'⟩ := exists_between (mem_D.mp hz)
  obtain ⟨r, hsr, hr⟩ := exists_between hs'
  obtain ⟨δ, hδ, C, hc⟩ := schottky_uniform hab ((norm_nonneg _).trans hs.le) hsr 0 x
  refine ⟨ball 0 s, ball_subset_ball hs'.le, isOpen_ball, mem_ball_zero_iff.mpr hs, δ, hδ, C, ?_⟩
  filter_upwards [h.source hr] with n hn
  have fd := (h.cov n).diff.mono hn
  have fm := (h.cov n).maps.mono hn (h.sub n)
  exact ⟨fd.mono (ball_subset_ball hsr.le), fun y hy => hc fd (h.cov n).base
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) ha)
    (fun _ hw => ne_of_mem_of_not_mem (fm hw) hb) y (ball_subset_closedBall hy)⟩
private theorem Approx.limit_branch (h : Approx U x p W S F)
    (lim : ∀ w ∈ D, ∀ a : ℕ → ℂ, Tendsto a p (𝓝 w) →
      Tendsto (fun n => F n (a n)) p (𝓝 (f w)))
    {c : ℂ} {r : ℝ} (sub : ball c r ⊆ U) (hz : z ∈ D) (hy : f z ∈ ball c r) :
    ∃ s : ℂ → ℂ, Branch f D (ball c r) s ∧ s (f z) = z := by
  have lz := lim z hz _ tendsto_const_nhds
  have aux : ∀ᶠ n in (p : Filter ℕ),
      ∃ s, Branch (F n) (S n) (ball c r) s ∧ s (F n z) = z := by
    obtain ⟨_, hz', hr⟩ := exists_between (mem_D.mp hz)
    filter_upwards [h.source hr, h.target sub, lz.eventually (isOpen_ball.mem_nhds hy)]
      with n hs hw hzn
    exact (h.cov n).branch hw (hs (mem_ball_zero_iff.mpr hz')) hzn
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ → ℂ, ∀ᶠ n in (p : Filter ℕ),
      Branch (F n) (S n) (ball c r) (t n) ∧ t n (F n z) = z := by
    obtain ⟨v, hv, haux⟩ := eventually_iff_exists_mem.mp aux
    choose! t ht using haux
    exact ⟨t, eventually_of_mem hv ht⟩
  have hbounded : ∀ᶠ n in (p : Filter ℕ),
      DifferentiableOn ℂ (t n) (ball c r) ∧ ∀ w ∈ ball c r, ‖t n w‖ ≤ 1 :=
    ht.mono fun n hn => ⟨hn.1.diff, fun _ hw => (mem_D.mp ((h.cov n).sub (hn.1.maps hw))).le⟩
  obtain ⟨s, sd, sl⟩ := normal_limit p (fun _ hw =>
    ⟨_, subset_rfl, isOpen_ball, hw, _, hbounded⟩)
  have sy : s (f z) = z :=
    tendsto_nhds_unique_of_eventuallyEq (sl _ hy _ lz) tendsto_const_nhds (ht.mono fun _ hn => hn.2)
  have sb (w) (hw : w ∈ ball c r) : ‖s w‖ ≤ 1 :=
    le_of_tendsto (sl w hw _ tendsto_const_nhds).norm
      (hbounded.mono fun _ hn => hn.2 w hw)
  have sm : MapsTo s (ball c r) D := by
    intro w hw
    rw [mem_D]
    by_contra! bad
    have ee : s (f z) = s w := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball c r).isPreconnected isOpen_ball sd hw
      (fun {v} hv => (sb v hv).trans bad) hy
    rw [← ee, sy] at bad
    exact bad.not_gt (mem_D.mp hz)
  refine ⟨s, ⟨sd, sm, fun w hw => ?_⟩, sy⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (lim _ (sm hw) _ (sl w hw _ tendsto_const_nhds)) tendsto_const_nhds
    (ht.mono fun _ hn => hn.1.rightInv hw)
theorem exists_cover (ho : IsOpen U) (hx : x ∈ U)
    (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) :
    ∃ f : ℂ → ℂ, Cover U x D f := by
  obtain ⟨p, W, S, F, h⟩ := exists_approx ho hx
  obtain ⟨f, fd, lim⟩ := normal_limit (U := D) (F := F) p (by
    intro z hz
    obtain ⟨_, sub, hv, hz', _, -, _, hbd⟩ := h.bounds ha hb hab hz
    exact ⟨_, sub, hv, hz', _, hbd.mono fun _ hn =>
      ⟨hn.1, fun y hy => (hn.2 y hy).2⟩⟩)
  have base := tendsto_nhds_unique_of_eventuallyEq (lim 0 zero_D _ tendsto_const_nhds)
    tendsto_const_nhds (Eventually.of_forall fun n => (h.cov n).base)
  refine ⟨f, ⟨ho, open_D, subset_rfl, zero_D, base, fd, ?_, fun sub _ => h.limit_branch lim sub⟩⟩
  intro z hz
  by_contra bad
  obtain ⟨d, hd, hne⟩ : ∃ d ∉ U, f z ≠ d := by
    by_cases e : f z = a
    · exact ⟨b, hb, e.symm ▸ hab⟩
    · exact ⟨a, ha, e⟩
  obtain ⟨_, -, -, hz', δ, hδ, _, hbd⟩ := h.bounds bad hd hne hz
  have contra : δ ≤ ‖f z - f z‖ :=
    ge_of_tendsto ((lim z hz _ tendsto_const_nhds).sub_const _).norm
      (hbd.mono fun _ hn => (hn.2 z hz').1)
  simpa using hδ.trans_le contra
variable {c y : ℂ} {r : ℝ} {s t : ℂ → ℂ}
theorem Cover.lift_unique (h : Cover U x V f)
    (sd : DifferentiableOn ℂ s (ball c r)) (td : DifferentiableOn ℂ t (ball c r))
    (e : EqOn (f ∘ s) (f ∘ t) (ball c r))
    (hy : y ∈ ball c r) (sy : s y ∈ V) (eq : s y = t y) :
    EqOn s t (ball c r) := by
  refine (sd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (td.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hy ?_
  have li := (h.diff.analyticOnNhd h.open_source _ sy).hasStrictDerivAt.eventually_left_inverse
    (h.deriv_ne_zero sy)
  have nh := isOpen_ball.mem_nhds hy
  have ts : Tendsto t (𝓝 y) (𝓝 (s y)) := eq.symm ▸ td.continuousOn.continuousAt nh
  filter_upwards [nh, (sd.continuousOn.continuousAt nh).eventually li, ts.eventually li]
    with w hw hws hwt
  exact hws.symm.trans ((congrArg _ (e hw)).trans hwt)
private theorem Cover.branch_unique (h : Cover U x V f)
    (hs : Branch f V (ball c r) s) (ht : Branch f V (ball c r) t)
    (hy : y ∈ ball c r) (eq : s y = t y) :
    EqOn s t (ball c r) :=
  h.lift_unique hs.diff ht.diff
    (fun _ hw => (hs.rightInv hw).trans (ht.rightInv hw).symm) hy (hs.maps hy) eq
public structure Fiber (f : ℂ → ℂ) (y : ℂ) where
  z : ℂ
  mem : z ∈ D
  «over» : f z = y
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber.ext : ∀ {f : ℂ → ℂ} {y : ℂ} {x y_1 : OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber f y}, Eq.{1} x.z y_1.z → Eq.{1} x y_1 := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber.ext_iff : ∀ {f : ℂ → ℂ} {y : ℂ} {x y_1 : OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber f y}, Eq.{1} x y_1 ↔ Eq.{1} x.z y_1.z := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Disc.Fiber.ext; exact _h⟩
theorem Cover.branch_at (h : Cover U x D f)
    (sub : ball c r ⊆ U) (hy : y ∈ ball c r) (i : Fiber f y) :
    ∃ s, Branch f D (ball c r) s ∧ s y = i.z := by
  simpa only [i.over] using h.branch sub i.mem (by rwa [i.over])
theorem Cover.branches (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) :
    ∃ s : Fiber f c → ℂ → ℂ,
      (∀ i, Branch f D (ball c r) (s i)) ∧ (∀ i, s i c = i.z) ∧
      ∀ y ∈ ball c r, ∃ e : Fiber f c ≃ Fiber f y, ∀ i, (e i).z = s i y := by
  have hc := mem_ball_self (x := c) hr
  choose s hs base using h.branch_at sub hc
  refine ⟨s, hs, base, fun w hw => ?_⟩
  let g (i : Fiber f c) : Fiber f w := ⟨s i w, (hs i).maps hw, (hs i).rightInv hw⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eqij
      apply Fiber.ext
      rw [← base, ← base]
      exact h.branch_unique (hs i) (hs j) hw (congrArg Fiber.z eqij) hc
    · intro j
      obtain ⟨t, ht, tj⟩ := h.branch_at sub hw j
      let i : Fiber f c := ⟨t c, ht.maps hc, ht.rightInv hc⟩
      exact ⟨i, Fiber.ext ((h.branch_unique (hs i) ht hc (base i) hw).trans tj)⟩
  exact ⟨.ofBijective g bij, fun _ => rfl⟩
open MeasureTheory
private theorem pack {ι : Type*} (p : ι → ℂ) (ρ : ι → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (sub : ∀ i, ball (p i) (ρ i) ⊆ D)
    (disj : ∀ i j, i ≠ j → Disjoint (ball (p i) (ρ i)) (ball (p j) (ρ j)))
    (S : Finset ι) :
    ∑ i ∈ S, ρ i ^ 2 ≤ 1 := by
  have hp : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [← mul_le_mul_iff_left₀ hp, one_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ S, volume.real (ball (p i) (ρ i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [measureReal_def]
        rw [Measure.addHaar_ball _ _ (hρ i), Complex.finrank_real_complex,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
    _ = volume.real (⋃ i ∈ S, ball (p i) (ρ i)) :=
        (measureReal_biUnion_finset (fun i _ j _ => disj i j)
          (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ _ := measureReal_mono (iUnion₂_subset fun i _ => sub i) measure_ball_lt_top.ne
theorem Cover.packing (h : Cover U x D f)
    (hr : 0 < r) (sub : ball c r ⊆ U) (S : Finset (Fiber f c)) :
    ∑ i ∈ S, (r / ‖deriv f i.z‖ / 40)^2 ≤ 1 := by
  obtain ⟨g, hg, base, -⟩ := h.branches hr sub
  have hc := mem_ball_self (x := c) hr
  have aux (i : Fiber f c) : ∃ a, ball a (r / ‖deriv f i.z‖ / 40) ⊆ g i '' ball c r := by
    have de := h.deriv_branch isOpen_ball (hg i) hc
    rw [base] at de
    rw [div_eq_inv_mul r, ← norm_inv, inv_eq_of_mul_eq_one_right de]
    exact bloch hr (hg i).diff
  choose p hp using aux
  refine pack p _ (fun i => by positivity)
    (fun i => (hp i).trans (hg i).maps.image_subset) ?_ S
  intro i j hij
  refine disjoint_left.mpr fun w hwi hwj => hij ?_
  obtain ⟨u, hu, rfl⟩ := hp i hwi
  obtain ⟨v, hv, eq⟩ := hp j hwj
  have : v = u := ((hg j).rightInv hv).symm.trans ((congrArg f eq).trans ((hg i).rightInv hu))
  subst v
  apply Fiber.ext
  rw [← base, ← base]
  exact h.branch_unique (hg i) (hg j) hu eq.symm hc
end OAI.NumberTheory.Transcendence.Curves.Kernel.Disc
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Weight ===
section
open Filter Metric Set
open scoped Topology
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
open Disc
variable {A : Finset ℂ} {R : ℝ}
public def holes (A : Finset ℂ) (R : ℝ) : Finset ℂ :=
  insert (-(2 * R : ℂ)) (insert (2 * R : ℂ) A)
lemma holes_left (A : Finset ℂ) (R : ℝ) : -(2 * R : ℂ) ∈ holes A R := by
  simp [holes]
lemma holes_right (A : Finset ℂ) (R : ℝ) : (2 * R : ℂ) ∈ holes A R := by
  simp [holes]
lemma holes_sub (A : Finset ℂ) (R : ℝ) : A ⊆ holes A R := by
  intro a ha; simp [holes, ha]
lemma holes_card (A : Finset ℂ) (R : ℝ) :
    (holes A R).card ≤ A.card + 2 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)
private lemma holes_cases (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    (a ∈ A) ∨ (‖a‖ = 2 * R ∧ (a = -(2 * R : ℂ) ∨ a = 2 * R)) := by
  simp only [holes, Finset.mem_insert] at ha
  rcases ha with rfl | rfl | ha
  · simp [abs_of_pos hg.pos]
  · simp [abs_of_pos hg.pos]
  · exact .inl ha
lemma holes_norm (hg : Geometry A R) {a : ℂ} (ha : a ∈ holes A R) :
    ‖a‖ ≤ 2 * R := by
  rcases holes_cases hg ha with ha' | ha'
  · exact (hg.norm_le ha').trans (by linarith [hg.pos])
  · exact ha'.1.le
private lemma holes_gap (hg : Geometry A R) {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ = 2 * R) :
    4 / R ≤ dist a b := by
  calc
    _ ≤ 1 := (div_le_one hg.pos).mpr (by linarith [hg.large])
    _ ≤ dist a b := by
      linarith [dist_triangle 0 a b, dist_zero_left a, dist_zero_left b, hg.large]
lemma holes_sep (hg : Geometry A R) {a b : ℂ}
    (ha : a ∈ holes A R) (hb : b ∈ holes A R) (hne : a ≠ b) :
    4 / R ≤ dist a b := by
  rcases holes_cases hg ha with ha' | ha' <;> rcases holes_cases hg hb with hb' | hb'
  · exact hg.sep ha' hb' hne
  · exact holes_gap hg (by linarith [hg.norm_le ha', hg.pos]) hb'.1
  · rw [dist_comm]; exact holes_gap hg (by linarith [hg.norm_le hb', hg.pos]) ha'.1
  · have he : b = -a := by
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl <;> first | contradiction | simp
    rw [he, dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, ha'.1]
    exact (div_le_one hg.pos |>.mpr (by linarith [hg.large])).trans (by linarith [hg.large])
lemma core_sep (hg : Geometry A R) {x : U A} (hx : InCore R x)
    {a : ℂ} (ha : a ∈ holes A R) :
    1 / R ≤ dist (x : ℂ) a := by
  rcases holes_cases hg ha with ha' | ha'
  · exact hx.le_dist ha'
  · exact (div_le_div_of_nonneg_right (by norm_num) hg.pos.le).trans
      (holes_gap hg hx.norm_le ha'.1)
public structure Region (A : Finset ℂ) (R : ℝ) (Ω : Set ℂ) : Prop where
  geo : Geometry A R
  open_target : IsOpen Ω
  sub : Ω ⊆ U (holes A R)
  margin {y : U A} : InCore R y → ball (y : ℂ) (1 / R^2) ⊆ Ω
variable {Ω : Set ℂ}
lemma full_region (hg : Geometry A R) : Region A R (U (holes A R)) where
  geo := hg
  open_target := isOpen_U _
  sub := subset_rfl
  margin hy a ha ha' := by
    rw [mem_ball, dist_comm] at ha
    exact ha.not_ge ((one_div_le_one_div_of_le hg.pos (le_self_pow₀ hg.one_le (by decide))).trans
      (core_sep hg hy ha'))
lemma Region.core_mem (h : Region A R Ω) {y : U A} (hy : InCore R y) :
    (y : ℂ) ∈ Ω :=
  h.margin hy (mem_ball_self (one_div_pos.mpr (pow_pos h.geo.pos _)))
lemma Region.subU (h : Region A R Ω) : Ω ⊆ U A :=
  fun _ hz ha => h.sub hz (holes_sub _ _ ha)
public structure Model (Ω : Set ℂ) (R : ℝ) (h : ℕ) (x : U A) where
  region : Region A R Ω
  four : 4 ≤ h
  core_x : InCore R x
  f : ℂ → ℂ
  cov : Kernel.Disc.Cover Ω x D f
variable {x : U A} {h : ℕ}
lemma exists_model (hregion : Region A R Ω) (hh : 4 ≤ h) (hx : InCore R x) :
    Nonempty (Model Ω R h x) := by
  have hne : -(2 * R : ℂ) ≠ 2 * R := by
    exact_mod_cast show -(2 * R) ≠ 2 * R by linarith [hregion.geo.pos]
  obtain ⟨f, hf⟩ := exists_cover hregion.open_target (hregion.core_mem hx)
    (fun ha => hregion.sub ha (holes_left _ _)) (fun hb => hregion.sub hb (holes_right _ _)) hne
  exact ⟨⟨hregion, hh, hx, f, hf⟩⟩
public def depth (z : ℂ) : ℝ := -Real.log (1 - ‖z‖)
lemma exp_depth {z : ℂ} (hz : z ∈ D) :
    Real.exp (-depth z) = 1 - ‖z‖ := by
  rw [depth, neg_neg, Real.exp_log (sub_pos.mpr (mem_D.mp hz))]
lemma depth_nonneg {z : ℂ} (hz : z ∈ D) : 0 ≤ depth z :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (mem_D.mp hz).le)
    (sub_le_self _ (norm_nonneg _)))
@[simp] public lemma depth_zero : depth 0 = 0 := by simp [depth]
public def ratio (A : Finset ℂ) (R : ℝ) (x y : ℂ) : ℂ :=
  ∏ a ∈ holes A R, ((y - a) / (x - a))
private lemma ratio_self {u : ℂ} (hu : u ∈ U (holes A R)) :
    ratio A R u u = 1 :=
  Finset.prod_eq_one fun _ ha =>
    div_self (sub_ne_zero.mpr (fun e => hu (e.symm ▸ ha)))
private lemma ratio_mul {u v : ℂ} (hu : u ∈ U (holes A R)) (hv : v ∈ U (holes A R)) :
    ratio A R u v * ratio A R v u = 1 := by
  rw [ratio, ratio, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (fun e : u = a => hu (e.symm ▸ ha))) |>.trans
    (div_self (sub_ne_zero.mpr (fun e => hv (e.symm ▸ ha))))
public def Decay (A : Finset ℂ) (R : ℝ) (y : ℂ) (δ : ℝ) : Prop :=
  δ = 1 ∨ ∃ a ∈ holes A R, δ = dist y a
lemma Decay.nonneg {y : ℂ} {δ : ℝ} (hd : Decay A R y δ) : 0 ≤ δ := by
  rcases hd with rfl | ⟨_, -, rfl⟩
  · exact zero_le_one
  · exact dist_nonneg
variable {y : ℂ} {Z δ : ℝ}
private lemma ratio_bound (hg : Geometry A R) (hx : InCore R x)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    ‖ratio A R x y‖ ≤ Z ^ (3 * (A.card + 2)) * δ := by
  have Z1 := hg.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  have fac (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z * dist y a := by
    rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
    calc
      _ ≤ dist y a / (1/R) :=
        div_le_div_of_nonneg_left dist_nonneg (one_div_pos.mpr hg.pos) (core_sep hg hx ha)
      _ ≤ _ := by rw [one_div, div_inv_eq_mul, mul_comm]; gcongr
  have fac' (a : ℂ) (ha : a ∈ holes A R) :
      ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 := by
    rw [show Z ^ 3 = Z * Z ^ 2 by ring]
    refine (fac a ha).trans (mul_le_mul_of_nonneg_left ?_ Zp.le)
    calc
      dist y a ≤ 3 * Z := by linarith [dist_le_norm_add_norm y a, holes_norm hg ha]
      _ ≤ Z^2 := by rw [sq]; gcongr; linarith [hg.large]
  obtain ⟨a, ha, he⟩ : ∃ a ∈ holes A R, ‖(y - a) / ((x : ℂ) - a)‖ ≤ Z^3 * δ := by
    rcases hd with rfl | ⟨a, ha, rfl⟩
    · exact ⟨_, holes_left A R, by rw [mul_one]; exact fac' _ (holes_left ..)⟩
    · exact ⟨a, ha, (fac a ha).trans
        (mul_le_mul_of_nonneg_right (le_self_pow₀ Z1 (by decide)) dist_nonneg)⟩
  rw [ratio, norm_prod, ← Finset.prod_erase_mul _ _ ha]
  calc
    _ ≤ (∏ _b ∈ (holes A R).erase a, Z^3) * (Z^3 * δ) := by
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun _ hb => fac' _ (Finset.mem_of_mem_erase hb))) he (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, Finset.prod_erase_mul _ (fun _ => Z^3) ha, Finset.prod_const, ← pow_mul]
      have := hd.nonneg
      gcongr; exact holes_card ..
lemma ratio_lower (hg : Geometry A R) (hx : InCore R x)
    {w : U A} (hw : InCore R w) :
    1 ≤ ‖ratio A R x w‖ * R ^ (3 * (A.card + 2)) := by
  have hu := (full_region hg).core_mem hx
  have hv := (full_region hg).core_mem hw
  calc
    _ = ‖ratio A R x w‖ * ‖ratio A R w x‖ := by rw [← norm_mul, ratio_mul hu hv, norm_one]
    _ ≤ _ := by
      gcongr
      simpa using ratio_bound hg hw le_rfl hx.norm_le (.inl rfl)
namespace Model
variable (m : Model Ω R h x)
public def weight (z : ℂ) : ℂ :=
  (ratio A R x (m.f z) ^ 20 * dslope m.f 0 z / deriv m.f z) ^ h
lemma weight_zero : m.weight 0 = 1 := by
  rw [weight, m.cov.base, ratio_self (m.region.sub (m.region.core_mem m.core_x)), one_pow,
    dslope_same, one_mul, div_self (m.cov.deriv_ne_zero zero_D), one_pow]
lemma weight_diag {z : ℂ} (hz : z ≠ 0) (he : m.f z = x) : m.weight z = 0 := by
  rw [weight, dslope_of_ne _ hz, slope_def_field, he, m.cov.base, sub_self, zero_div,
    mul_zero, zero_div, zero_pow (by have := m.four; omega)]
lemma weight_diff : DifferentiableOn ℂ m.weight D := by
  have ratio_d : DifferentiableOn ℂ (fun z => ratio A R x (m.f z)) D := by
    unfold ratio
    exact DifferentiableOn.fun_finsetProd (fun a _ => (m.cov.diff.sub_const _).div_const _)
  exact (((ratio_d.pow _).mul
    ((Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).mpr m.cov.diff)).div
    (m.cov.diff.deriv open_D) (fun _ => m.cov.deriv_ne_zero)).pow _
variable {z : ℂ}
lemma local_dslope {w : ℂ} (hw : ‖w‖ ≤ 1/2000) (hz : z ∈ ball w (1/2000)) :
    ‖dslope m.f w z‖ ≤ R^22 := by
  have hg := m.region.geo
  have sub : ball w (1/2000) ⊆ ball 0 (1/1000) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have bound (v : ℂ) (hv : v ∈ ball w (1/2000)) : ‖m.f v‖ ≤ R^20 := by
    refine schottky_small hg.large m.cov.diff (by rw [m.cov.base]; exact m.core_x.norm_le)
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_left A R))
      (fun _ ht e => m.region.sub (m.cov.maps ht) (e.symm ▸ holes_right A R))
      (mem_ball_zero_iff.mp (sub hv)).le
  have map : MapsTo m.f (ball w (1/2000)) (closedBall (m.f w) (2 * R^20)) :=
    fun v hv => (dist_le_norm_add_norm _ _).trans
      (by linarith [bound v hv, bound w (mem_ball_self (by norm_num))])
  refine (Complex.norm_dslope_le_div_of_mapsTo_ball
    (m.cov.diff.mono (sub.trans (ball_subset_ball (by norm_num)))) map hz).trans ?_
  have hs : (4000 : ℝ) ≤ R^2 := (show (4000:ℝ) ≤ 100^2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hg.large _)
  linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hg.pos.le 20)]
lemma dslope_bound (hZ : R ≤ Z) (hz : ‖m.f z‖ ≤ Z) :
    ‖dslope m.f 0 z‖ ≤ Z ^ 22 := by
  have g := m.region.geo
  rcases lt_or_ge ‖z‖ (1/2000) with h | h
  · exact (m.local_dslope (by norm_num) (mem_ball_zero_iff.mpr h)).trans
      (pow_le_pow_left₀ g.pos.le hZ _)
  · rw [dslope_of_ne _ (norm_pos_iff.mp (by linarith)), slope_def_field, norm_div, sub_zero,
      m.cov.base]
    have Zl := g.large.trans hZ
    calc
      _ ≤ (Z + Z) / (1/2000) := by
          gcongr
          exact (norm_sub_le ..).trans (add_le_add hz (m.core_x.norm_le.trans hZ))
      _ = Z * 4000 := by ring
      _ ≤ Z * Z^21 := mul_le_mul_of_nonneg_left (calc
          (4000:ℝ) ≤ 100^2 := by norm_num
          _ ≤ Z^2 := by gcongr
          _ ≤ Z^21 := by gcongr <;> linarith) (by linarith)
      _ = _ := by ring
public def mass (z : ℂ) : ℝ :=
  ‖m.weight z‖ * Real.exp (depth z * h / 2)
lemma mass_nonneg (z : ℂ) : 0 ≤ m.mass z := by
  unfold mass; positivity
lemma norm_weight_le (hz : z ∈ D) : ‖m.weight z‖ ≤ m.mass z :=
  le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by have := depth_nonneg hz; positivity))
variable {ρ : ℝ}
private lemma decay_factor (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω) (i : Fiber m.f y) :
    (ρ / ‖deriv m.f i.z‖ / 40 * Real.exp (depth i.z / 2)) ^ h ≤
      (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
  set b := ρ / ‖deriv m.f i.z‖ / 40
  have bp : 0 ≤ b := by unfold b; positivity
  have bd : b ≤ Real.exp (-depth i.z) := by
    have hy := m.cov.lower_deriv_gap i.mem hp (by rwa [i.over])
    have dd := (div_le_iff₀' (norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem))).mpr hy
    rw [exp_depth i.mem]
    unfold b
    linarith [sq_nonneg (1 - ‖i.z‖), mem_D.mp i.mem]
  have ble (u : ℝ) (hu : u ≤ depth i.z) : b * Real.exp u ≤ 1 := by
    calc
      _ ≤ Real.exp (-depth i.z) * Real.exp (depth i.z) := by gcongr
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (b * Real.exp (depth i.z / 2)) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (ble _ (by linarith [depth_nonneg i.mem])) m.four
    _ = (b * (b * Real.exp (depth i.z))) ^ 2 := by
      have eq : Real.exp (depth i.z / 2) ^ 2 = Real.exp (depth i.z) := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [← eq]; ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_right bp (ble _ le_rfl)
lemma sum_mass_of_dslope (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M)
    {S : Finset (Fiber m.f y)} (hs : ∀ i ∈ S, ‖dslope m.f 0 i.z‖ ≤ M) :
    ∑ i ∈ S, m.mass i.z ≤ (‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)) ^ h := by
  let C := ‖ratio A R x y‖ ^ 20 * (M * 40 / ρ)
  have Cp : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ S, C ^ h * (ρ / ‖deriv m.f i.z‖ / 40) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.decay_factor hp sub i) (pow_nonneg Cp h))
      rw [mass, weight, norm_pow, norm_div, norm_mul, norm_pow, i.over,
        show depth i.z * h / 2 = h * (depth i.z / 2) by ring, Real.exp_nat_mul,
        ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      calc
        _ ≤ ‖ratio A R x y‖ ^ 20 * M / ‖deriv m.f i.z‖ * Real.exp (depth i.z / 2) := by
          gcongr; exact hs i hi
        _ = _ := by unfold C; field_simp
    _ ≤ C ^ h := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg Cp h) (m.cov.packing hp sub S)
private lemma sum_mass (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ)
    (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤
      (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h := by
  have g := m.region.geo
  have Z1 := g.one_le.trans hZ
  have Zp := one_pos.trans_le Z1
  refine le_trans (m.sum_mass_of_dslope hp sub (by positivity)
    (fun i _ => m.dslope_bound hZ (by rwa [i.over]))) ?_
  have dp := hd.nonneg
  gcongr
  calc
    _ ≤ (Z ^ (3 * (A.card + 2)) * δ) ^ 20 * (Z ^ 22 * Z / ρ) := by
      gcongr
      · exact ratio_bound g m.core_x hZ hy hd
      · linarith [g.large]
    _ = Z ^ (3 * (A.card + 2) * 20 + 23) * δ ^ 20 / ρ := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := by gcongr; omega
public def total (y : ℂ) : ℝ :=
  ∑' i : Fiber m.f y, m.mass i.z
lemma total_nonneg (y : ℂ) : 0 ≤ m.total y :=
  tsum_nonneg (fun _ => m.mass_nonneg _)
lemma fiber_empty (hy : y ∉ Ω) : IsEmpty (Fiber m.f y) :=
  ⟨fun i => hy (i.over ▸ m.cov.maps i.mem)⟩
lemma total_out (hy : y ∉ Ω) : m.total y = 0 := by
  have := m.fiber_empty hy
  simp [total]
lemma summable_mass (y : ℂ) : Summable (fun i : Fiber m.f y => m.mass i.z) := by
  by_cases hy : y ∈ Ω
  · obtain ⟨_, hp, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
    exact summable_of_sum_le (fun _ => m.mass_nonneg _)
      (m.sum_mass hp sub (le_max_left ..) (le_max_right ..) (.inl rfl))
  · have := m.fiber_empty hy
    let : Fintype (Fiber m.f y) := Fintype.ofIsEmpty
    exact (hasSum_fintype _).summable
lemma sum_mass_le_total (S : Finset (Fiber m.f y)) :
    ∑ i ∈ S, m.mass i.z ≤ m.total y :=
  (m.summable_mass y).sum_le_tsum _ (fun _ _ => m.mass_nonneg _)
lemma total_bound (hp : 0 < ρ) (sub : ball y ρ ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ (Z ^ (100 * (A.card + 2)) * δ ^ 20 / ρ) ^ h :=
  (m.summable_mass y).tsum_le_of_sum_le (m.sum_mass hp sub hZ hy hd)
lemma locally_bounded_total (hy : y ∈ Ω) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 y, m.total w ≤ C := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  let Z := max R (‖y‖ + r)
  refine ⟨(Z ^ (100 * (A.card + 2)) * 1 ^ 20 / (r/2)) ^ h, ?_⟩
  filter_upwards [ball_mem_nhds y (half_pos hr)] with w hw
  rw [mem_ball] at hw
  exact m.total_bound (half_pos hr) ((ball_subset_ball' (by linarith)).trans sub)
    (le_max_left ..)
    (le_trans (by rw [dist_eq_norm] at hw; linarith [norm_le_norm_sub_add w y]) (le_max_right ..))
    (.inl rfl)
lemma total_core {w : U A} (hw : InCore R w) :
    m.total w ≤ (R ^ (110 * (A.card + 2))) ^ h := by
  have R1 := m.region.geo.one_le
  have Rp := one_pos.trans_le R1
  refine (m.total_bound (by positivity) (m.region.margin hw) le_rfl hw.norm_le (.inl rfl)).trans ?_
  rw [one_pow, mul_one, one_div, div_inv_eq_mul, ← pow_add]
  gcongr; omega
lemma total_full (full : U (holes A R) ⊆ Ω)
    (hZ : R ≤ Z) (hy : ‖y‖ ≤ Z) (hd : Decay A R y δ) :
    m.total y ≤ Z ^ (100 * (A.card + 2) * h) * δ ^ 2 := by
  have Zp := m.region.geo.pos.trans_le hZ
  by_cases hy' : y ∈ Ω
  case neg => rw [m.total_out hy']; positivity
  obtain ⟨a, ha, hmin⟩ := (holes A R).exists_min_image (dist y) ⟨_, holes_left A R⟩
  let d := min 1 (dist y a)
  have dp : 0 < d := lt_min one_pos (dist_pos.mpr (fun he => m.region.sub hy' (he.symm ▸ ha)))
  have d1 : d ≤ 1 := min_le_left ..
  have sd (b) (hb : b ∈ holes A R) : d ≤ dist y b :=
    (min_le_right ..).trans (hmin b hb)
  have sub : ball y d ⊆ Ω := by
    intro z hz
    rw [mem_ball, dist_comm] at hz
    exact full (fun he => hz.not_ge (sd z he))
  have ddec : Decay A R y d := by
    rcases min_choice 1 (dist y a) with e | e
    · exact .inl e
    · exact .inr ⟨a, ha, e⟩
  have dd : d ≤ δ := by
    rcases hd with rfl | ⟨_, hb, rfl⟩
    · exact d1
    · exact sd _ hb
  refine (m.total_bound dp sub hZ hy ddec).trans ?_
  rw [mul_div_assoc, show d^20 / d = d^19 by field_simp, mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one dp.le d1 (show 2 ≤ 19 * h by have := m.four; omega)).trans
      (pow_le_pow_left₀ dp.le dd _)) (by positivity)
private lemma dist_dslope (z : ℂ) :
    dist (m.f z) x = ‖z‖ * ‖dslope m.f 0 z‖ := by
  rw [dist_eq_norm, ← m.cov.base, ← sub_smul_dslope, norm_smul, sub_zero]
private lemma small_two (g : Geometry A R) : 1 / R^2 < 1/2000 :=
  one_div_lt_one_div_of_lt (by norm_num)
    (lt_of_lt_of_le (show (2000:ℝ) < 100^2 by norm_num)
      (pow_le_pow_left₀ (by norm_num) g.large _))
variable {s : ℂ → ℂ}
private lemma small_branch (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hz : ‖z‖ < 1 / R^24) :
    s (m.f z) = z := by
  have g := m.region.geo
  have Rp := g.pos
  have lt : 1 / R^24 < 1/2000 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ g.one_le (by decide))) (small_two g)
  have sub : ball 0 (1 / R^24) ⊆ D := ball_subset_ball (by linarith)
  have map : MapsTo m.f (ball 0 (1 / R^24)) (ball (x : ℂ) (1 / R^2)) := by
    intro w hw
    rw [mem_ball, m.dist_dslope]
    have le := m.local_dslope (by norm_num : ‖(0 : ℂ)‖ ≤ _) (ball_subset_ball lt.le hw)
    calc
      _ ≤ ‖w‖ * R^22 := by gcongr
      _ < 1 / R^24 * R^22 := by gcongr; exact mem_ball_zero_iff.mp hw
      _ = _ := by field_simp
  exact (m.cov.lift_unique differentiableOn_id (hs.diff.comp (m.cov.diff.mono sub) map)
    (fun _ hw => (hs.rightInv (map hw)).symm) (mem_ball_self (by positivity)) zero_D
    (by rw [Function.comp_apply, m.cov.base, sx]; rfl) (mem_ball_zero_iff.mpr hz)).symm
private lemma off_dslope (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R)
    (i : Fiber m.f y) (hne : i.z ≠ s y) :
    ‖dslope m.f 0 i.z‖ ≤ 1 / R^176 := by
  have lo : 1 / R^24 ≤ ‖i.z‖ := by
    by_contra! bad
    exact hne ((m.small_branch hs sx bad).symm.trans (congrArg _ i.over))
  have Rp := m.region.geo.pos
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 1 / R^24)]
  calc
    _ ≤ ‖i.z‖ * ‖dslope m.f 0 i.z‖ := by gcongr
    _ ≤ 1 / overhead R := by rw [← m.dist_dslope, i.over]; exact hy
    _ = _ := by rw [one_div_mul_one_div, ← pow_add]; rfl
private lemma direct_lower (hs : Branch m.f D (ball (x : ℂ) (1 / R^2)) s)
    (sx : s x = 0) (hy : dist y x ≤ 1 / overhead R) (hy' : y ∈ ball (x : ℂ) (1 / R^2)) :
    depth (s y) ≤ 1 ∧
      (‖ratio A R x y‖ ^ 20 / R^24) ^ h ≤ ‖m.weight (s y)‖ := by
  have g := m.region.geo
  have Rp := g.pos
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball hs.diff
    (R₂ := 1) (by rw [sx]; exact hs.maps.mono_right ball_subset_closedBall) hy'
  rw [sx, dist_zero_right, one_div_one_div] at d
  have ly : ‖s y‖ ≤ 1/2000 := by
    refine d.trans (le_trans ?_ (small_two g).le)
    calc
      _ ≤ R^2 * (1 / overhead R) := by gcongr
      _ ≤ R^2 * (1 / R^4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ g.one_le (by decide))) (by positivity)
      _ = _ := by field_simp
  constructor
  · rw [← neg_le_neg_iff, ← Real.exp_le_exp, exp_depth (hs.maps hy'), Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr (Real.add_one_le_exp 1)).trans
      (by linarith)
  have hi : ‖deriv m.f (s y)‖ ≤ R^22 := by
    rw [← dslope_same]
    exact m.local_dslope ly (mem_ball_self (by norm_num))
  have lo : 1 / R^2 ≤ ‖dslope m.f 0 (s y)‖ := by
    by_cases e : s y = 0
    · rw [e, dslope_same]
      exact m.cov.lower_deriv zero_D (by positivity)
        (by rw [m.cov.base]; exact m.region.margin m.core_x)
    rw [div_le_iff₀' (by positivity)]
    have ds := m.dist_dslope (s y)
    rw [hs.rightInv hy'] at ds
    rw [ds] at d
    exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr e)
  rw [weight, norm_pow, norm_div, norm_mul, norm_pow, hs.rightInv hy']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have dp := norm_pos_iff.mpr (m.cov.deriv_ne_zero (hs.maps hy'))
  calc
    _ = ‖ratio A R x y‖ ^ 20 * (1 / R^2) / R^22 := by field_simp
    _ ≤ _ := by gcongr
theorem dominant {w : U A} (hw : InCore R w) (hy : dist x w ≤ 1 / overhead R) :
    (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) ∧
    ∃ (s : ℂ → ℂ) (i : Fiber m.f w),
      Branch m.f D (ball (x : ℂ) (1 / R^2)) s ∧ s x = 0 ∧ s w = i.z ∧ depth i.z ≤ 1 ∧
      1 ≤ ‖m.weight i.z‖ * (R ^ (110 * (A.card + 2))) ^ h ∧
      ∀ S : Finset (Fiber m.f w), i ∉ S →
        ∑ j ∈ S, ‖m.weight j.z‖ ≤ (1/10 : ℝ) ^ h * ‖m.weight i.z‖ := by
  have g := m.region.geo
  have Rp := g.pos
  rw [dist_comm] at hy
  have hy' : (w : ℂ) ∈ ball (x : ℂ) (1 / R^2) :=
    hy.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by linarith [g.large]) (by decide)))
  obtain ⟨s, hs, sx⟩ := m.cov.branch_at (m.region.margin m.core_x)
    (mem_ball_self (by positivity)) ⟨0, zero_D, m.cov.base⟩
  let i : Fiber m.f w := ⟨s w, hs.maps hy', hs.rightInv hy'⟩
  obtain ⟨l, lo⟩ := m.direct_lower hs sx hy hy'
  refine ⟨hy', s, i, hs, sx, rfl, l, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lo (by positivity))
    rw [← mul_pow]
    apply one_le_pow₀
    calc
      1 ≤ (‖ratio A R x w‖ * R ^ (3 * (A.card + 2))) ^ 20 :=
        one_le_pow₀ (ratio_lower g m.core_x hw)
      _ = ‖ratio A R x w‖ ^ 20 / R^24 * R ^ (24 + 3 * (A.card + 2) * 20) := by
        rw [mul_pow, pow_add, pow_mul R (3 * (A.card + 2)), ← mul_assoc,
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one_le (by omega)) (by positivity)
  · intro S hS
    have ds (j) (hj : j ∈ S) := m.off_dslope hs sx hy j
      (fun e => hS ((Fiber.ext e : j = i) ▸ hj))
    refine le_trans (Finset.sum_le_sum fun j _ => m.norm_weight_le j.mem) ?_
    refine (m.sum_mass_of_dslope (by positivity) (m.region.margin hw) (by positivity) ds).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← mul_pow, mul_comm (1 / 10 : ℝ), div_eq_mul_one_div (‖ratio A R x w‖ ^ 20),
      mul_assoc]
    refine pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    field_simp
    exact le_trans (by norm_num : (40:ℝ)*10 ≤ 100^2)
      ((pow_le_pow_left₀ (by norm_num) g.large _).trans (pow_le_pow_right₀ g.one_le (by decide)))
private lemma finite_cut (y : ℂ) (T : ℝ) :
    {i : Fiber m.f y | depth i.z ≤ T}.Finite := by
  by_cases hy : y ∈ Ω
  case neg =>
    have := m.fiber_empty hy
    exact toFinite _
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp m.region.open_target y hy
  have sub' : closedBall 0 (1 - Real.exp (-T)) ⊆ D :=
    closedBall_subset_ball (by linarith [Real.exp_pos (-T)])
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    ((m.cov.diff.deriv open_D).continuousOn.mono sub')
  have summ := summable_of_sum_le (fun i => by positivity) (m.cov.packing hr sub)
  have ev : ∀ᶠ i : Fiber m.f y in cofinite, ¬ depth i.z ≤ T := by
    filter_upwards [summ.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : 0 < (r / max 1 C / 40)^2))]
      with i hi he
    have b := hC i.z (mem_closedBall_zero_iff.mpr (by
      linarith [exp_depth i.mem, Real.exp_le_exp.mpr (neg_le_neg he)]))
    have := norm_pos_iff.mpr (m.cov.deriv_ne_zero i.mem)
    apply not_le_of_gt hi
    gcongr
    exact b.trans (le_max_right ..)
  exact (mem_cofinite.mp ev).subset fun _ he hn => hn he
public def cut (y : ℂ) (T : ℝ) : Finset (Fiber m.f y) :=
  (m.finite_cut y T).toFinset
lemma mem_cut {T : ℝ} {i : Fiber m.f y} :
    i ∈ m.cut y T ↔ depth i.z ≤ T := by simp [cut]
end Model
end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.ModerateSpec ===
section
noncomputable section
open Path.Homotopic.Quotient
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
public def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)
section
variable {A : Finset ℂ} {x : U A} {M : Type*}
public def Hol [NormedAddCommGroup M] [NormedSpace ℂ M] (q : ∀ y, πpath x y → M) : Prop :=
  ∀ {y} (p : πpath x y),
    AnalyticAt ℂ (fun z => q _ (p.trans (direct y (toU A z)))) (y : ℂ)
end
public class ModerateClaim : Prop where
  extend {A : Finset ℂ} {R : ℝ}
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    {x : U A} {q : ∀ y, πpath x y → M} {d : ℕ} :
    Geometry A R → InCore R x → Hol q →
    (∃ C : ℝ, ∀ y p, ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) →
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * B
variable {A : Finset ℂ} {x : U A}
lemma Hol.smul {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) :
    Hol (x := x) (fun y p => D y • q y p) := by
  intro y p
  refine AnalyticAt.smul ?_ (hq p)
  exact (hD y).congr ((eventually_coe_toU y).mono fun z hz => congrArg D hz.symm)
variable [ModerateClaim] {R : ℝ}
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
lemma ModerateClaim.with_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, AnalyticAt ℂ D (y : ℂ)) (hxD : D x ≠ 0)
    (hg : Geometry A R) (hx : InCore R x)
    {q : ∀ y, πpath x y → M} (hq : Hol q)
    {d : ℕ} (hgr : ∃ C : ℝ, ∀ (y : U A) p, ‖D y‖ * ‖q y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    ∃ P : ℂ → M, Poly (d + extra A) P ∧ P x = q x (.refl x) ∧
      ∀ y, InCore R y → ∀ (N : Seminorm ℂ M) (B : ℝ), (∀ p, N (q y p) ≤ B) →
        N (P y) ≤ R ^ extra A * (‖D y‖ / ‖D x‖) * B := by
  let f (y : U A) (p : πpath x y) := (D y / D x) • q y p
  have hf : Hol f := hq.smul (D := fun z => D z / D x) fun y =>
    (hD y).div analyticAt_const hxD
  have hfgr : ∃ C : ℝ, ∀ y p, ‖f y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d := by
    obtain ⟨C, hC⟩ := hgr
    refine ⟨C / ‖D x‖, fun y p => ?_⟩
    dsimp only [f]
    rw [norm_smul, norm_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC y p) (norm_nonneg _)
  obtain ⟨P, hpoly, hPx, hP⟩ := ModerateClaim.extend hg hx hf hfgr
  refine ⟨P, hpoly, ?_, ?_⟩
  · simpa [f, hxD] using hPx
  · intro y hy N B hB
    rw [mul_assoc]
    apply hP y hy N
    intro p
    dsimp only [f]
    rw [map_smul_eq_mul, norm_div]
    exact mul_le_mul_of_nonneg_left (hB p) (by positivity)
omit [ModerateClaim] in
lemma exists_bound_moderate_multiplier
    {D : ℂ → ℂ} (hD : ∀ y : U A, ContinuousAt D (y : ℂ))
    (hne : ∀ y : U A, D y ≠ 0)
    (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : U A, InCore R x → InCore R y →
      R ^ extra A * (‖D y‖ / ‖D x‖) ≤ L := by
  have hd : Continuous (fun y : U A => D y) := continuous_iff_continuousAt.mpr fun y =>
    (hD y).comp continuous_subtype_val.continuousAt
  have hc : Continuous (fun p : U A × U A => R ^ extra A * (‖D p.2‖ / ‖D p.1‖)) :=
    continuous_const.mul ((hd.comp continuous_snd).norm.div (hd.comp continuous_fst).norm
      (fun _ => norm_ne_zero_iff.mpr (hne _)))
  obtain ⟨L, hL⟩ := ((isCompact_core A hR).prod (isCompact_core A hR)).bddAbove_image hc.continuousOn
  exact ⟨max L 1, lt_max_of_lt_right one_pos, fun x y hx hy =>
    (hL ⟨(x,y), ⟨hx,hy⟩, rfl⟩).trans (le_max_left ..)⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Trace ===
section
noncomputable section
open Set Filter Metric Path.Homotopic.Quotient
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model
open Disc
variable {A : Finset ℂ} {R : ℝ} {Ω : Set ℂ} {x : U A} {h : ℕ}
  (m : Model Ω R h x)
private abbrev pt {y : U A} (i : Fiber m.f y) : D := ⟨i.z, i.mem⟩
private def discMap : C(D, U A) where
  toFun z := ⟨m.f z, m.region.subU (m.cov.maps z.prop)⟩
  continuous_toFun := m.cov.diff.continuousOn.domRestrict.subtype_mk _
variable {y w v : U A}
private lemma pt_eq (i : Fiber m.f y) : y = m.discMap (m.pt i) := Subtype.ext i.over.symm
private lemma convex_D : Convex ℝ D := convex_ball ..
private def link (i : Fiber m.f y) (j : Fiber m.f w) : πpath y w :=
  ((segPath (m.pt i) (m.pt j) (convex_D.segment_subset i.mem j.mem)).map
    m.discMap).cast (m.pt_eq i) (m.pt_eq j)
public def origin : Fiber m.f x :=
  ⟨0, zero_D, m.cov.base⟩
public def path (i : Fiber m.f y) : πpath x y :=
  m.link m.origin i
private lemma link_eq (i : Fiber m.f y) (j : Fiber m.f w) (p : Path (m.pt i) (m.pt j)) :
    m.link i j = .mk ((p.map m.discMap.continuous).cast (m.pt_eq i) (m.pt_eq j)) := by
  rw [link, mk_cast, mk_map]
  exact congrArg (fun q => (q.map m.discMap).cast (m.pt_eq i) (m.pt_eq j))
    (πpath.allEq_of_convex convex_D _ (.mk p))
private lemma link_trans (i : Fiber m.f y) (j : Fiber m.f w) (k : Fiber m.f v) :
    (m.link i j).trans (m.link j k) = m.link i k := by
  rw [link, link, link, ← πpath.cast_trans, ← πpath.map_trans]
  rw [segPath_trans convex_D subset_rfl (m.pt i).prop (m.pt j).prop (m.pt k).prop]
lemma path_origin : m.path m.origin = refl x := by
  have e := m.link_trans m.origin m.origin m.origin
  exact πpath.trans_left_cancel _ (e.trans (trans_refl _).symm)
lemma path_trans {B : Set ℂ} (hc : Convex ℝ B) (sub : B ⊆ Ω)
    (hy : (y : ℂ) ∈ B) (hw : (w : ℂ) ∈ B)
    {s : ℂ → ℂ} (hs : Branch m.f D B s)
    {i : Fiber m.f y} {j : Fiber m.f w} (hi : s y = i.z) (hj : s w = j.z) :
    (m.path i).trans (direct y w) = m.path j := by
  suffices e : m.link i j = direct y w by
    rw [← e]
    exact m.link_trans m.origin i j
  let S (z : B) : D := ⟨s z, hs.maps z.2⟩
  have cs : Continuous S := hs.diff.continuousOn.domRestrict.subtype_mk _
  let p := segPathRep (s := B) ⟨y, hy⟩ ⟨w, hw⟩ (hc.segment_subset hy hw)
  let q : Path (m.pt i) (m.pt j) :=
    (p.map cs).cast (Subtype.ext hi.symm) (Subtype.ext hj.symm)
  rw [m.link_eq i j q]
  refine eq_direct hc (sub.trans m.region.subU) fun b => ?_
  change m.f (s (p b)) ∈ B
  rw [hs.rightInv (p b).2]
  exact (p b).2
lemma short_of_lift (i : Fiber m.f y)
    {g : unitInterval → ℂ} (g0 : g 0 = 0) (g1 : g 1 = i.z)
    (cg : Continuous g) (hg : ∀ t, g t ∈ D)
    {n : ℕ} (hn : 0 < n) {S : ℝ}
    (h : ∀ s t : unitInterval, dist s t ≤ 1 / (n : ℝ) →
      ∀ a b : U A, m.f (g s) = a → m.f (g t) = b → Edge S a b) :
    Short S n (m.path i) := by
  let p : Path (m.pt m.origin) (m.pt i) :=
    { toFun := fun t => ⟨g t, hg t⟩
      continuous_toFun := cg.subtype_mk _
      source' := Subtype.ext g0
      target' := Subtype.ext g1 }
  rw [path, m.link_eq _ _ p]
  exact short_of_motion hn fun s t d => h s t d _ _ rfl rfl
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
public def term (q : πpath x y → M) (i : Fiber m.f y) : M :=
  m.weight i.z • q (m.path i)
public def fiberSum (q : πpath x y → M) : M :=
  ∑' i, m.term q i
lemma term_origin (q : πpath x x → M) :
    m.term q m.origin = q (refl x) := by
  rw [term, path_origin]
  simp [origin, m.weight_zero]
lemma term_off_origin (q : πpath x x → M) (i : Fiber m.f x) (hi : i ≠ m.origin) :
    m.term q i = 0 := by
  rw [term, m.weight_diag (fun e => hi (Fiber.ext e)) i.over, zero_smul]
lemma fiberSum_diag (q : πpath x x → M) :
    m.fiberSum q = q (refl x) := by
  rw [fiberSum, tsum_eq_single _ (m.term_off_origin q), m.term_origin]
variable {q : πpath x y → M} {C : ℝ}
private lemma seminorm_sum {N : Seminorm ℂ M} (hC : 0 ≤ C) (s : Finset (Fiber m.f y))
    (hq : ∀ i ∈ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  refine (seminorm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (m.sum_mass_le_total s) hC))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [term, map_smul_eq_mul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i hi) (norm_nonneg _)
lemma seminorm_fiberSum [FiniteDimensional ℂ M]
    (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (hq : ∀ i, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q) ≤ m.total y * C := by
  by_cases h : Summable (m.term q)
  · exact le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp h.hasSum)
      (.of_forall fun s => m.seminorm_sum hC s (fun i _ => hq i))
  rw [fiberSum, tsum_eq_zero_of_not_summable h, map_zero]
  exact mul_nonneg (m.total_nonneg y) hC
lemma tail [FiniteDimensional ℂ M]
    (hsum : Summable (m.term q)) (N : Seminorm ℂ M) (hC : 0 ≤ C)
    (s : Finset (Fiber m.f y))
    (hq : ∀ i ∉ s, N (q (m.path i)) ≤ Real.exp (depth i.z * h / 2) * C) :
    N (m.fiberSum q - ∑ i ∈ s, m.term q i) ≤ m.total y * C := by
  classical
  refine le_of_tendsto ((continuous_seminorm N).continuousAt.tendsto.comp
    (hsum.hasSum.sub_const _)) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [Function.comp_apply, ← Finset.sum_sdiff_eq_sub ht]
  exact m.seminorm_sum hC _ fun i hi => hq i (Finset.mem_sdiff.mp hi).2
public def Growth (q : πpath x y → M) (C : ℝ) : Prop :=
  ∀ i, ‖q (m.path i)‖ ≤ Real.exp (depth i.z * h / 2) * C
omit [NormedSpace ℂ M] in
lemma growth_of_bounded (hC : 0 ≤ C) (hq : ∀ p, ‖q p‖ ≤ C) :
    m.Growth q C :=
  fun i => (hq _).trans (le_mul_of_one_le_left hC
    (Real.one_le_exp (by have := depth_nonneg i.mem; positivity)))
lemma summable_term [CompleteSpace M] (hq : m.Growth q C) :
    Summable (m.term q) := by
  refine ((m.summable_mass y).mul_right C).of_norm_bounded fun i => ?_
  rw [term, norm_smul, mass, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq i) (norm_nonneg _)
lemma norm_fiberSum [FiniteDimensional ℂ M] (hC : 0 ≤ C) (hq : m.Growth q C) :
    ‖m.fiberSum q‖ ≤ m.total y * C :=
  m.seminorm_fiberSum (normSeminorm ℂ M) hC hq
open Classical in
public def push (q : ∀ y, πpath x y → M) (z : ℂ) : M :=
  if h : z ∈ U A then m.fiberSum (q ⟨z,h⟩) else 0
variable {u : ∀ y, πpath x y → M}
lemma push_at (u : ∀ y, πpath x y → M) (v : U A) :
    m.push u v = m.fiberSum (u v) :=
  dif_pos v.prop
lemma push_diag (u : ∀ y, πpath x y → M) :
    m.push u x = u x (refl x) := by
  rw [push_at, fiberSum_diag]
lemma norm_push [FiniteDimensional ℂ M] {z : ℂ}
    (hC : 0 ≤ C) (hq : ∀ hz : z ∈ U A, m.Growth (u ⟨z,hz⟩) C) :
    ‖m.push u z‖ ≤ m.total z * C := by
  unfold push
  split
  · exact m.norm_fiberSum hC (hq _)
  · rw [norm_zero]; exact mul_nonneg (m.total_nonneg _) hC
public def Continues (u : ∀ y, πpath x y → M) (V : Set ℂ) : Prop :=
  ∀ (y : U A), (y : ℂ) ∈ V → ∀ p : πpath x y,
    AnalyticAt ℂ (fun z => u _ (p.trans (direct y (toU A z)))) (y : ℂ)
variable {V : Set ℂ}
private lemma continuesOn {B : Set ℂ} (hu : Continues u V)
    (hc : Convex ℝ B) (sub : B ⊆ U A) (sub' : B ⊆ V)
    (hy : (y : ℂ) ∈ B) (p : πpath x y) :
    DifferentiableOn ℂ (fun z => u _ (p.trans (direct y (toU A z)))) B := by
  intro z hz
  let w : U A := ⟨z,sub hz⟩
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  refine (hu w (sub' hz) (p.trans (direct y w))).congr ?_
  have seg : segment ℝ (y : ℂ) w ⊆ U A := (hc.segment_subset hy hz).trans sub
  filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
  rw [trans_assoc, hb]
theorem push_diff [CompleteSpace M] {z : ℂ} (hz : z ∈ Ω)
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, m.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (m.push u) z := by
  obtain ⟨B, hB⟩ := m.locally_bounded_total hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (m.region.open_target.mem_nhds hz) hV) (hB.and hgr))
  have sub : ball z r ⊆ Ω := fun _ hb => (hball hb).1.1
  have subU := sub.trans m.region.subU
  let y : U A := ⟨z,m.region.subU hz⟩
  have hy : (y : ℂ) ∈ ball z r := mem_ball_self hr
  obtain ⟨s, hs, hsi, equiv⟩ := m.cov.branches hr sub
  let g (i : Fiber m.f y) (b : ℂ) :=
    m.weight (s i b) • u _ ((m.path i).trans (direct y (toU A b)))
  have gd (i) : DifferentiableOn ℂ (g i) (ball z r) :=
    (m.weight_diff.comp (hs i).diff (hs i).maps).smul
      (continuesOn hu (convex_ball ..) subU (fun _ hb => (hball hb).1.2) hy (m.path i))
  let F (S : Finset (Fiber m.f y)) (b : ℂ) := ∑ i ∈ S, g i b
  have pt (b : ℂ) (hb : b ∈ ball z r) :
      Tendsto (fun S => F S b) atTop (𝓝 (m.push u b)) ∧
      ∀ S, ‖F S b‖ ≤ B * C := by
    let w : U A := ⟨b,subU hb⟩
    have gr : m.Growth (u w) C := (hball hb).2.2 _
    obtain ⟨e, he⟩ : ∃ e : Fiber m.f y ≃ Fiber m.f w, ∀ i, (e i).z = s i w := equiv w hb
    have eq (i : Fiber m.f y) : g i b = m.term (u w) (e i) := by
      change g i w = _
      rw [term, he, ← m.path_trans (convex_ball ..) sub hy
        (show (w : ℂ) ∈ _ from hb) (hs i) (hsi i) (he i).symm]
      unfold g
      rw [toU_coe]
    constructor
    · change HasSum (fun i => g i b) (m.push u w)
      simp only [eq, push_at]
      exact e.hasSum_iff.mpr (m.summable_term gr).hasSum
    · intro S
      calc
        ‖F S b‖ = ‖∑ j ∈ S.map e.toEmbedding, m.term (u w) j‖ := by simp [F, eq]
        _ ≤ m.total w * C := m.seminorm_sum (N := normSeminorm ℂ M) hC _ (fun _ _ => gr _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hball hb).2.1 hC
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds z hr)
  refine holomorphic_of_bounded (C := B * C) isOpen_ball ?_ (fun b hb => (pt b hb).1)
  exact .of_forall fun S =>
    ⟨DifferentiableOn.fun_sum (fun i _ => gd i), fun b hb => (pt b hb).2 S⟩
variable (M₀ : Model (U (holes A R)) R 4 x)
private lemma moderate_mass {z : ℂ} {δ : ℝ} (hd : Decay A R z δ) :
    M₀.total z ≤ R ^ extra A * (1 + ‖z‖) ^ extra A * δ ^ 2 := by
  have g := M₀.region.geo
  rw [← mul_pow]
  have hz : 1 ≤ 1 + ‖z‖ := by simp
  have hZ : R ≤ R * (1 + ‖z‖) := le_mul_of_one_le_right g.pos.le hz
  have hZ' : ‖z‖ ≤ R * (1 + ‖z‖) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hz) g.one_le)
  refine (M₀.total_full subset_rfl hZ hZ' hd).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (g.one_le.trans hZ) (by unfold extra; omega)) (sq_nonneg _)
variable [FiniteDimensional ℂ M]
private lemma moderate_diff {z : ℂ}
    (hV : V ∈ 𝓝 z) (hu : Continues u V) (hC : 0 ≤ C)
    (hgr : ∀ᶠ b in 𝓝 z, ∀ hb : b ∈ U A, M₀.Growth (u ⟨b,hb⟩) C) :
    DifferentiableAt ℂ (M₀.push u) z := by
  by_cases hz : z ∈ holes A R
  case neg => exact M₀.push_diff hz hV hu hC hgr
  have vz : M₀.push u z = 0 := by
    have h := M₀.norm_push hC hgr.self_of_nhds
    rw [M₀.total_out (fun hn => hn hz), zero_mul, norm_le_zero_iff] at h
    exact h
  let g (b : ℂ) := R ^ extra A * (1 + ‖b‖) ^ extra A * dist b z * C
  have cg : Continuous g := by unfold g; fun_prop
  have gz : g z = 0 := by simp [g]
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (squeeze_zero_norm' ?_ (gz ▸ cg.continuousWithinAt.tendsto))).differentiableAt
  filter_upwards [hgr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne
  rw [slope_def_module, vz, sub_zero, norm_smul, norm_inv, ← dist_eq_norm,
    inv_mul_le_iff₀ (dist_pos.mpr hne)]
  refine (M₀.norm_push hC hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (M₀.moderate_mass (.inr ⟨z,hz,rfl⟩)) hC).trans ?_
  unfold g
  exact le_of_eq (by ring)
private lemma moderate_poly {d : ℕ} (hu : Hol u) (hC : 0 ≤ C)
    (hg : ∀ y p, ‖u y p‖ ≤ C * (1 + ‖(y : ℂ)‖) ^ d) :
    Poly (d + extra A) (M₀.push u) := by
  have diff : Differentiable ℂ (M₀.push u) := by
    intro z
    refine M₀.moderate_diff univ_mem (fun _ _ => hu)
      (by positivity : 0 ≤ C * (1 + (‖z‖ + 1)) ^ d) ?_
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z‖ < ‖z‖ + 1 by simp))] with b hb hb'
    exact M₀.growth_of_bounded (by positivity) fun p => (hg _ p).trans (by gcongr)
  refine Poly.of_growth diff (C := R ^ extra A * C) (fun z => ?_)
  have ub := M₀.moderate_mass (z := z) (.inl rfl)
  refine le_trans (M₀.norm_push (by positivity : 0 ≤ C * (1 + ‖z‖) ^ d)
    (fun _ => M₀.growth_of_bounded (by positivity) (hg _))) ?_
  refine (mul_le_mul_of_nonneg_right ub (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.Curves.Kernel.Poincare.Model
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
open Poincare
theorem ModerateClaim.assemblyStep : ModerateClaim := by
  constructor
  intro A R M _ _ _ x q d hg hx hq hgr
  obtain ⟨C, hC⟩ := hgr
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  refine ⟨m.push q, ?_, m.push_diag q, ?_⟩
  · exact m.moderate_poly hq (le_max_right C 0) (fun y p =>
      (hC y p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · intro y hy N B hB
    have hB0 : 0 ≤ B := (apply_nonneg N _).trans (hB (direct x y))
    rw [m.push_at]
    refine (m.seminorm_fiberSum N hB0 (fun i => (hB _).trans
      (le_mul_of_one_le_left hB0 (Real.one_le_exp (by have := depth_nonneg i.mem; positivity))))).trans ?_
    refine mul_le_mul_of_nonneg_right ((m.total_core hy).trans ?_) hB0
    rw [← pow_mul]
    exact pow_le_pow_right₀ hg.one_le (by unfold extra; omega)
theorem SeparatorClaim.assemblyStep.{u} : SeparatorClaim.{u} := by
  intro A S T hrefl htrans x s
  classical
  obtain ⟨R, hg, hx⟩ := ((eventually_geometry A).and (eventually_inCore x)).exists
  obtain ⟨m⟩ := exists_model (full_region hg) (h := 4) le_rfl hx
  let q (y) (i : S y) (p : πpath x y) : ℂ := if i = T p s then 1 else 0
  have growth (y i) : m.Growth (q y i) 1 :=
    m.growth_of_bounded zero_le_one fun p => by unfold q; split <;> simp
  refine ⟨fun y i => m.fiberSum (q y i), ?_, ?_, ?_, ?_⟩
  · simp [m.fiberSum_diag, q, hrefl]
  · intro i hi
    simp [m.fiberSum_diag, q, hrefl, hi]
  · intro y i
    let u (w) := q w (T (direct y w) i)
    have hu : Model.Continues u (bubble y) := by
      intro w hw p
      refine (analyticAt_const (v := u w p)).congr ?_
      have seg := ((convex_bubble y).segment_subset (self_mem_bubble y) hw).trans
        (bubble_subset y)
      filter_upwards [(tendsto_toU w).eventually (eventually_direct_trans seg)] with b hb
      unfold u q
      rw [← hb, htrans, htrans]
      simp
    have diff : DifferentiableOn ℂ (m.push u) (bubble y) := fun _ hz =>
      (m.moderate_diff ((isOpen_bubble y).mem_nhds hz) hu zero_le_one
        (.of_forall fun _ _ => growth _ _)).differentiableWithinAt
    refine (diff.analyticAt ((isOpen_bubble y).mem_nhds (self_mem_bubble y))).congr ?_
    filter_upwards [eventually_coe_toU y] with b hb
    exact (congrArg (m.push u) hb.symm).trans (m.push_at u _)
  · refine ⟨extra A, R ^ extra A, pow_pos hg.pos _, fun y i => ?_⟩
    refine (m.norm_fiberSum zero_le_one (growth y i)).trans ?_
    simpa using m.moderate_mass (z := y) (.inl rfl)
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Cauchy ===
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
variable {c : ℂ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
section
variable [NormedSpace ℝ E] [CompleteSpace E]
theorem average_closure {ι : Type*} {s : Set (ι → E)} (hs : Convex ℝ s)
    {f : ι → ℂ → E} (hr : 0 ≤ r)
    (hf : ∀ i, ContinuousOn (f i) (sphere c r))
    (hm : ∀ b ∈ sphere c r, (fun i => f i b) ∈ s) :
    (fun i => Real.circleAverage (f i) c r) ∈ closure s := by
  refine mem_closure_iff.mpr fun V ho hV => ?_
  obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp ho _ hV
  let R : (ι → E) →ₗ[ℝ] (I → E) :=
    { toFun := fun a i => a i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g (b : ℂ) := R (fun i => f i b)
  have cg : ContinuousOn g (sphere c r) := continuousOn_pi.mpr fun i => hf i
  have avg := circleAverage_mem_closure (hs.linear_image R) hr cg
    (fun b hb => ⟨_, hm b hb, rfl⟩)
  have op : IsOpen (univ.pi (fun i : I => u i)) :=
    isOpen_set_pi finite_univ (fun i _ => (hu i i.2).1)
  have mem : Real.circleAverage g c r ∈ univ.pi (fun i : I => u i) := by
    intro i _
    change ContinuousLinearMap.proj (R := ℝ) i (Real.circleAverage g c r) ∈ _
    rw [← ContinuousLinearMap.circleAverage_comp_comm _ (cg.circleIntegrable hr)]
    exact (hu i i.2).2
  obtain ⟨_, ha, a, ha', rfl⟩ := mem_closure_iff.mp avg _ op mem
  exact ⟨a, sub (fun i hi => ha ⟨i,hi⟩ trivial), ha'⟩
end
variable [NormedSpace ℂ E] {V : Set ℂ}
theorem average_diff [CompleteSpace E]
    (ho : IsOpen V) (hr : 0 ≤ r) {f : ℂ → ℂ → E}
    (hf : ∀ z ∈ V, ContinuousOn (f z) (sphere c r))
    (hd : ∀ b ∈ sphere c r, DifferentiableOn ℂ (fun z => f z b) V)
    {M : ℝ} (hM : ∀ z ∈ V, ∀ b ∈ sphere c r, ‖f z b‖ ≤ M) :
    DifferentiableOn ℂ (fun z => Real.circleAverage (f z) c r) V := by
  classical
  let g (z : ℂ) := if z ∈ V then f z else fun _ => 0
  have cg (z) : ContinuousOn (g z) (sphere c r) := by
    unfold g; split
    · exact hf z ‹_›
    · exact continuousOn_const
  let G (z : ℂ) := Real.circleAverage (g z) c r
  let s := {u : ℂ → E | DifferentiableOn ℂ u V ∧ ∀ z ∈ V, ‖u z‖ ≤ M}
  have hs : Convex ℝ s := by
    rintro u ⟨du,bu⟩ v ⟨dv,bv⟩ a b ha hb hab
    refine ⟨(du.const_smul a).add (dv.const_smul b), fun z hz => ?_⟩
    exact mem_closedBall_zero_iff.mp (convex_closedBall (0:E) M
      (mem_closedBall_zero_iff.mpr (bu z hz))
      (mem_closedBall_zero_iff.mpr (bv z hz)) ha hb hab)
  have : (𝓝[s] G).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (average_closure hs hr cg (fun b hb => ?_))
    exact ⟨(hd b hb).congr (fun z hz => by simp [g,hz]),
      fun z hz => by simpa [g,hz] using hM z hz b hb⟩
  have diff : DifferentiableOn ℂ G V :=
    Disc.holomorphic_of_bounded ho (L := 𝓝[s] G) (F := id) (C := M) self_mem_nhdsWithin
      (fun z _ => (continuous_apply z).continuousWithinAt)
  exact diff.congr fun z hz => by simp [G,g,hz]
public structure Loop where
  c : ℂ
  r : ℝ
  pos : 0 < r
namespace Loop
variable (L : Loop)
public def rim : Set ℂ := sphere L.c L.r
public def ind (z : ℂ) : ℂ := if dist z L.c < L.r then 1 else 0
public def cauchy (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => ((b - L.c) / (b - z)) • f b) L.c L.r
private def regular (f : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (fun b => (b - L.c) • dslope f z b) L.c L.r
variable {f : ℂ → E} {z : ℂ}
private lemma ne (hz : z ∉ L.rim) {b} (hb : b ∈ L.rim) : b ≠ z :=
  fun e => hz (e ▸ hb)
private lemma kernel_cont (hz : z ∉ L.rim) :
    ContinuousOn (fun b => (b - L.c) / (b - z)) L.rim :=
  (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const)
    (fun _ hb => sub_ne_zero.mpr (L.ne hz hb))
private lemma ind_local (hz : z ∉ L.rim) :
    ∀ᶠ w in 𝓝 z, w ∉ L.rim ∧ L.ind w = L.ind z := by
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · filter_upwards [isOpen_ball.eventually_mem (mem_ball.mpr h)] with w hw
    exact ⟨(mem_ball.mp hw).ne, by simp [ind, h, mem_ball.mp hw]⟩
  · filter_upwards [(isOpen_lt continuous_const (continuous_id.dist
      (continuous_const (y := L.c)))).eventually_mem h] with w hw
    change L.r < dist w L.c at hw
    exact ⟨hw.ne', by simp [ind, h.not_gt, hw.not_gt]⟩
variable [CompleteSpace E]
private lemma avg_kernel (hz : z ∉ L.rim) (a : E) :
    Real.circleAverage (fun b => ((b - L.c) / (b - z)) • a) L.c L.r =
      L.ind z • a := by
  unfold ind
  rcases lt_or_gt_of_ne (show dist z L.c ≠ L.r from hz) with h | h
  · rw [if_pos h, one_smul]
    exact DiffContOnCl.circleAverage_smul_div (f := fun _ => a)
      ⟨differentiableOn_const _, continuousOn_const⟩ (by rwa [abs_of_pos L.pos])
  · rw [if_neg h.not_gt, zero_smul]
    rw [DiffContOnCl.circleAverage]
    · simp
    rw [abs_of_pos L.pos]
    apply DifferentiableOn.diffContOnCl
    refine ((differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
      (fun b hb => sub_ne_zero.mpr (fun e => ?_))).smul (differentiableOn_const _)
    subst b
    exact h.not_ge (closure_ball_subset_closedBall hb)
private lemma regular_eq (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    L.regular f z = L.cauchy f z - L.ind z • f z := by
  have kc := L.kernel_cont hz
  rw [regular, cauchy, ← L.avg_kernel hz,
    ← Real.circleAverage_fun_sub]
  swap
  · exact (kc.smul hf).circleIntegrable L.pos.le
  swap
  · exact (kc.smul continuousOn_const).circleIntegrable L.pos.le
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos L.pos]
  intro b hb
  dsimp only
  rw [dslope_of_ne _ (L.ne hz hb), slope_def_module, smul_smul, ← smul_sub, div_eq_mul_inv]
private lemma cauchy_diff (hf : ContinuousOn f L.rim) (hz : z ∉ L.rim) :
    DifferentiableAt ℂ (L.cauchy f) z := by
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (isClosed_sphere.isOpen_compl.mem_nhds hz)
  have cont : ContinuousOn (fun p : ℂ × ℂ => ((p.2 - L.c) / (p.2 - p.1)) • f p.2)
      (closedBall z r ×ˢ L.rim) := by
    exact ((continuousOn_snd.sub continuousOn_const).div
      (continuousOn_snd.sub continuousOn_fst)
      (fun _ hp => sub_ne_zero.mpr (L.ne (sub hp.1) hp.2))).smul
      (hf.comp continuousOn_snd fun _ hp => hp.2)
  obtain ⟨M,hM⟩ := ((isCompact_closedBall ..).prod
    (isCompact_sphere ..)).exists_bound_of_continuousOn cont
  unfold cauchy
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le
    (fun w hw => (L.kernel_cont (sub (ball_subset_closedBall hw))).smul hf) ?_
    (fun _ hw _ hb => hM (_,_) ⟨ball_subset_closedBall hw, hb⟩)
  intro b hb
  exact ((differentiableOn_const _).div (differentiableOn_id.const_sub _)
    (fun _ hw => sub_ne_zero.mpr (L.ne (sub (ball_subset_closedBall hw)) hb))).smul
    (differentiableOn_const _)
private lemma regular_diff (ho : IsOpen V) (hf : DifferentiableOn ℂ f V)
    (sub : L.rim ⊆ V) (hz : z ∈ V) :
    DifferentiableAt ℂ (L.regular f) z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let K := closedBall z r ∪ L.rim
  have hc : IsCompact K := (isCompact_closedBall ..).union (isCompact_sphere ..)
  have hK : K ⊆ V := union_subset hball sub
  have inc : ball z r ⊆ K := subset_union_of_subset_left ball_subset_closedBall _
  have ll : LocallyLipschitzOn K f := by
    intro w hw
    obtain ⟨C,s,hs,h⟩ :=
      (hf.analyticAt (ho.mem_nhds (hK hw))).contDiffAt.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨C,hC⟩ := ll.exists_lipschitzOnWith_of_compact hc
  have d (w) (hw : w ∈ V) : DifferentiableOn ℂ (dslope f w) V :=
    (Complex.differentiableOn_dslope (ho.mem_nhds hw)).mpr hf
  unfold regular
  refine DifferentiableOn.differentiableAt ?_ (ball_mem_nhds _ hr)
  refine average_diff isOpen_ball L.pos.le (fun w hw =>
    (continuousOn_id.sub continuousOn_const).smul
      ((d w (hK (inc hw))).continuousOn.mono sub)) ?_ (M := L.r * C) ?_
  · intro b hb
    apply DifferentiableOn.const_smul
    refine ((d b (sub hb)).mono (inc.trans hK)).congr ?_
    intro w _
    rcases eq_or_ne b w with rfl | hne
    · rfl
    · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_comm]
  · intro w hw b hb
    rw [norm_smul, ← dist_eq_norm, mem_sphere.mp hb]
    apply mul_le_mul_of_nonneg_left _ L.pos.le
    rcases eq_or_ne b w with rfl | hne
    · rw [dslope_same]
      exact norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_ball.mem_nhds hw) inc) hC
    · rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv,
        ← dist_eq_norm, inv_mul_le_iff₀ (dist_pos.mpr hne), ← dist_eq_norm, mul_comm]
      exact hC.dist_le_mul b (.inr hb) w (inc hw)
private lemma tendsto_regular (hf : ContinuousOn f L.rim) :
    Tendsto (L.regular f) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere ..).exists_bound_of_continuousOn hf
  have lim := tendsto_dist_right_cocompact_atTop L.c
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds.div_atTop (a := L.r * M)
      (tendsto_atTop_add_const_right _ (-L.r) lim))
  filter_upwards [lim.eventually (eventually_gt_atTop L.r)] with z hz
  have hn : z ∉ L.rim := hz.ne'
  rw [L.regular_eq hf hn, ind, if_neg hz.not_gt, zero_smul, sub_zero, cauchy,
    ← mem_closedBall_zero_iff, ← isClosed_closedBall.closure_eq]
  refine circleAverage_mem_closure (convex_closedBall ..) L.pos.le
    ((L.kernel_cont hn).smul hf) ?_
  intro b hb
  rw [mem_closedBall_zero_iff, norm_smul, norm_div, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere.mp hb, div_mul_eq_mul_div]
  have den : dist z L.c + -L.r ≤ dist b z := by
    rw [dist_comm b]
    linarith [dist_triangle z b L.c, mem_sphere.mp hb]
  exact div_le_div₀ (mul_nonneg L.pos.le ((norm_nonneg _).trans (hM _ hb)))
    (mul_le_mul_of_nonneg_left (hM _ hb) L.pos.le) (sub_pos.mpr hz) den
end Loop
variable {ι : Type*} [Fintype ι]
theorem formula [CompleteSpace E] {f : ℂ → E} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V)
    (L : ι → Loop) (a : ι → ℂ) (sub : ∀ i, (L i).rim ⊆ V)
    (cycle : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0)
    {w : ℂ} (hw : ∀ i, w ∉ (L i).rim) :
    (∑ i, a i • (L i).cauchy f w) = (∑ i, a i * (L i).ind w) • f w := by
  have cont (i) := hf.continuousOn.mono (sub i)
  let G (z) := ∑ i, a i • (L i).regular f z
  have eq (z) (hz : ∀ i, z ∉ (L i).rim) :
      G z = (∑ i, a i • (L i).cauchy f z) - (∑ i, a i * (L i).ind z) • f z := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(L i).regular_eq (cont i) (hz i), smul_sub, smul_smul]
  have lim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ => ((L i).tendsto_regular (cont i)).const_smul (a i))
  have diff : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ V
    · exact DifferentiableAt.fun_sum fun i _ =>
        ((L i).regular_diff ho hf (sub i) hz).const_smul _
    · have hn (i) : z ∉ (L i).rim := fun hb => hz (sub i hb)
      have d : DifferentiableAt ℂ (fun b => ∑ i, a i • (L i).cauchy f b) z :=
        DifferentiableAt.fun_sum fun i _ => ((L i).cauchy_diff (cont i) (hn i)).const_smul _
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [eventually_all.mpr (fun i => (L i).ind_local (hn i))] with b hb
      rw [eq b (fun i => (hb i).1)]
      simp only [fun i => (hb i).2, cycle z hz, zero_smul, sub_zero]
  exact sub_eq_zero.mp ((eq w hw).symm.trans (diff.apply_eq_of_tendsto_cocompact w lim))
variable {κ : Type*} {g : κ → ℂ} {p : κ → Seminorm ℂ E} {d : κ → ℝ} {n : ℕ}
public def TestContour (n : ℕ) (g : κ → ℂ) (p : κ → Seminorm ℂ E)
    (d : κ → ℝ) (f : ℂ → E) (L : Loop) : Prop :=
  ∀ b ∈ L.rim, ∃ Q, Poly n Q ∧ Q b = f b ∧
    ∀ y, L.r / dist b (g y) * p y (Q (g y)) ≤ d y
variable [FiniteDimensional ℂ E] {f : ℂ → E}
private lemma loop_approx (L : Loop) (hf : ContinuousOn f L.rim)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, g y ∉ L.rim)
    (extn : TestContour n g p d f L) :
    PolyApprox (n-1) g p d (fun y => L.cauchy f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  change _ ∈ {q | PolyApprox (n-1) g p d q}
  rw [← (PolyApprox.isClosed _ g hp d).closure_eq]
  unfold Loop.cauchy
  refine average_closure (PolyApprox.convex ..) L.pos.le
    (fun y => (L.kernel_cont (hg y)).smul hf) ?_
  intro b hb
  obtain ⟨Q, hQ, hQb, hcost⟩ := extn b hb
  obtain ⟨P, hP, hdiv⟩ := hQ.divide b
  refine ⟨_, hP.const_smul (b - L.c), fun y => ?_⟩
  have ne : b - g y ≠ 0 := sub_ne_zero.mpr (L.ne (hg y) hb)
  have eq :
      ((b - L.c) / (b - g y)) • f b - (b - L.c) • P (g y) =
        ((b - L.c) / (b - g y)) • Q (g y) := by
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← smul_sub, ← hQb,
      ← neg_sub (Q (g y)) (Q b), ← hdiv, ← neg_smul, neg_sub, smul_smul, div_mul_cancel₀ _ ne]
  rw [eq, map_smul_eq_mul, norm_div, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hb]
  exact hcost y
public structure Cycle (V : Set ℂ) (L : ι → Loop) (a : ι → ℂ) : Prop where
  op : IsOpen V
  sub : ∀ i, (L i).rim ⊆ V
  norm : ∀ i, ‖a i‖ = 1
  vanishing : ∀ z ∉ V, ∑ i, a i * (L i).ind z = 0
public structure Inside (L : ι → Loop) (a : ι → ℂ) (z : ℂ) : Prop where
  off : ∀ i, z ∉ (L i).rim
  ind : ∑ i, a i * (L i).ind z = 1
variable {L : ι → Loop} {a : ι → ℂ}
theorem Cycle.approx (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    (hp : ∀ y v, p y v = 0 → v = 0) (hg : ∀ y, Inside L a (g y))
    (extn : ∀ i, TestContour n g p d f (L i)) :
    PolyApprox (n-1) g p (fun y => Fintype.card ι * d y) (fun y => f (g y)) := by
  have := FiniteDimensional.complete ℂ E
  have eq (y) : ∑ i, a i • (L i).cauchy f (g y) = f (g y) := by
    rw [formula hc.op hf L a hc.sub hc.vanishing (hg y).off, (hg y).ind, one_smul]
  have approx (i) := (loop_approx (L i) (hf.continuousOn.mono (hc.sub i)) hp
    (fun y => (hg y).off i) (extn i)).smul (a i)
  simpa [eq, hc.norm] using PolyApprox.sum Finset.univ (fun i _ => approx i)
variable {A : Finset ℂ} {J K : Set (U A)} {N : U A → Seminorm ℂ E} {x : U A}
theorem Cycle.interpolate (hc : Cycle V L a) (hf : DifferentiableOn ℂ f V)
    {m : ℕ} (hm : 0 < m) {B e : ℝ} (he : 0 ≤ e)
    (extn : Extends J N n B)
    (sub : K ⊆ J) (hx : x ∈ K)
    (subJ : V ⊆ (fun z : U A => (z : ℂ)) '' J)
    (enclosed : ∀ y ∈ K, Inside L a y)
    (cost : ∀ i (b : U A), (b : ℂ) ∈ (L i).rim → ∀ y ∈ K,
      (L i).r / dist b y * ((dist y x / dist b x) ^ m * (B * N b (f b))) ≤ e) :
    ∃ P, Poly (m + n - 1) P ∧ P x = f x ∧
      ∀ y ∈ K, N y (f y - P y) ≤ Fintype.card ι * e := by
  classical
  let d (y : K) := if y.val = x then 0 else e
  let g (y : K) := (y.val : ℂ)
  have test (i) : TestContour (m + n) g (fun y => N y) d f (L i) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := subJ (hc.sub i hz)
    obtain ⟨Q,hQ,hQb,hQcost⟩ := extn.poly hb (f b)
    have pow : Poly m (fun z : ℂ => ((z - x) / ((b : ℂ) - x)) ^ m) :=
      (Poly.pow_id m).comp_linear
        ((Poly.id.sub (Poly.const _)).mul_const _)
    refine ⟨_, pow.smul hQ, ?_, ?_⟩
    · have ne := (L i).ne ((enclosed x hx).off i) hz
      rw [hQb, div_self (sub_ne_zero.mpr ne), one_pow, one_smul]
    · rintro ⟨y,hy⟩
      rw [map_smul_eq_mul, norm_pow, norm_div, ← dist_eq_norm, ← dist_eq_norm]
      dsimp only [d,g]
      split
      · subst y; simp [hm.ne']
      refine le_trans ?_ (cost i b hz y hy)
      simp only [Subtype.dist_eq]
      gcongr
      · exact div_nonneg (L i).pos.le dist_nonneg
      · exact hQcost y (sub hy)
  obtain ⟨P, hP, hcost⟩ := hc.approx (g := g) (p := fun y => N y) hf (fun y => extn.sep (sub y.prop))
    (fun y => enclosed y y.prop) test
  refine ⟨P,hP,?_,?_⟩
  · refine (sub_eq_zero.mp (extn.sep (sub hx) _ (le_antisymm ?_ (apply_nonneg ..)))).symm
    simpa [d,g] using hcost ⟨x,hx⟩
  · intro y hy
    exact (hcost ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_left (by unfold d; split <;> simp [he]) (by positivity))
end OAI.NumberTheory.Transcendence.Curves.Kernel.CircleCycle
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Trim ===
section
noncomputable section
open Set Metric
open Real (exp)
namespace OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
open CircleCycle Poincare
public structure Plan (A : Finset ℂ) (R X : ℝ) (h : ℕ) (B T : ℝ) : Prop where
  geo : Geometry A R
  X1 : 1 ≤ X
  four : 4 ≤ h
  Bdef : B = R ^ 6
  Tdef : T = B ^ 3 * X
variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}
namespace Plan
variable (P : Plan A R X h B T)
include P
lemma Xp : 0 < X := one_pos.trans_le P.X1
lemma h1 : (1:ℝ) ≤ h := by exact_mod_cast show 1 ≤ h from (by have := P.four; omega)
lemma hp : (0:ℝ) < h := one_pos.trans_le P.h1
lemma B_big : 100000 * R ^ 2 ≤ B := by
  rw [P.Bdef, show R ^ 6 = R ^ 4 * R ^ 2 by ring]
  gcongr
  exact le_trans (by norm_num : (100000:ℝ) ≤ 100 ^ 4)
    (pow_le_pow_left₀ (by norm_num) P.geo.large 4)
lemma B_lin : 100000 * R ≤ B :=
  le_trans (by gcongr; exact le_self_pow₀ P.geo.one_le (by decide)) P.B_big
lemma B_large : 100000 ≤ B := by linarith [P.B_lin, P.geo.one_le]
lemma B1 : 1 ≤ B := by linarith [P.B_large]
lemma Bp : 0 < B := one_pos.trans_le P.B1
lemma T_sq : 100 * B ^ 2 ≤ T := calc
  _ ≤ B * B ^ 2 := by gcongr; linarith [P.B_large]
  _ ≤ T := by
    rw [P.Tdef, ← pow_succ']
    exact le_mul_of_one_le_right (by have := P.Bp; positivity) P.X1
lemma T_lin : 100 * B ≤ T :=
  le_trans (by gcongr; exact le_self_pow₀ P.B1 (by decide)) P.T_sq
lemma T_X : 100 * X ≤ T := by
  rw [P.Tdef]
  have := P.Xp
  gcongr
  exact le_trans (by linarith [P.B_large]) (le_self_pow₀ P.B1 (by decide))
lemma T1 : 1 ≤ T := by linarith [P.T_X, P.X1]
lemma Tp : 0 < T := one_pos.trans_le P.T1
lemma budget (k : ℕ) (hk : k ≤ 30) : B ^ k ≤ overhead R := by
  rw [P.Bdef, ← pow_mul]
  exact pow_le_pow_right₀ P.geo.one_le (by omega)
lemma budget_lin : 2 * B ≤ overhead R :=
  le_trans (by
    rw [sq]
    have := P.Bp
    gcongr; linarith [P.B_large]) (P.budget 2 (by decide))
lemma budget_T : 2 * T ≤ overhead R * X := by
  rw [P.Tdef, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (P.budget 4 (by decide))) P.Xp.le
  rw [pow_succ' B 3]
  have := P.Bp
  gcongr; linarith [P.B_large]
private lemma outer_large : 100 * R ≤ exp T := by
  linarith [Real.add_one_le_exp T, P.T_lin, P.B_lin, P.geo.one_le]
private lemma inner_small : exp (-T) ≤ (1 / R) / 100 := by
  rw [Real.exp_neg, div_div, mul_comm, ← one_div]
  have := P.geo.pos
  exact one_div_le_one_div_of_le (by positivity) P.outer_large
private lemma inner_one : exp (-T) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.Tp.le)
end Plan
public def domain (A : Finset ℂ) (R T : ℝ) : Set ℂ :=
  {z | ‖z‖ < 2 * exp T ∧ ∀ a ∈ holes A R, exp (-T) / 2 < dist z a}
namespace Plan
variable (P : Plan A R X h B T) {z : ℂ}
include P
lemma region : Region A R (domain A R T) where
  geo := P.geo
  open_target := by
    unfold domain
    rw [ofPred_and, ofPred_forall]
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  sub z hz ha := (hz.2 z ha).not_ge (by rw [dist_self]; positivity)
  margin := by
    intro y hy z hz
    have hz' : dist (y : ℂ) z < (1/R)/2 := by
      rw [dist_comm]
      refine (mem_ball.mp hz).trans_le ?_
      rw [div_div, sq]
      have := P.geo.pos
      gcongr; linarith [P.geo.large]
    constructor
    · have h := (div_le_one P.geo.pos).mpr P.geo.one_le
      rw [dist_comm, dist_eq_norm] at hz'
      linarith [norm_le_norm_sub_add z (y : ℂ), hy.norm_le, P.outer_large, P.geo.one_le]
    · intro a ha
      linarith [P.inner_small, Real.exp_pos (-T), dist_triangle (y : ℂ) z a, core_sep P.geo hy ha]
private lemma margin (hn : ‖z‖ ≤ exp T)
    (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  intro w hw
  rw [mem_ball] at hw
  constructor
  · rw [dist_eq_norm] at hw
    linarith [norm_le_norm_sub_add w z, P.inner_one, Real.add_one_le_exp T, P.Tp]
  · intro a ha
    rw [dist_comm] at hw
    linarith [dist_triangle z w a, hd a ha]
private lemma exp_two : 4 * exp T ≤ exp (2 * T) := by
  rw [two_mul, Real.exp_add]
  gcongr
  linarith [P.outer_large, P.geo.one_le]
lemma domain_dist (hz : z ∈ domain A R T) {a : ℂ} (ha : a ∈ A) :
    exp (-(2*T)) ≤ dist z a ∧ dist z a ≤ exp (2*T) := by
  constructor
  · refine le_trans ?_ (hz.2 a (holes_sub _ _ ha)).le
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr
    linarith [P.exp_two, Real.exp_pos T]
  · exact (dist_le_norm_add_norm ..).trans (by
      linarith [hz.1, P.outer_large, P.exp_two, P.geo.norm_le ha, P.geo.one_le])
lemma test_in {y : U A} (hy : (y : ℂ) ∈ domain A R T) :
    InCore (testRadius R X) y where
  norm_le := le_trans (by linarith [P.exp_two, hy.1, Real.exp_pos T])
    (Real.exp_le_exp.mpr P.budget_T)
  le_dist ha := by
    rw [testRadius, one_div, ← Real.exp_neg]
    exact (Real.exp_le_exp.mpr (neg_le_neg P.budget_T)).trans (P.domain_dist hy ha).1
lemma core_sub :
    core A R ⊆ core A (testRadius R X) :=
  core_mono P.geo.pos (testRadius_ge P.geo.one_le P.X1)
end Plan
private abbrev Circles (A : Finset ℂ) (R : ℝ) := Option (holes A R)
private def curve (T : ℝ) : Circles A R → Loop
  | none => ⟨0, exp T, Real.exp_pos _⟩
  | some a => ⟨a, exp (-T), Real.exp_pos _⟩
private def sign : Circles A R → ℂ
  | none => 1
  | some _ => -1
namespace Plan
variable (P : Plan A R X h B T) {z : ℂ} {a : ℂ}
include P
private lemma near_hole_norm (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ ≤ 3 * R := by
  rw [dist_eq_norm] at hz
  linarith [norm_le_norm_sub_add z a, P.inner_one, holes_norm P.geo ha, P.geo.one_le]
private lemma near_hole_inside (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T)) :
    ‖z‖ < exp T := by
  linarith [P.near_hole_norm ha hz, P.outer_large, P.geo.one_le]
private lemma near_hole_unique (ha : a ∈ holes A R) (hz : dist z a ≤ exp (-T))
    {b : ℂ} (hb : b ∈ holes A R) (hne : b ≠ a) : exp (-T) < dist z b := by
  have sep := holes_sep P.geo hb ha hne
  rw [show (4:ℝ)/R = 4 * (1/R) by ring] at sep
  linarith [P.inner_small, dist_triangle b z a, dist_comm b z, Real.exp_pos (-T)]
private lemma curve_margin (i : Circles A R) (hz : z ∈ (curve T i).rim) :
    ball z (exp (-T) / 2) ⊆ domain A R T := by
  cases i with
  | none =>
    have eq : ‖z‖ = exp T := mem_sphere_zero_iff_norm.mp hz
    exact P.margin eq.le (fun a ha => le_of_not_gt
      (fun bad => (P.near_hole_inside ha bad.le).ne eq))
  | some a =>
    have eq : dist z a = exp (-T) := hz
    refine P.margin (P.near_hole_inside a.prop eq.le).le (fun b hb => ?_)
    rcases eq_or_ne b a.val with rfl | hne
    · exact eq.ge
    exact (P.near_hole_unique a.prop eq.le hb hne).le
omit P in
private lemma index_far (hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a) :
    ∑ i : Circles A R, sign i * (curve T i).ind z = if ‖z‖ < exp T then 1 else 0 := by
  rw [Fintype.sum_option, Finset.sum_eq_zero]
  · simp [curve, sign, Loop.ind]
  · intro a _
    simp [curve, Loop.ind, (hd a a.prop).not_gt]
private lemma cycle : Cycle (domain A R T) (curve T : Circles A R → _) sign where
  op := P.region.open_target
  sub i _ hz := P.curve_margin i hz (mem_ball_self (by positivity))
  norm i := by cases i <;> simp [sign]
  vanishing z hz := by
    by_cases hd : ∀ a ∈ holes A R, exp (-T) ≤ dist z a
    · rw [index_far hd, if_neg]
      intro bad
      exact hz (P.margin bad.le hd (mem_ball_self (by positivity)))
    push Not at hd
    obtain ⟨a, ha, bad⟩ := hd
    rw [Fintype.sum_option, Finset.sum_eq_single_of_mem (⟨a,ha⟩ : holes A R) (Finset.mem_univ _)]
    · simp [curve, sign, Loop.ind, bad, P.near_hole_inside ha bad.le]
    · intro b _ hne
      have hb := P.near_hole_unique ha bad.le b.prop (fun e => hne (Subtype.ext e))
      simp [curve, Loop.ind, hb.not_gt]
private lemma inside (y : U A) (hy : InCore R y) :
    Inside (curve T : Circles A R → _) sign y := by
  have lt : ‖(y : ℂ)‖ < exp T := by linarith [hy.norm_le, P.outer_large, P.geo.one_le]
  have hd (a) (ha : a ∈ holes A R) : exp (-T) < dist (y : ℂ) a := by
    linarith [P.inner_small, core_sep P.geo hy ha, Real.exp_pos (-T)]
  constructor
  · rintro (_|a) hbad
    · exact lt.ne (mem_sphere_zero_iff_norm.mp hbad)
    · exact (hd a a.prop).ne' hbad
  · rw [index_far (fun a ha => (hd a ha).le), if_pos lt]
private lemma circles_card : (Fintype.card (Circles A R) : ℝ) ≤ exp (T * h) := by
  rw [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_mul_of_one_le_right P.Tp.le P.h1))
  have : ((holes A R).card : ℝ) ≤ A.card + 2 := by exact_mod_cast holes_card A R
  linarith [P.outer_large, P.geo.card_le, P.geo.one_le]
lemma core_cost :
    (R ^ (110 * (A.card + 2))) ^ h ≤ exp (B * h) := by
  have Rp := P.geo.pos
  rw [mul_comm B, Real.exp_nat_mul]
  gcongr
  calc
    _ ≤ exp R ^ (110 * (A.card + 2)) := by gcongr; linarith [Real.add_one_le_exp R]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have : (A.card : ℝ) + 2 ≤ 2 * R := by linarith [P.geo.card_le, P.geo.large]
      linarith [mul_le_mul_of_nonneg_right this Rp.le, P.B_big, sq_nonneg R]
variable {x : U A} (D : Model (domain A R T) R h x)
lemma core_total {y : U A} (hy : InCore R y) : D.total y ≤ exp (B * h) :=
  (D.total_core hy).trans P.core_cost
private lemma curve_total (i : Circles A R) (hz : z ∈ (curve T i).rim)
    {u d C : ℝ} (hu : 0 ≤ u) (hR : R ≤ exp u) (hzu : ‖z‖ ≤ exp u)
    (hd : Decay A R z (exp d))
    (hc : 200 * R * u + 20 * d + 2 * T ≤ C) :
    D.total z ≤ exp (C * h) := by
  have r : exp (-(2*T)) ≤ exp (-T) / 2 := by
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div, div_div]
    gcongr; linarith [P.exp_two, Real.exp_pos T]
  refine (D.total_bound (Real.exp_pos _)
    ((ball_subset_ball r).trans (P.curve_margin i hz)) hR hzu hd).trans ?_
  rw [mul_comm C, Real.exp_nat_mul, ← Real.exp_nat_mul u, ← Real.exp_nat_mul d,
    ← Real.exp_add, ← Real.exp_sub, sub_neg_eq_add]
  push_cast
  gcongr
  refine le_trans ?_ hc
  gcongr ?_ * _ + _ + _
  linarith [P.geo.card_le, P.geo.large]
private lemma outer_total
    (hz : z ∈ (curve T (none : Circles A R)).rim) :
    D.total z ≤ exp (B / 10 * T * h) := by
  refine P.curve_total D _ hz P.Tp.le (by linarith [P.outer_large, P.geo.pos])
    (mem_sphere_zero_iff_norm.mp hz).le (.inl Real.exp_zero) ?_
  have : 200 * R + 2 ≤ B / 10 := by linarith [P.B_lin, P.geo.one_le]
  linarith [mul_le_mul_of_nonneg_right this P.Tp.le]
private lemma inner_total (a : holes A R) (hz : z ∈ (curve T (some a)).rim) :
    D.total z ≤ exp (-16 * T * h) := by
  have dz : dist z a = exp (-T) := hz
  have hR : 3 * R ≤ exp (3 * R) := by linarith [Real.add_one_le_exp (3*R)]
  refine P.curve_total D _ hz (by linarith [P.geo.pos]) (by linarith [P.geo.pos])
    ((P.near_hole_norm a.prop dz.le).trans hR) (.inr ⟨a,a.prop,dz.symm⟩) ?_
  linarith [P.T_lin, P.B_big, sq_nonneg R]
variable {b y : U A}
private lemma outer_sep (hb : (b : ℂ) ∈ (curve T (none : Circles A R)).rim)
    (hy : InCore R y) :
    exp T / 2 ≤ dist b y := by
  have hn : ‖(b : ℂ)‖ = exp T := mem_sphere_zero_iff_norm.mp hb
  rw [Subtype.dist_eq, dist_eq_norm]
  linarith [norm_le_norm_sub_add (b : ℂ) y, hy.norm_le, P.outer_large, P.geo.pos]
private lemma inner_sep (a : holes A R) (hb : (b : ℂ) ∈ (curve T (some a)).rim)
    (hy : InCore R y) :
    (1 / R) / 2 ≤ dist b y := by
  have hd : dist (b : ℂ) a = exp (-T) := hb
  rw [dist_comm, Subtype.dist_eq]
  linarith [dist_triangle (y : ℂ) b a, core_sep P.geo hy a.prop,
    P.inner_small, Real.exp_pos (-T)]
private lemma radius_cost (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (curve T i).r / dist b y ≤ exp (T * h) := by
  have lo : (curve T i).r / 2 ≤ dist b y := by
    cases i with
    | none => exact P.outer_sep hb hy
    | some a =>
      change exp (-T)/2 ≤ _
      linarith [P.inner_sep a hb hy, P.inner_small, Real.exp_pos (-T)]
  refine le_trans (b := 2) ?_ ?_
  · rw [div_le_iff₀ (lt_of_lt_of_le (half_pos (curve T i).pos) lo)]; linarith
  · linarith [one_le_mul_of_one_le_of_one_le P.T1 P.h1, Real.add_one_le_exp (T * h)]
private lemma ratio_cost {m : ℕ}
    (ml : B * h ≤ m) (mu : (m:ℝ) ≤ 2 * B * h)
    (i : Circles A R) (hb : (b : ℂ) ∈ (curve T i).rim)
    (hy : InCore R y) :
    (dist y x / dist b x) ^ m * D.total b ≤ exp (-8 * T * h) := by
  have dy : dist y x ≤ 2 * R := by
    rw [Subtype.dist_eq, two_mul]
    exact (dist_le_norm_add_norm ..).trans (add_le_add hy.norm_le D.core_x.norm_le)
  cases i with
  | none =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp (-(T/2)) := calc
      _ ≤ (2 * R) / (exp T / 2) := by gcongr; exact P.outer_sep hb D.core_x
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), ← mul_div_assoc, ← Real.exp_add]
        linarith [Real.add_one_le_exp (-(T/2) + T), P.T_lin, P.B_lin, P.geo.pos]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.outer_total D hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have b20 : 20 ≤ B := by linarith [P.B_large]
    linarith [mul_le_mul_of_nonneg_right ml P.Tp.le,
      mul_le_mul_of_nonneg_right b20 (mul_nonneg P.Tp.le P.hp.le)]
  | some a =>
    have Rp := P.geo.pos
    have ratio : dist y x / dist b x ≤ exp B := calc
      _ ≤ (2 * R) / ((1/R) / 2) := by gcongr; exact P.inner_sep a hb D.core_x
      _ = 4 * R ^ 2 := by field_simp; ring
      _ ≤ _ := by linarith [Real.add_one_le_exp B, P.B_big, sq_nonneg R]
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ratio m)
      (P.inner_total D a hb) (D.total_nonneg _) (by positivity)) ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right mu P.Bp.le,
      mul_le_mul_of_nonneg_right P.T_sq P.hp.le, mul_nonneg P.Tp.le P.hp.le]
theorem polynomialize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {N : U A → Seminorm ℂ E}
    (extn : Extends (core A (testRadius R X)) N h (exp (X * h)))
    {F : ℂ → E} (hf : DifferentiableOn ℂ F (domain A R T))
    (bound : ∀ y, N y (F y) ≤ D.total y * exp (2 * X * h)) :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = F x ∧
      ∀ y, InCore R y → N y (F y - Q y) ≤ exp (-3 * T * h) := by
  let m := ⌈B * h⌉₊
  have ml : B * h ≤ m := Nat.le_ceil _
  have one := one_le_mul_of_one_le_of_one_le P.B1 P.h1
  have mu : (m:ℝ) ≤ B * h + 1 := Nat.ceil_lt_add_one (zero_le_one.trans one) |>.le
  have mp : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le one_pos (one.trans ml))
  obtain ⟨Q,hQ,hQx,error⟩ := P.cycle.interpolate hf mp (Real.exp_pos (-4 * T * h)).le
    extn P.core_sub D.core_x
    (fun z hz => ⟨⟨z,P.region.subU hz⟩, P.test_in hz, rfl⟩) P.inside (by
      intro i b hb y hy
      let q := (dist y x / dist b x) ^ m
      have qp : 0 ≤ q := by unfold q; positivity
      have rc := P.radius_cost i hb hy
      have pos := apply_nonneg (N b) (F b)
      calc
        _ ≤ exp (T * h) * (q * (exp (X*h) * (D.total b * exp (2 * X * h)))) := by
          gcongr
          exact bound b
        _ = exp (T * h) * exp (X*h) * exp (2 * X * h) * (q * D.total b) := by ring
        _ ≤ exp (T * h) * exp (X*h) * exp (2 * X * h) * exp (-8 * T * h) := by
          gcongr; exact P.ratio_cost D ml (by linarith) i hb hy
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have : X ≤ T := by linarith [P.T_X, P.Xp]
          linarith [mul_le_mul_of_nonneg_right this P.hp.le])
  · refine ⟨Q, hQ.mono ?_, hQx, fun y hy => (error y hy).trans ?_⟩
    · refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _))
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le,
        le_mul_of_one_le_left P.hp.le P.B1]
    · refine (mul_le_mul_of_nonneg_right P.circles_card (by positivity)).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]; exact le_of_eq (by ring)
end Plan
end OAI.NumberTheory.Transcendence.Curves.Kernel.Trim
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Localization.Packet ===
section
noncomputable section
open Set Metric Filter
open Real (exp)
namespace OAI.NumberTheory.Transcendence.Curves.Kernel
namespace Trim
open Disc Poincare
variable {A : Finset ℂ} {R X B T : ℝ} {h : ℕ}
private lemma motion_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hT : 1 ≤ T)
    (bound : ∀ z ∈ D, exp (-(2*T)) ≤ ‖f z‖ ∧ ‖f z‖ ≤ exp (2*T))
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) :
    dist (f z) (f w) ≤ ‖f z‖ / 2 := by
  have fn (u) (hu : u ∈ D) : f u ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (bound u hu).1)
  obtain ⟨g, gd, ge, -⟩ := exists_log one_pos hf fn
  let r := 1 - ‖z‖
  have rp : 0 < r := sub_pos.mpr (mem_D.mp hz)
  rw [dist_comm, dist_eq_norm] at near
  have near' : 100 * ‖w - z‖ ≤ r := by
    refine le_trans ?_ near
    gcongr; linarith
  have map : MapsTo (fun v => v + z) (ball 0 r) D := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    exact mem_D.mpr ((norm_add_le v z).trans_lt (lt_sub_iff_add_lt.mp hv))
  have diff : DifferentiableOn ℂ (fun v => g (v + z) - g z) (ball 0 r) :=
    (gd.comp (differentiableOn_id.add_const _) map).sub_const _
  have re (u) (hu : u ∈ D) : -(2*T) ≤ (g u).re ∧ (g u).re ≤ 2*T := by
    simpa [← ge u hu, Complex.norm_exp, Real.exp_le_exp] using bound u hu
  have re' (v) (hv : v ∈ ball 0 r) : (g (v + z) - g z).re ≤ 4*T := by
    rw [Complex.sub_re]
    linarith [(re _ (map hv)).2, (re _ hz).1]
  have lt : ‖w - z‖ < r := by linarith
  have h := Complex.borelCaratheodory_zero (by linarith : 0 < 4*T) diff re' rp
    (mem_ball_zero_iff.mpr lt) (by simp)
  rw [sub_add_cancel] at h
  have le : ‖g w - g z‖ ≤ 1/4 := by
    refine h.trans ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
    change 100 * T * _ ≤ r at near
    linarith
  have expLe := Complex.norm_exp_sub_one_le (x := g w - g z) (by linarith)
  rw [Complex.exp_sub, ge w hw, ge z hz, div_sub_one (fn z hz), norm_div] at expLe
  rw [dist_comm, dist_eq_norm, div_eq_mul_one_div ‖f z‖, ← div_le_iff₀' (norm_pos_iff.mpr (fn z hz))]
  linarith
private lemma radial (hT : 1 ≤ T) {z : ℂ} (hz : z ∈ D) :
    ∃ g : unitInterval → ℂ, g 0 = 0 ∧ g 1 = z ∧ Continuous g ∧
      (∀ t, g t ∈ D) ∧
      ∀ s t : unitInterval, 200 * T * (depth z * dist s t) ≤ 1 →
        100 * T * dist (g s) (g t) ≤ 1 - ‖g s‖ := by
  obtain ⟨u,un,uz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖z‖ • u = z := by
    by_cases e : z = 0
    · exact ⟨1, norm_one, by simp [e]⟩
    have h := norm_pos_iff.mpr e
    refine ⟨‖z‖⁻¹ • z, ?_, smul_inv_smul₀ h.ne' z⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_cancel₀ h.ne']
  have dn := depth_nonneg hz
  let e (t : unitInterval) := exp (-(depth z * t))
  let g (t) := (1 - e t) • u
  have ng (t) : ‖g t‖ = 1 - e t := by
    have : e t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg dn (unitInterval.nonneg t)))
    rw [norm_smul, un, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr this)]
  refine ⟨g, by simp [g,e], by
      change (1 - exp (-(depth z * 1))) • u = z
      rw [mul_one, exp_depth hz, sub_sub_cancel, uz], by unfold g e; fun_prop,
    fun t => mem_D.mpr (by rw [ng]; exact sub_lt_self _ (Real.exp_pos _)), ?_⟩
  intro s t h
  let d := depth z * ((s:ℝ) - t)
  have ed : |d| = depth z * dist s t := by
    unfold d
    rw [abs_mul, abs_of_nonneg dn]
    rfl
  rw [← ed] at h
  have h1 : |d| ≤ 1 := le_trans
    (le_mul_of_one_le_left (abs_nonneg d) (by linarith : 1 ≤ 200 * T)) h
  have et : e t = exp d * e s := by unfold e d; rw [← Real.exp_add]; congr 1; ring
  rw [ng, sub_sub_cancel, dist_eq_norm]
  unfold g
  rw [← sub_smul, sub_sub_sub_cancel_left, et, ← sub_one_mul, norm_smul, un, mul_one,
    norm_mul, Real.norm_of_nonneg (show 0 ≤ e s from Real.exp_nonneg _), ← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h1) (by linarith))
    (by linarith)
namespace Plan
variable (P : Plan A R X h B T) {x y : U A} (m : Model (domain A R T) R h x)
include P
private lemma motion {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (near : 100 * T * dist z w ≤ 1 - ‖z‖) {a} (ha : a ∈ A) :
    dist (m.f z) (m.f w) ≤ dist (m.f z) a / 2 := by
  rw [← dist_sub_right _ _ a, dist_eq_norm (m.f z) a]
  exact motion_bound (m.cov.diff.sub_const a) P.T1
    (fun _ hu => by simpa only [dist_eq_norm] using P.domain_dist (m.cov.maps hu) ha) hz hw near
private lemma length (i : Fiber m.f y) :
    ∃ n, Short (testRadius R X) n (m.path i) ∧
      (n : ℝ) + 2 ≤ B * T * (1 + depth i.z) := by
  have tp := P.Tp
  have dn := depth_nonneg i.mem
  let s := T * (1 + depth i.z)
  have s1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le P.T1 (by linarith)
  let n := ⌈200 * s⌉₊
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  obtain ⟨g,g0,g1,gc,gd,near⟩ := radial P.T1 i.mem
  refine ⟨n,m.short_of_lift i g0 g1 gc gd (Nat.cast_pos.mp np) ?_, ?_⟩
  · intro u v huv a b ha hb
    have h : 200 * T * (depth i.z * dist u v) ≤ 1 := by
      rw [← mul_assoc]
      calc
        _ ≤ (n : ℝ) * (1 / n) := by
          gcongr
          exact le_trans (by unfold s; linarith) (Nat.le_ceil _)
        _ = _ := by field_simp
    refine ⟨P.test_in (ha ▸ m.cov.maps (gd u)), P.test_in (hb ▸ m.cov.maps (gd v)), ?_, ?_⟩
    · rw [Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd u) (gd v) (near u v h)
    · rw [dist_comm a, Subtype.dist_eq, ← ha, ← hb]
      exact P.motion m (gd v) (gd u) (near v u (by rwa [dist_comm]))
  · have h : (n:ℝ) < 200 * s + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [mul_assoc]
    change _ ≤ B * s
    linarith [mul_le_mul_of_nonneg_right P.B_large (zero_le_one.trans s1)]
private lemma short [CarrierClaim] (i : Fiber m.f y) (hy : InCore R y)
    (hi : depth i.z ≤ 40 * T) :
    Short R ⌈overhead R * X ^ 2⌉₊ (m.path i) := by
  have bp := P.Bp
  have tp := P.Tp
  have cut : 1 + depth i.z ≤ B * T := by
    linarith [P.T1, mul_le_mul_of_nonneg_right P.B_large tp.le]
  have ceil : (⌈R ^ 30⌉₊ : ℝ) ≤ B ^ 6 := by
    rw [show R ^ 30 = B ^ 5 by rw [P.Bdef, ← pow_mul]]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [pow_succ' B 5]
    linarith [mul_le_mul_of_nonneg_right P.B_large (pow_nonneg bp.le 5),
      one_le_pow₀ (n := 5) P.B1]
  obtain ⟨n,hs,hn⟩ := P.length m i
  refine (hs.shrink P.geo m.core_x hy).mono_length
    (Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil _)))
  push_cast
  calc
    _ ≤ B * T * (B * T) * B^6 := by
      gcongr
      exact hn.trans (by gcongr)
    _ = B ^ 14 * X ^ 2 := by rw [P.Tdef]; ring
    _ ≤ _ := by gcongr; exact P.budget _ (by decide)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q : ∀ y, πpath x y → E} {N : U A → Seminorm ℂ E}
    (test : Test R X h N q)
include test
private lemma cost (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 4 + 2 * X * h) := by
  obtain ⟨n,hs,hn⟩ := P.length m i
  have b : 4 * (B * T) ≤ overhead R * X := calc
    _ ≤ B * (B * T) := by
      have := P.Bp; have := P.Tp
      gcongr; linarith [P.B_large]
    _ = B ^ 5 * X := by rw [P.Tdef]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.budget _ (by decide)) P.Xp.le
  have d1 : 0 ≤ 1 + depth i.z := by have := depth_nonneg i.mem; positivity
  have le : (n : ℝ) ≤ (1 + depth i.z) / 4 * (overhead R * X) := by
    linarith [mul_le_mul_of_nonneg_right b d1]
  have fee : (n : ℝ) * h / (overhead R * X) ≤ (1 + depth i.z) / 4 * h := by
    rw [div_le_iff₀ (mul_pos (overhead_pos P.geo.pos) P.Xp), mul_right_comm _ (h : ℝ)]
    gcongr
  refine (test.growth hs).trans (Real.exp_le_exp.mpr ?_)
  linarith [le_mul_of_one_le_left P.hp.le P.X1]
private lemma cost' (i : Fiber m.f y) :
    N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (2 * X * h) := by
  rw [← Real.exp_add]
  exact (P.cost m test i).trans (Real.exp_le_exp.mpr
    (by linarith [mul_nonneg (depth_nonneg i.mem) P.hp.le]))
variable [FiniteDimensional ℂ E]
private lemma growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, m.Growth (q y) C := by
  obtain ⟨D,hD,u⟩ := test.extn.uniform (isCompact_core A (testRadius_pos ..))
  refine ⟨D * exp (2 * X * h), by positivity, fun y i => ?_⟩
  rw [mul_left_comm _ D]
  exact (u y (P.test_in (i.over ▸ m.cov.maps i.mem)) _).trans
    (mul_le_mul_of_nonneg_left (P.cost' m test i) hD.le)
private lemma push_diff :
    DifferentiableOn ℂ (m.push q) (domain A R T) := by
  obtain ⟨C,hC,u⟩ := P.growth m test
  exact fun _ hz =>
    (m.push_diff hz univ_mem (fun _ _ => test.analytic) hC
      (.of_forall fun _ _ => u _)).differentiableWithinAt
private lemma push_bound (y : U A) :
    N y (m.push q y) ≤ m.total y * exp (2 * X * h) := by
  rw [m.push_at]
  exact m.seminorm_fiberSum (N y) (by positivity) (P.cost' m test)
private lemma tail (hy : InCore R y) :
    N y (m.push q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-3 * T * h) := by
  obtain ⟨C,-,u⟩ := P.growth m test
  have sum := m.summable_term (u y)
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  have tb : B ≤ T := by linarith [P.T_lin, P.Bp]
  have small (i) (hi : i ∉ m.cut y (40*T)) :
      N y (q y (m.path i)) ≤ exp (depth i.z * h / 2) * exp (-4 * T * h) := by
    have dep := le_of_not_ge (mt (m.mem_cut).mpr hi)
    rw [← Real.exp_add]
    exact (P.cost m test i).trans (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right dep P.hp.le,
        mul_le_mul_of_nonneg_right tx P.hp.le, mul_nonneg P.Tp.le P.hp.le]))
  rw [m.push_at]
  refine (m.tail sum (N y) (by positivity) _ small).trans ?_
  refine (mul_le_mul_of_nonneg_right (P.core_total m hy) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right tb P.hp.le]
private lemma localize :
    ∃ Q, Poly ⌈overhead R * h⌉₊ Q ∧ Q x = q x (.refl x) ∧
      ∀ y, InCore R y →
        N y (Q y - ∑ i ∈ m.cut y (40*T), m.term (q y) i) ≤ exp (-X * h) := by
  obtain ⟨Q,hQ,hQx,herr⟩ := P.polynomialize m test.extn
    (P.push_diff m test) (P.push_bound m test)
  refine ⟨Q,hQ,hQx.trans (m.push_diag q), fun y hy => ?_⟩
  rw [← sub_add_sub_cancel (Q y) (m.push q y)]
  refine (map_add_le_add ..).trans ?_
  rw [← neg_sub (m.push q y) (Q y), map_neg_eq_map]
  refine (add_le_add (herr y hy) (P.tail m test hy)).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by
    linarith [Real.add_one_le_exp 1]) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have tx : X ≤ T := by linarith [P.T_X, P.Xp]
  linarith [mul_le_mul_of_nonneg_right tx P.hp.le, one_le_mul_of_one_le_of_one_le P.T1 P.h1]
end
end Plan
variable {x y : U A} (m : Model (domain A R T) R h x)
private def groupWeights (s : Finset (Fiber m.f y)) : πpath x y →₀ ℂ :=
  ∑ i ∈ s, Finsupp.single (m.path i) (m.weight i.z)
private lemma group_norm (s : Finset (Fiber m.f y)) (u : Finset (πpath x y)) :
    ∑ p ∈ u, ‖groupWeights m s p‖ ≤ ∑ i ∈ s, ‖m.weight i.z‖ := by
  classical
  unfold groupWeights
  simp only [Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum (fun p _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Finsupp.single_apply, apply_ite (‖·‖), norm_zero, Finset.sum_ite_eq]
  split <;> simp
private def raw (y : U A) := groupWeights m (m.cut y (40*T))
private lemma raw_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q : πpath x y → E) :
    ∑ p ∈ (raw m y).support, raw m y p • q p =
      ∑ i ∈ m.cut y (40*T), m.term q i := by
  change Finsupp.linearCombination ℂ q (raw m y) = _
  rw [raw, groupWeights, map_sum]
  simp [Model.term]
namespace Plan
variable (P : Plan A R X h B T)
include P
private lemma raw_short [CarrierClaim] (hy : InCore R y)
    {p} (hp : p ∈ (raw m y).support) :
    Short R ⌈overhead R * X ^ 2⌉₊ p := by
  classical
  rw [Finsupp.mem_support_iff, raw, groupWeights, Finsupp.finsetSum_apply] at hp
  obtain ⟨i,hi,hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.single_apply] at hpi
  split at hpi
  · subst p
    exact P.short m i hy (m.mem_cut.mp hi)
  · exact absurd rfl hpi
private lemma raw_mass (hy : InCore R y) (s : Finset (πpath x y)) :
    ∑ p ∈ s, ‖raw m y p‖ ≤ exp (overhead R * h) := by
  refine (group_norm m _ _).trans ((Finset.sum_le_sum
    (fun i _ => m.norm_weight_le i.mem)).trans ((m.sum_mass_le_total _).trans
    ((P.core_total m hy).trans ?_)))
  gcongr; linarith [P.budget_lin, P.B1]
private lemma raw_diag : raw m x = Finsupp.single (.refl x) 1 := by
  rw [raw, groupWeights,
    Finset.sum_eq_single_of_mem m.origin (m.mem_cut.mpr (by simp [Model.origin, P.Tp.le]))]
  · rw [m.path_origin]
    simp [Model.origin, m.weight_zero]
  · intro i _ hi
    rw [m.weight_diag (fun e => hi (Fiber.ext e)) i.over]
    simp
private lemma tiny : (1 / 10 : ℝ)^h * 2 ≤ exp (-(h : ℝ)) := by
  have small : (2:ℝ) * (1 / 10) ≤ exp (-1) := by
    have h := Real.add_one_le_exp (-1/2)
    rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul h h (by norm_num) (Real.exp_nonneg _))
  rw [show -(h : ℝ) = h * (-1 : ℝ) by ring, Real.exp_nat_mul, mul_comm]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) small h)
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ (by norm_num) (by have := P.four; omega)
private lemma raw_near (hy : InCore R y) (hxy : dist x y ≤ 1 / overhead R) :
    exp (-overhead R * h) ≤ ‖raw m y (direct x y)‖ ∧
      ∀ u : Finset (πpath x y), direct x y ∉ u →
        ∑ p ∈ u, ‖raw m y p‖ ≤ exp (-(h : ℝ)) * ‖raw m y (direct x y)‖ := by
  classical
  obtain ⟨yball,s,i,hs,sx,sy,di,lo,off⟩ := m.dominant hy hxy
  have dir : m.path i = direct x y := by
    have := P.geo.pos
    have eq := m.path_trans (convex_ball ..) (m.region.margin m.core_x)
      (mem_ball_self (by positivity)) yball hs (i := m.origin) sx sy
    rwa [m.path_origin, Path.Homotopic.Quotient.refl_trans, eq_comm] at eq
  let a := m.weight i.z
  let S := (m.cut y (40*T)).erase i
  let w := groupWeights m S
  have eq : raw m y = Finsupp.single (direct x y) a + w := by
    have mem := m.mem_cut.mpr (di.trans (by linarith [P.T1] : (1:ℝ) ≤ 40*T))
    rw [raw, groupWeights, ← Finset.add_sum_erase _ _ mem, dir]
    rfl
  have cost (u : Finset (πpath x y)) :
      ∑ p ∈ u, ‖w p‖ ≤ (1 / 10 : ℝ)^h * ‖a‖ :=
    (group_norm m S u).trans (off S (Finset.notMem_erase _ _))
  have hdir : ‖a‖ ≤ 2 * ‖raw m y (direct x y)‖ := by
    have at_dir := cost {direct x y}
    rw [Finset.sum_singleton] at at_dir
    have small : (1 / 10 : ℝ)^h * 2 ≤ 1 :=
      P.tiny.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr P.hp.le))
    have n := norm_sub_le (raw m y (direct x y)) (w (direct x y))
    have val : raw m y (direct x y) - w (direct x y) = a := by simp [eq]
    rw [val] at n
    linarith [mul_le_mul_of_nonneg_right small (norm_nonneg a)]
  constructor
  · rw [neg_mul, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ ‖a‖ * (R ^ (110 * (A.card + 2))) ^ h := lo
      _ ≤ (2 * ‖raw m y (direct x y)‖) * exp (B*h) :=
        mul_le_mul_of_nonneg hdir P.core_cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        gcongr
        have : 2 ≤ exp (B*h) := by
          linarith [Real.add_one_le_exp (B*h), one_le_mul_of_one_le_of_one_le P.B1 P.h1]
        refine (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right P.budget_lin P.hp.le]
  · intro u hu
    calc
      _ = ∑ p ∈ u, ‖w p‖ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ne : direct x y ≠ p := by rintro rfl; exact hu hp
        simp [eq, ne]
      _ ≤ (1 / 10 : ℝ)^h * (2 * ‖raw m y (direct x y)‖) :=
        (cost u).trans (mul_le_mul_of_nonneg_left hdir (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right P.tiny (norm_nonneg _)
private theorem packet [CarrierClaim] : Nonempty (Packet A R X h) := by
  classical
  let m (x : U A) (hx : InCore R x) :=
    Classical.choice (exists_model P.region P.four hx)
  let w (x y : U A) :=
    if h : InCore R x ∧ InCore R y then raw (m x h.1) y else 0
  have val (x y : U A) (hx : InCore R x) (hy : InCore R y) :
      w x y = raw (m x hx) y := dif_pos ⟨hx,hy⟩
  exact ⟨{
    w := w
    short := by
      intro x y p hp
      unfold w at hp
      split at hp
      · rename_i hxy
        exact P.raw_short (m x hxy.1) hxy.2 hp
      · simp at hp
    diag := fun {x} hx => (val x x hx hx).trans (P.raw_diag (m x hx))
    mass := by
      intro x y
      unfold w
      split
      · rename_i hxy
        exact P.raw_mass (m x hxy.1) hxy.2 _
      · simpa using Real.exp_nonneg (overhead R * h)
    direct_lower := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).1
    off_direct := by
      intro x y hx hy hxy
      rw [val x y hx hy]
      exact (P.raw_near (m x hx) hy hxy).2
    localize := by
      intro E _ _ _ x N q hx test
      obtain ⟨Q,hQ,hQx,error⟩ := P.localize (m x hx) test
      refine ⟨Q,hQ,hQx,fun y hy => ?_⟩
      rw [val x y hx hy, raw_eval]
      exact error y hy
  }⟩
end Plan
end Trim
theorem KernelClaim.assemblyStep [CarrierClaim] : KernelClaim := by
  constructor
  intro A R X h hg hX hh
  exact Trim.Plan.packet ⟨hg,hX,hh,rfl,rfl⟩
end OAI.NumberTheory.Transcendence.Curves.Kernel
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.TopSite.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory TopologicalSpace
public abbrev TopSite (X : Type) [TopologicalSpace X] : Site where
  Obj := Opens X
  pt := X
  ptOver U x := PLift (x ∈ U)
  map f _ hx := ⟨f.le hx.down⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  inhabited _ := ⟨⊤, ⟨⟨trivial⟩⟩⟩
  refine_pair {_ U V} h k :=
    ⟨U ⊓ V, ⟨h.down, k.down⟩, inf_le_left.hom, inf_le_right.hom, rfl, rfl⟩
  refine_eq _ _ _ h _ := ⟨_, h, 𝟙 _, rfl, rfl⟩
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
public abbrev TopSite.map (f : C(X, Y)) : Geom (TopSite X) (TopSite Y) where
  pt := f
  «over» U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := fun h => ⟨Opens.comap f U, h, fun _ h' => h', trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, rfl, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial
@[simp]
theorem TopSite.map_pt (f : C(X, Y)) : (TopSite.map f).pt = (f : X → Y) := rfl
section
variable {S : Site}
theorem TopSite.over_good (f : Geom S (TopSite X)) (U : Opens X) {V : S.Obj}
    (s : S.Fam (fun x => (TopSite X).ptOver U (f x)) V) : (f.over U).Good s := by
  refine (f.over U).locality fun x hx => ?_
  obtain ⟨W, y, t, ht, -⟩ := (f.over U).exists_good (s x hx)
  obtain ⟨Z, z, i, j, hi, -⟩ := S.refine_pair hx y
  refine ⟨Z, z, i, hi, ?_⟩
  have : (fun p hp => s p (S.map i p hp)) = (fun p hp => t p (S.map j p hp)) :=
    Subsingleton.elim _ _
  rw [this]
  exact (f.over U).res j ht
theorem TopSite.geom_ext {f g : Geom S (TopSite X)} (h : ∀ x, f x = g x) : f = g := by
  have hf := TopSite.over_good f
  have hg := TopSite.over_good g
  rcases f with ⟨p, a, _⟩
  rcases g with ⟨q, b, _⟩
  obtain rfl : p = q := funext h
  suffices a = b by subst b; rfl
  funext U
  have hU : @(a U).Good = @(b U).Good := by
    funext V s
    exact propext ⟨fun _ => hg U s, fun _ => hf U s⟩
  revert hU
  cases a U
  cases b U
  exact (Sheets.mk.injEq ..).mpr
end
theorem Geom.continuous (f : Geom (TopSite X) (TopSite Y)) : Continuous f := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, y, t, -⟩ := (f.over ⟨U, hU⟩).exists_good (p := x) ⟨hx⟩
  exact ⟨V, fun _ hy => (t _ ⟨hy⟩).down, V.isOpen, y.down⟩
theorem TopSite.map_bijective :
    Function.Bijective (TopSite.map : C(X, Y) → Geom _ _) :=
  ⟨fun _ _ h => ContinuousMap.coe_injective (congrArg Geom.pt h),
    fun g => ⟨⟨g, g.continuous⟩, geom_ext (fun _ => rfl)⟩⟩
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.TopSite.Reg ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory TopologicalSpace Filter Topology
variable {X : Type} [TopologicalSpace X]
variable {A : X → Type*} {B : X → Type*} {D : X → Type*}
public abbrev TopSheets (A : X → Type*) := Sheets (S := TopSite X) A
theorem TopSite.exists_open_forall {p : X → Prop} {x : X} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, x ∈ U ∧ ∀ y ∈ U, p y := by
  obtain ⟨V, hV, ho, hx⟩ := mem_nhds_iff.mp hp
  exact ⟨⟨V, ho⟩, hx, fun _ hy => hV hy⟩
theorem TopSite.eventually_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx
theorem TopSite.exists_extend [∀ x, Nonempty (A x)] {U : Opens X}
    (s : (TopSite X).Fam A U) :
    ∃ t : ∀ x, A x, ∀ x h, t x = s x h := by
  classical
  refine ⟨fun x => if h : x ∈ U then s x ⟨h⟩ else Classical.ofNonempty, fun x h => ?_⟩
  exact dif_pos h.down
namespace Sheets
public def RegAt (a : TopSheets A) (x : X) (s : ∀ y, A y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ a.Good (U := U) (fun y _ => s y)
public def RegOn (a : TopSheets A) (W : Set X) (s : ∀ y, A y) : Prop :=
  ∀ ⦃x⦄, x ∈ W → a.RegAt x s
variable {a : TopSheets A} {b : TopSheets B} {d : TopSheets D}
variable {x : X} {U V : Opens X} {W W' : Set X}
variable {s t : ∀ y, A y}
theorem Good.regOn (h : a.Good (U := U) (fun y _ => s y)) : a.RegOn U s :=
  fun _ hx => ⟨U, hx, h⟩
theorem RegOn.good (h : a.RegOn U s) : a.Good (U := U) (fun y _ => s y) := by
  refine a.locality fun p hp => ?_
  obtain ⟨V, hx, hV⟩ := h hp.down
  exact ⟨U ⊓ V, ⟨hp.down, hx⟩, inf_le_left.hom, rfl, a.res inf_le_right.hom hV⟩
theorem regOn_iff_good :
    a.RegOn U s ↔ a.Good (U := U) (fun y _ => s y) :=
  ⟨RegOn.good, Good.regOn⟩
theorem RegAt.exists_regOn (h : a.RegAt x s) :
    ∃ U : Opens X, x ∈ U ∧ a.RegOn U s :=
  let ⟨U, hx, hU⟩ := h
  ⟨U, hx, hU.regOn⟩
theorem RegAt.eventually (h : a.RegAt x s) : ∀ᶠ y in 𝓝 x, a.RegAt y s :=
  let ⟨_, hx, hU⟩ := h.exists_regOn
  (TopSite.eventually_mem hx).mono fun _ hy => hU hy
theorem isOpen_regAt : IsOpen {x | a.RegAt x s} :=
  isOpen_iff_mem_nhds.mpr fun _ hx => RegAt.eventually hx
theorem RegOn.mono (h : a.RegOn W s) (hsub : W' ⊆ W) : a.RegOn W' s :=
  fun _ hx => h (hsub hx)
theorem RegAt.congr (h : a.RegAt x s) (hst : ∀ᶠ y in 𝓝 x, s y = t y) :
    a.RegAt x t := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (h.eventually.and hst)
  have hs : a.RegOn U s := fun _ hy => (hU _ hy).1
  refine ⟨U, hx, ?_⟩
  have he : (fun y (_ : PLift (y ∈ U)) => s y) = (fun y _ => t y) :=
    funext fun y => funext fun hy => (hU y hy.down).2
  rw [← he]
  exact hs.good
theorem RegOn.congr (h : a.RegOn W s) (ho : IsOpen W) (hst : ∀ y ∈ W, s y = t y) :
    a.RegOn W t :=
  fun x hx => (h hx).congr ((show ∀ᶠ y in 𝓝 x, y ∈ W from ho.mem_nhds hx).mono hst)
theorem RegAt.eventuallyEq (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and ht.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hut : a.RegOn U t := fun _ hy => (hU _ hy).2
  obtain ⟨V, hy, _, -, hV⟩ := a.local_eq hus.good hut.good ⟨hx⟩ he
  exact (TopSite.eventually_mem hy.down).mono fun _ hz => hV _ ⟨hz⟩
theorem Good.exists_extend [∀ x, Nonempty (A x)] {r : (TopSite X).Fam A U} (hr : a.Good r) :
    ∃ s, a.RegOn U s ∧ ∀ y h, s y = r y h := by
  obtain ⟨s, he⟩ := TopSite.exists_extend r
  refine ⟨s, regOn_iff_good.mpr ?_, he⟩
  have : (fun y _ => s y) = r := funext fun y => funext (he y)
  rw [this]
  exact hr
theorem exists_regAt [∀ x, Nonempty (A x)] (a : TopSheets A) (v : A x) :
    ∃ s, a.RegAt x s ∧ s x = v := by
  obtain ⟨U, hx, r, hr, he⟩ := a.exists_good v
  obtain ⟨s, hs, hs'⟩ := hr.exists_extend
  exact ⟨s, hs hx.down, (hs' x hx).trans he⟩
theorem Global.regAt (h : a.Global s) (x : X) : a.RegAt x s := ⟨⊤, trivial, h ⊤⟩
theorem Global.regOn (h : a.Global s) (W : Set X) : a.RegOn W s := fun x _ => h.regAt x
theorem global_of_regAt (h : ∀ x, a.RegAt x s) : a.Global s :=
  fun _ => regOn_iff_good.mp (fun x _ => h x)
theorem global_iff_regAt : a.Global s ↔ ∀ x, a.RegAt x s :=
  ⟨fun h => h.regAt, global_of_regAt⟩
@[simp] theorem regOn_univ : a.RegOn Set.univ s ↔ a.Global s :=
  ⟨fun h => global_of_regAt (fun _ => h (Set.mem_univ _)), fun h => h.regOn _⟩
section
variable {f : ∀ x, A x → B x} {g : ∀ x, A x → B x → D x} {r : ∀ x, B x}
theorem Map.regAt (hf : a.Map b f) (hs : a.RegAt x s) :
    b.RegAt x (fun y => f y (s y)) :=
  let ⟨U, hx, hU⟩ := hs
  ⟨U, hx, hf hU⟩
theorem Map.regOn (hf : a.Map b f) (hs : a.RegOn W s) :
    b.RegOn W (fun y => f y (s y)) :=
  fun _ hx => hf.regAt (hs hx)
theorem Map₂.regAt (hg : a.Map₂ b d g) (hs : a.RegAt x s) (hr : b.RegAt x r) :
    d.RegAt x (fun y => g y (s y) (r y)) := by
  obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (hs.eventually.and hr.eventually)
  have hus : a.RegOn U s := fun _ hy => (hU _ hy).1
  have hur : b.RegOn U r := fun _ hy => (hU _ hy).2
  exact ⟨U, hx, hg hus.good hur.good⟩
theorem Map₂.regOn (hg : a.Map₂ b d g) (hs : a.RegOn W s) (hr : b.RegOn W r) :
    d.RegOn W (fun y => g y (s y) (r y)) :=
  fun _ hx => hg.regAt (hs hx) (hr hx)
theorem Hom.regAt (F : a.Hom b) (hs : a.RegAt x s) : b.RegAt x (fun y => F y (s y)) :=
  F.map.regAt hs
theorem Hom.regOn (F : a.Hom b) (hs : a.RegOn W s) : b.RegOn W (fun y => F y (s y)) :=
  F.map.regOn hs
variable [∀ x, Nonempty (A x)]
theorem map_of_regAt (h : ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y))) :
    a.Map b f := by
  intro V s hs
  obtain ⟨s', hs', he⟩ := hs.exists_extend
  have he' : (fun y _ => s' y) = s := funext fun y => funext (he y)
  rw [← he']
  exact RegOn.good fun y hy => h y s' (hs' hy)
theorem map_iff_regAt :
    a.Map b f ↔ ∀ x s, a.RegAt x s → b.RegAt x (fun y => f y (s y)) :=
  ⟨fun hf _ _ => hf.regAt, map_of_regAt⟩
theorem eq_of_regAt {a' : TopSheets A}
    (h : ∀ x s, a.RegAt x s ↔ a'.RegAt x s) : a = a' := by
  have h1 : a.Map a' (fun _ x => x) := map_of_regAt fun x s => (h x s).mp
  have h2 : a'.Map a (fun _ x => x) := map_of_regAt fun x s => (h x s).mpr
  have : @a.Good = @a'.Good :=
    funext fun _ => funext fun _ => propext ⟨fun hs => h1 hs, fun hs => h2 hs⟩
  cases a; cases a'; exact (Sheets.mk.injEq ..).mpr this
variable [∀ x, Nonempty (B x)]
theorem map₂_of_regAt
    (h : ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y))) :
    a.Map₂ b d g := by
  intro V s r hs hr
  obtain ⟨s', hs', hse⟩ := hs.exists_extend
  obtain ⟨r', hr', hre⟩ := hr.exists_extend
  have hse' : (fun y _ => s' y) = s := funext fun y => funext (hse y)
  have hre' : (fun y _ => r' y) = r := funext fun y => funext (hre y)
  rw [← hse', ← hre']
  exact RegOn.good fun y hy => h y s' r' (hs' hy) (hr' hy)
theorem map₂_iff_regAt :
    a.Map₂ b d g ↔
      ∀ x s r, a.RegAt x s → b.RegAt x r → d.RegAt x (fun y => g y (s y) (r y)) :=
  ⟨fun hg _ _ _ => hg.regAt, map₂_of_regAt⟩
end
section Additive
variable [∀ x, AddCommGroup (A x)] [a.Additive]
theorem regAt_zero (a : TopSheets A) [a.Additive] (x : X) : a.RegAt x 0 :=
  (Additive.zero (a := a)).regAt x
theorem regOn_zero (a : TopSheets A) [a.Additive] (W : Set X) : a.RegOn W 0 :=
  (Additive.zero (a := a)).regOn W
theorem RegAt.add (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s + t) :=
  (Additive.add (a := a)).regAt hs ht
theorem RegAt.neg (hs : a.RegAt x s) : a.RegAt x (-s) :=
  (Additive.neg (a := a)).regAt hs
theorem RegAt.sub (hs : a.RegAt x s) (ht : a.RegAt x t) : a.RegAt x (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
public def regAtAddSubgroup (a : TopSheets A) [a.Additive] (x : X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegAt x s}
  add_mem' := RegAt.add
  zero_mem' := a.regAt_zero x
  neg_mem' := RegAt.neg
theorem RegAt.nsmul (hs : a.RegAt x s) (n : ℕ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).nsmul_mem hs n
theorem RegAt.zsmul (hs : a.RegAt x s) (n : ℤ) : a.RegAt x (n • s) :=
  (a.regAtAddSubgroup x).zsmul_mem hs n
theorem regAt_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegAt x (f i)) : a.RegAt x (∑ i ∈ I, f i) :=
  (a.regAtAddSubgroup x).sum_mem h
theorem RegOn.add (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s + t) :=
  (Additive.add (a := a)).regOn hs ht
theorem RegOn.neg (hs : a.RegOn W s) : a.RegOn W (-s) :=
  (Additive.neg (a := a)).regOn hs
theorem RegOn.sub (hs : a.RegOn W s) (ht : a.RegOn W t) : a.RegOn W (s - t) := by
  rw [sub_eq_add_neg]
  exact hs.add ht.neg
public def regOnAddSubgroup (a : TopSheets A) [a.Additive] (W : Set X) :
    AddSubgroup (∀ x, A x) where
  carrier := {s | a.RegOn W s}
  add_mem' := RegOn.add
  zero_mem' := a.regOn_zero W
  neg_mem' := RegOn.neg
theorem RegOn.nsmul (hs : a.RegOn W s) (n : ℕ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).nsmul_mem hs n
theorem RegOn.zsmul (hs : a.RegOn W s) (n : ℤ) : a.RegOn W (n • s) :=
  (a.regOnAddSubgroup W).zsmul_mem hs n
theorem regOn_sum {ι : Type*} {I : Finset ι} {f : ι → ∀ x, A x}
    (h : ∀ i ∈ I, a.RegOn W (f i)) : a.RegOn W (∑ i ∈ I, f i) :=
  (a.regOnAddSubgroup W).sum_mem h
end Additive
end Sheets
public structure SheetGerms (A : X → Type*) where
  RegAt (x : X) (s : ∀ y, A y) : Prop
  congr {x s t} : RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → RegAt x t
  eventually {x s} : RegAt x s → ∀ᶠ y in 𝓝 x, RegAt y s
  exists_regAt {x : X} (v : A x) : ∃ s, RegAt x s ∧ s x = v
  local_eq {x s t} : RegAt x s → RegAt x t → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y
public def Sheets.sheetGerms [∀ x, Nonempty (A x)] (a : TopSheets A) : SheetGerms A where
  RegAt := a.RegAt
  congr := Sheets.RegAt.congr
  eventually := Sheets.RegAt.eventually
  exists_regAt := a.exists_regAt
  local_eq := Sheets.RegAt.eventuallyEq
namespace SheetGerms
variable (g : SheetGerms A)
public def sheets : TopSheets A where
  Good {U} s := ∀ x ∈ U, ∃ t, g.RegAt x t ∧ ∀ᶠ y in 𝓝 x, ∀ h, t y = s y h
  res f _ hs x hx := by
    obtain ⟨t, ht, he⟩ := hs x (f.le hx)
    exact ⟨t, ht, he.mono fun _ hy _ => hy _⟩
  locality h x hx := by
    obtain ⟨V, hy, f, -, hV⟩ := h x ⟨hx⟩
    obtain ⟨t, ht, he⟩ := hV x hy.down
    refine ⟨t, ht, ?_⟩
    filter_upwards [he, TopSite.eventually_mem hy.down] with y he' hy' h'
    rw [he' ⟨hy'⟩]
  exists_good v := by
    obtain ⟨s, hs, he⟩ := g.exists_regAt v
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, ⟨hx⟩, fun y _ => s y,
      fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩, he⟩
  local_eq {U s t} hs ht x hx he := by
    obtain ⟨s', hs', hse⟩ := hs x hx.down
    obtain ⟨t', ht', hte⟩ := ht x hx.down
    have he' : s' x = t' x := by rw [hse.self_of_nhds hx, hte.self_of_nhds hx, he]
    obtain ⟨V, hy, hV⟩ :=
      TopSite.exists_open_forall ((g.local_eq hs' ht' he').and (hse.and hte))
    refine ⟨U ⊓ V, ⟨hx.down, hy⟩, inf_le_left.hom, rfl, fun y hz => ?_⟩
    obtain ⟨hst, hss, htt⟩ := hV y hz.down.2
    rw [← hss, ← htt, hst]
@[simp]
theorem regAt_sheets {x : X} {s : ∀ y, A y} : g.sheets.RegAt x s ↔ g.RegAt x s := by
  constructor
  · rintro ⟨U, hx, hs⟩
    obtain ⟨t, ht, he⟩ := hs x hx
    exact g.congr ht ((he.and (TopSite.eventually_mem hx)).mono fun _ hy => hy.1 ⟨hy.2⟩)
  · intro hs
    obtain ⟨U, hx, hU⟩ := TopSite.exists_open_forall (g.eventually hs)
    exact ⟨U, hx, fun y hy => ⟨s, hU y hy, Eventually.of_forall fun _ _ => rfl⟩⟩
public def equiv [∀ x, Nonempty (A x)] : SheetGerms A ≃ TopSheets A where
  toFun := sheets
  invFun := Sheets.sheetGerms
  left_inv g := by
    have h : g.sheets.sheetGerms.RegAt = g.RegAt :=
      funext fun _ => funext fun _ => propext g.regAt_sheets
    cases g
    exact (SheetGerms.mk.injEq ..).mpr h
  right_inv _ := Sheets.eq_of_regAt fun _ _ => regAt_sheets _
end SheetGerms
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.TopSite.Local ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
namespace TopSite
theorem map_id : map (ContinuousMap.id X) = Geom.id (TopSite X) :=
  geom_ext (fun _ => rfl)
theorem map_comp (f : C(Y, Z)) (g : C(X, Y)) : map (f.comp g) = (map f).comp (map g) :=
  geom_ext (fun _ => rfl)
theorem chart_good (U : Opens X) {V : Opens X}
    (s : (TopSite X).Fam ((TopSite X).ptOver U) V) : ((TopSite X).chart U).Good s :=
  over_good (Geom.id (TopSite X)) U s
theorem over_eq_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).over U = (TopSite X).chart (Opens.comap f U) :=
  Sheets.eq_of_le fun _ _ _ => chart_good _ _
theorem pull_chart (f : C(X, Y)) (U : Opens Y) :
    (map f).pullSheets ((TopSite Y).chart U) = (TopSite X).chart (Opens.comap f U) :=
  ((map f).pull_chart U).trans (over_eq_chart f U)
theorem pull_id {A : X → Type*} (a : TopSheets A) :
    (map (ContinuousMap.id X)).pullSheets a = a :=
  Eq.symm <| Sheets.eq_of_le fun _ _ hs =>
    (map (ContinuousMap.id X)).pull_good (u := fun _ h => h) trivial hs
theorem pull_comp {A : Z → Type*} (f : C(Y, Z)) (g : C(X, Y)) (a : TopSheets A) :
    (map (f.comp g)).pullSheets a = (map g).pullSheets ((map f).pullSheets a) := by
  apply Sheets.eq_of_le
  apply Geom.from_pull
  intro U s V t _
  have ht : ((map g).pullSheets ((map f).over U)).Good t := by
    rw [over_eq_chart]
    erw [pull_chart g (Opens.comap f U)]
    exact chart_good _ _
  exact (map g).pull_map ((map f).pullSec s).map ht
end TopSite
namespace Sheets
section Pull
variable {A : X → Type*} {B : Y → Type*} {a : TopSheets A} {b : TopSheets B}
variable {x : X} {U : Opens Y}
variable (f : C(X, Y))
theorem Good.pull {s : (TopSite Y).Fam B U} (h : b.Good s) :
    ((TopSite.map f).pullSheets b).Good (U := Opens.comap f U) (fun x hx => s (f x) hx) :=
  (TopSite.map f).pull_good (D := Opens.comap f U) (U := U) (u := fun _ h => h) trivial h
theorem RegAt.pull {s : ∀ y, B y} (h : b.RegAt (f x) s) :
    ((TopSite.map f).pullSheets b).RegAt x (fun z => s (f z)) :=
  let ⟨_, hx, hU⟩ := h
  ⟨_, hx, hU.pull f⟩
theorem RegOn.pull {s : ∀ y, B y} {W : Set Y} (h : b.RegOn W s) :
    ((TopSite.map f).pullSheets b).RegOn (f ⁻¹' W) (fun z => s (f z)) :=
  fun _ hz => (h hz).pull f
public def Hom.pullOpen (s : b.Sec U) : ((TopSite.map f).pullSheets b).Sec (Opens.comap f U) :=
  mkSec _ _ (s.good.pull f)
@[simp]
theorem Hom.pullOpen_app (s : b.Sec U) (x : X) (h) :
    s.pullOpen f x h = s (f x) h := rfl
variable {f}
theorem regAt_pull_iff [∀ y, Nonempty (B y)] {s : ∀ x, B (f x)} :
    ((TopSite.map f).pullSheets b).RegAt x s ↔
      ∃ t, b.RegAt (f x) t ∧ ∀ᶠ z in 𝓝 x, t (f z) = s z := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := b.exists_regAt (s x)
    exact ⟨t, ht, (ht.pull f).eventuallyEq hs he⟩
  · rintro ⟨t, ht, he⟩
    exact (ht.pull f).congr he
variable {m : ∀ x, B (f x) → A x}
theorem map_pull_iff [∀ y, Nonempty (B y)] :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ x s, b.RegAt (f x) s → a.RegAt x (fun z => m z (s (f z))) := by
  constructor
  · exact fun h _ _ hs => h.regAt (hs.pull f)
  · intro h
    refine map_of_regAt fun x s hs => ?_
    obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp hs
    exact (h x t ht).congr (he.mono fun z => congrArg (m z))
theorem map_pull_iff_good :
    ((TopSite.map f).pullSheets b).Map a m ↔
      ∀ (V : Opens Y) (s : (TopSite Y).Fam B V), b.Good s →
        a.Good (U := Opens.comap f V) (fun x hx => m x (s (f x) hx)) := by
  constructor
  · exact fun h _ _ hs => h (hs.pull f)
  · intro h
    apply Geom.from_pull
    intro V s
    rw [TopSite.over_eq_chart]
    exact (h _ _ s.good).map
end Pull
section Good
variable {A : X → Type*} {a : TopSheets A} {x : X} {U V : Opens X}
variable {s : (TopSite X).Fam A U} {t : (TopSite X).Fam A V}
theorem Good.eventuallyEq (hs : a.Good s) (ht : a.Good t)
    {hx kx} (h : s x hx = t x kx) :
    ∀ᶠ y in 𝓝 x, ∀ hy ky, s y hy = t y ky := by
  let i : U ⊓ V ⟶ U := inf_le_left.hom
  let j : U ⊓ V ⟶ V := inf_le_right.hom
  obtain ⟨_, hz, _, -, hW⟩ := a.local_eq (hs.res i) (ht.res j)
    (p := x) ⟨hx.down, kx.down⟩ h
  exact (TopSite.eventually_mem hz.down).mono fun y hy _ _ => hW y ⟨hy⟩
theorem Good.isOpen_eq (hs : a.Good s) (ht : a.Good t) :
    IsOpen {x | ∃ hx kx, s x hx = t x kx} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, kx, h⟩
  filter_upwards [TopSite.eventually_mem hx.down, TopSite.eventually_mem kx.down,
    hs.eventuallyEq ht h] with y hy ky eq
  exact ⟨⟨hy⟩, ⟨ky⟩, eq _ _⟩
theorem good_of_isOpen_eq
    (h : ∀ (V : Opens X) (t : (TopSite X).Fam A V), a.Good t →
      IsOpen {x | ∃ hx kx, s x hx = t x kx}) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, kx, t, ht, e⟩ := a.exists_good (s x hx)
  let W : Opens X := ⟨_, h V t ht⟩
  have i : W ≤ U := by rintro _ ⟨hy, -⟩; exact hy.down
  have j : W ≤ V := by rintro _ ⟨_, ky, -⟩; exact ky.down
  refine ⟨W, ⟨hx, kx, e.symm⟩, i.hom, rfl, (ht.res j.hom).congr fun y hy => ?_⟩
  obtain ⟨hy', ky, e'⟩ := hy.down
  exact e'.symm
theorem good_of_pull (f : C(Y, X))
    (hf : ∀ W : Set X, W ⊆ U → IsOpen (f ⁻¹' W) → IsOpen W)
    (h : ((TopSite.map f).pullSheets a).Good (U := Opens.comap f U)
      (fun y hy => s (f y) hy)) :
    a.Good s := by
  refine good_of_isOpen_eq fun V t ht => hf _ (fun _ h => ?_) ?_
  · obtain ⟨hy, -⟩ := h
    exact hy.down
  exact h.isOpen_eq (ht.pull f)
end Good
end Sheets
namespace TopSite
public abbrev val (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
public abbrev subtype (W : Set X) := map (val W)
end TopSite
namespace Sheets
section Subtype
variable {A : X → Type*} {a : TopSheets A} {U : Opens X}
public abbrev onSet (a : TopSheets A) (W : Set X) : TopSheets (fun x : W => A x) :=
  (TopSite.subtype W).pullSheets a
theorem RegOn.global_onSet {s : ∀ x, A x} {W : Set X} (h : a.RegOn W s) :
    (a.onSet W).Global (fun x => s x) :=
  global_of_regAt fun x => (h x.property).pull (TopSite.val W)
theorem good_iff_global_onSet {s : (TopSite X).Fam A U} :
    a.Good s ↔ (a.onSet U).Global (fun x => s x ⟨x.property⟩) := by
  constructor
  · intro hs V
    have h : V ≤ Opens.comap (TopSite.val U) U := fun x _ => x.property
    exact (hs.pull (TopSite.val U)).res h.hom
  · intro hs
    refine good_of_pull (TopSite.val U) ?_ (hs _)
    intro W hW ho
    have e : Subtype.val '' ((TopSite.val U) ⁻¹' W) = W :=
      Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hW)
    exact e ▸ U.isOpen.isOpenMap_subtype_val _ ho
theorem regOn_iff_global_onSet {W : Set X} (ho : IsOpen W) {s : ∀ x, A x} :
    a.RegOn W s ↔ (a.onSet W).Global (fun x => s x) :=
  (regOn_iff_good (U := ⟨W, ho⟩)).trans good_iff_global_onSet
public def secEquivOnSet (a : TopSheets A) (U : Opens X) : a.Sec U ≃ (a.onSet U).Sections where
  toFun s := mkGlobal _ _ (good_iff_global_onSet.mp s.good)
  invFun t := mkSec _ (fun x hx => t ⟨x, hx.down⟩ ()) (good_iff_global_onSet.mpr t.isGlobal)
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
theorem secEquivOnSet_app (s : a.Sec U) (x : U) :
    a.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl
@[simp]
theorem secEquivOnSet_symm_app (s : (a.onSet U).Sections) (x hx) :
    (a.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl
end Subtype
section Const
variable {R : Type*}
theorem regAt_const_iff {x : X} {s : X → R} :
    (const (TopSite X) R).RegAt x s ↔ ∀ᶠ y in 𝓝 x, s y = s x :=
  let h := (global_const (TopSite X) (s x)).regAt x
  ⟨fun hs => hs.eventuallyEq h rfl, fun hs => h.congr (hs.mono fun _ => Eq.symm)⟩
theorem global_const_iff {s : X → R} :
    (const (TopSite X) R).Global s ↔ IsLocallyConstant s := by
  rw [global_iff_regAt, IsLocallyConstant.iff_eventually_eq]
  exact forall_congr' fun _ => regAt_const_iff
theorem onSet_const (W : Set X) :
    (const (TopSite X) R).onSet W = const (TopSite W) R :=
  (TopSite.subtype W).pull_const R
theorem good_const_iff {U : Opens X} {s : (TopSite X).Fam (fun _ => R) U} :
    (const (TopSite X) R).Good s ↔
      IsLocallyConstant (fun x : U => s x ⟨x.property⟩) := by
  rw [good_iff_global_onSet, onSet_const, global_const_iff]
  rfl
end Const
section Extension
variable {A : X → Type*} {a : TopSheets A} {U : Opens X}
public def RegOn.sec {s : ∀ x, A x} (h : a.RegOn U s) : a.Sec U := mkSec _ _ h.good
@[simp] theorem RegOn.sec_app {s : ∀ x, A x} (h : a.RegOn U s) (x hx) :
    h.sec x hx = s x := rfl
namespace Hom
variable [∀ x, Zero (A x)] (s : a.Sec U)
open Classical in
public def extend (x : X) : A x :=
  if h : x ∈ U then s x ⟨h⟩ else 0
@[simp]
theorem extend_of_mem {x : X} (h : x ∈ U) : s.extend x = s x ⟨h⟩ :=
  dif_pos h
@[simp]
theorem extend_of_notMem {x : X} (h : x ∉ U) : s.extend x = 0 :=
  dif_neg h
theorem regOn_extend : a.RegOn U s.extend :=
  Good.regOn (s.good.congr fun _ h => (s.extend_of_mem h.down).symm)
@[simp]
theorem sec_extend : s.regOn_extend.sec = s :=
  Hom.ext (funext fun _ => funext fun h => s.extend_of_mem h.down)
theorem extend_injective : Function.Injective (extend (a := a) (U := U)) := by
  intro s t e
  refine Hom.ext (funext fun x => funext fun h => ?_)
  exact (s.extend_of_mem h.down).symm.trans ((congrFun e x).trans (t.extend_of_mem h.down))
end Hom
section
variable [∀ x, AddCommGroup (A x)] [a.Additive]
@[simp]
theorem Hom.extend_zero : (0 : a.Sec U).extend = 0 := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx]
    rfl
  · exact extend_of_notMem _ hx
@[simp]
theorem Hom.extend_add (s t : a.Sec U) : (s + t).extend = s.extend + t.extend := by
  funext x
  by_cases hx : x ∈ U
  · rw [extend_of_mem _ hx, Pi.add_apply, extend_of_mem _ hx, extend_of_mem _ hx]
    rfl
  · simp [hx]
public def extendAddHom (a : TopSheets A) [a.Additive] (U : Opens X) :
    a.Sec U →+ ∀ x, A x where
  toFun := Hom.extend
  map_zero' := Hom.extend_zero
  map_add' := Hom.extend_add
@[simp] theorem extendAddHom_apply (s : a.Sec U) : a.extendAddHom U s = s.extend := rfl
end
end Extension
section Local
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
variable {s : ∀ x, A x} {x : X} {m : ∀ x, A x → B x}
theorem regAt_of_pull (f : C(Y, X)) (y : Y) (hf : 𝓝 (f y) ≤ Filter.map f (𝓝 y))
    (h : ((TopSite.map f).pullSheets a).RegAt y (fun z => s (f z))) :
    a.RegAt (f y) s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, he⟩ := regAt_pull_iff.mp h
  exact ht.congr (Eventually.filter_mono hf (eventually_map.mpr he))
theorem Map.exists_lift_regAt (hm : a.Map b m) [∀ x, Nonempty (A x)]
    {t : ∀ x, B x} (ht : b.RegAt x t) (v : A x) (hv : m x v = t x) :
    ∃ s, a.RegAt x s ∧ s x = v ∧ ∀ᶠ z in 𝓝 x, m z (s z) = t z := by
  obtain ⟨s, hs, rfl⟩ := a.exists_regAt v
  exact ⟨s, hs, rfl, (hm.regAt hs).eventuallyEq ht hv⟩
theorem Map.reflect_regAt (hm : a.Map b m)
    (hi : ∀ᶠ z in 𝓝 x, Function.Injective (m z))
    (h : b.RegAt x (fun z => m z (s z))) :
    a.RegAt x s := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  obtain ⟨t, ht, -, he⟩ := hm.exists_lift_regAt h (s x) rfl
  exact ht.congr ((hi.and he).mono fun _ hz => hz.1 hz.2)
end Local
end Sheets
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Geo.TopSite.Total ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open CategoryTheory TopologicalSpace Filter Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {a : TopSheets A}
variable {Z : Type*} [TopologicalSpace Z]
public structure Total (a : TopSheets A) where
  base : X
  fiber : A base
public instance (a : TopSheets A) : TopologicalSpace a.Total :=
  ⨆ (U : Opens X) (s : a.Sec U),
    .coinduced (fun x : U => ⟨x, s x ⟨x.property⟩⟩) inferInstance
variable {U : Opens X}
public abbrev graph (a : TopSheets A) (s : (TopSite X).Fam A U) (x : U) : a.Total :=
  ⟨x, s x ⟨x.property⟩⟩
theorem Total.isOpen_iff {W : Set a.Total} :
    IsOpen W ↔ ∀ (U : Opens X) (s : a.Sec U), IsOpen (a.graph s ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
theorem Good.continuous_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    Continuous (a.graph s) :=
  continuous_def.mpr fun _ ho => Total.isOpen_iff.mp ho U (mkSec _ _ h)
theorem Total.continuous_iff {f : a.Total → Z} :
    Continuous f ↔ ∀ (U : Opens X) (s : a.Sec U), Continuous (fun x : U => f (a.graph s x)) := by
  constructor
  · exact fun hf _ s => hf.comp s.good.continuous_graph
  · intro h
    exact continuous_def.mpr fun _ ho => isOpen_iff.mpr fun _ s => ho.preimage (h _ s)
theorem Total.continuous_base (a : TopSheets A) : Continuous (base (a := a)) :=
  continuous_iff.mpr fun _ _ => continuous_subtype_val
theorem mem_range_graph {s : (TopSite X).Fam A U} {z : a.Total} :
    z ∈ Set.range (a.graph s) ↔ ∃ h, s z.base h = z.fiber := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.property⟩, rfl⟩
  · rintro ⟨h, he⟩
    exact ⟨⟨z.base, h.down⟩, congrArg (Total.mk z.base) he⟩
theorem Good.isOpen_range_graph {s : (TopSite X).Fam A U} (h : a.Good s) :
    IsOpen (Set.range (a.graph s)) := by
  refine Total.isOpen_iff.mpr fun V t => ?_
  have e : a.graph t ⁻¹' Set.range (a.graph s) =
      Subtype.val ⁻¹' {x | ∃ hx kx, s x hx = t x kx} := by
    ext x
    rw [Set.mem_preimage, mem_range_graph]
    exact ⟨fun ⟨hx, he⟩ => ⟨hx, ⟨x.property⟩, he⟩,
      fun ⟨hx, _, he⟩ => ⟨hx, he⟩⟩
  rw [e]
  exact (h.isOpen_eq t.good).preimage continuous_subtype_val
theorem Total.exists_sec (z : a.Total) :
    ∃ (U : Opens X) (s : a.Sec U), z ∈ Set.range (a.graph s) := by
  obtain ⟨U, hx, s, hs, he⟩ := a.exists_good z.fiber
  exact ⟨U, mkSec _ _ hs, mem_range_graph.mpr ⟨hx, he⟩⟩
namespace Total
theorem isOpenMap_base (a : TopSheets A) : IsOpenMap (base (a := a)) := by
  intro W ho
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, s, x, rfl⟩ := z.exists_sec
  exact ⟨Subtype.val '' (a.graph s ⁻¹' W), by
      rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hy, rfl⟩,
    U.isOpen.isOpenMap_subtype_val _ (isOpen_iff.mp ho _ s), x, hz, rfl⟩
theorem isLocalHomeomorph_base (a : TopSheets A) : IsLocalHomeomorph (base (a := a)) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨U, s, hz⟩ := z.exists_sec
  have ho := s.good.isOpen_range_graph
  refine ⟨_, ho.mem_nhds hz,
    .of_continuous_injective_isOpenMap ((continuous_base a).comp continuous_subtype_val) ?_
      ((isOpenMap_base a).comp ho.isOpenMap_subtype_val)⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  obtain rfl : x = y := Subtype.ext h
  rfl
end Total
section Lift
variable {p : Z → Y}
public def ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) : TopSheets A where
  Good {U} s := Continuous fun x : U => (e x (s x ⟨x.property⟩)).val
  res i _ h := h.comp (continuous_inclusion i.le)
  locality {U s} h := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨V, hx, i, -, hV⟩ := h x ⟨x.property⟩
    have hi : IsOpenEmbedding (Set.inclusion i.le : V → U) :=
      IsOpenEmbedding.inclusion _ (V.isOpen.preimage continuous_subtype_val)
    exact (hi.continuousAt_iff (x := (⟨x, hx.down⟩ : V))
      (g := fun y : U => (e y (s y ⟨y.property⟩)).val)).mp hV.continuousAt
  exists_good {x} v := by
    obtain ⟨g, hx, rfl⟩ := hp (e x v).val
    have hx' : f x ∈ g.target := (e x v).property ▸ g.map_source hx
    let U : Opens X := ⟨f ⁻¹' g.target, g.open_target.preimage f.continuous⟩
    refine ⟨U, ⟨hx'⟩, fun y hy => (e y).symm ⟨g.symm (f y), g.right_inv hy.down⟩, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply]
      exact g.symm.continuousOn.comp_continuous
        (f.continuous.comp continuous_subtype_val) (fun y : U => y.property)
    · apply (e x).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg g.symm (e x v).property.symm).trans (g.left_inv hx)
  local_eq {U s t} hs ht x hx h := by
    have ho := hp.isLocallyInjective.isOpen_eqLocus hs ht
      (funext fun y => (e y _).property.trans (e y _).property.symm)
    let V : Opens X := ⟨_, U.isOpen.isOpenMap_subtype_val _ ho⟩
    have hV : V ≤ U := by
      rintro _ ⟨z, -, rfl⟩
      exact z.property
    refine ⟨V, ⟨⟨x, hx.down⟩, congrArg (fun b => (e x b).val) h, rfl⟩, hV.hom, rfl, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (e z).injective (Subtype.ext hz)
theorem pull_ofLift (hp : IsLocalHomeomorph p) (f : C(X, Y))
    (e : ∀ x, A x ≃ {z : Z // p z = f x}) {T : Type} [TopologicalSpace T] (g : C(T, X)) :
    (TopSite.map g).pullSheets (ofLift hp f e) =
      ofLift hp (f.comp g) (fun t => e (g t)) := by
  apply eq_of_le
  rw [map_pull_iff_good]
  intro V s h
  change Continuous _ at h
  let i (x : Opens.comap g V) : V := ⟨g x, x.property⟩
  have hi : Continuous i := (g.continuous.comp continuous_subtype_val).subtype_mk _
  exact h.comp hi
public def ofFiber (hp : IsLocalHomeomorph p) :
    TopSheets (fun y => {z : Z // p z = y}) :=
  ofLift hp (ContinuousMap.id Y) (fun _ => Equiv.refl _)
public def totalFiberEquiv (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ Z where
  toFun z := z.fiber.val
  invFun z := ⟨p z, ⟨z, rfl⟩⟩
  left_inv := by rintro ⟨_, z, rfl⟩; rfl
  right_inv _ := rfl
public def totalFiber (hp : IsLocalHomeomorph p) : (ofFiber hp).Total ≃ₜ Z :=
  have hc : Continuous (totalFiberEquiv hp) :=
    Total.continuous_iff.mpr fun _ s => s.good
  have hl : IsLocalHomeomorph (p ∘ totalFiberEquiv hp) := by
    rw [show p ∘ totalFiberEquiv hp = Total.base from funext fun z => z.fiber.property]
    exact Total.isLocalHomeomorph_base _
  (totalFiberEquiv hp).toHomeomorphOfContinuousOpen hc (hl.of_comp hp hc).isOpenMap
@[simp] theorem totalFiber_apply (hp : IsLocalHomeomorph p) (z) :
    totalFiber hp z = z.fiber.val := rfl
@[simp] theorem totalFiber_symm_apply (hp : IsLocalHomeomorph p) (z) :
    (totalFiber hp).symm z = ⟨p z, ⟨z, rfl⟩⟩ := rfl
end Lift
public def Total.fiberEquiv (a : TopSheets A) (x : X) :
    A x ≃ {z : a.Total // z.base = x} where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := z.property ▸ z.val.fiber
  left_inv _ := rfl
  right_inv := by rintro ⟨z, rfl⟩; rfl
theorem ofLift_total (a : TopSheets A) :
    ofLift (Total.isLocalHomeomorph_base a) (ContinuousMap.id X) (Total.fiberEquiv a) = a :=
  Eq.symm <| eq_of_le fun _ _ hs => hs.continuous_graph
theorem good_iff_continuous_graph {s : (TopSite X).Fam A U} :
    a.Good s ↔ Continuous (a.graph s) :=
  Iff.of_eq (congrArg (fun b => b.Good s) (ofLift_total a).symm)
theorem global_iff_continuous {s : ∀ x, A x} :
    a.Global s ↔ Continuous (fun x => (⟨x, s x⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => good_iff_continuous_graph.mpr (h.comp continuous_subtype_val)⟩
  let i (x : X) : (⊤ : Opens X) := ⟨x, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact (h ⊤).continuous_graph.comp hi
theorem regAt_iff_continuousAt {s : ∀ x, A x} {x : X} :
    a.RegAt x s ↔ ContinuousAt (fun y => (⟨y, s y⟩ : a.Total)) x := by
  constructor
  · rintro ⟨V, hx, h⟩
    exact (V.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (⟨x, hx⟩ : V))).mp h.continuous_graph.continuousAt
  · intro h
    let : ∀ y, Nonempty (A y) := fun y => ⟨s y⟩
    obtain ⟨t, ⟨V, hx, ht⟩, he⟩ := a.exists_regAt (s x)
    refine (show a.RegAt x t from ⟨V, hx, ht⟩).congr ?_
    filter_upwards [h.preimage_mem_nhds (ht.isOpen_range_graph.mem_nhds
      (mem_range_graph.mpr ⟨⟨hx⟩, he⟩))] with y hy
    obtain ⟨_, e⟩ := mem_range_graph.mp hy
    exact e
section Map
variable {B : X → Type*} {b : TopSheets B}
public def Total.map (f : ∀ x, A x → B x) (z : a.Total) : b.Total :=
  ⟨z.base, f z.base z.fiber⟩
theorem map_iff_continuous {f : ∀ x, A x → B x} :
    a.Map b f ↔ Continuous (Total.map f : a.Total → b.Total) := by
  refine ⟨fun h => Total.continuous_iff.mpr fun _ s => (h s.good).continuous_graph, ?_⟩
  exact fun hf _ _ h => good_iff_continuous_graph.mpr (hf.comp h.continuous_graph)
theorem Map.isLocalHomeomorph {f : ∀ x, A x → B x} (hf : a.Map b f) :
    IsLocalHomeomorph (Total.map f : a.Total → b.Total) :=
  IsLocalHomeomorph.of_comp (g := Total.base) (Total.isLocalHomeomorph_base a)
    (Total.isLocalHomeomorph_base b) (map_iff_continuous.mp hf)
end Map
section Pull
variable (f : C(Y, X))
theorem pull_eq_ofLift (a : TopSheets A) :
    (TopSite.map f).pullSheets a =
      ofLift (Total.isLocalHomeomorph_base a) f (fun y => Total.fiberEquiv a (f y)) := by
  conv_lhs => rw [← ofLift_total a]
  exact pull_ofLift _ _ _ _
theorem good_pull_iff_continuous {V : Opens Y}
    {s : (TopSite Y).Fam (fun y => A (f y)) V} :
    ((TopSite.map f).pullSheets a).Good s ↔
      Continuous (fun y : V => (⟨f y, s y ⟨y.property⟩⟩ : a.Total)) := by
  rw [pull_eq_ofLift]
  rfl
theorem global_pull_iff_continuous {s : ∀ y, A (f y)} :
    ((TopSite.map f).pullSheets a).Global s ↔
      Continuous (fun y => (⟨f y, s y⟩ : a.Total)) := by
  refine ⟨fun h => ?_, fun h V => (good_pull_iff_continuous f).mpr
    (h.comp continuous_subtype_val)⟩
  let i (y : Y) : (⊤ : Opens Y) := ⟨y, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  exact ((good_pull_iff_continuous f).mp (h ⊤)).comp hi
namespace Total
public def pullProj (z : ((TopSite.map f).pullSheets a).Total) : a.Total :=
  ⟨f z.base, z.fiber⟩
theorem continuous_pullProj :
    Continuous (pullProj f (a := a)) :=
  continuous_iff.mpr fun _ s => (good_pull_iff_continuous f).mp s.good
theorem ext_pull {z z' : ((TopSite.map f).pullSheets a).Total}
    (h : z.base = z'.base) (h' : pullProj f z = pullProj f z') : z = z' := by
  rcases z with ⟨y, v⟩
  rcases z' with ⟨y', v'⟩
  change y = y' at h
  subst y'
  obtain rfl := eq_of_heq (Total.mk.inj h').2
  rfl
theorem tendsto_pull_iff {ι : Type*} {l : Filter ι}
    {s : ι → ((TopSite.map f).pullSheets a).Total} {z} :
    Tendsto s l (𝓝 z) ↔
      Tendsto (fun i => (s i).base) l (𝓝 z.base) ∧
      Tendsto (fun i => pullProj f (s i)) l (𝓝 (pullProj f z)) := by
  refine ⟨fun h => ⟨((continuous_base _).tendsto _).comp h,
    ((continuous_pullProj f).tendsto _).comp h⟩, ?_⟩
  rintro ⟨hb, hp⟩ W hW
  obtain ⟨V, hVW, hV, hz⟩ := mem_nhds_iff.mp hW
  obtain ⟨O, hO, hz', hi⟩ := (isLocalHomeomorph_base a).isLocallyInjective (pullProj f z)
  have hopen := isOpenMap_base _ _ (hV.inter (hO.preimage (continuous_pullProj f)))
  change s ⁻¹' W ∈ l
  filter_upwards [hb.eventually (hopen.mem_nhds ⟨z, ⟨hz, hz'⟩, rfl⟩),
    hp.eventually (hO.mem_nhds hz')]
  rintro i ⟨t, ⟨ht, ht'⟩, he⟩ h
  have : t = s i := ext_pull f he (hi ht' h (congrArg f he))
  exact hVW (this ▸ ht)
theorem continuous_pull_iff {s : Z → ((TopSite.map f).pullSheets a).Total} :
    Continuous s ↔ Continuous (fun z => (s z).base) ∧ Continuous (fun z => pullProj f (s z)) := by
  simp only [continuous_iff_continuousAt, ContinuousAt]
  rw [← forall_and]
  exact forall_congr' fun _ => tendsto_pull_iff f
public def pullHomeomorph (a : TopSheets A) :
    ((TopSite.map f).pullSheets a).Total ≃ₜ {p : Y × a.Total // f p.1 = p.2.base} where
  toFun z := ⟨(z.base, pullProj f z), rfl⟩
  invFun p := ⟨p.val.1, show A (f p.val.1) from p.property.symm ▸ p.val.2.fiber⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨y, x, v⟩, e⟩; change f y = x at e; subst x; rfl
  continuous_toFun := ((continuous_base _).prodMk (continuous_pullProj f)).subtype_mk _
  continuous_invFun := by
    refine (continuous_pull_iff f).mpr ⟨continuous_subtype_val.fst,
      continuous_subtype_val.snd.congr ?_⟩
    rintro ⟨⟨y, x, v⟩, e⟩
    change f y = x at e
    subst x
    rfl
end Total
end Pull
end OAI.NumberTheory.Transcendence.Sheets
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Deep.Lisse.TopPath ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}
namespace Sheets
section Covering
variable {U : Opens X} {ι : Type*}
public def Frame.homeo [TopologicalSpace ι] [DiscreteTopology ι] (e : a.Frame U ι) :
    (Total.base (a := a) ⁻¹' (U : Set X)) ≃ₜ U × ι where
  toFun z := (⟨z.1.base, z.2⟩, (e z.1.base ⟨z.2⟩).symm z.1.fiber)
  invFun p := ⟨⟨p.1, e p.1 ⟨p.1.prop⟩ p.2⟩, p.1.prop⟩
  left_inv := by intro z; simp
  right_inv := by intro p; simp
  continuous_invFun := continuous_prod_of_discrete_right.mpr fun i =>
    (e.good i).continuous_graph.subtype_mk _
  continuous_toFun := by
    refine (((Total.continuous_base a).comp continuous_subtype_val).subtype_mk _).prodMk ?_
    apply IsLocallyConstant.continuous
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro i
    convert (e.good i).isOpen_range_graph.preimage continuous_subtype_val using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_range_graph, Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨⟨z.prop⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
theorem IsLocal.covering (ha : a.IsLocal) :
    IsCoveringMap (Total.base (a := a)) := by
  intro x
  obtain ⟨U, hx, e, -⟩ := ha.frame x
  let : TopologicalSpace (A x) := ⊥
  have : DiscreteTopology (A x) := ⟨rfl⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := A x)
    ⟨this, U, hx.down, U.isOpen, U.isOpen.preimage (Total.continuous_base _), e.homeo, fun _ => rfl⟩
theorem isLocal_ofFiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p) :
    (ofFiber hp.isLocalHomeomorph).IsLocal := by
  intro x
  obtain ⟨-, U, hx, ho, -, e, he⟩ := hp x
  have hs z : p (e.symm z) = z.1 := by rw [← he, e.apply_symm_apply]
  exact ⟨⟨U, ho⟩, ⟨hx⟩, fun y hy =>
    { toFun := fun z => ⟨e.symm (⟨y, hy.down⟩, z), hs _⟩
      invFun := fun z => (e ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩).2
      left_inv := by intro; simp
      right_inv := by
        intro z
        let z' : p ⁻¹' U := ⟨z, show p z ∈ U by rw [z.prop]; exact hy.down⟩
        have : (e z').1 = ⟨y, hy.down⟩ := Subtype.ext ((he z').trans z.prop)
        apply Subtype.ext
        change (e.symm (_, (e z').2)).val = z'.val
        rw [← this, Prod.mk.eta, e.symm_apply_apply] },
    fun z => continuous_subtype_val.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
theorem isLocal_iff : a.IsLocal ↔ IsCoveringMap (Total.base (a := a)) := by
  refine ⟨IsLocal.covering, fun h => (isLocal_ofFiber h).of_map
    (fun x => (Total.fiberEquiv a x).symm) ?_⟩
  intro U s hs
  rw [good_iff_continuous_graph]
  change Continuous _ at hs
  refine hs.congr fun x => ?_
  exact congrArg Subtype.val ((Total.fiberEquiv a x).apply_symm_apply _).symm
end Covering
namespace IsLocal
open scoped unitInterval
variable {x y z : X}
public def tr (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : A x ≃ A y :=
  (Total.fiberEquiv a x).trans
    ((Equiv.ofBijective _ (ha.covering.monodromy_bijective g)).trans (Total.fiberEquiv a y).symm)
theorem tr_eq (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) (v : A x) :
    Total.fiberEquiv a y (ha.tr g v) = ha.covering.monodromy g (Total.fiberEquiv a x v) :=
  (Total.fiberEquiv a y).apply_symm_apply _
@[simp]
theorem tr_refl (ha : a.IsLocal) (x : X) : ha.tr (.refl x) = .refl _ := by
  ext
  apply (Total.fiberEquiv a x).injective
  rw [tr_eq, ha.covering.monodromy_refl]
  rfl
@[simp]
theorem tr_trans (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) (h : (Path.Homotopic.Quotient) y z) :
    ha.tr (g.trans h) = (ha.tr g).trans (ha.tr h) := by
  ext
  apply (Total.fiberEquiv a z).injective
  erw [Equiv.trans_apply, tr_eq, tr_eq, tr_eq, ha.covering.monodromy_trans_apply] <;> exact ha
@[simp]
theorem tr_symm (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : ha.tr g.symm = (ha.tr g).symm := by
  ext
  apply (ha.tr g).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← tr_trans]
  simp
theorem tr_iff (ha : a.IsLocal) {g : Path x y} {v : A x} {w : A y} :
    ha.tr (.mk g) v = w ↔
      ∃ l : I → a.Total, Continuous l ∧ (∀ t, (l t).base = g t) ∧
        l 0 = ⟨x, v⟩ ∧ l 1 = ⟨y, w⟩ := by
  rw [← (Total.fiberEquiv a y).injective.eq_iff, Subtype.ext_iff, tr_eq]
  refine (exists_eq_left (a' := ⇑(ha.covering.liftPath g ⟨x,v⟩ g.source))
    (p := fun l => l 1 = ⟨y, w⟩)).symm.trans ?_
  exact exists_congr fun l => by rw [IsCoveringMap.eq_liftPath_iff, and_assoc, and_assoc, funext_iff]; rfl
theorem tr_map (ha : a.IsLocal) (hb : b.IsLocal)
    {f : ∀ x, A x → B x} (hf : a.Map b f)
    (g : (Path.Homotopic.Quotient) x y) (v : A x) : hb.tr g (f x v) = f y (ha.tr g v) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  obtain ⟨l, hl, he, h0, h1⟩ := ha.tr_iff.mp (Eq.refl (ha.tr (.mk g) v))
  exact hb.tr_iff.mpr ⟨_, (map_iff_continuous.mp hf).comp hl, he,
    congrArg (Total.map f) h0, congrArg (Total.map f) h1⟩
theorem tr_pull {x y : Y} (ha : a.IsLocal) (f : C(Y, X))
    (h : ((TopSite.map f).pullSheets a).IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    h.tr g = ha.tr (g.map f) := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  ext v
  obtain ⟨l, hl, he, h0, h1⟩ := h.tr_iff.mp (Eq.refl (h.tr (.mk g) v))
  refine (ha.tr_iff.mpr ?_).symm
  exact ⟨_, (Total.continuous_pullProj f).comp hl, fun t => congrArg f (he t),
    congrArg (Total.pullProj f) h0, congrArg (Total.pullProj f) h1⟩
theorem tr_global (ha : a.IsLocal) {s : ∀ x, A x} (hs : a.Global s)
    (g : (Path.Homotopic.Quotient) x y) : ha.tr g (s x) = s y := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact ha.tr_iff.mpr ⟨_, (global_iff_continuous.mp hs).comp g.continuous, fun _ => rfl,
    by rw [Function.comp_apply, g.source], by rw [Function.comp_apply, g.target]⟩
theorem tr_good (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U} (hs : a.Good s)
    (g : Path x y) (hg : ∀ t, g t ∈ U) (hx hy) : ha.tr (.mk g) (s x hx) = s y hy := by
  exact ha.tr_iff.mpr ⟨_, hs.continuous_graph.comp (g.continuous.subtype_mk hg), fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0, hg 0⟩ : U) = ⟨x, hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1, hg 1⟩ : U) = ⟨y, hy.down⟩ from Subtype.ext g.target)⟩
theorem tr_of_fiber {Z : Type*} [TopologicalSpace Z] {p : Z → X} (hp : IsCoveringMap p)
    (g : (Path.Homotopic.Quotient) x y) (v : {z // p z = x}) :
    (isLocal_ofFiber hp).tr g v = hp.monodromy g v := by
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  apply ((isLocal_ofFiber hp).tr_iff).mpr
  refine ⟨_, (totalFiber hp.isLocalHomeomorph).symm.continuous.comp
    (hp.liftPath g v (g.source.trans v.prop.symm)).continuous,
    congr_fun (hp.liftPath_lifts ..), ?_, ?_⟩ <;>
    rw [Function.comp_apply, Homeomorph.symm_apply_eq]
  · exact hp.liftPath_zero ..
  · rfl
variable {ι : Type*} [Finite ι] {D : ι → X → Type*} {d : ∀ i, TopSheets (D i)}
  {C : X → Type*} {c : TopSheets C}
theorem tr_prod (ha : a.IsLocal) (hb : b.IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    (ha.prod hb).tr g = (ha.tr g).prodCongr (hb.tr g) := by
  ext v : 1
  exact Prod.ext ((ha.prod hb).tr_map ha (map_fst a b) g v).symm
    ((ha.prod hb).tr_map hb (map_snd a b) g v).symm
theorem tr_pi (hd : ∀ i, (d i).IsLocal) (g : (Path.Homotopic.Quotient) x y) :
    (IsLocal.pi hd).tr g = Equiv.piCongrRight (fun i => (hd i).tr g) := by
  ext v i
  exact ((IsLocal.pi hd).tr_map (hd i) (map_eval d i) g v).symm
theorem tr_map₂ (ha : a.IsLocal) (hb : b.IsLocal) (hc : c.IsLocal)
    {f : ∀ r, A r → B r → C r} (hf : a.Map₂ b c f) (g : (Path.Homotopic.Quotient) x y) (v : A x) (w : B x) :
    hc.tr g (f x v w) = f y (ha.tr g v) (hb.tr g w) := by
  simpa [tr_prod ha hb] using (ha.prod hb).tr_map hc hf.uncurry g (v, w)
variable [∀ x, AddCommGroup (A x)] [hadd : a.Additive] in
public def trAdd (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : A x ≃+ A y :=
  ⟨ha.tr g, ha.tr_map₂ ha ha hadd.add g⟩
@[simp] theorem trAdd_toEquiv [∀ x, AddCommGroup (A x)] [a.Additive]
    (ha : a.IsLocal) (g : (Path.Homotopic.Quotient) x y) : (ha.trAdd g).toEquiv = ha.tr g := rfl
theorem tr_congr {a' : TopSheets A} (e : a = a') (ha : a.IsLocal) (ha' : a'.IsLocal)
    (g : (Path.Homotopic.Quotient) x y) : ha.tr g = ha'.tr g := by subst a'; rfl
variable [LocallyPathConnectedSpace X]
theorem good_of_tr (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U}
    (hs : ∀ (x y : X) (g : Path x y), (∀ t, g t ∈ U) → ∀ hx hy,
      ha.tr (.mk g) (s x hx) = s y hy) :
    a.Good s := by
  refine a.locality fun x hx => ?_
  obtain ⟨V, y, i, rfl, t, ht, eq⟩ := a.exists_good_over hx (s x hx)
  let W : Opens X := ⟨pathComponentIn (V : Set X) x, V.isOpen.pathComponentIn x⟩
  have e : W ≤ V := pathComponentIn_subset ..
  refine ⟨W, ⟨mem_pathComponentIn_self y.down⟩, (e.trans i.le).hom, rfl,
    (ht.res e.hom).congr fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := hz.down
  rw [← ha.tr_good ht g hg y, eq, hs _ _ _ (fun t => i.le (hg t))]
theorem global_of_tr (ha : a.IsLocal) {s : ∀ x, A x}
    (hs : ∀ (x y : X) (g : (Path.Homotopic.Quotient) x y), ha.tr g (s x) = s y) :
    a.Global s :=
  fun _ => ha.good_of_tr fun x y _ _ _ _ => hs x y _
theorem map_of_tr (ha : a.IsLocal) (hb : b.IsLocal) {f : ∀ x, A x → B x}
    (hf : ∀ (x y : X) (g : (Path.Homotopic.Quotient) x y) v, hb.tr g (f x v) = f y (ha.tr g v)) :
    a.Map b f :=
  fun _ _ h => hb.good_of_tr fun x y g hg hx hy =>
    (hf x y _ _).trans (congrArg _ (ha.tr_good h g hg hx hy))
end IsLocal
end Sheets
namespace TopSite
variable {x y z : X}
public def finitePath (g : (Path.Homotopic.Quotient) x y) : (TopSite X).FPath x y where
  test t := t.isLocal.tr g
  natural {s t} f v := s.isLocal.tr_map t.isLocal f.map g v
@[simp]
theorem finitePath_tr (g : (Path.Homotopic.Quotient) x y) (ha : a.Lisse) :
    (finitePath g).tr ha = ha.isLocal.tr g := by
  ext v
  apply (ha.model.equiv y).injective
  simp only [Site.FPath.tr, finitePath, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ha.isLocal.tr_map _ ha.model.to_map g v
@[simp]
theorem finitePath_refl (x : X) : finitePath (.refl x) = .refl _ := by apply Site.FPath.ext; intros; simp
@[simp]
theorem finitePath_symm (g : (Path.Homotopic.Quotient) x y) : finitePath g.symm = (finitePath g).symm := by apply Site.FPath.ext; intros; simp
theorem finitePath_trans (g : (Path.Homotopic.Quotient) x y) (h : (Path.Homotopic.Quotient) y z) :
    finitePath (g.trans h) = (finitePath g).trans (finitePath h) := by apply Site.FPath.ext; intros; simp
theorem send_finitePath (g : (Path.Homotopic.Quotient) x y) (f : C(X, Y)) :
    (map f).sendPath (finitePath g) = finitePath (g.map f) := by
  apply Site.FPath.ext
  intro _ _ hb
  erw [Geom.sendPath_tr, finitePath_tr, finitePath_tr]
  exact hb.isLocal.tr_pull f _ g
end TopSite
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Filter Topology Function Set
namespace Analytic
theorem CManifold.slc (X : Type*) [TopologicalSpace X] [Plots X] [CManifold X] :
    StronglyLocallyContractibleSpace X :=
  .of_bases basis_contractible fun _ _ h => h.2.2
end Analytic
namespace Curves
universe u
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {F : X → Type u} {F' : X → Type*}
namespace PathAction
public def ofSheaf {f : TopSheets F} (h : f.IsLocal) : PathAction F where
  act := h.tr
  act_trans _ _ _ := by rw [h.tr_trans]; rfl
@[simp] theorem act_ofSheaf {f : TopSheets F} (h : f.IsLocal) (p : πpath x y) :
    (ofSheaf h).act p = h.tr p := rfl
public def iso_ofSheaf {f : TopSheets F} (h : f.IsLocal) :
    (ofSheaf h).Iso (Covering.action h.covering) where
  e := Sheets.Total.fiberEquiv f
  commutes p a := (h.tr_eq p a).symm
theorem map_ofSheaf {f : TopSheets F} {f' : TopSheets F'}
    (h : f.IsLocal) (h' : f'.IsLocal) {g : ∀ x, F x → F' x} (hg : f.Map f' g) :
    (ofSheaf h).Map (ofSheaf h') g :=
  fun _ _ => h.tr_map h' hg
theorem map_ofSheaf_iff [LocallyPathConnectedSpace X]
    {f : TopSheets F} {f' : TopSheets F'}
    (h : f.IsLocal) (h' : f'.IsLocal) {g : ∀ x, F x → F' x} :
    (ofSheaf h).Map (ofSheaf h') g ↔ f.Map f' g :=
  ⟨fun k => h.map_of_tr h' (fun _ _ p => k p), map_ofSheaf h h'⟩
end PathAction
public structure FrameAtlas (F : X → Type u) (I : Type*) where
  patch : I → Set X
  isOpen : ∀ i, IsOpen (patch i)
  covers : ∀ x, ∃ i, x ∈ patch i
  label : I → Type u
  val : ∀ i x, x ∈ patch i → (label i ≃ F x)
  compat : ∀ i j v w x hi hj, val i x hi v = val j x hj w →
    ∀ᶠ y in 𝓝 x, ∀ hi hj, val i y hi v = val j y hj w
namespace FrameAtlas
variable {I : Type*} (A : FrameAtlas F I)
public def patchOpen (i : I) : Opens X := ⟨A.patch i, A.isOpen i⟩
public def basis : Sheets.Basis (S := TopSite X) F where
  Basic {U} s := ∃ (i : I) (v : A.label i) (h : U ≤ A.patchOpen i),
    s = fun x hx => A.val i x (h hx.down) v
  res f := by
    rintro _ ⟨i, v, h, rfl⟩
    exact ⟨i, v, f.le.trans h, rfl⟩
  exists_basic {x} f := by
    obtain ⟨i, h⟩ := A.covers x
    obtain ⟨v, rfl⟩ := (A.val i x h).surjective f
    exact ⟨A.patchOpen i, ⟨h⟩, _, ⟨i, v, le_rfl, rfl⟩, rfl⟩
  local_eq {U} := by
    rintro _ _ ⟨i, v, h, rfl⟩ ⟨j, w, k, rfl⟩ x hx e
    obtain ⟨V, hV, p⟩ := TopSite.exists_open_forall (A.compat i j v w x _ _ e)
    exact ⟨U ⊓ V, ⟨hx.down, hV⟩, inf_le_left.hom, rfl,
      fun y hy => p y hy.down.2 _ _⟩
public def sheaf : TopSheets F := A.basis.generate
public def frame (i : I) : A.sheaf.Frame (A.patchOpen i) (A.label i) where
  equiv x h := A.val i x h.down
  good v := A.basis.good ⟨i, v, le_rfl, rfl⟩
theorem isLocal : A.sheaf.IsLocal := .of_frames (fun x => by
  obtain ⟨i, h⟩ := A.covers x
  exact ⟨A.patchOpen i, ⟨h⟩, _, ⟨A.frame i⟩⟩)
public def action : PathAction F := .ofSheaf A.isLocal
theorem act_val (i : I) (p : Path x y) (hp : range p ⊆ A.patch i) (v : A.label i) :
    A.action.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
      A.val i y (hp p.target_mem_range) v :=
  A.isLocal.tr_good ((A.frame i).good v) p (fun _ => hp (mem_range_self _))
    ⟨hp p.source_mem_range⟩ ⟨hp p.target_mem_range⟩
theorem action_unique (T : PathAction F)
    (h : ∀ i x y (p : Path x y) (hp : range p ⊆ A.patch i) v,
      T.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
        A.val i y (hp p.target_mem_range) v) : A.action = T := by
  have : ∀ x y (p : πpath x y) a, A.action.act p a = T.act p a := by
    apply path_induction
    · intro x y z p q hp hq a
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hx⟩ := A.covers x
      refine ⟨_, (A.isOpen i).mem_nhds hx, ?_⟩
      intro y z p hp a
      obtain ⟨v, rfl⟩ := (A.val i y (hp p.source_mem_range)).surjective a
      rw [A.act_val i p hp, h i y z p hp]
  apply PathAction.ext; funext x y p; ext a; apply this
end FrameAtlas
namespace PathAction
variable (T : PathAction F)
public def Trivializes (s : Set X) (x : X) (e : ∀ y ∈ s, F x ≃ F y) : Prop :=
  ∀ y z (p : Path y z) (hp : range p ⊆ s) a,
    T.act (.mk p) (e y (hp p.source_mem_range) a) = e z (hp p.target_mem_range) a
theorem exists_trivializes {s : Set X} (hs : IsSimplyConnected s) (hx : x ∈ s) :
    ∃ e, T.Trivializes s x e := by
  choose p hp using hs.isPathConnected.joinedIn x hx
  refine ⟨fun y hy => T.act (.mk (p y hy)), ?_⟩
  intro y z q hq a
  rw [← T.act_trans, ← Path.Homotopic.Quotient.mk_trans]
  have eq := @path_class_eq _ _ s hs x z ((p y (hq q.source_mem_range)).trans q)
    (p z (hq q.target_mem_range)) (by
      rw [Path.trans_range]
      exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _))
  rw [eq]
public def LocallyTrivial : Prop :=
  ∀ x, ∃ s, IsOpen s ∧ x ∈ s ∧ ∃ e, T.Trivializes s x e
theorem locallyTrivial [StronglyLocallyContractibleSpace X] : T.LocallyTrivial := by
  intro x
  obtain ⟨s, ⟨hs, h⟩, -⟩ := (contractible_basis x).mem_iff.mp univ_mem
  obtain ⟨e, he⟩ := T.exists_trivializes (by change SimplyConnectedSpace s; infer_instance)
    (mem_of_mem_nhds hs)
  exact ⟨interior s, isOpen_interior, mem_interior_iff_mem_nhds.mpr hs,
    fun y hy => e y (interior_subset hy), fun y z p hp => he _ _ p (hp.trans interior_subset)⟩
theorem LocallyTrivial.realize [LocallyPathConnectedSpace X] {T : PathAction F}
    (h : T.LocallyTrivial) : ∃ (f : TopSheets F) (hf : f.IsLocal), ofSheaf hf = T := by
  choose p po pc e he using h
  let A : FrameAtlas F X := {
    patch := p
    isOpen := po
    covers x := ⟨x, pc x⟩
    label := F
    val := e
    compat := by
      intro i j a b x hi hj eq
      have nh : pathComponentIn (p i ∩ p j) x ∈ 𝓝 x :=
        (((po i).inter (po j)).pathComponentIn x).mem_nhds
          (mem_pathComponentIn_self ⟨hi, hj⟩)
      filter_upwards [nh] with y hy
      intro hi' hj'
      obtain ⟨q, hq⟩ := hy
      rw [← he i x y q (range_subset_iff.mpr (fun t => (hq t).1)),
        ← he j x y q (range_subset_iff.mpr (fun t => (hq t).2)), eq] }
  exact ⟨_, A.isLocal, A.action_unique T he⟩
theorem locallyTrivial_ofSheaf {f : TopSheets F} (h : f.IsLocal) :
    (ofSheaf h).LocallyTrivial := by
  intro x
  obtain ⟨U, hx, e, -⟩ := h.frame x
  exact ⟨U, U.isOpen, hx.down, fun y hy => e y ⟨hy⟩, fun _ _ p hp a =>
    h.tr_good (e.good a) p (fun _ => hp (mem_range_self _)) _ _⟩
theorem unique_ofSheaf [LocallyPathConnectedSpace X] {f f' : TopSheets F}
    (h : f.IsLocal) (h' : f'.IsLocal) (he : ofSheaf h = ofSheaf h') : f = f' := by
  have m₁ : f.Map f' (fun _ => id) := (map_ofSheaf_iff h h').mp
    (by rw [he]; intro _ _ _ _; rfl)
  have m₂ : f'.Map f (fun _ => id) := (map_ofSheaf_iff h' h).mp
    (by rw [he]; intro _ _ _ _; rfl)
  exact Sheets.ext fun _ _ => ⟨fun hs => m₁ hs, fun hs => m₂ hs⟩
variable [StronglyLocallyContractibleSpace X]
theorem exists_isLocal : ∃ (f : TopSheets F) (hf : f.IsLocal), ofSheaf hf = T :=
  T.locallyTrivial.realize
public def sheafEquiv : PathAction F ≃ {f : TopSheets F // f.IsLocal} :=
  .symm (Equiv.ofBijective (fun f => ofSheaf f.property)
    ⟨fun _ _ h => Subtype.ext (unique_ofSheaf _ _ h), fun T => by
      obtain ⟨_, h, rfl⟩ := T.exists_isLocal
      exact ⟨⟨_, h⟩, rfl⟩⟩)
theorem exists_covering :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (hp : IsCoveringMap p),
      Nonempty (T.Iso (Covering.action hp)) := by
  obtain ⟨_, h, rfl⟩ := T.exists_isLocal
  exact ⟨_, _, _, _, ⟨iso_ofSheaf h⟩⟩
theorem exists_lisse [∀ x, Finite (F x)] :
    ∃ (f : TopSheets F) (hf : f.Lisse), ofSheaf hf.isLocal = T := by
  obtain ⟨_, h, rfl⟩ := T.exists_isLocal
  exact ⟨_, ⟨h, inferInstance⟩, rfl⟩
theorem exists_finCovering {F : X → Type} [∀ x, Finite (F x)] (T : PathAction F) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → X) (hp : FinCovering p),
      Nonempty (T.Iso (Covering.action hp.covering)) := by
  obtain ⟨E, t, p, h, ⟨i⟩⟩ := T.exists_covering
  exact ⟨E, t, p, ⟨h, fun x => Finite.of_equiv _ (i.e x)⟩, ⟨i⟩⟩
end PathAction
namespace ProPath
open PathAction
public def sitePath (p : ProPath x y) : (TopSite X).FPath x y where
  test t := (ofSheaf t.isLocal).proAct p
  natural f := (map_ofSheaf _ _ f.map).proAct p
@[simp] theorem sitePath_of (γ : πpath x y) :
    (of γ).sitePath = TopSite.finitePath γ := by
  exact Site.FPath.test_ext fun t => (ofSheaf t.isLocal).proAct_of γ
theorem continuous_sitePath : Continuous (sitePath (x := x) (y := y)) :=
  Site.FPath.continuous_of_test fun t => (ofSheaf t.isLocal).isLocallyConstant_proAct
@[simp] theorem sitePath_trans (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).sitePath = p.sitePath.trans q.sitePath :=
  Site.FPath.test_ext fun t => Equiv.ext ((ofSheaf t.isLocal).proAct_trans p q)
@[simp] theorem sitePath_refl (x : X) : (refl x).sitePath = Site.FPath.refl (S := TopSite X) x := by
  rw [←of_refl, sitePath_of, TopSite.finitePath_refl]
@[simp] theorem sitePath_symm (p : ProPath x y) :
    p.symm.sitePath = p.sitePath.symm :=
  Site.FPath.test_ext fun t => (ofSheaf t.isLocal).proAct_symm p
theorem sitePath_map (p : ProPath x y) (f : C(X, Y)) :
    (p.map f).sitePath = (TopSite.map f).sendPath p.sitePath := by
  induction p using ProPath.induction
  · exact isClosed_eq (continuous_sitePath.comp (continuous_map f))
      ((TopSite.map f).continuous_sendPath.comp continuous_sitePath)
  · rw [map_of, sitePath_of, sitePath_of, TopSite.send_finitePath]
theorem sitePath_tr {F : X → Type} {f : TopSheets F} (h : f.Lisse) (p : ProPath x y) :
    letI := h.finite
    p.sitePath.tr h = (ofSheaf h.isLocal).proAct p := by
  let := h.finite
  let : TopologicalSpace (F x ≃ F y) := ⊥
  have : DiscreteTopology (F x ≃ F y) := ⟨rfl⟩
  induction p using ProPath.induction
  · exact isClosed_eq ((Site.FPath.locallyConstant_tr h).continuous.comp continuous_sitePath)
      (ofSheaf h.isLocal).isLocallyConstant_proAct.continuous
  · rw [sitePath_of, TopSite.finitePath_tr, proAct_of]; rfl
theorem sitePath_injective [StronglyLocallyContractibleSpace X] :
    Injective (sitePath (x := x) (y := y)) := by
  intro p q eq
  apply ProPath.ext
  intro A _ T a
  obtain ⟨_, h, rfl⟩ := T.exists_lisse
  rw [← sitePath_tr h, ← sitePath_tr h, eq]
end ProPath
end Curves
namespace TopSite
open Curves
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x y : X}
theorem exists_path_tr {F : X → Type*} {f : TopSheets F} (h : f.Lisse)
    (g : (TopSite X).FPath x y) (a : F x) :
    ∃ p : πpath x y, h.isLocal.tr p a = g.tr h a := by
  let orbit z b := ∃ p : πpath x z, h.isLocal.tr p a = b
  have stable {z w : X} (p : πpath z w) {b} (hb : orbit z b) :
      orbit w (h.isLocal.tr p b) := by
    obtain ⟨q, rfl⟩ := hb
    exact ⟨q.trans p, by rw [h.isLocal.tr_trans, Equiv.trans_apply]⟩
  have c := Sheets.lisse_const (TopSite X) Prop
  have m : f.Map (Sheets.const _ Prop) orbit := by
    apply h.isLocal.map_of_tr c.isLocal
    intro z w p b
    rw [c.isLocal.tr_global (Sheets.global_const _ (orbit z b))]
    exact propext ⟨stable p, fun hb => by simpa using stable p.symm hb⟩
  change orbit y (g.tr h a)
  rw [← g.tr_map h c m, Site.FPath.tr_const, Equiv.refl_apply]
  exact ⟨.refl _, by simp⟩
theorem denseRange_finitePath :
    DenseRange (finitePath (x := x) (y := y)) := by
  intro g
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨t, v, k⟩ := g.nhds_basis h
  obtain ⟨p, hp⟩ := exists_path_tr t.lisse g v
  exact ⟨_, k _ (by rw [finitePath_tr, hp]), p, rfl⟩
end TopSite
namespace Curves.ProPath
variable {X : Type} [TopologicalSpace X] {x y : X}
theorem sitePath_surjective [LocallyPathConnectedSpace X] :
    Surjective (sitePath (x := x) (y := y)) := by
  intro g
  exact closure_minimal (s := range TopSite.finitePath)
    (by rintro _ ⟨p, rfl⟩; exact ⟨_, sitePath_of p⟩)
    (isCompact_range continuous_sitePath).isClosed (TopSite.denseRange_finitePath g)
variable [StronglyLocallyContractibleSpace X]
public def siteEquiv (x y : X) : ProPath x y ≃ₜ (TopSite X).FPath x y :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _
    ⟨sitePath_injective, sitePath_surjective⟩) continuous_sitePath
@[simp] theorem siteEquiv_apply (p : ProPath x y) :
    siteEquiv x y p = p.sitePath := rfl
end Curves.ProPath
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Graph ===
section
section
noncomputable section
open Function Set Topology
namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite
variable {X A B : Type} [TopologicalSpace X]
public structure Parts (U : Set X) (A : Type) where
  part : A → Set X
  open_part : ∀ i, IsOpen (part i)
  contractible : ∀ i, ContractibleSpace (part i)
  unique : ∀ {x i j}, x ∈ part i → x ∈ part j → i = j
  union : ⋃ i, part i = U
namespace Parts
variable {U : Set X} (P : Parts U A)
include P in
theorem isOpen : IsOpen U := P.union ▸ isOpen_iUnion P.open_part
theorem path (i) : IsPathConnected (P.part i) :=
  have := P.contractible i
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance
lemma sub (i) : P.part i ⊆ U :=
  fun _ h => P.union.le (mem_iUnion.mpr ⟨_, h⟩)
lemma exists_mem {x} (hx : x ∈ U) : ∃ i, x ∈ P.part i :=
  mem_iUnion.mp (P.union.ge hx)
public def idx {x} (hx : x ∈ U) : A := (P.exists_mem hx).choose
lemma idx_mem {x} (hx : x ∈ U) : x ∈ P.part (P.idx hx) :=
  (P.exists_mem hx).choose_spec
lemma contains {s : Set X} (hs : IsPreconnected s) (sub : s ⊆ U)
    {x i} (hx : x ∈ s) (hi : x ∈ P.part i) : s ⊆ P.part i := by
  have := Subtype.preconnectedSpace hs
  have h : IsLocallyConstant (fun y : s => P.idx (sub y.property)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩]
  exact P.idx_mem _
open Classical in
public def piece {G : Type} (f : A → X → G) (g : X → G) : X → G :=
  fun x => if h : x ∈ U then f (P.idx h) x else g x
lemma piece_apply {G : Type} (f : A → X → G) (g : X → G) {x i} (hx : x ∈ P.part i) :
    P.piece f g x = f i x := by
  rw [piece, dif_pos (P.sub i hx), P.unique (P.idx_mem (P.sub i hx)) hx]
end Parts
section Tree
variable {V E : Type} (l r : E → V)
public def Joins (T : Set E) (s : Set V) : Prop :=
  ∀ P : V → Prop, (∀ e ∈ T, P (l e) ↔ P (r e)) → ∀ a ∈ s, ∀ b ∈ s, P a → P b
public def Sync (T : Set E) : Prop :=
  ∀ {G : Type} [Nonempty G] (f : E → Equiv.Perm G),
    ∃ g : V → G, ∀ e ∈ T, f e (g (l e)) = g (r e)
public structure Tree (T : Set E) : Prop where
  joins : Joins l r T univ
  sync : Sync l r T
variable {l r}
private structure Partial (l r : E → V) (T : Set E) (s : Set V) : Prop where
  ends : ∀ e ∈ T, l e ∈ s ∧ r e ∈ s
  joins : Joins l r T s
  sync : Sync l r T
  card : T.ncard + 1 = s.ncard
  ne : s.Nonempty
private lemma Partial.flip {T : Set E} {s : Set V} (h : Partial l r T s) :
    Partial r l T s where
  ends e he := (h.ends e he).symm
  joins P hp := h.joins P fun e he => (hp e he).symm
  sync := by
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync (fun e => (f e).symm)
    exact ⟨g, fun e he => by rw [← hg e he, Equiv.apply_symm_apply]⟩
  card := h.card
  ne := h.ne
variable [Finite V] [Finite E]
private lemma Partial.step {T : Set E} {s : Set V} (h : Partial l r T s)
    {e} (hl : l e ∈ s) (hr : r e ∉ s) : Partial l r (insert e T) (insert (r e) s) where
  ends := by
    rintro d (rfl|hd)
    · exact ⟨.inr hl, .inl rfl⟩
    · exact ⟨.inr (h.ends d hd).1, .inr (h.ends d hd).2⟩
  joins := by
    intro P hp
    have j := h.joins P fun d hd => hp d (.inr hd)
    have k : ∀ x ∈ insert (r e) s, P (l e) ↔ P x := by
      rintro x (rfl|hx)
      · exact hp e (.inl rfl)
      · exact ⟨j _ hl _ hx, j _ hx _ hl⟩
    exact fun a ha b hb => ((k a ha).symm.trans (k b hb)).mp
  ne := insert_nonempty ..
  card := by
    rw [ncard_insert_of_notMem hr, ncard_insert_of_notMem
      (show e ∉ T from fun he => hr (h.ends e he).2), h.card]
  sync := by
    classical
    intro G _ f
    obtain ⟨g, hg⟩ := h.sync f
    refine ⟨fun v => if v ∈ s then g v else f e (g (l e)), ?_⟩
    rintro d (rfl|hd) <;> dsimp only
    · rw [if_pos hl, if_neg hr]
    · rw [if_pos (h.ends d hd).1, if_pos (h.ends d hd).2, hg d hd]
lemma exists_tree [Nonempty V] (connected : Joins l r univ univ) :
    ∃ T, Tree l r T ∧ Nat.card T + 1 = Nat.card V := by
  let S := {s | ∃ T, Partial l r T s}
  have ne : S.Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    refine ⟨{v}, ∅, ⟨by simp, by simp [Joins], ?_, by simp, singleton_nonempty v⟩⟩
    intro G _ f
    exact ⟨fun _ => Classical.ofNonempty, by simp⟩
  obtain ⟨s, ⟨T, h⟩, max⟩ := S.toFinite.exists_maximal ne
  have edge (e) : l e ∈ s ↔ r e ∈ s := by
    constructor <;> intro hl <;> by_contra hr
    · exact hr (max ⟨_, h.step hl hr⟩ (subset_insert ..) (.inl rfl))
    · exact hr (max ⟨_, (h.flip.step hl hr).flip⟩ (subset_insert ..) (.inl rfl))
  obtain ⟨v, hv⟩ := h.ne
  obtain rfl : s = univ := eq_univ_of_forall fun b =>
    connected _ (fun e _ => edge e) v trivial b trivial hv
  exact ⟨T, ⟨h.joins, h.sync⟩, by simpa using h.card⟩
end Tree
public structure Trace (X G : Type) [TopologicalSpace X] [Group G] where
  val {x y : X} : πpath x y → G
  mul {x y z : X} (p : πpath x y) (q : πpath y z) :
    val (p.trans q) = val q * val p
variable {G : Type} [Group G]
namespace Trace
variable (t : Trace X G)
lemma refl (x : X) : t.val (.refl x) = 1 := by
  have := t.mul (.refl x) (.refl x)
  simpa using this.symm
lemma inv {x y} (p : πpath x y) : t.val p.symm = (t.val p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul]; simp [refl])
public def Flat (U : Set X) (c : X → G) : Prop :=
  ∀ ⦃x y⦄ (p : Path x y), range p ⊆ U → t.val (.mk p) * c x = c y
lemma exists_flat {U : Set X} (hu : IsSimplyConnected U) : ∃ c, t.Flat U c := by
  classical
  obtain ⟨o, ho⟩ := hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx : x ∈ U then t.val (.mk (p x hx)) else 1, ?_⟩
  intro x y q hq
  dsimp only
  rw [dif_pos (hq q.source_mem_range), dif_pos (hq q.target_mem_range), ← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))
lemma exists_faithful [PathConnectedSpace X] (o : X) :
    ∃ t : Trace X (FundamentalGroup X o), ∀ x y, Injective (t.val (x := x) (y := y)) := by
  let p x : πpath o x := .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm, ?_⟩, ?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have := congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this
lemma from_frames {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (w : X → G) (hw : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, w y = w x) :
    ∃ t : Trace X G, t.Flat U (fun _ => 1) ∧ t.Flat V w := by
  let h : Bool → X → G := fun b => if b then w else fun _ => 1
  let a : FrameAtlas (fun _ : X => G) Bool :=
    { patch := fun b => if b then V else U
      isOpen := fun | true => ov | false => ou
      covers := fun x => (cover x).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
      label := fun _ => G
      val := fun b x _ => Equiv.mulLeft (h b x)
      compat := by
        intro i j r s x m n e
        by_cases eq : i = j
        · subst j
          cases (Equiv.mulLeft _).injective e
          exact Filter.Eventually.of_forall fun _ _ _ => rfl
        have hx : x ∈ U ∩ V := by cases i <;> cases j <;> grind
        filter_upwards [hw x hx] with y hy _ _
        have g (b) : h b y = h b x := by cases b <;> simp [h, hy]
        rw [g, g]
        exact e }
  have loc (i) {x y} (p : Path x y) (hp : range p ⊆ a.patch i) (r) :
      a.action.act (.mk p) (h i x * r) = h i y * r :=
    a.act_val i p hp r
  have right : ∀ x y (p : πpath x y) (r s),
      a.action.act p r * s = a.action.act p (r*s) := by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hi⟩ := a.covers x
      refine ⟨_, (a.isOpen i).mem_nhds hi, fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h i y) r, loc i p hp, mul_assoc (h i y), loc i p hp, mul_assoc]
  let t : Trace X G := ⟨fun p => a.action.act p 1,
    fun p q => by rw [PathAction.act_trans, right, one_mul]⟩
  have flat (i) : t.Flat (a.patch i) (h i) := by
    intro x y p hp
    change a.action.act _ 1 * _ = _
    rw [right, one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t, flat false, flat true⟩
end Trace
public structure Split (U V : Set X) (A B E : Type) where
  cover : ∀ x, x ∈ U ∨ x ∈ V
  left : Parts U A
  right : Parts V B
  band : Parts (U ∩ V) E
namespace Split
variable {U V : Set X} {E : Type} (D : Split U V A B E)
public def patch : A ⊕ B → Set X := Sum.elim D.left.part D.right.part
lemma open_patch (i) : IsOpen (D.patch i) := by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _
lemma covers_patch (x : X) : ∃ i, x ∈ D.patch i := by
  cases D.cover x with
  | inl m => exact ⟨.inl _, D.left.idx_mem m⟩
  | inr m => exact ⟨.inr _, D.right.idx_mem m⟩
lemma patch_sc (i) : IsSimplyConnected (D.patch i) := by
  have : ContractibleSpace (D.patch i) := by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)
public def point (e) : D.band.part e := Classical.choice (D.band.path e).nonempty.to_subtype
public def l (e : E) : A ⊕ B := .inl (D.left.idx (D.band.sub _ (D.point e).property).1)
public def r (e : E) : A ⊕ B := .inr (D.right.idx (D.band.sub _ (D.point e).property).2)
lemma band_left (e) : D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)
lemma band_right (e) : D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)
lemma agree {x : X} {Z : Type} {f : A ⊕ B → Z}
    (hf : ∀ e, x ∈ D.band.part e → f (D.l e) = f (D.r e))
    {i j} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    f i = f j := by
  have lr {a b} (ha : x ∈ D.left.part a) (hb : x ∈ D.right.part b) :
      f (.inl a) = f (.inr b) := by
    obtain ⟨e, he⟩ := D.band.exists_mem ⟨D.left.sub _ ha, D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he), D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]
public def vertex (x : X) : A ⊕ B := (D.covers_patch x).choose
lemma vertex_mem (x) : x ∈ D.patch (D.vertex x) := (D.covers_patch x).choose_spec
lemma joins [PreconnectedSpace X] : Joins D.l D.r univ univ := by
  intro P h i _ j _
  have a {x k} (mx : x ∈ D.patch k) : P (D.vertex x) = P k :=
    D.agree (fun e _ => propext (h e trivial)) (D.vertex_mem x) mx
  have lc : IsLocallyConstant (P ∘ D.vertex) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(D.open_patch _).mem_nhds (D.vertex_mem x)] with y hy using a hy
  obtain ⟨x, hx⟩ := (D.patch_sc i).isPathConnected.nonempty
  obtain ⟨y, hy⟩ := (D.patch_sc j).isPathConnected.nonempty
  rw [← a hx, ← a hy]
  exact Eq.mp (lc.apply_eq_of_preconnectedSpace x y)
public structure Frames (t : Trace X G) (s : E → G) (f : A ⊕ B → X → G) : Prop where
  flat (i) : t.Flat (D.patch i) (f i)
  transition (e) {x} : x ∈ D.band.part e → f (D.r e) x * s e = f (D.l e) x
lemma exists_frames (t : Trace X G) : ∃ s f, D.Frames t s f := by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e), f, hf, ?_⟩
  intro e x hx
  obtain ⟨p, hp⟩ := (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc, mul_inv_cancel_left]
variable {T : Set E}
lemma normalized_frames (tree : Tree D.l D.r T) (t : Trace X G) :
    ∃ s f, D.Frames t s f ∧ ∀ e ∈ T, s e = 1 := by
  obtain ⟨s, f, h⟩ := D.exists_frames t
  obtain ⟨g, hg⟩ := tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)), fun i x => f i x * g i,
    ⟨?_, ?_⟩, ?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc, h.flat i p hp]
  · intro e x hx
    rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he, inv_mul_cancel]
public def rightFrame (s : E → G) : X → G :=
  D.band.piece (fun e _ => (s e)⁻¹) (fun _ => 1)
lemma rightFrame_apply (s : E → G) {x e} (hx : x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx
lemma trace_of_label (s : E → G) :
    ∃ t : Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f, D.Frames t s f := by
  obtain ⟨t, tu, tv⟩ := Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e, he⟩ := D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy, D.rightFrame_apply s he])
  refine ⟨t, tu, tv, Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s), ?_, ?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx, inv_mul_cancel]
variable {D} {t : Trace X G} {s : E → G} {f : A ⊕ B → X → G}
lemma Frames.surj (h : D.Frames t s f) (tree : Tree D.l D.r T) (ht : ∀ e ∈ T, s e = 1)
    (gen : Subgroup.closure (range s) = ⊤)
    (x y : X) : Surjective (t.val (x := x) (y := y)) := by
  let P i z g := ∃ p : πpath x z, t.val p = f i z * g
  let V i g := ∀ z ∈ D.patch i, P i z g
  have step {i z g} (hz : z ∈ D.patch i) : V i g ↔ P i z g := by
    refine ⟨fun hv => hv z hz, ?_⟩
    rintro ⟨p, hp⟩ z' hz'
    obtain ⟨q, hq⟩ := (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q), ?_⟩
    rw [t.mul, hp, ← mul_assoc, h.flat i q (range_subset_iff.mpr hq)]
  have edge e g : V (D.l e) g ↔ V (D.r e) (s e * g) := by
    rw [step (D.band_left _ (D.point e).property), step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc, h.transition e (D.point e).property]
  have same i j g : V i g ↔ V j g := by
    have a := tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial, a j trivial i trivial⟩
  obtain ⟨i, hi⟩ := D.covers_patch x
  obtain ⟨j, hj⟩ := D.covers_patch y
  have trans (a : G) : ∀ g, V i g ↔ V i (a * g) := by
    have ma : a ∈ Subgroup.closure (range s) := gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g) : V j g := by
    rw [same j i, trans ((f i x)⁻¹ * g⁻¹), inv_mul_cancel_right, step hi]
    exact ⟨.refl x, by rw [t.refl, mul_inv_cancel]⟩
  intro a
  obtain ⟨p, hp⟩ := full ((f j y)⁻¹ * a) y hj
  exact ⟨p, hp.trans (mul_inv_cancel_left _ _)⟩
lemma Frames.factor (h : D.Frames t s f)
    {H : Type} [Group H] {t' : Trace X H} {f' : A ⊕ B → X → H} {s' : E → H}
    (h' : D.Frames t' s' f')
    (φ : G →* H) (he : ∀ e, φ (s e) = s' e) :
    ∃ g : X → H, ∀ x y (p : πpath x y), t'.val p * g x = g y * φ (t.val p) := by
  let c i x := f' i x * (φ (f i x))⁻¹
  let g x := c (D.vertex x) x
  have hg {i x} (hx : x ∈ D.patch i) : g x = c i x := by
    refine D.agree (f := fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he', ← h'.transition e he', map_mul, he,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨g, path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul, t.mul, map_mul, mul_assoc, hp, ← mul_assoc, hq, mul_assoc]
  · intro x
    obtain ⟨i, hi⟩ := D.covers_patch x
    refine ⟨_, (D.open_patch i).mem_nhds hi, fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range), hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc, h'.flat i p hp, ← h.flat i p hp, map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_right]
variable {α : Type}
open Classical in
public def canonical (lab : ↥(Tᶜ) ≃ α) (e : E) : FreeGroup α :=
  if he : e ∈ Tᶜ then FreeGroup.of (lab ⟨e, he⟩) else 1
lemma tree_basis (tree : Tree D.l D.r T) (lab : ↥(Tᶜ) ≃ α) :
    ∃ b : PathBasis X α,
      (∀ {x y} (p : Path x y), range p ⊆ U → b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p : Path x y), range p ⊆ V →
        x ∈ D.band.part e → y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e) := by
  obtain ⟨t, tu, tv, f, h⟩ := D.trace_of_label (canonical lab)
  have surj := h.surj tree (fun e m => by simp [canonical, m]) ?_
  swap
  · rw [eq_top_iff, ← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨e, m⟩, rfl⟩ := lab.surjective a
    exact ⟨e, dif_pos m⟩
  have inj (x y : X) : Injective (t.val (x := x) (y := y)) := by
    have : PathConnectedSpace X := by
      refine ⟨⟨x⟩, fun a b => ?_⟩
      obtain ⟨⟨p⟩, -⟩ := surj a b 1
      exact ⟨p⟩
    obtain ⟨t', hi⟩ := Trace.exists_faithful x
    obtain ⟨s', f', h', k⟩ := D.normalized_frames tree t'
    obtain ⟨g, hg⟩ := h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m : e ∈ T <;> simp [canonical, m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b := g x)
    rw [hg, hg, e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _, surj _ _⟩, fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp), ?_⟩
  intro e e' x y p hp hx hy
  have v := tv p hp
  rw [D.rightFrame_apply _ hx, D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)
variable (D)
include D in
lemma rank [ConnectedSpace X] [Finite A] [Finite B] [Finite E] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      Nat.card α + (Nat.card A + Nat.card B) = 1 + Nat.card E := by
  have : Nonempty (A ⊕ B) := ⟨D.vertex Classical.ofNonempty⟩
  obtain ⟨T, tree, c⟩ := exists_tree D.joins
  obtain ⟨b, -⟩ := tree_basis tree (Equiv.refl _)
  refine ⟨_, inferInstance, ⟨b⟩, ?_⟩
  rw [← Nat.card_sum, ← c]
  have := Set.ncard_add_ncard_compl T
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  omega
end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Pieces ===
section
section
noncomputable section
open Set Topology Filter Function
open scoped unitInterval
namespace OAI.NumberTheory.Transcendence.Curves.Bipartite
variable {X Y A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X}
namespace Parts
public def single (ou : IsOpen U) (h : ContractibleSpace U) : Parts U Unit where
  part _ := U
  open_part _ := ou
  contractible _ := h
  unique _ _ := Subsingleton.elim ..
  union := Set.iUnion_const _
public def reindex (P : Parts U A) (e : A ≃ B) : Parts U B where
  part j := P.part (e.symm j)
  open_part _ := P.open_part _
  contractible _ := P.contractible _
  unique h h' := e.symm.injective (P.unique h h')
  union := (e.symm.surjective.iUnion_comp P.part).trans P.union
public def sigma {s : A → Set X} {β : A → Type} (P : ∀ i, Parts (s i) (β i))
    (u : ∀ {x i j}, x ∈ s i → x ∈ s j → i = j)
    (e : (⋃ i, s i) = U) : Parts U (Σ i, β i) where
  part a := (P a.1).part a.2
  open_part a := (P a.1).open_part a.2
  contractible a := (P a.1).contractible a.2
  unique := by
    rintro x ⟨i, a⟩ ⟨j, b⟩ hx hx'
    obtain rfl : i = j := u ((P i).sub _ hx) ((P j).sub _ hx')
    cases (P i).unique hx hx'
    rfl
  union := by rw [iUnion_sigma]; simp_rw [Parts.union]; exact e
public def image (P : Parts U A) {f : X → Y} (h : IsOpenEmbedding f)
    {V : Set Y} (e : f '' U = V) : Parts V A where
  part i := f '' P.part i
  open_part i := h.isOpenMap _ (P.open_part i)
  contractible i :=
    have := P.contractible i
    (h.toIsEmbedding.homeomorphImage _).symm.contractibleSpace
  unique := by
    rintro x i j ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    cases h.injective e
    exact P.unique hz hw
  union := by rw [← image_iUnion, P.union, e]
public def prod [ContractibleSpace X] [DiscreteTopology Y] : Parts (univ : Set (X × Y)) Y where
  part y := Prod.snd ⁻¹' {y}
  open_part _ := (isOpen_discrete _).preimage continuous_snd
  contractible y := Homeomorph.contractibleSpace (Y := X) {
    toFun p := p.val.1
    invFun x := ⟨(x, y), rfl⟩
    left_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
  }
  unique h h' := Eq.trans (Eq.symm h) h'
  union := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p.2, rfl⟩
lemma of_cover [LocallyPathConnectedSpace X] (ou : IsOpen U) (ct : ContractibleSpace U)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    {x} (hx : x ∈ U) :
    Nonempty (Parts (f ⁻¹' U) (Pfiber f x)) := by
  let x' : U := ⟨x, hx⟩
  have := ou.locallyPathConnectedSpace
  have c := h.isCoveringMap_restrictPreimage U
  have := (c x').discreteTopology_fiber
  obtain ⟨e, -⟩ := Covering.trivial_of_simplyConnected c x'
  let r : Pfiber (U.restrictPreimage f) x' ≃ Pfiber f x :=
    { toFun := fun y => ⟨y.val.val, congrArg Subtype.val y.property⟩
      invFun := fun y => ⟨⟨y.val, show f y.val ∈ U by rw [show f y.val = x from y.property]; exact hx⟩,
        Subtype.ext y.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine ⟨(prod.reindex r).image ((ou.preimage hc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding) ?_⟩
  rw [image_comp, image_univ, e.symm.surjective.range_eq, image_univ, Subtype.range_val]
lemma preimage [LocallyPathConnectedSpace X] [Finite A] (P : Parts U A)
    {f : Y → X} (hc : Continuous f) (h : IsCoveringMapOn f U)
    (hf : ∀ x ∈ U, Finite (Pfiber f x)) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
      ∀ d, (∀ x ∈ U, Nat.card (Pfiber f x) = d) → Nat.card B = Nat.card A * d := by
  choose x hx using fun a => (P.path a).nonempty
  let Q := fun a => Classical.choice (of_cover (P.open_part a) (P.contractible a) hc
    (h.mono (P.sub a)) (hx a))
  have : ∀ a, Finite (Pfiber f (x a)) := fun a => hf _ (P.sub a (hx a))
  refine ⟨Σ a, Pfiber f (x a), inferInstance,
    ⟨sigma Q (fun h₁ h₂ => P.unique h₁ h₂) (by rw [← preimage_iUnion, P.union])⟩,
    fun d hd => ?_⟩
  let := Fintype.ofFinite A
  rw [Nat.card_sigma]
  simp [hd _ (P.sub _ (hx _)), Nat.card_eq_fintype_card]
end Parts
lemma contractible_via (f : C(X, Y)) (g : C(Y, X)) [ContractibleSpace Y]
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) : ContractibleSpace X := by
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨x, e⟩ := ((id_nullhomotopic Y).comp_left f).comp_right g
  exact ⟨x, h.trans e⟩
lemma Parts.of_basin (S : A → Set X)
    (ct : ∀ a, ContractibleSpace (S a))
    (uniq : ∀ {x a b}, x ∈ S a → x ∈ S b → a = b)
    (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, ∃ a, S a ∈ 𝓝 (H (1, x)))
    (stay : ∀ a, ∃ x ∈ S a, H (1, x) ∈ S a) :
    Nonempty (Parts (univ : Set X) A) := by
  choose k hk' using h1
  have hk x := mem_of_mem_nhds (hk' x)
  have endc : Continuous (fun x => H (1, x)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have kl : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [endc.continuousAt (hk' x)] with z hz
    exact uniq (hk z) hz
  let P a := {x | k x = a}
  refine ⟨⟨P, fun a => kl {a}, ?_, fun h h' => Eq.trans (Eq.symm h) h',
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨k x, rfl⟩)⟩⟩
  intro a
  obtain ⟨x, hx, hx'⟩ := stay a
  have := ct a
  have spa : S a ⊆ P a := fun _ hy =>
    ((kl.comp_continuous (show Continuous (Subtype.val : S a → X) from continuous_subtype_val)).apply_eq_of_preconnectedSpace
      ⟨_, hy⟩ ⟨x, hx⟩).trans (uniq (hk x) hx')
  have hit (x : P a) : H (1, x) ∈ S a := by have h := hk x.val; rwa [show k x.val = a from x.property] at h
  have maps (p : I × P a) : H (p.1, p.2) ∈ P a := by
    have hc : Continuous (fun t => H (t, p.2)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((kl.comp_continuous hc).apply_eq_of_preconnectedSpace p.1 1).trans
      (spa (hit p.2))
  let f : C(P a, S a) := ⟨_, (endc.comp continuous_subtype_val).subtype_mk hit⟩
  refine contractible_via f ⟨inclusion spa, continuous_inclusion _⟩ ⟨⟨⟨_,
    (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk maps⟩,
      fun x => Subtype.ext (h0 x.val), fun x => rfl⟩⟩
lemma lift_stationary {f : X → Y} {s : Set Y} (hc : Continuous f)
    (hs : IsOpen s) (hf : IsCoveringMapOn f s)
    (h : C(I × X, Y)) (h0 : ∀ x, h (0, x) = f x)
    (hm : ∀ t x, f x ∈ s → h (t, x) ∈ s)
    (hid : ∀ x, f x ∉ s → ∀ᶠ z in 𝓝 x, ∀ t, h (t, z) = f z) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ t x, f (H (t, x)) = h (t, x)) ∧
      ∀ t x, f x ∉ s → H (t, x) = x := by
  classical
  let u := f ⁻¹' s
  have c := hf.isCoveringMap_restrictPreimage s
  let a : C(I × u, s) :=
    ⟨_, (h.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
      (fun p => hm _ _ p.2.property)⟩
  let b : C(I × u, u) := c.liftHomotopy a (.id _) (fun x => Subtype.ext (h0 x))
  have b0 x : b (0, x) = x := c.liftHomotopy_zero ..
  have bl t x : f (b (t, x)) = h (t, x.val) :=
    congrArg Subtype.val (congrFun (c.liftHomotopy_lifts a (.id _) _) _)
  have fix t (x : u) (hx : ∀ t, h (t, x.val) = f x.val) : b (t, x) = x :=
    (c.const_of_comp (g := fun t => b (t, x))
      (b.continuous.comp (continuous_id.prodMk continuous_const))
      (fun _ _ => Subtype.ext (by simp only [restrictPreimage_coe, bl, hx])) t 0).trans (b0 x)
  let H (p : I × X) := if hp : f p.2 ∈ s then (b (p.1, ⟨p.2, hp⟩)).val else p.2
  have cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : f x ∈ s
    · have e : H ∘ Prod.map id Subtype.val = Subtype.val ∘ b := by
        funext p; exact dif_pos p.2.property
      exact (IsOpenEmbedding.id.prodMap (hs.preimage hc).isOpenEmbedding_subtypeVal).continuousAt_iff.mp
        (show ContinuousAt (H ∘ Prod.map id Subtype.val) (t, (⟨x, hx⟩ : u)) from
          e.symm ▸ (continuous_subtype_val.comp b.continuous).continuousAt)
    · apply continuous_snd.continuousAt.congr
      filter_upwards [continuous_snd.continuousAt.eventually (hid x hx)] with p hp
      unfold H
      split
      · rw [fix _ _ hp]
      · rfl
  refine ⟨⟨H, cont⟩, ?_, ?_, fun t x hx => dif_neg hx⟩
  · intro x; simp [H, b0]
  · intro t x
    by_cases hx : f x ∈ s
    · exact (congrArg f (dif_pos hx)).trans (bl t _)
    · exact (congrArg f (dif_neg hx)).trans ((hid x hx).self_of_nhds t).symm
public def ShrinksTo (a : Y) : Prop :=
  ∀ W ∈ 𝓝 a, ∃ h : C(I × Y, Y),
    (∀ y, h (0, y) = y) ∧ (∀ y, h (1, y) ∈ W) ∧
    (∀ᶠ y in 𝓝 a, ∀ t, h (t, y) = y) ∧
    (∀ y, y ≠ a → ∀ t, h (t, y) ≠ a)
lemma Parts.of_ramified [StronglyLocallyContractibleSpace X] [T2Space X] [T1Space Y]
    {a : Y} (ha : ShrinksTo a) {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f ({a}ᶜ)) :
    Nonempty (Parts (univ : Set X) (Pfiber f a)) := by
  obtain ⟨U, op, disj⟩ := fin.t2_separation
  choose S s using fun x : Pfiber f a =>
    (contractible_basis x.val).mem_iff.mp ((op x).2.mem_nhds (op x).1)
  let K := ⋃ x, interior (S x)
  have w : (f '' Kᶜ)ᶜ ∈ 𝓝 a := by
    refine (hf _ (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, h⟩
    exact hx (mem_iUnion.mpr ⟨⟨x, h⟩, mem_interior_iff_mem_nhds.mpr (s ⟨x, h⟩).1.1⟩)
  obtain ⟨h, h0, h1, hid, hm⟩ := ha _ w
  obtain ⟨H, H0, l, id⟩ := lift_stationary hc (isClosed_singleton.isOpen_compl) cv
    ⟨_, h.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))⟩
    (fun x => h0 _) (fun t x hx => hm _ hx t)
    (fun x hx => hc.continuousAt.eventually
      ((show f x = a from not_not.mp hx).symm ▸ hid))
  refine of_basin S (fun _ => (s _).1.2) ?_ H H0 ?_ ?_
  · intro x b c hb hc
    refine Subtype.ext (by_contra fun ne =>
      Set.disjoint_left.mp (disj b.property c.property ne) ((s b).2 hb) ((s c).2 hc))
  · intro x
    have : H (1, x) ∈ K := by
      by_contra hn
      exact h1 (f x) ⟨_, hn, l 1 x⟩
    obtain ⟨z, hz⟩ := mem_iUnion.mp this
    exact ⟨z, mem_interior_iff_mem_nhds.mp hz⟩
  · intro z
    have hz := mem_of_mem_nhds (s z).1.1
    exact ⟨z, hz, by rw [id 1 z (not_not.mpr z.property)]; exact hz⟩
lemma shrinks_convex {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (a : s) : ShrinksTo a := by
  intro W hW
  obtain ⟨ε, he, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  let r (x : s) := ε / max ε (dist x a)
  have d x : 0 < max ε (dist x a) := he.trans_le (le_max_left ..)
  have rp x : 0 < r x := div_pos he (d x)
  have ru x : r x ≤ 1 := (div_le_one (d x)).mpr (le_max_left ..)
  let k (p : I × s) := 1 - p.1 * (1 - r p.2)
  have kp p : 0 < k p := by
    have q := mul_le_of_le_one_left (sub_nonneg.mpr (ru p.2)) p.1.property.2
    unfold k
    linarith [rp p.2]
  have ku p : k p ≤ 1 := sub_le_self _ (mul_nonneg p.1.property.1 (sub_nonneg.mpr (ru p.2)))
  let h : C(I × s, s) := by
    have rc : Continuous r := continuous_const.div
      (continuous_const.max (continuous_id.dist continuous_const)) (fun x => (d x).ne')
    have kc : Continuous k := by unfold k; fun_prop
    exact ⟨fun p => ⟨(1-k p) • a.val + k p • p.2.val,
      hs a.property p.2.property (sub_nonneg.mpr (ku p)) (kp p).le (sub_add_cancel ..)⟩,
      by fun_prop⟩
  have dist_eq t y : dist (h (t, y)) a = k (t, y) * dist y a := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have e : (h (t, y)).val - a.val = k (t, y) • (y.val - a.val) := by
      simp [h, sub_smul, smul_sub]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (kp _).le]
  refine ⟨h, fun y => Subtype.ext (by simp [h, k]), ?_, ?_, ?_⟩
  · intro y
    apply sub
    rw [Metric.mem_closedBall, dist_eq, show k (1, y) = r y by simp [k]]
    rw [show r y = ε / _ from rfl, div_mul_eq_mul_div, div_le_iff₀ (d y)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) he.le
  · filter_upwards [Metric.closedBall_mem_nhds a he] with y hy t
    exact Subtype.ext (by simp [h, k, r, max_eq_left (Metric.mem_closedBall.mp hy), he.ne'])
  · intro y ne t
    rw [← dist_pos, dist_eq]
    exact mul_pos (kp _) (dist_pos.mpr ne)
lemma Parts.ramified_convex [StronglyLocallyContractibleSpace X] [T2Space X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) (op : IsOpen s) {a : V} (ha : a ∈ s)
    {f : X → V} (hc : Continuous f) (hf : IsClosedMap f)
    (fin : (f ⁻¹' {a}).Finite) (cv : IsCoveringMapOn f (s \ {a})) :
    ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' s) B) := by
  let x : s := ⟨a, ha⟩
  have hfin : ((s.restrictPreimage f) ⁻¹' {x}).Finite := by
    apply (fin.preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact congrArg Subtype.val hy
  have := (op.preimage hc).stronglyLocallyContractibleSpace
  obtain ⟨P⟩ := of_ramified (shrinks_convex hs x)
    hc.restrictPreimage (hf.restrictPreimage s) hfin
    ((cv.restrictPreimage s).mono (fun y hy => ⟨y.property, fun h => hy (Subtype.ext h)⟩))
  exact ⟨_, hfin, ⟨P.image (op.preimage hc).isOpenEmbedding_subtypeVal (by rw [image_univ, Subtype.range_val])⟩⟩
end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Cuts ===
section
section
noncomputable section
open Function Set Topology
namespace OAI.NumberTheory.Transcendence.Curves.Bipartite
variable {α : Type}
public structure Cuts (p : α → ℂ) where
  c : ℂ
  c_ne : c ≠ 0
  d : ℝ
  pos : 0 < d
  sep : ∀ i j, i ≠ j → 2 * d ≤ dist (c*p i).re (c*p j).re
namespace Cuts
variable {p : α → ℂ}
lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)
variable (C : Cuts p)
public def X : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
public def Y : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (C.c • ContinuousLinearMap.id ℝ ℂ)
public def xy (x y : ℝ) : ℂ := (x + y * Complex.I) / C.c
@[simp] lemma X_xy (x y) : C.X (C.xy x y) = x := by
  change (C.c * (_ / C.c)).re = _
  simp [mul_div_cancel₀ _ C.c_ne]
@[simp] lemma Y_xy (x y) : C.Y (C.xy x y) = y := by
  change (C.c * (_ / C.c)).im = _
  simp [mul_div_cancel₀ _ C.c_ne]
lemma continuous_xy {Z : Type} [TopologicalSpace Z] {x y : Z → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun z => C.xy (x z) (y z)) := by
  unfold xy
  fun_prop
lemma ext {z w} (hx : C.X z = C.X w) (hy : C.Y z = C.Y w) : z = w :=
  mul_left_cancel₀ C.c_ne (Complex.ext hx hy)
public def slit : Set ℂ := {z | ∀ i, C.X z = C.X (p i) → C.Y z < C.Y (p i)}
lemma slit_sub : C.slit ⊆ (range p)ᶜ := by
  rintro _ hz ⟨i, rfl⟩
  exact lt_irrefl _ (hz i rfl)
lemma open_slit [Finite α] : IsOpen C.slit := by
  simp only [slit, imp_iff_not_or, ofPred_forall, ofPred_or]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne.preimage C.X.continuous).union (isOpen_gt' _ |>.preimage C.Y.continuous)
open unitInterval in
lemma slit_vert [Finite α] {S : Set ℝ} [ContractibleSpace S] :
    ContractibleSpace ↥(C.slit ∩ (C.X ⁻¹' S)) := by
  obtain ⟨m, hm⟩ := (finite_range fun i => C.Y (p i)).bddBelow
  obtain ⟨y, hy⟩ := exists_lt m
  have hy' (i) : y < C.Y (p i) := hy.trans_le (hm ⟨i, rfl⟩)
  let D := C.slit ∩ C.X ⁻¹' S
  let f : C(D, S) := ⟨fun z => ⟨_, z.property.2⟩, by fun_prop⟩
  let g : C(S, D) := ⟨fun x => ⟨C.xy x y, fun i _ => by simpa using hy' i,
    show C.X _ ∈ S by rw [X_xy]; exact x.property⟩, by unfold xy; fun_prop⟩
  let h : I × D → ℂ := fun q =>
    C.xy (C.X q.2) ((1-q.1.val) • C.Y q.2 + q.1.val • y)
  have hm' (q) : h q ∈ D := by
    constructor
    · intro i e
      simp only [h, X_xy] at e
      simp only [h, Y_xy]
      rw [← mem_Iio]
      exact convex_Iio _ (mem_Iio.mpr (q.2.property.1 i e)) (mem_Iio.mpr (hy' i)) (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)
    · simpa [h] using q.2.property.2
  refine contractible_via f g ⟨⟨⟨_, Continuous.subtype_mk (by unfold h xy; fun_prop) hm'⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply C.ext <;> simp [h]
  · intro z
    apply Subtype.ext
    simp [h, g, f]
public def slitParts [Finite α] : Parts C.slit Unit :=
  Parts.single C.open_slit (by
    have := (convex_univ (𝕜:=ℝ)).contractibleSpace (univ_nonempty (α:=ℝ))
    have h := C.slit_vert (S:=univ)
    rwa [preimage_univ, inter_univ] at h)
public def strip (i : α) := C.X ⁻¹' Metric.ball (C.X (p i)) C.d
lemma convex_strip (i) : Convex ℝ (C.strip i) :=
  (convex_ball ..).linear_preimage C.X.toLinearMap
lemma open_strip (i) : IsOpen (C.strip i) := Metric.isOpen_ball.preimage C.X.continuous
lemma mem_strip {z i} (hx : C.X z = C.X (p i)) : z ∈ C.strip i := by
  rw [strip, mem_preimage, hx]
  exact Metric.mem_ball_self C.pos
lemma strip_unique {z i j} (hi : z ∈ C.strip i) (hj : z ∈ C.strip j) : i = j := by
  by_contra ne
  have he : 2*C.d ≤ dist (C.X (p i)) (C.X (p j)) := C.sep i j ne
  rw [strip, mem_preimage, Metric.mem_ball] at hi hj
  rw [dist_comm] at hi
  linarith [dist_triangle (C.X (p i)) (C.X z) (C.X (p j))]
lemma strip_sub (i) : C.strip i \ {p i} ⊆ (range p)ᶜ := by
  rintro _ ⟨h, n⟩ ⟨j, rfl⟩
  cases C.strip_unique h (C.mem_strip rfl)
  exact n rfl
lemma strip_slit {z i} (hi : z ∈ C.strip i)
    (h : C.X z = C.X (p i) → C.Y z < C.Y (p i)) : z ∈ C.slit := by
  intro j hx
  cases C.strip_unique hi (C.mem_strip hx)
  exact h hx
lemma slit_or_strip (z) : z ∈ C.slit ∨ z ∈ ⋃ i, C.strip i :=
  or_iff_not_imp_right.mpr fun h i hx => (h (mem_iUnion.mpr ⟨i, C.mem_strip hx⟩)).elim
public def stripParts [Finite α] : Parts (C.slit ∩ ⋃ i, C.strip i) α where
  part i := C.slit ∩ C.strip i
  open_part i := C.open_slit.inter (C.open_strip i)
  contractible i := by
    have := (convex_ball (C.X (p i)) C.d).contractibleSpace ⟨_, Metric.mem_ball_self C.pos⟩
    exact C.slit_vert
  unique hi hj := C.strip_unique hi.2 hj.2
  union := (inter_iUnion ..).symm
public def spike (i) := C.strip i ∩ C.Y ⁻¹' Ioi (C.Y (p i))
lemma convex_spike (i) : Convex ℝ (C.spike i) :=
  (C.convex_strip i).inter ((convex_Ioi _).linear_preimage C.Y.toLinearMap)
lemma open_spike (i) : IsOpen (C.spike i) :=
  (C.open_strip i).inter (isOpen_Ioi.preimage C.Y.continuous)
public def spikes := ⋃ i, C.spike i
lemma spikes_sub : C.spikes ⊆ (range p)ᶜ := by
  refine iUnion_subset fun i z hz => C.strip_sub i ⟨hz.1, ?_⟩
  rintro (rfl : z = p i)
  exact lt_irrefl (C.Y (p i)) hz.2
lemma slit_or_spikes {z} (hz : z ∈ (range p)ᶜ) : z ∈ C.slit ∨ z ∈ C.spikes := by
  refine or_iff_not_imp_right.mpr fun h i hx => lt_of_le_of_ne
    (not_lt.mp fun lt => h (mem_iUnion.mpr ⟨i, C.mem_strip hx, lt⟩))
    fun e => hz ⟨i, (C.ext hx e).symm⟩
public def lip (i : α) (right : Bool) :=
  C.spike i ∩ C.X ⁻¹' ((if right then Ioi else Iio) (C.X (p i)))
lemma lip_nonempty (i b) : (C.lip i b).Nonempty := by
  refine ⟨C.xy (C.X (p i) + if b then C.d/2 else -C.d/2) (C.Y (p i)+1), ?_⟩
  cases b <;> simp [lip, spike, strip, Metric.mem_ball, abs_of_pos C.pos] <;>
    repeat' first | constructor | linarith [C.pos]
lemma convex_lip (i b) : Convex ℝ (C.lip i b) := by
  refine (C.convex_spike i).inter (Convex.linear_preimage ?_ C.X.toLinearMap)
  split
  · exact convex_Ioi _
  · exact convex_Iio _
lemma open_lip (i b) : IsOpen (C.lip i b) := by
  refine (C.open_spike i).inter (IsOpen.preimage C.X.continuous ?_)
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio
public def spikeParts : Parts C.spikes α where
  part := C.spike
  open_part := C.open_spike
  contractible i := (C.convex_spike i).contractibleSpace
    ((C.lip_nonempty i true).mono inter_subset_left)
  unique hi hj := C.strip_unique hi.1 hj.1
  union := rfl
public def lipParts : Parts (C.slit ∩ C.spikes) (α × Bool) where
  part e := C.lip e.1 e.2
  open_part e := C.open_lip e.1 e.2
  contractible e := (C.convex_lip e.1 e.2).contractibleSpace (C.lip_nonempty ..)
  unique := by
    rintro z ⟨i, b⟩ ⟨j, c⟩ hi hj
    obtain rfl : i=j := C.strip_unique hi.1.1 hj.1.1
    cases b <;> cases c
    · rfl
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hi.2 hj.2).elim
    · exact (lt_asymm (a:=C.X z) (b:=C.X (p i)) hj.2 hi.2).elim
    · rfl
  union := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      rintro ⟨i, b⟩ z ⟨h, hb⟩
      refine ⟨C.strip_slit h.1 (fun hx => ?_), mem_iUnion.mpr ⟨i, h⟩⟩
      cases b <;> simp [hx] at hb
    · rintro z ⟨h, k⟩
      obtain ⟨i, m⟩ := mem_iUnion.mp k
      rcases lt_trichotomy (C.X z) (C.X (p i)) with l|e|g
      · exact mem_iUnion.mpr ⟨(i, false), m, l⟩
      · exact (lt_asymm (h i e) m.2).elim
      · exact mem_iUnion.mpr ⟨(i, true), m, g⟩
end Cuts
public def Parts.subtype {X : Type} [TopologicalSpace X] {s U : Set X}
    (P : Parts U α) (h : U ⊆ s) : Parts ((Subtype.val : s → X) ⁻¹' U) α where
  part i := Subtype.val ⁻¹' P.part i
  open_part i := (P.open_part i).preimage continuous_subtype_val
  contractible i := by
    have := P.contractible i
    exact Homeomorph.contractibleSpace (Y:=P.part i) {
      toFun z := ⟨z.val.val, z.property⟩
      invFun z := ⟨⟨z.val, h (P.sub i z.property)⟩, z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop
    }
  unique hi hj := P.unique hi hj
  union := by rw [← preimage_iUnion, P.union]
namespace Cuts
variable {p : α → ℂ} (C : Cuts p)
public def split [Finite α] :
    Split ((Subtype.val : ↥(range p)ᶜ → ℂ) ⁻¹' C.slit) (Subtype.val ⁻¹' C.spikes)
      Unit α (α × Bool) where
  left := C.slitParts.subtype C.slit_sub
  right := C.spikeParts.subtype C.spikes_sub
  band := C.lipParts.subtype (inter_subset_left.trans C.slit_sub)
  cover z := C.slit_or_spikes z.property
public def treeSet : Set (α × Bool) := {e | e.2 = false}
public def lab : ↥((treeSet (α:=α))ᶜ) ≃ α where
  toFun e := e.val.1
  invFun i := ⟨(i, true), show true ≠ false by decide⟩
  left_inv := by
    rintro ⟨⟨i, _|_⟩, h⟩
    · exact (h rfl).elim
    · rfl
  right_inv _ := rfl
lemma tree [Finite α] : Tree C.split.l C.split.r treeSet := by
  have el : C.split.l = fun _ => .inl () := rfl
  have er : C.split.r = fun e => .inr e.1 := by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el, er]
  constructor
  · intro P h
    have h' : ∀ a, P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i, false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩ := inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i, false) g), ?_⟩
    rintro ⟨i, b⟩ (rfl : b = false)
    rfl
open unitInterval
private lemma upper_arc {x : ℝ} (hx : Real.pi/2<x) (hk : x<2*Real.pi+Real.pi/2)
    (h : Real.cos x = 0) : Real.sin x < 0 := by
  rcases lt_trichotomy x (Real.pi + Real.pi/2) with l|rfl|g
  · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hx l).ne h).elim
  · simp [Real.sin_add]
  · have : 0 < Real.cos (x-2*Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [h] at this
lemma circle (i : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℂ) (y : ↥(range p)ᶜ) (q : Path y y) (a : I),
      u ≠ 0 ∧ ‖u‖ < ε ∧
      (∀ t, (q t : ℂ) = p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) ∧
      (q 0 : ℂ) ∈ C.lip i true ∧ (q a : ℂ) ∈ C.lip i false ∧
      (∀ t ≤ a, (q t : ℂ) ∈ C.spikes) ∧
      (∀ t, a ≤ t → (q t : ℂ) ∈ C.slit) := by
  have hc := norm_pos_iff.mpr C.c_ne
  obtain ⟨r, hr, h⟩ := exists_between (lt_min C.pos (mul_pos hε hc))
  let θ (t : I) := Real.pi/4 + 2*Real.pi*t.val
  let e (x : ℝ) := Complex.exp (x * Complex.I)
  let u := (r/C.c : ℂ) * e (Real.pi/4)
  let z (t : I) := p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))
  have zz (t) : C.c * z t = C.c * p i + r * e (θ t) := by
    unfold z u θ e
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    field_simp [C.c_ne]
  have x (t) : C.X (z t) = C.X (p i) + r*Real.cos (θ t) := by
    change (C.c * z t).re = (C.c * p i).re + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_re]
  have y (t) : C.Y (z t) = C.Y (p i) + r*Real.sin (θ t) := by
    change (C.c * z t).im = (C.c * p i).im + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_im]
  have hs (t) : z t ∈ C.strip i := by
    rw [strip, mem_preimage, Metric.mem_ball, x, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt (lt_min_iff.mp h).1
  let a : I := ⟨1/4, by constructor <;> norm_num⟩
  have ta : θ a = 3*Real.pi/4 := by simp [θ, a]; ring
  have t0 : θ 0 = Real.pi/4 := by simp [θ]
  have inc : Monotone θ := fun _ _ h => by unfold θ; gcongr
  have hp := Real.pi_pos
  have sp (t) (ht : t ≤ a) : z t ∈ C.spike i := by
    refine ⟨hs _, show _ < C.Y _ from ?_⟩
    rw [y, lt_add_iff_pos_right]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [inc (show 0 ≤ t from nonneg t)]) (by linarith [inc ht]))
  have spikes (t) (ht : t ≤ a) : z t ∈ C.spikes := mem_iUnion.mpr ⟨_, sp t ht⟩
  have slit (t) (ht : a ≤ t) : z t ∈ C.slit := by
    refine C.strip_slit (hs _) ?_
    rw [x, y, add_eq_left, mul_eq_zero, or_iff_right hr.ne', add_lt_iff_neg_left]
    intro hx
    apply mul_neg_of_pos_of_neg hr
    refine upper_arc (by linarith [inc ht]) ((inc (show t ≤ 1 from le_one t)).trans_lt ?_) hx
    simp [θ]
    linarith
  have m (t) : z t ∈ (range p)ᶜ := (le_total t a).elim
    (fun ht => C.spikes_sub (spikes t ht)) (fun ht => C.slit_sub (slit t ht))
  have n : ‖u‖ = r / ‖C.c‖ := by
    unfold u e
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hr]
  refine ⟨u, ⟨_, m 0⟩,
    ⟨⟨fun t => ⟨_, m t⟩, by unfold z; fun_prop⟩, rfl, Subtype.ext (show z 1 = z 0 by simp [z])⟩,
    a, norm_pos_iff.mp (n.symm ▸ div_pos hr hc), ?_, fun _ => rfl,
    ⟨sp 0 (nonneg a), show C.X (p i) < C.X (z 0) from ?_⟩,
    ⟨sp a le_rfl, show C.X (z a) < C.X (p i) from ?_⟩,
    spikes, slit⟩
  · rw [n, div_lt_iff₀ hc]
    exact (lt_min_iff.mp h).2
  · rw [x, t0, lt_add_iff_pos_right]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [x, ta, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
open Path.Homotopic.Quotient
lemma subdivide {Z : Type} [TopologicalSpace Z] (b : PathBasis Z α)
    {x y : Z} (q : Path x y) (a : I) :
    b.equiv (.mk q) = b.equiv (.mk (q.subpath a 1)) * b.equiv (.mk (q.subpath 0 a)) := by
  rw [← b.equiv_trans, ← mk_trans,
    eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩, Path.subpath_zero_one]
  exact (b.equiv_cast ..).symm
include C in
lemma positive [Finite α] :
    ∃ b : PathBasis ↥(range p)ᶜ α, ∀ x i, PositiveAround (p i) (b.gen x i) := by
  obtain ⟨b, hb₁, hb₂⟩ := Split.tree_basis C.tree lab
  refine ⟨b, fun x i ε hε => ?_⟩
  obtain ⟨u, y, q, a, ne, lt, e, r, l, h, g⟩ := C.circle i hε
  refine ⟨u, y, b.refPath x y, q, ne, lt, e, b.equiv.injective ?_⟩
  rw [b.equiv_gen, b.equiv_trans, b.equiv_symm, b.equiv_trans, b.equiv_refPath,
    inv_one, one_mul, mul_one, subdivide b q a, hb₁, one_mul,
    hb₂ (e:=(i, true)) (e':=(i, false)) _ _ r l]
  · simp [Split.canonical, treeSet]
    rfl
  · rw [Path.range_subpath_of_le _ _ _ (nonneg a)]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2
  · rw [Path.range_subpath_of_le _ _ _ (le_one a)]
    rintro _ ⟨t, ht, rfl⟩
    exact g t ht.1
end Cuts
variable {X : Type} [TopologicalSpace X] {f : X → ℂ}
theorem rank_cover [ConnectedSpace X] (s : Finset ℂ)
    (hc : Continuous f) (hm : ∀ x, f x ∉ s) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ)
    (hf : ∀ z ∉ s, Finite (Pfiber f z))
    (d) (hd : ∀ z ∉ s, Nat.card (Pfiber f z) = d) :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis X α) ∧
      0 < d ∧ Nat.card α + d = 1 + d*s.card := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  have pull {A : Type} [Finite A] {U : Set ℂ} (P : Parts U A) (sub : U ⊆ (range p)ᶜ) :
      ∃ B : Type, Finite B ∧ Nonempty (Parts (f ⁻¹' U) B) ∧
        Nat.card B = Nat.card A * d := by
    rw [e] at sub
    obtain ⟨B, h₁, h₂, g⟩ := P.preimage hc (h.mono sub) (fun z hz => hf z (sub hz))
    exact ⟨B, h₁, h₂, g d fun z hz => hd z (sub hz)⟩
  obtain ⟨_, _, ⟨L⟩, l⟩ := pull C.slitParts C.slit_sub
  obtain ⟨_, _, ⟨R⟩, r⟩ := pull C.spikeParts C.spikes_sub
  obtain ⟨_, _, ⟨M⟩, m⟩ := pull C.lipParts (inter_subset_left.trans C.slit_sub)
  obtain ⟨β, n, b, k⟩ := Split.rank {
    left:=L, right:=R, band:=M,
    cover:=fun x => by exact C.slit_or_spikes (by rw [e]; exact hm x)}
  refine ⟨β, n, b, ?_, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [← hd _ (hm x)]
    exact Nat.card_pos_iff.mpr ⟨⟨x, rfl⟩, hf _ (hm x)⟩
  · rw [l, r, m] at k
    simp [Nat.card_eq_fintype_card] at k ⊢
    linarith
theorem split_ramified [T2Space X] [StronglyLocallyContractibleSpace X]
    (s : Finset ℂ) (hc : Continuous f) (hf : IsClosedMap f)
    (fin : ∀ z, (f ⁻¹' {z}).Finite) (h : IsCoveringMapOn f (s:Set ℂ)ᶜ) :
    ∃ (U V : Set X) (A B E : Type), Finite A ∧ Finite B ∧ Finite E ∧
      Nonempty (Split U V A B E) := by
  let p := (Subtype.val : s → ℂ)
  have e : range p = ↑s := Subtype.range_val
  rw [←e] at h
  obtain ⟨C⟩ := Cuts.exists_cuts (p:=p) Subtype.val_injective
  obtain ⟨A, m, ⟨L⟩, -⟩ := C.slitParts.preimage hc (h.mono C.slit_sub) (fun z _ => fin z)
  obtain ⟨E, n, ⟨M⟩, -⟩ := C.stripParts.preimage hc
    (h.mono (inter_subset_left.trans C.slit_sub)) (fun z _ => fin z)
  choose B g P using fun i => Parts.ramified_convex (C.convex_strip i) (C.open_strip i)
    (C.mem_strip rfl) hc hf (fin _) (h.mono (C.strip_sub i))
  exact ⟨_, _, A, Σ i, B i, E, m, inferInstance, n, ⟨{
    left := L
    right := Parts.sigma (fun i => Classical.choice (P i))
      (fun hi hj => C.strip_unique hi hj) (preimage_iUnion ..).symm
    band := M
    cover := fun x => C.slit_or_strip (f x)
  }⟩⟩
theorem assemblyStepFreeLine : FreeLine := by
  constructor
  intro α _ s p hs
  subst s
  obtain ⟨C⟩ := Cuts.exists_cuts p.injective
  exact C.positive
end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Affine ===
section
section
noncomputable section
open Set Function Topology
namespace OAI.NumberTheory.Transcendence.Curves
open Bipartite
theorem FreeCover.assemblyStep : FreeCover where
  basis_card {k} _ {L} A ι _ := by
    have m x := (A.proj ι x).property
    have op := (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
theorem Projection.covering_over (P : Projection k A) (σ : k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)) := by
  let e := (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op : IsOpen (U (P.L.poles σ)) := (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)
open Analytic in
theorem Bipartite.smooth_split [SmoothCurve k A] [CurveTopo] [Shrinking] (σ : k →+* ℂ) :
    ∃ (U V : Set (Sol σ A)) (L R E : Type), Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E) := by
  have : CManifold (Sol σ A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol σ A)
  have := σ.charZero
  obtain ⟨P, -⟩ := Shrinking.projection k A ∅
  have pr := P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (P.covering_over σ)
theorem FreeCurve.assemblyStep [CurveTopo] [Shrinking] : FreeCurve where
  exists_basis A _ _ _ _ σ _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) σ
    obtain ⟨α, h, b, -⟩ := D.rank
    exact ⟨α, h, b⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.GalExists ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open TensorProduct Set Filter Topology
namespace Sol
variable {R A B K K' : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing K] [CommRing K']
  [Algebra R A] [Algebra R B] {ι : R →+* K}
public def tensorLift (a : Sol ι A) (b : Sol ι B) : Sol ι (A ⊗[R] B) :=
  letI := ι.toAlgebra
  equivAlgHom.symm (Algebra.TensorProduct.lift
    (equivAlgHom a) (equivAlgHom b) (fun _ _ => .all _ _))
@[simp] theorem tensorLift_tmul (a : Sol ι A) (b : Sol ι B) (x : A) (y : B) :
    tensorLift a b (x ⊗ₜ[R] y) = a x * b y := by
  let := ι.toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => .all _ _) _ _
@[simp] theorem tensorLift_comp_left (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeLeft = a := by
  apply Sol.ext; intro x; simp
@[simp] theorem tensorLift_comp_right (a : Sol ι A) (b : Sol ι B) :
    (a.tensorLift b).comp Algebra.TensorProduct.includeRight = b := by
  apply Sol.ext; intro x; simp
theorem tensor_ext {a b : Sol ι (A ⊗[R] B)}
    (hl : a.comp Algebra.TensorProduct.includeLeft = b.comp Algebra.TensorProduct.includeLeft)
    (hr : a.comp Algebra.TensorProduct.includeRight = b.comp Algebra.TensorProduct.includeRight) :
    a = b :=
  letI := ι.toAlgebra
  equivAlgHom.injective <| Algebra.TensorProduct.ext
    (congrArg equivAlgHom hl) (congrArg equivAlgHom hr)
theorem tensorLift_map_apply (σ : K →+* K') {ι' : R →+* K'}
    {a : Sol ι A} {b : Sol ι B}
    {a' : Sol ι' A} {b' : Sol ι' B}
    (ha : ∀ z, σ (a z) = a' z) (hb : ∀ z, σ (b z) = b' z)
    (z : A ⊗[R] B) : σ (a.tensorLift b z) = a'.tensorLift b' z := by
  induction z with
  | zero => simp
  | tmul x y => simp [ha, hb]
  | add u v hu hv => simp only [map_add, hu, hv]
end Sol
namespace Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' : k →+* ℂ} {σ : Gal(ℂ/ℚ)}
  {x y : Sol ι A} {x' y' : Sol ι' A}
namespace FinEt
public instance [SmoothCurve k A] (B : FinEt k A) : SmoothCurve k B :=
  SmoothCurve.of_etale k A B
public abbrev tensor (B D : FinEt k A) : FinEt k A where
  carrier := B ⊗[A] D
  etale := Algebra.Etale.comp A B _
theorem tr_tensorLift (B D : FinEt k A) (p : ProPath x y) (u : B.Fiber x) (v : D.Fiber x) :
    (B.tensor D).tr p (u.tensorLift v) = (B.tr p u).tensorLift (D.tr p v) := by
  apply Sol.tensor_ext
  · rw [← tr_comp, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
  · rw [← tr_comp, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right]
theorem tr_tensorLift_eq_iff (B D : FinEt k A) (p : ProPath x y)
    (u : B.Fiber x) (v : D.Fiber x) (u' : B.Fiber y) (v' : D.Fiber y) :
    (B.tensor D).tr p (u.tensorLift v) = u'.tensorLift v' ↔
      B.tr p u = u' ∧ D.tr p v = v' := by
  rw [tr_tensorLift]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeLeft) h,
      by simpa using congrArg (fun z => z.comp Algebra.TensorProduct.includeRight) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl
theorem exists_tr_iff (B : FinEt k A) (u : B.Fiber x) (v : B.Fiber y) :
    (∃ p, B.tr p u = v) ↔ Joined (B.point u) (B.point v) := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨q, _⟩ := (B.tr_eq_iff ..).mp h
    exact q.joined
  · intro h
    let q : ProPath (B.point u) (B.point v) := ⟨h, 1⟩
    exact ⟨(q.map (B.proj ι)).cast (B.proj_point u).symm (B.proj_point v).symm,
      (B.tr_eq_iff ..).mpr ⟨q, by
        erw [ProPath.cast_cast]
        rfl⟩⟩
end FinEt
theorem ProPath.exists_for_rel (hxy : Joined x y)
    (r : (B : FinEt k A) → B.Fiber x → B.Fiber y → Prop)
    (hj : ∀ B u v, r B u v → Joined (B.point u) (B.point v))
    (ht : ∀ B D u v w z, r B u v → r D w z → r (B.tensor D) (u.tensorLift w) (v.tensorLift z)) :
    ∃ p, ∀ B u v, r B u v → B.tr p u = v := by
  let I := (B : FinEt k A) × (u : B.Fiber x) × {v : B.Fiber y // r B u v}
  rcases isEmpty_or_nonempty I with h|h
  · exact ⟨⟨hxy, 1⟩, fun B u v h' => (h.false ⟨B, u, v, h'⟩).elim⟩
  let t (i : I) := {p | i.1.tr p i.2.1 = i.2.2.val}
  have hc i : IsClosed (t i) := ((i.1.lc _ _ _).isClopen_fiber _).isClosed
  have hn i : (t i).Nonempty := (i.1.exists_tr_iff ..).mpr (hj _ _ _ i.2.2.property)
  have hd : Directed (· ⊇ ·) t := by
    rintro ⟨B, u, v, hr⟩ ⟨D, w, z, hr'⟩
    refine ⟨⟨_, _, _, ht B D u v w z hr hr'⟩, fun p hp => ?_, fun p hp => ?_⟩
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).1
    · exact ((B.tr_tensorLift_eq_iff D p u w v z).mp hp).2
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn (fun i => (hc i).isCompact) hc
  exact ⟨p, fun B u v h => mem_iInter.mp hp ⟨B, u, v, h⟩⟩
theorem idempotent_eq_of_joined (h : Joined x y) (a : A) (ha : IsIdempotentElem a) :
    x a = y a := by
  let f (x : Sol ι A) : ({0, 1} : Set ℂ) :=
    ⟨x a, IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map x)⟩
  let p := h.somePath.map (f := f) ((Sol.continuous_apply _).subtype_mk _)
  exact congrArg Subtype.val ((isPreconnected_range p.continuous).subsingleton
    ⟨0, p.source⟩ ⟨1, p.target⟩)
variable [CurveComponents]
theorem joined_iff_idempotent [IsAlgClosed k] [SmoothCurve k A] :
    Joined x y ↔ ∀ a, IsIdempotentElem a → x a = y a := by
  have : CharZero k := ι.charZero
  refine ⟨fun h => idempotent_eq_of_joined h, fun h => ?_⟩
  obtain ⟨a, ha, h'⟩ := CurveComponents.cut x
  exact (h' y).mp ((h a ha) ▸ ((h' x).mpr (.refl x)))
theorem joined_iff_tensor_idempotent [SmoothCurve k A]
    {L : Type} [Field L] [IsAlgClosed L] [Algebra k L] (j : L →+* ℂ)
    {x y : Sol (j.comp (algebraMap k L)) A} :
    Joined x y ↔ ∀ a : L ⊗[k] A, IsIdempotentElem a → x.extendTensor a = y.extendTensor a := by
  let e : Sol j (L ⊗[k] A) ≃ₜ _ := Sol.tensorHomeomorph
  rw [← joined_iff_idempotent]
  change Joined x y ↔ Joined (e.symm x) (e.symm y)
  exact ⟨fun h => ⟨h.somePath.map e.symm.continuous⟩,
    fun h => by simpa using (show Joined _ _ from ⟨h.somePath.map e.continuous⟩)⟩
theorem joined_conj [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (h : Joined x y) : Joined x' y' := by
  let := ι.toAlgebra
  have he : ι' = (σ : ℂ →+* ℂ).comp (algebraMap k ℂ) :=
    RingHom.ext (fun a => (hx.base a).symm)
  subst ι'
  have key (x : Sol ι A) (x' : Sol ((σ : ℂ →+* ℂ).comp (algebraMap k ℂ)) A)
      (hx : Sol.Conj σ x x') (a : ℂ ⊗[k] A) :
      σ (x.extendTensor (σ := RingHom.id ℂ) a) = x'.extendTensor a := by
    induction a with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [hx b]
  refine (joined_iff_tensor_idempotent _).mpr (fun a ha => ?_)
  rw [← key x x' hx, ← key y y' hy]
  exact congrArg σ ((joined_iff_tensor_idempotent (RingHom.id ℂ)).mp h a ha)
theorem ProPath.exists_galRel [SmoothCurve k A]
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (p : ProPath x y) : ∃ p' : ProPath x' y', GalRel σ p p' := by
  let r (B : FinEt k A) (u' : B.Fiber x') (v' : B.Fiber y') :=
    ∃ u : B.Fiber x, Sol.Conj σ u u' ∧ Sol.Conj σ (B.tr p u) v'
  obtain ⟨p', hp'⟩ := ProPath.exists_for_rel (joined_conj hx hy p.joined) r (by
      rintro B u' v' ⟨u, hu, hv⟩
      exact joined_conj (σ := σ) hu hv ((B.exists_tr_iff ..).mp ⟨p, rfl⟩))
    (by
      rintro B D u' v' w' z' ⟨u, hu, hv⟩ ⟨w, hw, hz⟩
      refine ⟨u.tensorLift w, Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hu hw, ?_⟩
      rw [FinEt.tr_tensorLift]
      exact Sol.tensorLift_map_apply (σ : ℂ →+* ℂ) hv hz)
  refine ⟨p', hx, hy, fun B u u' hu => ?_⟩
  rw [hp' B u' _ ⟨u, hu, Sol.Conj.conj σ hy _⟩]
  exact .conj σ hy _
omit [CurveComponents] in
public abbrev FinEt.trivial (k A : Type) [Field k] [CommRing A] [Algebra k A] : FinEt k A where
  carrier := A
set_option maxHeartbeats 800000 in
theorem ProPath.exists_tr_of_natural [IsAlgClosed k] [SmoothCurve k A]
    (f : (B : FinEt k A) → B.Fiber x → B.Fiber y)
    (hn : ∀ (B D : FinEt k A) (g : D.carrier →ₐ[A] B.carrier) (u : B.Fiber x),
      f D (u.comp g) = (f B u).comp g) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) u, B.tr p u = f B u := by
  have : CharZero k := ι.charZero
  have hj (B : FinEt k A) (u : B.Fiber x) : Joined (B.point u) (B.point (f B u)) := by
    obtain ⟨r, hr, h⟩ := CurveComponents.cut (B.point u)
    have hu : IsUnit (u.toRingHom r) := isUnit_iff_ne_zero.mpr ((h _).mpr (.refl _))
    let D : FinEt k A :=
      { carrier := Localization.Away r
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem r hr) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift r hu,
      fun a => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes a)⟩
    apply (h _).mp
    rw [show u = v.comp i from Sol.ext fun a => (IsLocalization.Away.lift_eq r hu a).symm, hn]
    exact ((IsLocalization.Away.algebraMap_isUnit r).map (f D v)).ne_zero
  have hxy : Joined x y := by
    let B := FinEt.trivial k A
    let u : B.Fiber x := ⟨x.toRingHom, fun _ => rfl⟩
    exact ⟨((hj B u).somePath.map (B.proj ι).continuous).cast
      (B.proj_point u).symm (B.proj_point _).symm⟩
  obtain ⟨p, hp⟩ := exists_for_rel hxy (fun B u v => f B u = v)
    (by rintro B u _ rfl; exact hj B u)
    (by
      rintro B D u _ v _ rfl rfl
      apply Sol.tensor_ext
      · rw [← hn _ B, Sol.tensorLift_comp_left, Sol.tensorLift_comp_left]
      · rw [← hn _ D, Sol.tensorLift_comp_right, Sol.tensorLift_comp_right])
  exact ⟨p, fun B u => hp B u _ rfl⟩
section
variable {L M D : Type} [Field L] [CommRing M] [Nontrivial M] [CommRing D]
theorem joined_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    Joined x y := by
  let := j.toAlgebra
  obtain rfl : ι = l.comp (algebraMap k L) := RingHom.ext fun z => (hι z).symm
  let ψ : Sol (d.comp (algebraMap k L)) A := ⟨φ, hφ⟩
  have key (x : Sol (l.comp (algebraMap k L)) A) (s : D →+* M)
      (hs : ∀ z, s (d z) = ρ z)
      (hx : ∀ a, ∃ z, x a = l z ∧ s (ψ a) = ρ z)
      (b : L ⊗[k] A) :
      ∃ z, x.extendTensor b = l z ∧ s (ψ.extendTensor b) = ρ z := by
    induction b with
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b ha hb =>
      obtain ⟨u, hu, hu'⟩ := ha
      obtain ⟨v, hv, hv'⟩ := hb
      exact ⟨u+v, by simp [hu, hv, hu', hv']⟩
    | tmul z a =>
      obtain ⟨u, hu, hu'⟩ := hx a
      exact ⟨z*u, by simp [hu, hu', hs]⟩
  refine (joined_iff_tensor_idempotent l).mpr fun b hb => ?_
  obtain ⟨u, hu, hu'⟩ := key x s hs hx b
  obtain ⟨v, hv, hv'⟩ := key y t ht hy b
  rw [hu, hv, ρ.injective (hu'.symm.trans ((hid _ (hb.map _)).trans hv'))]
omit [CurveComponents] [Nontrivial M] in
private theorem tensor_match {B E : FinEt k A} {φ : A →+* D}
    {l : L →+* ℂ} {ρ : L →+* M} {s : D →+* M}
    (u : B.Fiber x) (v : E.Fiber x) (f : Sol φ B) (g : Sol φ E)
    (hf : ∀ b, ∃ z, u b = l z ∧ s (f b) = ρ z)
    (hg : ∀ b, ∃ z, v b = l z ∧ s (g b) = ρ z)
    (a : B ⊗[A] E) :
    ∃ z, u.tensorLift v a = l z ∧ s (f.tensorLift g a) = ρ z := by
  induction a with
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨z, h, h'⟩ := h₁
    obtain ⟨w, e, e'⟩ := h₂
    exact ⟨z+w, by simp [h, e, h', e']⟩
  | tmul b c =>
    obtain ⟨z, h, h'⟩ := hf b
    obtain ⟨w, e, e'⟩ := hg c
    exact ⟨z*w, by simp [h, e, h', e']⟩
theorem ProPath.exists_of_specialization [SmoothCurve k A] [IsAlgClosed L]
    (j : k →+* L) (d : L →+* D)
    (l : L →+* ℂ) (ρ : L →+* M) (s t : D →+* M)
    (hs : ∀ z, s (d z) = ρ z) (ht : ∀ z, t (d z) = ρ z)
    (hι : ∀ z, l (j z) = ι z)
    (hid : ∀ a, IsIdempotentElem a → s a = t a)
    (φ : A →+* D) (hφ : ∀ z, φ (algebraMap k A z) = d (j z))
    (hx : ∀ a, ∃ z, x a = l z ∧ s (φ a) = ρ z)
    (hy : ∀ a, ∃ z, y a = l z ∧ t (φ a) = ρ z) :
    ∃ p : ProPath x y, ∀ (B : FinEt k A) (w : Sol φ B) (u : B.Fiber x) (v : B.Fiber y),
      (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) →
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z) →
      B.tr p u = v := by
  have hxy := joined_of_specialization j d l ρ s t hs ht hι hid φ hφ hx hy
  obtain ⟨p, hp⟩ := exists_for_rel hxy
    (fun B u v => ∃ w : Sol φ B, (∀ b, ∃ z, u b = l z ∧ s (w b) = ρ z) ∧
      (∀ b, ∃ z, v b = l z ∧ t (w b) = ρ z))
    (by
      rintro B u v ⟨w, hu, hv⟩
      exact joined_of_specialization j d l ρ s t hs ht hι hid w.toRingHom
        (fun z => by rw [IsScalarTower.algebraMap_apply k A B]; exact (w.commutes _).trans (hφ _))
        hu hv)
    (by
      rintro B E u v u' v' ⟨f, hu, hv⟩ ⟨g, hu', hv'⟩
      exact ⟨f.tensorLift g, tensor_match u u' f g hu hu', tensor_match v v' f g hv hv'⟩)
  exact ⟨p, fun B w u v hu hv => hp B u v ⟨w, hu, hv⟩⟩
end
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Spread ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Function Set
open scoped TensorProduct
namespace IsChange
section
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
theorem spread [Algebra.FinitePresentation A B] {s : Set B} (hs : s.Finite) :
    ∃ (t : Set A) (g : Set B), t.Finite ∧ g.Finite ∧
      ∀ {A₀ : Type} [CommRing A₀] (f : A₀ →+* A), t ⊆ range f →
        ∃ (B₀ : Type) (_ : CommRing B₀) (_ : Algebra A₀ B₀) (h : B₀ →+* B),
          Algebra.FinitePresentation A₀ B₀ ∧ IsChange f h ∧ s ⊆ range h ∧
          h.range = Subring.closure (g ∪ range ((algebraMap A B).comp f)) := by
  let P := Algebra.Presentation.ofFinitePresentation A B
  let t := P.coeffs ∪ ⋃ b ∈ s, ((P.σ b).coeffs : Set A)
  refine ⟨t, range P.val, P.finite_coeffs.union (hs.biUnion fun _ _ => Finset.finite_toSet _),
    finite_range _, ?_⟩
  intro A₀ _ f hf
  let := f.toAlgebra
  let := ((algebraMap A B).comp f).toAlgebra
  have : IsScalarTower A₀ A B := .of_algebraMap_eq fun _ => rfl
  have : P.HasCoeffs A₀ := ⟨fun _ ha => hf (Or.inl ha)⟩
  let B₀ := P.ModelOfHasCoeffs A₀
  let e : A ⊗[A₀] B₀ ≃ₐ[A] B := P.tensorModelOfHasCoeffsEquiv A₀
  let h : B₀ →+* B := e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hh : IsChange f h := of_tensorEquiv e (fun _ => rfl)
  have mk (q : MvPolynomial _ A₀) : h (Ideal.Quotient.mk _ q) = MvPolynomial.aeval P.val q := by
    simpa only [map_one, one_mul] using! P.tensorModelOfHasCoeffsEquiv_tmul A₀ 1 q
  refine ⟨B₀, _, _, h, inferInstance, hh, ?_, ?_⟩
  · intro b hb
    have : P.σ b ∈ range (MvPolynomial.map (algebraMap A₀ A)) :=
      MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun _ ha =>
        hf (Or.inr (mem_biUnion hb ha))
    obtain ⟨q, hq⟩ := this
    exact ⟨Ideal.Quotient.mk _ q, by
      rw [mk, ← MvPolynomial.aeval_map_algebraMap A, hq, P.aeval_val_σ]⟩
  · apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [mk]
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C]
        exact Subring.subset_closure (Or.inr ⟨a, rfl⟩)
      | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X _ i hp =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact mul_mem hp (Subring.subset_closure (Or.inl ⟨i, rfl⟩))
    · apply Subring.closure_le.mpr
      rintro _ (⟨i, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X i), by rw [mk, MvPolynomial.aeval_X]⟩
      · exact ⟨_, hh.commutes r⟩
end
section
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B]
theorem transpose [Algebra R S] [Algebra A B]
    (h : IsChange (algebraMap R S) (algebraMap A B)) :
    IsChange (algebraMap R A) (algebraMap S B) := by
  refine ⟨fun _ => (h.commutes _).symm, fun g => ⟨?_, ?_⟩⟩
  · intro x y e
    have : x.toRingHom = y.toRingHom := h.hom_ext (DFunLike.congr_fun e)
      (fun _ => (x.commutes _).trans (y.commutes _).symm)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  · intro x
    have k := fun r => (x.commutes' r).symm
    exact ⟨⟨h.lift x.toRingHom g k, h.lift_apply _ _ _⟩, Sol.ext (h.lift_algebraMap _ _ _)⟩
variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)
include h
theorem finite_down (hs : σ.FaithfullyFlat) [Module.Finite S B] : Module.Finite R A := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hs
  change IsChange (algebraMap R S) f at h
  have : Module.Finite S (S ⊗[R] A) := .equiv h.tensorEquiv.symm.toLinearEquiv
  exact .of_finite_tensorProduct_of_faithfullyFlat S
theorem etale_down (hs : σ.FaithfullyFlat) [Algebra.Etale S B] : Algebra.Etale R A := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hs
  change IsChange (algebraMap R S) f at h
  have : Algebra.Etale S (S ⊗[R] A) := .of_equiv h.tensorEquiv.symm
  exact .of_etale_tensorProduct_of_faithfullyFlat S
theorem faithfullyFlat (hs : σ.FaithfullyFlat) : f.FaithfullyFlat := by
  let := σ.toAlgebra
  let := f.toAlgebra
  have : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hs
  change IsChange (algebraMap R S) (algebraMap A B) at h
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    (.of_linearEquiv _ _ h.transpose.tensorEquiv.symm.toLinearEquiv)
end
theorem field_faithfullyFlat {k K : Type} [Field k] [Field K] (σ : k →+* K) :
    σ.FaithfullyFlat := by
  let := σ.toAlgebra
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
section
variable {R S T A B C : Type} [CommRing R] [CommRing S] [CommRing T]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]
  {σ : R →+* S} {τ : S →+* T} {f : A →+* B} {p : A →+* C}
theorem cancel {g : B →+* C} (hf : IsChange σ f)
    (hp : IsChange (τ.comp σ) (g.comp f))
    (h : ∀ s, g (algebraMap S B s) = algebraMap T C (τ s)) : IsChange τ g := by
  refine ⟨h, fun k => ?_⟩
  exact ((hf.bijective (k.comp τ)).of_comp_iff' _).mp (hp.bijective k)
theorem factor (hf : IsChange σ f) (hp : IsChange (τ.comp σ) p) :
    ∃ g : B →+* C, IsChange τ g ∧ ∀ a, g (f a) = p a := by
  let g := hf.lift ((algebraMap T C).comp τ) p hp.commutes
  have e (a) : g (f a) = p a := hf.lift_apply ..
  have : g.comp f = p := DFunLike.ext _ _ e
  exact ⟨g, hf.cancel (by rw [this]; exact hp) (hf.lift_algebraMap _ _ _), e⟩
theorem finite_control (hf : IsChange σ f) {s : Set B} (hs : s.Finite) :
    ∃ t : Set S, t.Finite ∧ ∀ d : Subring B, (∀ a, f a ∈ d) →
      (∀ r ∈ t, algebraMap S B r ∈ d) → s ⊆ d := by
  have (b : B) : ∃ t : Set S, t.Finite ∧ ∀ d : Subring B, (∀ a, f a ∈ d) →
      (∀ r ∈ t, algebraMap S B r ∈ d) → b ∈ d := by
    induction b using hf.induction with
    | smul r a =>
      exact ⟨{r}, finite_singleton _, fun d ha hr => by
        rw [Algebra.smul_def]; exact d.mul_mem (hr _ rfl) (ha a)⟩
    | add _ _ h k =>
      obtain ⟨t, ht, h⟩ := h
      obtain ⟨u, hu, k⟩ := k
      exact ⟨t ∪ u, ht.union hu, fun d ha hr =>
        d.add_mem (h d ha (fun _ hr' => hr _ (Or.inl hr')))
          (k d ha (fun _ hr' => hr _ (Or.inr hr')))⟩
  choose t ht h using this
  exact ⟨_, hs.biUnion (fun b _ => ht b), fun d ha hr b hb =>
    h b d ha (fun _ h => hr _ (mem_biUnion hb h))⟩
end
end IsChange
namespace Curves
variable {k K A A' : Type} [Field k] [Field K]
  [CommRing A] [CommRing A'] [Algebra k A] [Algebra K A']
namespace FinEt
theorem spread (B : FinEt K A') {s : Set B} (hs : s.Finite) :
    ∃ (t : Set A') (g : Set B), t.Finite ∧ g.Finite ∧
      ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] {σ : k →+* K} {f : A →+* A'},
        IsChange σ f → t ⊆ range f →
        ∃ (D : FinEt k A) (p : D →+* B), IsChange f p ∧ s ⊆ range p ∧
          p.range = Subring.closure (g ∪ range ((algebraMap A' B).comp f)) := by
  obtain ⟨t, g, ht, hg, h⟩ := IsChange.spread A' B hs
  refine ⟨_, _, ht, hg, ?_⟩
  intro k A _ _ _ σ f hf he
  obtain ⟨D, _, _, p, -, hp, hp₁, hp₂⟩ := h f he
  have hff := hf.faithfullyFlat (IsChange.field_faithfullyFlat σ)
  have := hp.finite_down hff
  have := hp.etale_down hff
  exact ⟨of k A D, p, hp, hp₁, hp₂⟩
variable [Algebra k K] [Algebra.IsAlgebraic k K]
  {f : A →+* A'}
theorem spread_finite (hf : IsChange (algebraMap k K) f) (B : FinEt K A')
    {s : Set B} (hs : s.Finite) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E)
      (A₀ : Type) (_ : CommRing A₀) (_ : Algebra E A₀)
      (i : A →+* A₀) (j : A₀ →+* A') (D : FinEt E A₀) (p : D →+* B),
      j.comp i = f ∧ IsChange (algebraMap k E) i ∧
      IsChange (algebraMap E K) j ∧ IsChange j p ∧ s ⊆ range p := by
  obtain ⟨t, _, ht, -, h⟩ := B.spread hs
  obtain ⟨u, hu, h'⟩ := hf.finite_control ht
  let E := IntermediateField.adjoin k u
  have : Finite u := hu
  have hE : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hi := IsChange.tensor k E A
  obtain ⟨j, hj, e⟩ := hi.factor (τ := algebraMap E K) (p := f) (by
    rw [← IsScalarTower.algebraMap_eq]; exact hf)
  obtain ⟨D, p, hp, e', -⟩ := h hj (h' j.range
    (fun a => ⟨_, e a⟩) (fun _ r => ⟨_, hj.commutes ⟨_, IntermediateField.subset_adjoin _ _ r⟩⟩))
  exact ⟨_, hE, _, _, _, _, j, D, p, DFunLike.ext _ _ e, hi, hj, hp, e'⟩
theorem cofinal [CharZero k] (hf : IsChange (algebraMap k K) f) (B : FinEt K A') :
    ∃ (D : FinEt k A) (p : D →+* B),
      (∀ a, p (algebraMap A D a) = algebraMap A' B (f a)) ∧
      ∀ {R : Type} [CommRing R] {x : A' →+* R} {u v : Sol x B},
        (∀ d, u (p d) = v (p d)) → u = v := by
  obtain ⟨E, _, A₀, _, _, i, j, D, p, e, hi, -, hp, -⟩ := spread_finite hf B finite_empty
  let := i.toAlgebra
  let := ((algebraMap A₀ D).comp i).toAlgebra
  have : IsScalarTower A A₀ D := .of_algebraMap_eq fun _ => rfl
  change IsChange _ (algebraMap A A₀) at hi
  have h := hi.transpose
  have : Algebra.Etale k E := Cover.finite_etale_extension
  have := h.etale
  have := h.finite
  have := Algebra.Etale.comp A A₀ D
  have : Module.Finite A D := .trans A₀ D
  exact ⟨of k A D, p, fun a => by rw [← e]; exact hp.commutes (i a), hp.sol_ext⟩
theorem cofinal_tr [CharZero k] (hf : IsChange (algebraMap k K) f)
    {ι : k →+* ℂ} {ι' : K →+* ℂ} (g : C(Sol ι' A', Sol ι A))
    (hg : ∀ x a, g x a = x (f a)) {x y : Sol ι' A'} {p q : ProPath x y}
    (h : ∀ (D : FinEt k A) (v : D.Fiber (g x)),
      D.tr (p.map g) v = D.tr (q.map g) v)
    (B : FinEt K A') (u : B.Fiber x) :
    B.tr p u = B.tr q u := by
  obtain ⟨D, m, hm, e⟩ := cofinal hf B
  let v : D.Fiber (g x) := ⟨u.toRingHom.comp m, fun a => by simp [hm, hg]⟩
  apply e
  intro d
  rw [← B.tr_natural D g f hg m hm p u v (fun _ => rfl),
    ← B.tr_natural D g f hg m hm q u v (fun _ => rfl), h]
end FinEt
namespace Line
open Polynomial
variable (L : Line K)
theorem exists_change {σ : k →+* K} (h : (L.d.coeffs : Set K) ⊆ range σ) :
    ∃ L₀ : Line k, Change σ L₀ L := by
  obtain ⟨d, hd⟩ := (mem_lifts _).mp ((lifts_iff_coeffs_subset_range _).mpr h)
  exact ⟨⟨d, by rintro rfl; exact L.ne (by rw [← hd, Polynomial.map_zero])⟩, ⟨hd.symm⟩⟩
theorem spread_range {s : Set L.R} (hs : s.Finite) :
    ∃ t : Set K, t.Finite ∧ ∀ {k : Type} [Field k] {σ : k →+* K} {L₀ : Line k},
      t ⊆ range σ → ∀ h : Change σ L₀ L, s ⊆ range h.hom := by
  choose n f e using (IsLocalization.Away.surj L.d (S := L.R))
  refine ⟨_, hs.biUnion (fun x _ => (f x).coeffs.finite_toSet), ?_⟩
  intro k _ σ L₀ ht h x hx
  obtain ⟨g, hg⟩ := (mem_lifts (f x)).mp ((lifts_iff_coeffs_subset_range _).mpr
    (fun _ h => ht (mem_biUnion hx h)))
  obtain ⟨y, hy⟩ := (L₀.d_unit.pow (n x)).dvd (a := algebraMap _ L₀.R g)
  refine ⟨y, (L.d_unit.pow (n x)).mul_right_cancel ?_⟩
  rw [e, ← hg, ← h.hom_poly, hy, map_mul, map_pow, h.hom_poly, ← h.d, mul_comm]
theorem eval_mem_range {L₀ : Line k} {σ : k →+* K} (p : Sol σ L₀.R)
    (ht : p L₀.t ∈ range σ) (a : L₀.R) : p a ∈ range σ := by
  obtain ⟨t, ht⟩ := ht
  have h := L₀.eval_isUnit p
  rw [← ht, eval₂_at_apply] at h
  let q := L₀.eval (RingHom.id k) t
    (show IsUnit (Polynomial.eval t L₀.d) from isUnit_iff_ne_zero.mpr (fun e =>
      h.ne_zero (by rw [e, map_zero])))
  have hq : q L₀.t = t := L₀.eval_t _ _ _
  have : p = q.extend σ := L₀.sol_ext (by rw [Sol.extend_apply, hq, ht])
  exact ⟨q a, by rw [this]; rfl⟩
end Line
theorem exists_extend_of_mem_range {σ : k →+* K} (p : Sol σ A) (h : ∀ a, p a ∈ range σ) :
    ∃ q : Sol (.id k) A, ∀ a, σ (q a) = p a := by
  choose q hq using h
  exact ⟨⟨{ toFun := q
            map_zero' := σ.injective (by simp [hq])
            map_one' := σ.injective (by simp [hq])
            map_add' := fun _ _ => σ.injective (by simp [hq])
            map_mul' := fun _ _ => σ.injective (by simp [hq]) },
          fun _ => σ.injective ((hq _).trans (p.commutes _))⟩, hq⟩
namespace Cover
variable {L : Line K}
theorem spread_fixed (B : Cover L) {s : Set B} (hs : s.Finite)
    {t : Set (B.Pt (.id K))} (ht : t.Finite) :
    ∃ u : Set K, u.Finite ∧
      ∀ {k : Type} [Field k] {σ : k →+* K} {M : Line k},
        Line.Change σ M L → u ⊆ range σ →
        ∃ (D : Cover M) (e : Change σ D B),
          s ⊆ range e ∧ ∀ p ∈ t, ∃ q : D.Pt (.id k), ∀ d, σ (q d) = p (e d) := by
  let F : FinEt K L.R := { carrier := B }
  obtain ⟨w, g, hw, hg, H⟩ := F.spread hs
  obtain ⟨v, hv, vh⟩ := L.spread_range hw
  refine ⟨_, hv.union (ht.biUnion fun p _ => (hg.image p).insert (B.z p)), ?_⟩
  intro k _ σ M hm hr
  obtain ⟨G, f, hf, hfs, r⟩ := H hm.isChange (vh (subset_union_left.trans hr) hm)
  let D := ofRing M G
  let e : Change σ D B := ⟨f, hm, hf⟩
  refine ⟨D, e, hfs, ?_⟩
  intro p hp
  have hp' : insert (B.z p) (p '' g) ⊆ range σ :=
    fun _ h => hr (Or.inr (mem_biUnion hp h))
  apply exists_extend_of_mem_range (A := D) (e.pt _ p)
  suffices f.range ≤ σ.range.comap p.toRingHom from fun a => this ⟨a, rfl⟩
  rw [r]
  apply Subring.closure_le.mpr
  rintro x (hx|⟨a, rfl⟩)
  · exact hp' (Or.inr ⟨_, hx, rfl⟩)
  · let q : Sol σ M.R := hm.isChange.sol (.id K) (p.comp (IsScalarTower.toAlgHom K L.R B))
    change q a ∈ range σ
    apply Line.eval_mem_range q
    change p (algebraMap L.R B (hm.hom M.t)) ∈ range σ
    rw [hm.hom_t]
    exact hp' (mem_insert _ _)
theorem spread (B : Cover L) {s : Set B} (hs : s.Finite)
    {t : Set (B.Pt (.id K))} (ht : t.Finite) :
    ∃ u : Set K, u.Finite ∧
      ∀ {k : Type} [Field k] (σ : k →+* K), u ⊆ range σ →
        ∃ (M : Line k) (D : Cover M) (e : Change σ D B),
          s ⊆ range e ∧ ∀ p ∈ t, ∃ q : D.Pt (.id k), ∀ d, σ (q d) = p (e d) := by
  obtain ⟨v, hv, h⟩ := B.spread_fixed hs ht
  refine ⟨_, L.d.coeffs.finite_toSet.union hv, fun σ hσ => ?_⟩
  obtain ⟨M, hm⟩ := L.exists_change (subset_union_left.trans hσ)
  exact ⟨M, h hm (subset_union_right.trans hσ)⟩
open Filter Topology
theorem spread_qbar {ι : Type*} [Finite ι] {M : ι → Line qbar} (B : ∀ i, Cover (M i))
    {s : ∀ i, Set (B i)} (hs : ∀ i, (s i).Finite)
    {t : ∀ i, Set ((B i).Pt (.id qbar))} (ht : ∀ i, (t i).Finite)
    {v : Set qbar} (hv : v.Finite) (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), IsGalois ℚ K ∧ K₀ ≤ K ∧
      v ⊆ range (inclQbar K) ∧
      ∀ i, ∃ (L : Line K) (D : Cover L) (e : Change (inclQbar K).toRingHom D (B i)),
        s i ⊆ range e ∧ ∀ p ∈ t i, ∃ q : D.Pt (.id K), ∀ d, inclQbar K (q d) = p (e d) := by
  choose u hu d using fun i => (B i).spread (hs i) (ht i)
  let w := v ∪ ⋃ i, u i
  have hw : w.Finite := hv.union (finite_iUnion hu)
  have hs : {g : GQ | ∀ x ∈ w, g x = x} ∈ 𝓝 1 :=
    (eventually_all_finite hw).mpr fun _ _ =>
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) 1
  obtain ⟨K, hK, hg, hk, h⟩ := exists_galois_GK_subset K₀ hs
  have e : w ⊆ range (inclQbar K) :=
    fun x hx => ⟨⟨(x : ℂ), (forall_GK_apply_eq_iff K).mp (fun _ g => h g x hx)⟩, rfl⟩
  exact ⟨K, hK, hg, hk, subset_union_left.trans e, fun i =>
    d i (inclQbar K).toRingHom (fun _ hx => e (Or.inr (mem_iUnion.mpr ⟨i, hx⟩)))⟩
end Cover
end Curves
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Riemann ===
section
section
noncomputable section
open Function Set Topology
namespace OAI.NumberTheory.Transcendence.Curves
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {s : k →+* ℂ}
  {L : Line k}
namespace FinEt
public def asCover (D : Cover L) (B : FinEt k D) : Cover L :=
  letI := ((algebraMap D B).comp (algebraMap L.R D)).toAlgebra
  have : IsScalarTower L.R D B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := ((algebraMap L.R B).comp (algebraMap (Polynomial k) L.R)).toAlgebra
  { carrier := B
    towerPoly := IsScalarTower.of_algebraMap_eq fun _ => rfl
    tower := IsScalarTower.to₁₂₄ k L.R D B
    finite := .trans D _
    etale := .comp _ D _ }
public def coverMap (D : Cover L) (B : FinEt k D) : D →ₐ[L.R] B.asCover D where
  __ := algebraMap D B
  commutes' _ := rfl
lemma z_proj (D : Cover L) (B : FinEt k D) (x : Sol s B) :
    D.z (B.proj s x) = (B.asCover D).z x :=
  Cover.z_pull (B.coverMap D) x
lemma unit_or {u v : A} (h : IsCoprime u v) (x : Sol s A) :
    IsUnit (x u) ∨ IsUnit (x v) := by
  obtain ⟨a, b, e⟩ := h
  have e' := congrArg x e
  simp only [isUnit_iff_ne_zero]
  by_contra! hh
  simp [hh.1, hh.2] at e'
variable [Cover.RET] [IsAlgClosed k]
lemma full_chart (D : Cover L) (B : FinEt k A)
    (f : A →+* D) (g : Sol s D → Sol s B) (gc : Continuous g)
    (gf : ∀ x a, g x (algebraMap A B a) = x (f a)) (b : B) :
    ∃ d, ∀ x, g x b = x d := by
  obtain ⟨E, ψ, h⟩ := B.baseChange k f
  let i (x : Sol s D) : Sol s E :=
    ⟨h.lift x.toRingHom (g x).toRingHom (gf x), fun r => by
      rw [IsScalarTower.algebraMap_apply k D E r, h.lift_algebraMap]
      exact x.commutes r⟩
  have ip x d : i x (algebraMap D E d) = x d := h.lift_algebraMap ..
  have ig x v : i x (ψ v) = g x v := h.lift_apply ..
  have ic : Continuous i := by
    rw [Sol.continuous_iff]
    intro e
    induction e using h.induction with
    | smul d v =>
      simp_rw [Algebra.smul_def, map_mul, ip, ig]
      exact (Sol.continuous_apply d).mul ((Sol.continuous_apply v).comp gc)
    | add _ _ h₁ h₂ => simp_rw [map_add]; exact h₁.add h₂
  have iz (x) : (E.asCover D).z (i x) = D.z x := by
    rw [← E.z_proj, show E.proj s (i x) = x from Sol.ext (ip x)]
  obtain ⟨t, ht⟩ := (Cover.RET.full (A := E.asCover D) (B := D) i ic iz).exists
  refine ⟨t (ψ b), fun x => ?_⟩
  rw [← ig, ← ht]
  rfl
lemma full_curve {D : Type} [CommRing D] [Algebra k D] [SmoothCurve k D] (B : FinEt k A)
    (f : A →+* D) (g : Sol s D → Sol s B) (gc : Continuous g)
    (gf : ∀ x a, g x (algebraMap A B a) = x (f a)) (b : B) :
    ∃ d, ∀ x, g x b = x d := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through (A := D) s ∅
  have h (P : Projection k D) : ∃ p, ∀ x : Sol s P.B, g (x.restrict D) b = x p :=
    B.full_chart P.B ((algebraMap D P.B).comp f) _
      (gc.comp (Sol.continuous_restrict D)) (fun x a => gf _ a) b
  obtain ⟨p, hp⟩ := h T.P
  obtain ⟨q, hq⟩ := h T.Q
  have e : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    apply ext_points s
    intro x
    rw [← Sol.restrict_apply, ← Sol.restrict_apply, ← hp, ← hq]
    congr 2
    apply Sol.ext; intro a
    simp only [Sol.restrict_apply, ← IsScalarTower.algebraMap_apply]
  obtain ⟨d, rfl, rfl⟩ := T.glue_funcs e
  refine ⟨d, fun x => ?_⟩
  rcases unit_or T.coprime x with xp|xq
  · simpa using hp (Sol.liftAway _ _ x xp)
  · simpa using hq (Sol.liftAway _ _ x xq)
lemma full [SmoothCurve k A] (B D : FinEt k A)
    (g : Sol s D → Sol s B) (gc : Continuous g)
    (gf : ∀ x, B.proj s (g x) = D.proj s x) :
    ∃! f : B →ₐ[A] D, ∀ x b, g x b = x (f b) := by
  have h x a : g x (algebraMap A B a) = x (algebraMap A D a) := DFunLike.congr_fun (gf x) a
  choose f hf using B.full_curve _ g gc h
  exact ⟨{
    toFun := f
    map_zero' := ext_points s fun x => by rw [← hf, map_zero, map_zero]
    map_one' := ext_points s fun x => by rw [← hf, map_one, map_one]
    map_add' u v := ext_points s fun x => by rw [← hf, map_add, map_add, hf, hf]
    map_mul' u v := ext_points s fun x => by rw [← hf, map_mul, map_mul, hf, hf]
    commutes' a := ext_points s fun x => by rw [← hf, h]
  }, fun x b => hf b x,
    fun _ hi => AlgHom.ext fun b => ext_points s fun x => (hi x b).symm.trans (hf b x)⟩
end FinEt
variable {Y : Type} [TopologicalSpace Y]
namespace FinEt
public def ofCover {B D : Cover L} (f : B →ₐ[L.R] D) : FinEt k B :=
  letI := f.toAlgebra
  have : IsScalarTower L.R B D := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  { carrier := D
    tower := IsScalarTower.to₁₃₄ k L.R B D
    etale := .of_restrictScalars L.R _ _
    finite := .of_restrictScalars_finite L.R _ _ }
lemma realize_over [Cover.RET] [IsAlgClosed k] {B : Cover L}
    {p : Y → Sol s B} (hp : FinCovering p) :
    ∃ (E : FinEt k B) (e : Sol s E ≃ₜ Y), ∀ x, p (e x) = E.proj s x := by
  have hb : FinCovering (B.proj s) := ⟨B.isCoveringMap s, B.finite_fiber_proj s⟩
  obtain ⟨D, d, hd⟩ := Cover.RET.ess_surj L s _
    (hb.comp hp).covering (hb.comp hp).finite_fiber
  have hz x : B.z (p (d.symm x)) = D.z x := by
    have := hd (d.symm x)
    rw [d.apply_symm_apply] at this
    exact congrArg Subtype.val this.symm
  obtain ⟨f, hf⟩ := (Cover.RET.full (A := B) (B := D) (p ∘ d.symm)
    (hp.covering.continuous.comp d.symm.continuous) hz).exists
  exact ⟨ofCover f, d.symm, congrFun hf.symm⟩
end FinEt
lemma FinCovering.homeo_comp {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {p : Y → X} (hp : FinCovering p) (e : X ≃ₜ Z) : FinCovering (e ∘ p) where
  covering := hp.covering.homeomorph_comp e
  finite_fiber z := (hp.finite_fiber (e.symm z)).subset (fun _ h =>
    e.injective ((show _ = z from h).trans (e.apply_symm_apply z).symm))
namespace Riemann
public def locus (p : Y → Sol s A) (a : A) := {y | p y a ≠ 0}
public structure Chart (p : Y → Sol s A) where
  P : Projection k A
  E : FinEt k P.B
  e : Sol s E ≃ₜ locus p P.s
  comm (x : Sol s E) : p (e x) = (E.proj s x).restrict A
variable {p : Y → Sol s A}
lemma exists_chart [Cover.RET] [IsAlgClosed k] (hp : FinCovering p) (P : Projection k A) :
    ∃ C : Chart p, C.P = P := by
  obtain ⟨E, e, h⟩ := FinEt.realize_over ((hp.restrictPreimage _).homeo_comp
    (Sol.awayHomeo P.B P.s (ι := s)).symm)
  exact ⟨⟨P, E, e, fun x => by rw [← h x]; exact (Sol.restrict_awayHomeo_symm (ι:=s) P.B P.s
    ⟨p (e x), (e x).property⟩).symm⟩, rfl⟩
namespace Chart
variable (C D : Chart p)
public abbrev pullA : A →+* C.E :=
  (algebraMap C.P.B C.E).comp (algebraMap A C.P.B)
lemma comm_apply (x : Sol s C.E) (a) :
    p (C.e x) a = x (C.pullA a) :=
  DFunLike.congr_fun (C.comm x) a
lemma pullA_unit : IsUnit (C.pullA C.P.s) :=
  (IsLocalization.Away.algebraMap_isUnit C.P.s : IsUnit (algebraMap A C.P.B C.P.s)).map (algebraMap C.P.B C.E)
section
variable [Cover.RET] [IsAlgClosed k]
lemma plot {R : Type} [CommRing R] [Algebra k R] [SmoothCurve k R]
    (f : A →+* R) (fu : IsUnit (f C.P.s))
    (g : Sol s R → locus p C.P.s) (gc : Continuous g)
    (gf : ∀ x a, p (g x) a = x (f a)) (b : C.E) :
    ∃ r, ∀ x, C.e.symm (g x) b = x r := by
  refine C.E.full_curve (IsLocalization.Away.lift C.P.s fu) (C.e.symm ∘ g)
    (C.e.symm.continuous.comp gc) ?_ b
  intro x
  suffices h : (C.e.symm (g x)).toRingHom.comp (algebraMap C.P.B C.E) =
      x.toRingHom.comp (IsLocalization.Away.lift C.P.s fu) from DFunLike.congr_fun h
  apply IsLocalization.ringHom_ext (Submonoid.powers C.P.s)
  ext a
  change (C.e.symm (g x)) (C.pullA a) = x (IsLocalization.Away.lift C.P.s fu (algebraMap A C.P.B a))
  rw [← comm_apply, Homeomorph.apply_symm_apply, gf, IsLocalization.Away.lift_eq]
lemma extend_pow (b : C.E) (u : Y → ℂ) (hu : ∀ x, u (C.e x) = x b) :
    ∃ (n : ℕ) (c : D.E),
      ∀ x, u (D.e x) * p (D.e x) C.P.s ^ n = x c := by
  let r := D.pullA C.P.s
  let R := Localization.Away r
  have : Algebra.Etale D.E R := .of_isLocalizationAway r
  have : SmoothCurve k R := .of_etale k D.E _
  have unit : IsUnit (algebraMap D.E R r) := IsLocalization.Away.algebraMap_isUnit r
  let g (x : Sol s R) : locus p C.P.s :=
    ⟨D.e (x.restrict D.E), by
      change p _ _ ≠ 0
      rw [D.comm_apply]
      exact (unit.map x).ne_zero⟩
  obtain ⟨z, hz⟩ := C.plot ((algebraMap D.E R).comp D.pullA) unit g
    (((continuous_subtype_val.comp D.e.continuous).comp (Sol.continuous_restrict _)).subtype_mk _)
    (fun x a => D.comm_apply _ _) b
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj r z
  refine ⟨n+1, c*r, fun x => ?_⟩
  rw [D.comm_apply, map_mul, pow_succ, ← mul_assoc]
  change _ * x r = _
  by_cases hx : x r = 0
  · rw [hx, mul_zero, mul_zero]
  obtain ⟨x, rfl⟩ : ∃ x' : Sol s R, x'.restrict D.E = x :=
    ⟨_, Sol.restrict_liftAway _ _ _ (isUnit_iff_ne_zero.mpr hx)⟩
  have e := hu (C.e.symm (g x))
  rw [Homeomorph.apply_symm_apply, hz] at e
  change u (g x) * _ * _ = _
  rw [e, Sol.restrict_apply, Sol.restrict_apply,
    ← map_pow, ← map_mul, hc]
end
omit [TopologicalSpace Y] in
public def base (p : Y → Sol s A) : A →+* (Y → ℂ) :=
  RingHom.pi (fun y => (p y).toRingHom)
public def reg : Subring (Y → ℂ) where
  carrier := {u | ∃ b, ∀ x, u (C.e x) = x b}
  zero_mem' := ⟨0, fun x => (map_zero x).symm⟩
  one_mem' := ⟨1, fun x => (map_one x).symm⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, fun x => by rw [Pi.add_apply, h, h', map_add]⟩
  neg_mem' := fun ⟨a, h⟩ => ⟨-a, fun x => by rw [Pi.neg_apply, h, map_neg]⟩
  mul_mem' := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a * b, fun x => by rw [Pi.mul_apply, h, h', map_mul]⟩
lemma base_mem (a) : base p a ∈ C.reg :=
  ⟨C.pullA a, fun x => C.comm_apply x a⟩
variable {R : Type} [CommRing R] [Algebra A R] [Algebra k R]
public structure Model (q : Y → Sol s R) : Prop where
  comm (y a) : q y (algebraMap A R a) = p y a
  sep {r r'} : (∀ y, q y r = q y r') → r = r'
  funs : range (fun r y => q y r) = ((C.reg ⊓ D.reg : Subring (Y → ℂ)) : Set (Y → ℂ))
lemma exists_model :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra k R)
      (_ : IsScalarTower k A R) (q : Y → Sol s R), C.Model D q := by
  let R := C.reg ⊓ D.reg
  have h (a) : base p a ∈ R := ⟨C.base_mem a, D.base_mem a⟩
  let := ((base p).codRestrict R h).toAlgebra
  let := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q (y : Y) : Sol s R :=
    ⟨(Pi.evalRingHom _ y).comp R.subtype, fun k => (p y).commutes k⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, this, q,
    fun _ _ => rfl, fun h => Subtype.ext (funext h), ?_⟩
  exact Subtype.range_val
variable {q : Y → Sol s R}
lemma Model.symm (m : C.Model D q) : D.Model C q :=
  ⟨m.comm, m.sep, by rw [m.funs, inf_comm]⟩
lemma Model.res_exists [Cover.RET] [IsAlgClosed k] (m : C.Model D q) :
    ∃ (_ : Algebra R C.E) (_ : IsScalarTower k R C.E),
      (∀ x, q (C.e x) = x.restrict R) ∧
      (∀ a, algebraMap R C.E (algebraMap A R a) = C.pullA a) ∧
      IsLocalization.Away (algebraMap A R C.P.s) C.E := by
  have reg r : ∃ b, ∀ x, q (C.e x) r = x b :=
    (m.funs.le (mem_range_self r)).1
  choose f hf using reg
  let F : R →ₐ[k] C.E :=
    { toFun := f
      map_zero' := ext_points s fun x => by rw [← hf, map_zero, map_zero]
      map_one' := ext_points s fun x => by rw [← hf, map_one, map_one]
      map_add' a b := ext_points s fun x => by rw [← hf, map_add, map_add, hf, hf]
      map_mul' a b := ext_points s fun x => by rw [← hf, map_mul, map_mul, hf, hf]
      commutes' a := ext_points s fun x => by rw [← hf, Sol.commutes, Sol.commutes] }
  let := F.toAlgebra
  have : IsScalarTower k R C.E :=
    IsScalarTower.of_algebraMap_eq fun a => (F.commutes a).symm
  have hf : ∀ r x, q (C.e x) r = x (algebraMap R C.E r) := hf
  have e (a) : algebraMap R C.E (algebraMap A R a) = C.pullA a :=
    ext_points s fun x => by rw [← hf, m.comm, C.comm_apply]
  refine ⟨inferInstance, this, fun x => Sol.ext fun a => hf a x, e,
    .mk _ (by rw [e]; exact C.pullA_unit) ?_ ?_⟩
  · intro b
    classical
    let u (y : Y) := if h : y ∈ locus p C.P.s then C.e.symm ⟨y, h⟩ b else 0
    have hu (x) : u (C.e x) = x b := by simp [u]
    obtain ⟨n, c, hc⟩ := C.extend_pow D b u hu
    let v (y) := u y * p y C.P.s ^ n
    have hv x : v (C.e x) = x (b * C.pullA C.P.s ^ n) := by
      rw [map_mul, map_pow, ← C.comm_apply, ← hu]
    obtain ⟨r, hr⟩ := m.funs.ge (show v ∈ (C.reg ⊓ D.reg) from ⟨⟨_, hv⟩, c, hc⟩)
    rw [e]
    exact ⟨n, r, ext_points s fun x => by rw [← hv, ← hf, ← hr]⟩
  · intro r r' h
    refine ⟨1, m.sep fun y => ?_⟩
    rw [pow_one, map_mul, map_mul, m.comm]
    by_cases hy : p y C.P.s = 0
    · rw [hy, zero_mul, zero_mul]
    obtain ⟨x, hx⟩ := C.e.surjective ⟨y, hy⟩
    rw [← show (C.e x).val = y from congrArg Subtype.val hx, hf, hf, h]
variable {C D}
lemma Model.finite_etale [Cover.RET] [IsAlgClosed k]
    (m : C.Model D q) (h : IsCoprime C.P.s D.P.s) :
    Module.Finite A R ∧ Algebra.Etale A R := by
  rw [← RingHom.finite_algebraMap, ← RingHom.etale_algebraMap]
  refine (RingHom.finite_ofLocalizationSpan.and RingHom.Etale.ofLocalizationSpan).ofIsLocalization
    (RingHom.finite_respectsIso.and RingHom.Etale.respectsIso)
    _ {C.P.s, D.P.s} ((Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_pair.mpr h)) ?_
  rintro ⟨a, ha⟩
  obtain ⟨B, B', mb, rfl⟩ : ∃ B B' : Chart p, B.Model B' q ∧ a = B.P.s :=
    ha.elim (fun e => ⟨_, _, m, e⟩) (fun e => ⟨_, _, m.symm, e⟩)
  obtain ⟨_, _, -, e, hloc⟩ := Model.res_exists _ _ mb
  exact ⟨B.P.B, B.E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hloc, algebraMap _ _, (RingHom.ext e).symm,
    RingHom.finite_algebraMap.mpr inferInstance, RingHom.etale_algebraMap.mpr inferInstance⟩
variable [IsScalarTower k A R] [Cover.RET] [IsAlgClosed k]
lemma Model.pt (m : C.Model D q) (h : IsCoprime C.P.s D.P.s) (hp : Continuous p)
    (x : Sol s R) :
    ∃ y, q y = x ∧ ContinuousAt q y ∧ ∀ z, q z = x → z = y := by
  obtain ⟨B, B', mb, u⟩ : ∃ B B' : Chart p, B.Model B' q ∧
      IsUnit (x (algebraMap A R B.P.s)) :=
    (FinEt.unit_or h (x.restrict A)).elim (fun e => ⟨_, _, m, e⟩) (fun e => ⟨_, _, m.symm, e⟩)
  obtain ⟨_, _, e, -, _⟩ := Model.res_exists _ _ mb
  obtain ⟨x, rfl⟩ : ∃ w : Sol s B.E, w.restrict R = x :=
    ⟨_, Sol.restrict_liftAway _ _ _ u⟩
  refine ⟨B.e x, e x, ?_, fun z hz => ?_⟩
  · have o : IsOpen (locus p B.P.s) := (Sol.isOpen_away B.P.s).preimage hp
    apply (o.isOpenEmbedding_subtypeVal.comp B.e.isOpenEmbedding).continuousAt_iff.mp
    rw [show q ∘ (Subtype.val ∘ B.e) = Sol.restrict R from funext e]
    exact (Sol.continuous_restrict R).continuousAt
  · have uz : p z B.P.s ≠ 0 := by rw [← mb.comm, hz]; exact u.ne_zero
    obtain ⟨w, hw⟩ := B.e.surjective ⟨z, uz⟩
    obtain rfl := congrArg Subtype.val hw
    rw [e] at hz
    rw [Sol.restrict_injective (Submonoid.powers (algebraMap A R B.P.s)) hz]
end Chart
end Riemann
open Riemann
lemma FinEt.realize [Cover.RET] [IsAlgClosed k] [SmoothCurve k A]
    {p : Y → Sol s A} (hp : FinCovering p) :
    ∃ (B : FinEt k A) (e : Y ≃ₜ Sol s B), ∀ y, B.proj s (e y) = p y := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through (A := A) s ∅
  obtain ⟨C, hC⟩ := exists_chart hp T.P
  obtain ⟨D, hD⟩ := exists_chart hp T.Q
  have h : IsCoprime C.P.s D.P.s := by rw [hC, hD]; exact T.coprime
  obtain ⟨R, _, _, _, _, q, m⟩ := C.exists_model D
  obtain ⟨_, _⟩ := m.finite_etale h
  let B : FinEt k A := ⟨R⟩
  have comm y : B.proj s (q y) = p y := Sol.ext (m.comm y)
  choose r hr hc hu using m.pt h hp.covering.continuous
  have cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun y => hu _ y rfl ▸ hc (q y)
  have fq : FinCovering q :=
    (B.proj_finCovering s).of_comp cont (by rwa [show B.proj s ∘ q = p from funext comm])
  let e : Y ≃ Sol s B := ⟨q, r, fun y => (hu _ y rfl).symm, hr⟩
  exact ⟨B, e.toHomeomorphOfContinuousOpen cont fq.covering.isOpenMap, comm⟩
variable [Cover.RET] [CurveTopo] [SmoothCurve k A]
open Analytic in
lemma FinEt.realize_action [IsAlgClosed k]
    {F : Sol s A → Type} [∀ x, Finite (F x)] (T : PathAction F) :
    ∃ B : FinEt k A, Nonempty (T.Iso (B.action s)) := by
  have : CManifold (Sol s A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol s A)
  obtain ⟨E, _, p, hp, ⟨i⟩⟩ := T.exists_finCovering
  obtain ⟨B, e, h⟩ := FinEt.realize hp
  exact ⟨B, ⟨(i.trans (Covering.isoFiberOver _ _ e h)).trans (B.fiberIso s)⟩⟩
lemma ProPath.detect_algClosed [IsAlgClosed k] {x y : Sol s A} {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) : p = q := by
  apply ProPath.ext
  intro D _ T d
  obtain ⟨B, ⟨i⟩⟩ := FinEt.realize_action T
  apply (i.e y).injective
  rw [← i.proAct, ← i.proAct]
  exact h B _
omit [Cover.RET] [CurveTopo] in
lemma ProPath.map_surj_homeo {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (x y : X) :
    Surjective (ProPath.map (x:=x) (y:=y) (⟨e, e.continuous⟩ : C(X, Y))) := by
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  intro p
  refine ⟨(p.map g).cast (e.left_inv x).symm (e.left_inv y).symm, ?_⟩
  erw [map_cast, map_leftInverse, cast_cast, cast_rfl]
  exact e.right_inv
open scoped TensorProduct in
lemma ProPath.detect {x y : Sol s A} {p q : ProPath x y}
    (h : ∀ (B : FinEt k A) (u : B.Fiber x), B.tr p u = B.tr q u) : p = q := by
  let := s.toAlgebra
  have := s.charZero
  let K := algebraicClosure k ℂ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let e : Sol (algebraMap K ℂ) (K ⊗[k] A) ≃ₜ Sol s A := Sol.tensorHomeomorph
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  obtain ⟨p, rfl⟩ := map_surj_homeo e x y p
  obtain ⟨q, rfl⟩ := map_surj_homeo e x y q
  congr 1
  exact detect_algClosed (FinEt.cofinal_tr (IsChange.tensor k K A)
    ⟨e, e.continuous⟩ (fun _ _ => rfl) h)
theorem ProGalois.assemblyStep [CurveComponents] : ProGalois where
  exists_unique hx hy p := by
    obtain ⟨q, hq⟩ := ProPath.exists_galRel hx hy p
    refine ⟨q, hq, ?_⟩
    intro r hr
    apply ProPath.detect
    intro B u
    obtain ⟨u, rfl⟩ := (Sol.conj _ hx).surjective u
    exact (ProPath.GalRel.tr_conj hr B u).trans (hq.tr_conj B u).symm
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.ArithmeticBridge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
open Set Function Topology
open scoped TensorProduct
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
section Descent
variable [Algebra k ℂ]
private def twist (σ : Gal(ℂ/k)) : ℂ ⊗[k] A →ₐ[k] ℂ ⊗[k] A :=
  Algebra.TensorProduct.map σ.toAlgHom (.id k A)
private lemma twist_mul (σ τ : Gal(ℂ/k)) (z : ℂ ⊗[k] A) :
    twist σ (twist τ z) = twist (σ*τ) z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, map_add, map_add, h, g]
  | tmul => simp [twist]
private lemma twist_one (z : ℂ ⊗[k] A) : twist 1 z = z := by
  induction z with
  | zero => simp
  | add x y h g => rw [map_add, h, g]
  | tmul => simp [twist]
private lemma descend (z : ℂ ⊗[k] A) (h : ∀ σ, twist σ z = z) :
    ∃ a : A, (1:ℂ) ⊗ₜ[k] a = z := by
  have := (algebraMap k ℂ).charZero
  let b := Module.Free.chooseBasis k A
  let d := b.baseChange ℂ
  have hb (i) (σ : Gal(ℂ/k)) (w : ℂ ⊗[k] A) :
      σ (d.repr w i) = d.repr (twist σ w) i := by
    induction w with
    | zero => simp
    | add _ _ e g => simp only [map_add, Finsupp.add_apply, e, g]
    | tmul => simp [d, twist]; rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]
  change z ∈ (Algebra.TensorProduct.includeRight : A →ₐ[k] ℂ ⊗[k] A).range
  rw [← d.linearCombination_repr z]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply sum_mem
  intro i _
  obtain ⟨r, e⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff k (d.repr z i)).mp
    (fun σ => by rw [hb, h]))
  rw [← e, algebraMap_smul]
  rw [show d i = (1:ℂ) ⊗ₜ[k] b i by simp [d]]
  refine ⟨r • b i, ?_⟩
  simp
private def satIdeal (e : ℂ ⊗[k] A) : Ideal (ℂ ⊗[k] A) :=
  Ideal.span (range fun σ => twist σ e)
private lemma saturated [Algebra.FiniteType k A] (e : ℂ ⊗[k] A) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ 1 ⊗ₜ a ∈ satIdeal e ∧ (1 ⊗ₜ a) * e = e := by
  have mem (σ) : twist σ e ∈ satIdeal e := Ideal.subset_span ⟨_, rfl⟩
  have h : satIdeal e ≤ satIdeal e * satIdeal e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change twist σ e ∈ satIdeal e * satIdeal e
    exact (he.map (twist σ)).eq ▸ Ideal.mul_mem_mul (mem σ) (mem σ)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨r, hr, g⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian _) h
  simp only [smul_eq_mul] at g
  have t (σ) : twist σ r ∈ satIdeal e := by
    have : satIdeal e ≤ Ideal.comap (twist σ) (satIdeal e) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨τ, rfl⟩
      change twist σ (twist τ e) ∈ satIdeal e
      rw [twist_mul]
      exact mem _
    exact this hr
  obtain ⟨a, rfl⟩ := descend r (fun σ => by
    have := congrArg (twist σ) (g _ (t σ⁻¹))
    rwa [map_mul, twist_mul, mul_inv_cancel, twist_one, mul_comm, g _ (t σ)] at this)
  refine ⟨a, ?_, hr, g _ (by simpa only [twist_one] using mem 1)⟩
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k ℂ).injective
  rw [map_mul]
  exact g _ hr
end Descent
variable {ι : k →+* ℂ}
lemma conjugate_joined [SmoothCurve k A] [CurveComponents]
    (x y : Sol ι A)
    (h : ∀ a, IsIdempotentElem a → x a = y a) :
    ∃ (σ : Gal(ℂ/ℚ)) (z : Sol ι A), Sol.Conj σ x z ∧ Joined z y := by
  let := ι.toAlgebra
  let f : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol ι A := Sol.tensorHomeomorph
  have tm (w) (c : ℂ) (a : A) : f.symm w (c ⊗ₜ a) = c * w a :=
    w.extendTensor_tmul (σ:=RingHom.id ℂ) c a
  obtain ⟨e, he, cut⟩ := CurveComponents.cut (f.symm y)
  obtain ⟨a, ha, ma, g⟩ := saturated e he
  have h₁ : f.symm y e ≠ 0 := (cut _).mpr (.refl _)
  have h₂ : f.symm x (1 ⊗ₜ a) ≠ 0 := by
    rw [tm, h a ha, ← tm]
    exact left_ne_zero_of_mul (by rw [← map_mul, g]; exact h₁)
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(ℂ/k), f.symm x (twist τ e) ≠ 0 := by
    by_contra! k
    have : satIdeal e ≤ RingHom.ker (f.symm x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨τ, rfl⟩; exact k τ)
    exact h₂ (this ma)
  have := ι.charZero
  let σ : Gal(ℂ/ℚ) := τ.symm.restrictScalars ℚ
  let z := Sol.conj σ (fun a => τ.symm.commutes a : ∀ a, σ (ι a) = ι a) x
  have tw (b) : f.symm x (twist τ b) = τ (f.symm z b) := by
    induction b with
    | zero => simp
    | add _ _ h g => simp only [map_add, h, g]
    | tmul c d =>
      have : τ (z d) = x d := τ.apply_symm_apply _
      simp [twist, tm, this]
  rw [tw, map_ne_zero_iff _ τ.injective] at hτ
  refine ⟨σ, z, fun _ => rfl, ?_⟩
  have j : Joined (f (f.symm z)) (f (f.symm y)) :=
    ⟨((cut _).mp hτ).symm.somePath.map f.continuous⟩
  simpa using j
variable (x : Sol ι A)
public structure Actions (G : Type*) [TopologicalSpace G] where
  act (B : FinEt k A) : G → Equiv.Perm (B.Fiber x)
  lc (B) (u) : IsLocallyConstant (fun g => act B g u)
  natural {B D} (f : D.carrier →ₐ[A] B.carrier) (g : G) (u : B.Fiber x) :
    act D g (u.comp f) = (act B g u).comp f
namespace Actions
variable {x} {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (r : Actions x G)
set_option maxHeartbeats 800000 in
lemma preserves_idempotent (B : FinEt k A) (g : G) (u : B.Fiber x)
    (a : B) (ha : IsIdempotentElem a) :
    u a = r.act B g u a := by
  have nz (a : B) (ha : IsIdempotentElem a) (h : u a ≠ 0) :
      r.act B g u a ≠ 0 := by
    have hu : IsUnit (u.toRingHom a) := isUnit_iff_ne_zero.mpr h
    let D : FinEt k A :=
      { carrier := Localization.Away a
        etale := Algebra.Etale.comp A B _
        finite := .of_surjective (IsScalarTower.toAlgHom A B _).toLinearMap
          (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem a ha) }
    let i : B →ₐ[A] D := IsScalarTower.toAlgHom ..
    let v : D.Fiber x := ⟨IsLocalization.Away.lift a hu,
      fun b => by rw [← i.commutes]; exact (IsLocalization.Away.lift_eq ..).trans (u.commutes b)⟩
    rw [show u = v.comp i from Sol.ext fun b => (IsLocalization.Away.lift_eq a hu b).symm,
      r.natural]
    exact ((IsLocalization.Away.algebraMap_isUnit a).map (r.act D g v)).ne_zero
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map u) with h|h
  · have n := nz _ ha.one_sub (by simp [h])
    rw [map_sub, map_one, sub_ne_zero] at n
    exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_right (Ne.symm n)).symm
  · exact h.trans ((IsIdempotentElem.iff_eq_zero_or_one.mp (ha.map _)).resolve_left
      (nz a ha (by simp [h]))).symm
public def Complete : Prop :=
  ∀ (B : FinEt k A) (u v : B.Fiber x),
    (∀ a, IsIdempotentElem a → u a = v a) → ∃ g : G, r.act B g u = v
lemma exists_match [CompactSpace G] (c : r.Complete)
    (s : Actions x H) (h : H) : ∃ g : G, ∀ B, r.act B g = s.act B h := by
  let I := (B : FinEt k A) × B.Fiber x
  have : Nonempty I := ⟨FinEt.trivial k A, x.toRingHom, fun _ => rfl⟩
  let t (i : I) := {g | r.act i.1 g i.2 = s.act i.1 h i.2}
  have cn i : (t i).Nonempty := c _ _ _ (s.preserves_idempotent _ h _)
  have cl i : IsClosed (t i) := ((r.lc _ _).isClopen_fiber _).isClosed
  have d : Directed (· ⊇ ·) t := by
    have sub {B D : FinEt k A} (f : D →ₐ[A] B) (u : B.Fiber x) (v : D.Fiber x)
        (e : u.comp f = v) : t ⟨B, u⟩ ⊆ t ⟨D, v⟩ := by
      intro g (m : r.act B g u = s.act B h u)
      change r.act D g v = s.act D h v
      rw [← e, r.natural, s.natural, m]
    rintro ⟨B, u⟩ ⟨D, v⟩
    exact ⟨⟨B.tensor D, u.tensorLift v⟩,
      sub _ _ _ (Sol.tensorLift_comp_left u v),
      sub _ _ _ (Sol.tensorLift_comp_right u v)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d cn (fun i => (cl i).isCompact) cl
  exact ⟨g, fun B => Equiv.ext fun u => mem_iInter.mp hg ⟨B, u⟩⟩
end Actions
section Et
public abbrev point := OverPoint.ofRing x.toRingHom
public abbrev Γ := EtPath (point x) (point x)
public def cmp (B : FinEt k A) : Sol (point x).rv B ≃ B.Fiber x :=
  EtSite.solCast (OverPoint.rv_ofRing _)
variable [ConnectedSpace (PrimeSpectrum A)]
open Site.FPath
public def perm (B : FinEt k A) : Γ x →* Equiv.Perm (B.Fiber x) :=
  MonoidHom.mk' (fun g => (cmp x B).symm.trans (g.trSol.trans (cmp x B))) (by
    intro g h
    change (cmp x B).symm.trans ((h.trans g).trSol.trans _) = _
    rw [trSol_trans]
    ext; rfl)
lemma lc_perm (B : FinEt k A) : IsLocallyConstant (perm x B) :=
  locallyConstant_trSol.comp
    (fun e => (cmp x B).symm.trans (e.trans (cmp x B)))
public def et : Actions x (Γ x) where
  act B := perm x B
  lc B u := (lc_perm x B).comp (fun e => e u)
  natural {B D} f g u := congrArg (cmp x D) (trSol_comp g ((cmp x B).symm u) f)
lemma et_complete : (et x).Complete := by
  intro B u v h
  let P w := ∃ g, perm x B g u = w
  have inv (g) (w) : P w → P (perm x B g w) := by
    rintro ⟨k, rfl⟩
    exact ⟨g*k, by rw [map_mul]; rfl⟩
  have iff (g) (w) : P (perm x B g w) ↔ P w :=
    ⟨fun a => by simpa using inv g⁻¹ _ a, inv g w⟩
  obtain ⟨a, ha, d⟩ := EtSite.invariant_idem (x:=point x) (fun s => P (cmp x B s))
    (fun g s => iff g (cmp x B s))
  have k (w) : P w ↔ w a = 1 := by
    have e := d _ (.refl _) ((cmp x B).symm w)
    rw [trSol_refl, Equiv.refl_apply, Equiv.apply_symm_apply] at e
    change w a = _ at e
    rw [e]
    simp
  change P v
  rw [k, ← h a ha, ← k]
  exact ⟨1, by simp⟩
lemma full (B D : FinEt k A) (f : B.Fiber x → D.Fiber x)
    (hf : ∀ g u, perm x D g (f u) = f (perm x B g u)) :
    ∃ φ : D →ₐ[A] B, ∀ u : B.Fiber x, u.comp φ = f u := by
  obtain ⟨φ, h⟩ := EtSite.full (x:=point x)
    (fun s => (cmp x D).symm (f (cmp x B s)))
    (fun g s => congrArg (cmp x D).symm (hf g (cmp x B s)))
  exact ⟨φ, fun u => congrArg (cmp x D) (h ((cmp x B).symm u))⟩
end Et
section Pairs
public structure Pair where
  σ : Gal(ℂ/ℚ)
  fix : Sol.Conj σ x x
  p : ProPath x x
namespace Pair
variable {x}
public def key (g : Pair x) : GQ × ProPath x x := (galRes g.σ, g.p)
public instance : TopologicalSpace (Pair x) := .induced key inferInstance
lemma inducing : IsInducing (key (x:=x)) := ⟨rfl⟩
lemma continuous_p : Continuous (p (x:=x)) := inducing.continuous.snd
lemma continuous_σ : Continuous (galRes ∘ σ (x:=x)) := inducing.continuous.fst
lemma compact (hx : x.Algebraic) : CompactSpace (Pair x) := by
  let q (a : A) : qbar := ⟨x a, hx a⟩
  have e : range (key (x:=x)) = ⋂ a, {z | z.1 (q a) = q a} := by
    ext ⟨s, p⟩
    obtain ⟨σ, rfl⟩ := galRes_surjective s
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, m⟩ a
      rw [← show galRes g.σ = galRes σ from congrArg Prod.fst m]
      exact Subtype.ext ((coe_galRes ..).trans (g.fix a))
    · intro h
      exact ⟨⟨σ, fun a => (coe_galRes σ (q a)).symm.trans (congrArg Subtype.val (h a)), p⟩, rfl⟩
  constructor
  rw [inducing.isCompact_iff, image_univ, e]
  refine (isClosed_iInter fun a => ?_).isCompact
  have lc : IsLocallyConstant (fun s : GQ => s (q a)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _))
  exact ((lc.isClopen_fiber _).isClosed.preimage continuous_fst)
public def move (g : Pair x) (B : FinEt k A) : Equiv.Perm (B.Fiber x) :=
  (Sol.conj g.σ g.fix).trans (B.tr g.p)
public def family (hx : x.Algebraic) : Actions x (Pair x) where
  act B g := g.move B
  lc B u := by
    have c := (B.algebraic hx u).continuous_conj σ continuous_σ (fun g => g.fix)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have j : ∀ᶠ g' in 𝓝 g, Sol.conj g'.σ g'.fix u = Sol.conj g.σ g.fix u :=
      c.tendsto g ((isOpen_discrete {Sol.conj g.σ g.fix u}).mem_nhds rfl)
    filter_upwards [j,
      (continuous_p.tendsto g).eventually ((IsLocallyConstant.iff_eventually_eq _).mp
        (B.lc _ _ (Sol.conj g.σ g.fix u)) g.p)]
      with g' h h'
    change B.tr g'.p (Sol.conj g'.σ g'.fix u) = _
    rw [h]
    exact h'
  natural f g u := FinEt.tr_comp f g.p (Sol.conj g.σ g.fix u)
lemma complete [SmoothCurve k A] [CurveComponents]
    (a : Sol (RingHom.id k) A) (hx : (a.extend ι).Algebraic) : (family hx).Complete := by
  intro B u v h
  obtain ⟨σ, z, c, j⟩ := conjugate_joined (B.point u) (B.point v) h
  have ha := a.conj_extend c.base
  rw [show z = B.point (Sol.conj σ ha u) from Sol.ext (fun b => (c b).symm)] at j
  obtain ⟨p, hp⟩ := (B.exists_tr_iff _ _).mpr j
  exact ⟨⟨σ, ha, p⟩, hp⟩
lemma sigma_eq (g h : Pair x) (e : ∀ B, g.move B = h.move B) : galRes g.σ = galRes h.σ := by
  have := ι.charZero
  let := ι.toAlgebra
  refine AlgEquiv.ext (fun z => Subtype.ext ?_)
  rw [coe_galRes, coe_galRes]
  have hz : IsIntegral k (z:ℂ) :=
    ((mem_algebraicClosure_iff.mp z.property).isIntegral.tower_top)
  let L := IntermediateField.adjoin k ({(z:ℂ)} : Set ℂ)
  have : Module.Finite k L := IntermediateField.adjoin.finiteDimensional hz
  have : Algebra.Etale k L :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  let B : FinEt k A := { carrier := A ⊗[k] L }
  let w : Sol ι (A ⊗[k] L) := x.tensorLift (Sol.equivAlgHom.symm L.val)
  let u : B.Fiber x := ⟨w.toRingHom, fun b => by
    change w (b ⊗ₜ 1) = x b
    simp [w]⟩
  let z' : L := ⟨_, IntermediateField.subset_adjoin k _ rfl⟩
  let r : L →ₐ[k] B := Algebra.TensorProduct.includeRight
  let f : Sol ι B → Sol ι L := fun s => s.comp r
  have fc : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  have : Finite (Sol ι L) := Finite.of_equiv (L →ₐ[k] ℂ) Sol.equivAlgHom.symm
  have mv (d : Pair x) : d.move B u (r z') = d.σ z := by
    have j : Joined (B.point (Sol.conj d.σ d.fix u)) (B.point (d.move B u)) :=
      (B.exists_tr_iff ..).mp ⟨d.p, rfl⟩
    have eq := (isPreconnected_range (j.somePath.map fc).continuous).subsingleton
      ⟨0, (j.somePath.map fc).source⟩ ⟨1, (j.somePath.map fc).target⟩
    have : w (r z') = z := by
      change w (1 ⊗ₜ z') = _
      rw [show w = _ from rfl, Sol.tensorLift_tmul, map_one, one_mul]
      rfl
    exact (DFunLike.congr_fun eq.symm z').trans (congrArg d.σ this)
  rw [← mv, ← mv, e]
variable [ProGalois] [SmoothCurve k A]
lemma p_eq (hx : x.Algebraic) (g h : Pair x) (e : ∀ B, g.move B = h.move B) : g.p = h.p := by
  apply ProPath.finite_ext
  intro B v
  obtain ⟨u, rfl⟩ := (Sol.conj g.σ g.fix).surjective v
  change g.move B u = _
  rw [e, (show Sol.conj g.σ g.fix u = Sol.conj h.σ h.fix u from
    (Sol.Conj.of_galRes_eq (B.algebraic hx _) (.conj h.σ h.fix u) (sigma_eq g h e)).conj_eq)]
  rfl
public def mul (g h : Pair x) : Pair x :=
  ⟨g.σ*h.σ, h.fix.trans g.fix, (ProPath.gal g.σ g.fix g.fix h.p).trans g.p⟩
lemma move_mul (g h : Pair x) (B) : (g.mul h).move B = g.move B * h.move B := by
  ext1 u
  change B.tr ((ProPath.gal g.σ g.fix g.fix h.p).trans g.p)
      (Sol.conj g.σ g.fix (Sol.conj h.σ h.fix u)) =
    B.tr g.p (Sol.conj g.σ g.fix (B.tr h.p _))
  rw [B.tr_trans, (ProPath.galRel ..).tr_conj]
end Pair
variable [ConnectedSpace (PrimeSpectrum A)] {x}
public def Match (g : Pair x) (γ : Γ x) : Prop := ∀ B, g.move B = perm x B γ
lemma Pair.exists_match (hx : x.Algebraic) (g : Pair x) : ∃ γ, Match g γ := by
  obtain ⟨γ, e⟩ := (et x).exists_match (et_complete x) (Pair.family hx) g
  exact ⟨γ, fun B => (e B).symm⟩
variable [SmoothCurve k A] [CurveComponents] [NumberField k]
  (a : Sol (RingHom.id k) A)
lemma exists_match (γ : Γ (a.extend ι)) : ∃ g, Match g γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  exact (Pair.family hx).exists_match (Pair.complete a hx) (et _) γ
variable [ProGalois]
lemma descend_pair {H : Type} [Group H]
    (f : Pair (a.extend ι) → H) (c : IsLocallyConstant f)
    (mul : ∀ g h, f (g.mul h) = f g * f h)
    (ext : ∀ g h, galRes g.σ = galRes h.σ → g.p = h.p → f g = f h) :
    ∃ r : Γ (a.extend ι) →* H, IsLocallyConstant r ∧ ∀ g γ, Match g γ → f g = r γ := by
  have hx := a.algebraic_extend ι
  have := Pair.compact hx
  choose p hp using exists_match (ι:=ι) a
  have eq g γ (m : Match g γ) : f g = f (p γ) :=
    have e B := (m B).trans (hp γ B).symm
    ext _ _ (Pair.sigma_eq _ _ e) (Pair.p_eq hx _ _ e)
  refine ⟨MonoidHom.mk' (f ∘ p) ?_, ?_, eq⟩
  · intro γ δ
    simp only [comp_apply]
    rw [← mul, eq ((p γ).mul (p δ)) (γ*δ) (by intro B; rw [Pair.move_mul, hp γ B, hp δ B, map_mul])]
  · change IsLocallyConstant (f ∘ p)
    have cl : IsClosed {z : Pair (a.extend ι) × Γ (a.extend ι) | Match z.1 z.2} := by
      simp only [Match, Equiv.ext_iff, ofPred_forall]
      refine isClosed_iInter fun B => isClosed_iInter fun u => isClosed_eq ?_ ?_
      · exact ((Pair.family hx).lc B u).continuous.comp continuous_fst
      · exact ((lc_perm _ B).comp (fun e => e u)).continuous.comp continuous_snd
    intro s
    rw [← isClosed_compl_iff, ← preimage_compl]
    have e : (f ∘ p) ⁻¹' sᶜ = Prod.snd '' ({z | Match z.1 z.2} ∩ Prod.fst ⁻¹' (f ⁻¹' sᶜ)) :=
      Subset.antisymm (fun γ h => ⟨(p γ, γ), ⟨hp γ, h⟩, rfl⟩) (by
        rintro _ ⟨⟨g, γ⟩, ⟨m, n⟩, rfl⟩
        change f (p γ) ∈ sᶜ
        rw [← eq g γ m]
        exact n)
    rw [e]
    have k : IsClosed (f ⁻¹' sᶜ) := (c s).isClosed_compl
    exact ((cl.inter (k.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
end Pairs
lemma perm_as_tr [CurveComponents] [IsAlgClosed k] [SmoothCurve k A]
    [ConnectedSpace (PrimeSpectrum A)] (γ : Γ x) :
    ∃ p : ProPath x x, ∀ B, perm x B γ = B.tr p := by
  obtain ⟨p, h⟩ := ProPath.exists_tr_of_natural (x:=x) (y:=x)
    (fun B => perm x B γ) (fun _ _ f u => (et x).natural f γ u)
  exact ⟨p, fun B => Equiv.ext (fun u => (h B u).symm)⟩
end OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge
end
end
end

namespace OAI.MT
public def M18 : Prop := ∀ {k A : Type} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ} (x : OAI.NumberTheory.Transcendence.Sol ι A) [ConnectedSpace (PrimeSpectrum A)] {I : Type} [Finite I] (r : OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Γ x →* Equiv.Perm I), IsLocallyConstant r → ∃ (B : OAI.NumberTheory.Transcendence.Curves.FinEt k A) (e : B.Fiber x ≃ I), ∀ g u, e (OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.perm x B g u) = r g (e u)
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M6 → OAI.MT.M18
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → OAI.MT.M9 → OAI.MT.M10 → OAI.MT.M11 → OAI.MT.M12 → OAI.MT.M13 → OAI.MT.M14 → OAI.MT.M15 → OAI.MT.M16 → OAI.MT.M17 → OAI.MT.M18 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 hm17 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15 hm16 hm17 (h1 hm6)
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
