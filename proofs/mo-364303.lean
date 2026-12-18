import OMAStatements.S_mo_364303
namespace MO364303
open OMA.S_mo_364303
open Quiver (Path)
open MulOpposite (op unop)
open PathAlgebra (single pathCastLeft)
open scoped TensorProduct
abbrev PA := PathAlgebra
abbrev EA := EnvelopingAlgebra
section PathFiniteness
variable {V : Type} [Quiver.{0} V]
def pathVerts : ∀ {u v : V}, Path u v → List V
  | u, _, .nil => [u]
  | _, w, .cons p _ => w :: pathVerts p
theorem pathVerts_length {u v : V} (p : Path u v) :
    (pathVerts p).length = p.length + 1 := by
  induction p with
  | nil => simp [pathVerts]
  | cons p _ ih => simp [pathVerts, ih]
theorem mem_pathVerts_end {u v : V} (p : Path u v) : v ∈ pathVerts p := by
  cases p <;> simp [pathVerts]
theorem mem_pathVerts_start {u v : V} (p : Path u v) : u ∈ pathVerts p := by
  induction p with
  | nil => simp [pathVerts]
  | cons p _ ih => simp only [pathVerts]; exact List.mem_cons_of_mem _ ih
theorem split_of_mem_pathVerts {u v x : V} (p : Path u v) (hx : x ∈ pathVerts p) :
    ∃ (p₁ : Path u x) (p₂ : Path x v), p₁.length + p₂.length = p.length := by
  induction p with
  | nil =>
    simp only [pathVerts, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, .nil, rfl⟩
  | cons p e ih =>
    simp only [pathVerts, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨p.cons e, .nil, by simp⟩
    · obtain ⟨p₁, p₂, hlen⟩ := ih hx
      exact ⟨p₁, p₂.cons e, by simp [← hlen, add_assoc]⟩
theorem pathVerts_nodup (hacyc : IsAcyclic V) {u v : V} (p : Path u v) :
    (pathVerts p).Nodup := by
  induction p with
  | nil => simp [pathVerts]
  | @cons b c p e ih =>
    simp only [pathVerts, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hc
    obtain ⟨_, p₂, _⟩ := split_of_mem_pathVerts p hc
    have h0 := hacyc c (p₂.cons e)
    simp at h0
theorem path_length_lt_card [Fintype V] (hacyc : IsAcyclic V) {u v : V} (p : Path u v) :
    p.length < Fintype.card V := by
  have hnd := pathVerts_nodup hacyc p
  have hle : (pathVerts p).length ≤ Fintype.card V := hnd.length_le_card
  rw [pathVerts_length] at hle
  omega
def PathOfLen : ℕ → V → V → Type
  | 0, u, v => PLift (u = v)
  | n + 1, u, v => Σ x : V, PathOfLen n u x × (x ⟶ v)
theorem finite_pathOfLen [Finite V] [∀ u v : V, Finite (u ⟶ v)] :
    ∀ (n : ℕ) (u v : V), Finite (PathOfLen n u v)
  | 0, _, _ => inferInstanceAs (Finite (PLift _))
  | n + 1, u, v =>
    haveI := fun x => finite_pathOfLen n u x
    inferInstanceAs (Finite (Σ x : V, PathOfLen n u x × (x ⟶ v)))
def pathToLen : ∀ {u v : V} (p : Path u v), PathOfLen p.length u v
  | _, _, .nil => ⟨rfl⟩
  | _, _, .cons p e => ⟨_, pathToLen p, e⟩
def lenToPath : ∀ {n : ℕ} {u v : V}, PathOfLen n u v → Path u v
  | 0, _, _, ⟨h⟩ => h ▸ .nil
  | _ + 1, _, _, ⟨_, q, e⟩ => (lenToPath q).cons e
theorem lenToPath_pathToLen {u v : V} (p : Path u v) :
    lenToPath (pathToLen p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [pathToLen, lenToPath, ih]
theorem finite_path [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) (u v : V) :
    Finite (Path u v) := by
  have : ∀ n : ℕ, Finite (PathOfLen n u v) := fun n => finite_pathOfLen n u v
  let f : Path u v → Σ k : Fin (Fintype.card V), PathOfLen k.val u v :=
    fun p => ⟨⟨p.length, path_length_lt_card hacyc p⟩, pathToLen p⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have h := congrArg (fun z : Σ k : Fin (Fintype.card V), PathOfLen k.val u v => lenToPath z.2) hpq
    simpa [f, lenToPath_pathToLen] using h
  exact Finite.of_injective f hf
theorem finite_pathKey [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    Finite (PathKey V) := by
  have : ∀ u v : V, Finite (Path u v) := finite_path hacyc
  infer_instance
end PathFiniteness
section PathAlgebraLemmas
variable {K V : Type} [Field K] [Quiver.{0} V]
noncomputable def idemp (K : Type) [Field K] (v : V) : PA K V :=
  single (Path.nil : Path v v) 1
noncomputable def aElem (K : Type) [Field K] {u v : V} (a : u ⟶ v) : PA K V :=
  single (Path.nil.cons a) 1
theorem pathAlgebra_ext {x y : PA K V} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; exact congrArg PathAlgebra.mk h
theorem toFinsupp_zero : (0 : PA K V).toFinsupp = 0 := rfl
theorem toFinsupp_add (x y : PA K V) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
theorem toFinsupp_neg (x : PA K V) : (-x).toFinsupp = -x.toFinsupp := rfl
theorem toFinsupp_sub (x y : PA K V) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
theorem toFinsupp_smul (c : K) (x : PA K V) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl
theorem toFinsupp_mul (x y : PA K V) :
    (x * y).toFinsupp = PathAlgebra.mulLin K x.toFinsupp y.toFinsupp := rfl
theorem toFinsupp_single {u v : V} (p : Path u v) (c : K) :
    (single p c : PA K V).toFinsupp = Finsupp.single ⟨u, v, p⟩ c := rfl
theorem single_zero {u v : V} (p : Path u v) :
    (single p (0 : K) : PA K V) = 0 := by
  apply pathAlgebra_ext; simp [single, toFinsupp_zero]
theorem single_add {u v : V} (p : Path u v) (c d : K) :
    (single p (c + d) : PA K V) =
      single p c + single p d := by
  apply pathAlgebra_ext; simp [single, toFinsupp_add]
theorem smul_single {u v : V} (c d : K) (p : Path u v) :
    c • (single p d : PA K V) = single p (c * d) := by
  apply pathAlgebra_ext; simp [single, toFinsupp_smul]
theorem single_mul_single [DecidableEq V] {u v v' w : V}
    (p : Path u v) (q : Path v' w) (c d : K) :
    (single p c : PA K V) * single q d =
      if h : v = v' then single (p.comp (pathCastLeft h q)) (c * d)
      else 0 := by
  classical
  apply pathAlgebra_ext
  rw [toFinsupp_mul, toFinsupp_single, toFinsupp_single]
  rw [show Finsupp.single (⟨u, v, p⟩ : PathKey V) c = c • Finsupp.single ⟨u, v, p⟩ (1 : K) by simp,
      show Finsupp.single (⟨v', w, q⟩ : PathKey V) d = d • Finsupp.single ⟨v', w, q⟩ (1 : K) by simp]
  simp only [map_smul, LinearMap.smul_apply, PathAlgebra.mulLin, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, one_smul, PathAlgebra.mulKey]
  split_ifs with h
  · rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm d c]
    rfl
  · simp [toFinsupp_zero]
theorem single_mul_single_eq {u v w : V} (p : Path u v) (q : Path v w) (c d : K) :
    (single p c : PA K V) * single q d =
      single (p.comp q) (c * d) := by
  classical
  rw [single_mul_single]
  simp [pathCastLeft]
theorem idemp_mul_idemp [DecidableEq V] (u v : V) :
    (idemp K u : PA K V) * idemp K v = if u = v then idemp K u else 0 := by
  unfold idemp
  rw [single_mul_single]
  split_ifs with h
  · subst h; simp [pathCastLeft]
  · rfl
theorem idemp_mul_self (v : V) : (idemp K v : PA K V) * idemp K v = idemp K v := by
  classical simp [idemp_mul_idemp]
theorem idemp_mul_ne {u v : V} (h : u ≠ v) : (idemp K u : PA K V) * idemp K v = 0 := by
  classical simp [idemp_mul_idemp, h]
theorem idemp_mul_single [DecidableEq V] {u v w : V} (p : Path v w) (c : K) :
    (idemp K u : PA K V) * single p c =
      if u = v then single p c else 0 := by
  unfold idemp
  rw [single_mul_single]
  split_ifs with h
  · subst h; simp [pathCastLeft]
  · rfl
theorem single_mul_idemp [DecidableEq V] {u v w : V} (p : Path u v) (c : K) :
    (single p c : PA K V) * idemp K w =
      if v = w then single p c else 0 := by
  unfold idemp
  rw [single_mul_single]
  split_ifs with h
  · subst h; simp [pathCastLeft]
  · rfl
theorem sum_idemp [Fintype V] : (∑ v : V, (idemp K v : PA K V)) = 1 := by
  apply pathAlgebra_ext
  have hto : ∀ s : Finset V,
      (∑ v ∈ s, (idemp K v : PA K V)).toFinsupp =
      ∑ v ∈ s, Finsupp.single (⟨v, v, Path.nil⟩ : PathKey V) (1 : K) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, toFinsupp_add, ih]
      rfl
  exact hto Finset.univ
noncomputable def paEquiv (K V : Type) [Field K] [Quiver.{0} V] :
    PA K V ≃ₗ[K] (PathKey V →₀ K) where
  toFun := PathAlgebra.toFinsupp
  invFun := PathAlgebra.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem finiteDimensional_pathAlgebra [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) : FiniteDimensional K (PA K V) := by
  have : Finite (PathKey V) := finite_pathKey hacyc
  let _ : Fintype (PathKey V) := Fintype.ofFinite (PathKey V)
  exact (paEquiv K V).symm.finiteDimensional
theorem finiteDimensional_enveloping [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) : FiniteDimensional K (EA K V) := by
  have : FiniteDimensional K (PA K V) := finiteDimensional_pathAlgebra hacyc
  have : FiniteDimensional K (PA K V)ᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv K (M := PA K V)).finiteDimensional
  infer_instance
def lenGe (K V : Type) [Field K] [Quiver.{0} V] (k : ℕ) : Submodule K (PA K V) where
  carrier := {x | ∀ p : PathKey V, x.toFinsupp p ≠ 0 → k ≤ p.2.2.length}
  zero_mem' := fun p hp => (hp rfl).elim
  add_mem' := fun {x y} hx hy p hp => by
    have hxy : x.toFinsupp p ≠ 0 ∨ y.toFinsupp p ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (by rw [toFinsupp_add, Finsupp.add_apply, h.1, h.2, add_zero])
    exact hxy.elim (hx p) (hy p)
  smul_mem' := fun c {x} hx p hp => by
    apply hx p
    intro h0
    exact hp (by rw [toFinsupp_smul, Finsupp.smul_apply, h0, smul_zero])
theorem single_mem_lenGe {u v : V} (p : Path u v) (c : K) {k : ℕ}
    (hk : k ≤ p.length) : single p c ∈ lenGe K V k := by
  intro q hq
  by_cases hqp : q = ⟨u, v, p⟩
  · subst hqp; exact hk
  · exfalso; exact hq (by rw [toFinsupp_single, Finsupp.single_eq_of_ne hqp])
theorem sum_single_eq (z : PA K V) :
    z = ∑ p ∈ z.toFinsupp.support, single p.2.2 (z.toFinsupp p) := by
  classical
  apply pathAlgebra_ext
  have hto : ∀ s : Finset (PathKey V),
      (∑ p ∈ s, (single p.2.2 (z.toFinsupp p) : PA K V)).toFinsupp =
      ∑ p ∈ s, Finsupp.single p (z.toFinsupp p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, toFinsupp_add, ih]
      rfl
  rw [hto]
  exact (Finsupp.sum_single z.toFinsupp).symm
theorem mul_mem_lenGe [Fintype V] {k₁ k₂ : ℕ} {x y : PA K V}
    (hx : x ∈ lenGe K V k₁) (hy : y ∈ lenGe K V k₂) :
    x * y ∈ lenGe K V (k₁ + k₂) := by
  classical
  rw [sum_single_eq x, sum_single_eq y, Finset.sum_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hp' : k₁ ≤ p.2.2.length := hx p (Finsupp.mem_support_iff.mp hp)
  have hq' : k₂ ≤ q.2.2.length := hy q (Finsupp.mem_support_iff.mp hq)
  rw [single_mul_single]
  split_ifs with h
  · apply single_mem_lenGe
    cases p with | mk u₁ p' => cases p' with | mk v₁ pp =>
    cases q with | mk u₂ q' => cases q' with | mk v₂ qq =>
    dsimp at h hp' hq'; subst h
    simp only [pathCastLeft, Path.length_comp]
    omega
  · exact Submodule.zero_mem _
theorem lenGe_eq_bot_of_card [Fintype V] (hacyc : IsAcyclic V) :
    lenGe K V (Fintype.card V) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply pathAlgebra_ext
  ext p
  by_contra hne
  have hle := hx p hne
  have hlt := path_length_lt_card hacyc p.2.2
  omega
theorem arrowElem_mem_lenGe_one {u v : V} (a : u ⟶ v) :
    aElem K a ∈ lenGe K V 1 :=
  single_mem_lenGe _ _ (by simp)
noncomputable def envLenGe (K V : Type) [Field K] [Fintype V] [Quiver.{0} V] (k : ℕ) :
    Submodule K (EA K V) :=
  Submodule.span K {z | ∃ i j : ℕ, ∃ a b : PA K V,
    i + j = k ∧ a ∈ lenGe K V i ∧ b ∈ lenGe K V j ∧ z = a ⊗ₜ[K] op b}
theorem tmul_mem_envLenGe [Fintype V] {k₁ k₂ : ℕ} {x y : PA K V}
    (hx : x ∈ lenGe K V k₁) (hy : y ∈ lenGe K V k₂) :
    x ⊗ₜ[K] op y ∈ envLenGe K V (k₁ + k₂) :=
  Submodule.subset_span ⟨k₁, k₂, x, y, rfl, hx, hy, rfl⟩
theorem envLenGe_mul_mem [Fintype V] {k₁ k₂ : ℕ} {r s : EA K V}
    (hr : r ∈ envLenGe K V k₁) (hs : s ∈ envLenGe K V k₂) :
    r * s ∈ envLenGe K V (k₁ + k₂) := by
  have hmul : ∀ z ∈ envLenGe K V k₁, ∀ w ∈ envLenGe K V k₂, z * w ∈ envLenGe K V (k₁ + k₂) := by
    intro z hz
    refine Submodule.span_induction ?_ (fun _ _ => by simp)
      (fun x y _ _ ihx ihy w hw => by rw [add_mul]; exact Submodule.add_mem _ (ihx w hw) (ihy w hw))
      (fun c x _ ihx w hw => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (ihx w hw)) hz
    rintro _ ⟨i₁, j₁, a₁, b₁, hij₁, ha₁, hb₁, rfl⟩ w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ ihx ihy => by rw [mul_add]; exact Submodule.add_mem _ ihx ihy)
      (fun c x _ ihx => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihx) hw
    rintro _ ⟨i₂, j₂, a₂, b₂, hij₂, ha₂, hb₂, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    exact Submodule.subset_span
      ⟨i₁ + i₂, j₂ + j₁, a₁ * a₂, b₂ * b₁, by omega,
        mul_mem_lenGe ha₁ ha₂, mul_mem_lenGe hb₂ hb₁, rfl⟩
  exact hmul r hr s hs
theorem envLenGe_zero_top [Fintype V] : envLenGe K V 0 = ⊤ := by
  have hall : ∀ r : EA K V, r ∈ envLenGe K V 0 := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y ihx ihy => exact Submodule.add_mem _ ihx ihy
    | tmul a b =>
      rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
      exact tmul_mem_envLenGe (k₁ := 0) (k₂ := 0)
        (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  rw [eq_top_iff]
  intro r _
  exact hall r
theorem envLenGe_eq_bot_of_card [Fintype V] (hacyc : IsAcyclic V) :
    envLenGe K V (2 * Fintype.card V) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.span_induction ?_ rfl
    (fun x y _ _ ihx ihy => by rw [ihx, ihy, add_zero])
    (fun c x _ ihx => by rw [ihx, smul_zero]) hz
  rintro _ ⟨i, j, a, b, hij, ha, hb, rfl⟩
  by_cases hi : Fintype.card V ≤ i
  · have ha0 : a = 0 := by
      have hmem : a ∈ lenGe K V (Fintype.card V) := fun p hp => le_trans hi (ha p hp)
      rw [lenGe_eq_bot_of_card hacyc] at hmem
      exact hmem
    rw [ha0, TensorProduct.zero_tmul]
  · have hj : Fintype.card V ≤ j := by omega
    have hb0 : b = 0 := by
      have hmem : b ∈ lenGe K V (Fintype.card V) := fun p hp => le_trans hj (hb p hp)
      rw [lenGe_eq_bot_of_card hacyc] at hmem
      exact hmem
    rw [hb0, MulOpposite.op_zero, TensorProduct.tmul_zero]
theorem isSuperfluous_of_nilpotent {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M]
    (I : ℕ → Set Λ)
    (hI0 : ∀ r : Λ, r ∈ I 0)
    (hImul : ∀ k₁ k₂ : ℕ, ∀ a ∈ I k₁, ∀ b ∈ I k₂, a * b ∈ I (k₁ + k₂))
    (hI_top : ∃ n : ℕ, ∀ a ∈ I n, a = 0)
    (N : Submodule Λ M)
    (hN : N ≤ Submodule.span Λ {m : M | ∃ a ∈ I 1, ∃ x : M, m = a • x}) :
    IsSuperfluous N := by
  let S : ℕ → Submodule Λ M := fun k =>
    Submodule.span Λ {z : M | ∃ a ∈ I k, ∃ x : M, z = a • x}
  have hsmul : ∀ (k : ℕ) (u : M), u ∈ S 1 → ∀ a ∈ I k, a • u ∈ S (k + 1) := by
    intro k u hu
    refine Submodule.span_induction ?_ (fun a _ => by simp)
      (fun x y _ _ ihx ihy a ha => by rw [smul_add]; exact Submodule.add_mem _ (ihx a ha) (ihy a ha))
      (fun r x _ ihx a ha => by
        rw [smul_smul]
        have har : a * r ∈ I k := by simpa using hImul k 0 a ha r (hI0 r)
        exact ihx (a * r) har) hu
    rintro _ ⟨b, hb, x, rfl⟩ a ha
    rw [smul_smul]
    exact Submodule.subset_span ⟨a * b, hImul k 1 a ha b hb, x, rfl⟩
  intro L hLN
  have hsup : ∀ k : ℕ, L ⊔ S k = ⊤ := by
    intro k
    induction k with
    | zero =>
      rw [eq_top_iff]
      intro m _
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨1, hI0 1, m, by simp⟩)
    | succ k ih =>
      rw [eq_top_iff]
      intro m _
      have hm : m ∈ L ⊔ S k := by rw [ih]; trivial
      rcases Submodule.mem_sup.mp hm with ⟨l, hl, s, hs, rfl⟩
      have hs' : s ∈ L ⊔ S (k + 1) := by
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun x y _ _ ihx ihy => Submodule.add_mem _ ihx ihy)
          (fun r x _ ihx => Submodule.smul_mem _ r ihx) hs
        rintro _ ⟨a, ha, x, rfl⟩
        have hx : x ∈ L ⊔ N := by rw [hLN]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨lx, hlx, nx, hnx, rfl⟩
        rw [smul_add]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem L a hlx))
          (Submodule.mem_sup_right (hsmul k nx (hN hnx) a ha))
      exact Submodule.add_mem _ (Submodule.mem_sup_left hl) hs'
  obtain ⟨n, hn⟩ := hI_top
  have hbot : S n = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro m hm
    refine Submodule.span_induction ?_ rfl
      (fun x y _ _ ihx ihy => by rw [ihx, ihy, add_zero])
      (fun r x _ ihx => by rw [ihx, smul_zero]) hm
    rintro _ ⟨a, ha, x, rfl⟩
    rw [hn a ha, zero_smul]
  have htop := hsup n
  rw [hbot, sup_bot_eq] at htop
  exact htop
theorem isSuperfluous_of_le_envLenGe_one [Fintype V] (hacyc : IsAcyclic V)
    {M : Type} [AddCommGroup M] [Module (EA K V) M]
    (N : Submodule (EA K V) M)
    (hN : N ≤ Submodule.span (EA K V)
      {m : M | ∃ a ∈ (envLenGe K V 1 : Set (EA K V)), ∃ x : M, m = a • x}) :
    IsSuperfluous N :=
  isSuperfluous_of_nilpotent (fun k => (envLenGe K V k : Set (EA K V)))
    (fun r => by rw [SetLike.mem_coe, envLenGe_zero_top]; trivial)
    (fun _ _ _ ha _ hb => envLenGe_mul_mem ha hb)
    ⟨2 * Fintype.card V, fun a ha => by
      have ha' : a ∈ envLenGe K V (2 * Fintype.card V) := ha
      rw [envLenGe_eq_bot_of_card hacyc] at ha'
      exact ha'⟩
    N hN
end PathAlgebraLemmas
section IdempProjectives
variable {Λ : Type} [Ring Λ]
def rightMulLin (Λ : Type) [Ring Λ] (E : Λ) : Λ →ₗ[Λ] Λ where
  toFun x := x * E
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := mul_assoc _ _ _
abbrev ProjIdemp (Λ : Type) [Ring Λ] (E : Λ) : Type :=
  LinearMap.range (rightMulLin Λ E)
theorem mem_projIdemp_iff {E : Λ} (hE : E * E = E) {x : Λ} :
    x ∈ LinearMap.range (rightMulLin Λ E) ↔ x * E = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change (y * E) * E = y * E
    rw [mul_assoc, hE]
  · intro hx
    exact ⟨x, hx⟩
def projIdempMk (E : Λ) : Λ →ₗ[Λ] ProjIdemp Λ E :=
  (rightMulLin Λ E).rangeRestrict
theorem projIdemp_retract {E : Λ} (hE : E * E = E) :
    (projIdempMk E).comp (LinearMap.range (rightMulLin Λ E)).subtype = LinearMap.id := by
  ext ⟨x, hx⟩
  exact (mem_projIdemp_iff hE).mp hx
theorem projective_projIdemp {E : Λ} (hE : E * E = E) :
    Module.Projective Λ (ProjIdemp Λ E) :=
  Module.Projective.of_split (LinearMap.range (rightMulLin Λ E)).subtype (projIdempMk E)
    (projIdemp_retract hE)
theorem finite_projIdemp {E : Λ} (hE : E * E = E) :
    Module.Finite Λ (ProjIdemp Λ E) :=
  Module.Finite.of_surjective (projIdempMk E)
    (fun y => ⟨y.1, by simpa using LinearMap.congr_fun (projIdemp_retract hE) y⟩)
def projIdempGen {E : Λ} (hE : E * E = E) : ProjIdemp Λ E :=
  ⟨E, ⟨E, hE⟩⟩
def RightIdemp (Λ : Type) [Ring Λ] (E : Λ) : Submodule Λᵐᵒᵖ Λ where
  carrier := {y : Λ | E * y = y}
  zero_mem' := mul_zero E
  add_mem' := fun {x y} hx hy => by
    change E * (x + y) = x + y
    rw [mul_add, hx, hy]
  smul_mem' := fun a {x} hx => by
    change E * (x * a.unop) = x * a.unop
    rw [← mul_assoc, hx]
def dualHomProjIdempEquiv {E : Λ} (hE : E * E = E) :
    DualHom Λ (ProjIdemp Λ E) ≃ₗ[Λᵐᵒᵖ] RightIdemp Λ E where
  toFun φ := ⟨φ.toLinearMap (projIdempGen hE), by
    change E * φ.toLinearMap (projIdempGen hE) = φ.toLinearMap (projIdempGen hE)
    have hsm : E • projIdempGen hE = projIdempGen hE := Subtype.ext hE
    rw [← smul_eq_mul, ← LinearMap.map_smul, hsm]⟩
  invFun y := ⟨{
    toFun := fun x => x.1 * y.1
    map_add' := fun _ _ => add_mul _ _ _
    map_smul' := fun _ _ => mul_assoc _ _ _ }⟩
  left_inv φ := by
    apply congrArg DualHom.mk
    ext ⟨x, hx⟩
    have hxE : x * E = x := (mem_projIdemp_iff hE).mp hx
    have hsm : x • projIdempGen hE = ⟨x, hx⟩ := Subtype.ext hxE
    change x * φ.toLinearMap (projIdempGen hE) = φ.toLinearMap ⟨x, hx⟩
    rw [← smul_eq_mul, ← LinearMap.map_smul, hsm]
  right_inv y := by
    apply Subtype.ext
    exact y.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def dualHomPiEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)] :
    DualHom Λ ((i : ι) → M i) ≃ₗ[Λᵐᵒᵖ] ((i : ι) → DualHom Λ (M i)) where
  toFun φ i := ⟨φ.toLinearMap.comp (LinearMap.single Λ M i)⟩
  invFun ψ := ⟨∑ i : ι, (ψ i).toLinearMap.comp (LinearMap.proj i)⟩
  left_inv φ := by
    apply congrArg DualHom.mk
    refine LinearMap.ext fun x => ?_
    change (∑ i : ι, (φ.toLinearMap.comp (LinearMap.single Λ M i)).comp (LinearMap.proj i)) x =
      φ.toLinearMap x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← map_sum]
    congr 1
    ext i
    simp [Finset.sum_apply]
  right_inv ψ := by
    funext i
    apply congrArg DualHom.mk
    refine LinearMap.ext fun x => ?_
    change (∑ j : ι, (ψ j).toLinearMap.comp (LinearMap.proj j)) (LinearMap.single Λ M i x) =
      (ψ i).toLinearMap x
    rw [LinearMap.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  map_add' _ _ := by funext _; apply congrArg DualHom.mk; rfl
  map_smul' _ _ := by funext _; apply congrArg DualHom.mk; rfl
end IdempProjectives
def pathCastRight {V : Type} [Quiver.{0} V] {u v v' : V}
    (h : v = v') (p : Path u v) : Path u v' :=
  h ▸ p
section StandardResolution
variable (K V : Type) [Field K] [Fintype V] [Quiver.{0} V]
abbrev AKey (V : Type) [Quiver.{0} V] : Type :=
  Σ u v : V, u ⟶ v
noncomputable def eV (v : V) : EA K V :=
  idemp K v ⊗ₜ[K] op (idemp K v)
noncomputable def eA (α : AKey V) : EA K V :=
  idemp K α.1 ⊗ₜ[K] op (idemp K α.2.1)
theorem envIdempV_mul_self (v : V) :
    eV K V v * eV K V v = eV K V v := by
  unfold eV
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, idemp_mul_self]
theorem envIdempA_mul_self (α : AKey V) :
    eA K V α * eA K V α = eA K V α := by
  unfold eA
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, idemp_mul_self, idemp_mul_self]
abbrev StdP0 : Type :=
  (v : V) → ProjIdemp (EA K V) (eV K V v)
abbrev StdP1 : Type :=
  (α : AKey V) → ProjIdemp (EA K V) (eA K V α)
theorem projective_stdP0 [DecidableEq V] : Module.Projective (EA K V) (StdP0 K V) := by
  have : ∀ v : V, Module.Projective (EA K V)
      (ProjIdemp (EA K V) (eV K V v)) :=
    fun v => projective_projIdemp (envIdempV_mul_self K V v)
  let lin : (Π₀ v : V, ProjIdemp (EA K V) (eV K V v)) ≃ₗ[EA K V]
      StdP0 K V :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv lin
theorem finite_stdP0 : Module.Finite (EA K V) (StdP0 K V) := by
  have : ∀ v : V, Module.Finite (EA K V)
      (ProjIdemp (EA K V) (eV K V v)) :=
    fun v => finite_projIdemp (envIdempV_mul_self K V v)
  infer_instance
theorem projective_stdP1 [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] :
    Module.Projective (EA K V) (StdP1 K V) := by
  classical
  have : ∀ α : AKey V, Module.Projective (EA K V)
      (ProjIdemp (EA K V) (eA K V α)) :=
    fun α => projective_projIdemp (envIdempA_mul_self K V α)
  let lin : (Π₀ α : AKey V, ProjIdemp (EA K V) (eA K V α)) ≃ₗ[EA K V]
      StdP1 K V :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv lin
theorem finite_stdP1 [∀ u v : V, Fintype (u ⟶ v)] :
    Module.Finite (EA K V) (StdP1 K V) := by
  have : ∀ α : AKey V, Module.Finite (EA K V)
      (ProjIdemp (EA K V) (eA K V α)) :=
    fun α => finite_projIdemp (envIdempA_mul_self K V α)
  infer_instance
noncomputable def bimodValHom : BimoduleA K V →+ PA K V where
  toFun := BimoduleA.val
  map_zero' := rfl
  map_add' _ _ := rfl
theorem bimoduleA_tmul_smul (a b x : PA K V) :
    ((a ⊗ₜ[K] op b : EA K V) • (⟨x⟩ : BimoduleA K V)) =
      ⟨a * x * b⟩ := by
  apply congrArg BimoduleA.mk
  change BimoduleA.actionHom K V (a ⊗ₜ[K] op b) x = a * x * b
  have hact : BimoduleA.actionHom K V (a ⊗ₜ[K] op b) =
      LinearMap.mulLeft K a * LinearMap.mulRight K b :=
    Algebra.TensorProduct.lift_tmul _ _
      (fun x y => LinearMap.ext fun z => (mul_assoc x z (unop y)).symm)
      a (op b)
  rw [hact]
  change a * (x * b) = a * x * b
  rw [mul_assoc]
noncomputable def stdMu : StdP0 K V →ₗ[EA K V] BimoduleA K V where
  toFun x := ∑ v : V, (x v).1 • (⟨idemp K v⟩ : BimoduleA K V)
  map_add' x y := by
    simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]
theorem stdMu_surjective : Function.Surjective (stdMu K V) := by
  rintro ⟨a⟩
  let x : StdP0 K V := fun v =>
    ⟨(idemp K v ⊗ₜ[K] op (idemp K v * a)), by
      rw [mem_projIdemp_iff (envIdempV_mul_self K V v)]
      unfold eV
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        idemp_mul_self, ← mul_assoc, idemp_mul_self]⟩
  refine ⟨x, ?_⟩
  apply congrArg BimoduleA.mk
  have hval : bimodValHom K V (stdMu K V x) = ∑ v : V, idemp K v * a := by
    unfold stdMu
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change ((idemp K v ⊗ₜ[K] op (idemp K v * a) :
      EA K V) • (⟨idemp K v⟩ : BimoduleA K V)).val = idemp K v * a
    rw [bimoduleA_tmul_smul, idemp_mul_self, ← mul_assoc, idemp_mul_self]
  change bimodValHom K V (stdMu K V x) = a
  rw [hval, ← Finset.sum_mul, sum_idemp, one_mul]
noncomputable def arrowRight (α : AKey V) : EA K V :=
  aElem K α.2.2 ⊗ₜ[K] op (idemp K α.2.1)
noncomputable def arrowLeft (α : AKey V) : EA K V :=
  idemp K α.1 ⊗ₜ[K] op (aElem K α.2.2)
theorem arrowRight_mul_envIdempV (α : AKey V) :
    arrowRight K V α * eV K V α.2.1 = arrowRight K V α := by
  classical
  unfold arrowRight eV aElem
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    single_mul_idemp, if_pos rfl, idemp_mul_self]
theorem arrowLeft_mul_envIdempV (α : AKey V) :
    arrowLeft K V α * eV K V α.1 = arrowLeft K V α := by
  classical
  unfold arrowLeft eV aElem
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    idemp_mul_self, idemp_mul_single, if_pos rfl]
noncomputable def stdD [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] :
    StdP1 K V →ₗ[EA K V] StdP0 K V where
  toFun y w :=
    ⟨(∑ α : AKey V, if α.2.1 = w then (y α).1 * arrowRight K V α else 0) -
     (∑ α : AKey V, if α.1 = w then (y α).1 * arrowLeft K V α else 0), by
      rw [mem_projIdemp_iff (envIdempV_mul_self K V w), sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h; rw [mul_assoc, arrowRight_mul_envIdempV]
        · exact zero_mul _
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h; rw [mul_assoc, arrowLeft_mul_envIdempV]
        · exact zero_mul _⟩
  map_add' y₁ y₂ := by
    ext w
    change (∑ α : AKey V, if α.2.1 = w then ((y₁ α).1 + (y₂ α).1) * arrowRight K V α else 0) -
      (∑ α : AKey V, if α.1 = w then ((y₁ α).1 + (y₂ α).1) * arrowLeft K V α else 0) =
      ((∑ α : AKey V, if α.2.1 = w then (y₁ α).1 * arrowRight K V α else 0) -
       (∑ α : AKey V, if α.1 = w then (y₁ α).1 * arrowLeft K V α else 0)) +
      ((∑ α : AKey V, if α.2.1 = w then (y₂ α).1 * arrowRight K V α else 0) -
       (∑ α : AKey V, if α.1 = w then (y₂ α).1 * arrowLeft K V α else 0))
    have h1 : (∑ α : AKey V, if α.2.1 = w then ((y₁ α).1 + (y₂ α).1) * arrowRight K V α else 0) =
        (∑ α : AKey V, if α.2.1 = w then (y₁ α).1 * arrowRight K V α else 0) +
        (∑ α : AKey V, if α.2.1 = w then (y₂ α).1 * arrowRight K V α else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [add_mul]
    have h2 : (∑ α : AKey V, if α.1 = w then ((y₁ α).1 + (y₂ α).1) * arrowLeft K V α else 0) =
        (∑ α : AKey V, if α.1 = w then (y₁ α).1 * arrowLeft K V α else 0) +
        (∑ α : AKey V, if α.1 = w then (y₂ α).1 * arrowLeft K V α else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [add_mul]
    rw [h1, h2]; abel
  map_smul' r y := by
    ext w
    change (∑ α : AKey V, if α.2.1 = w then (r * (y α).1) * arrowRight K V α else 0) -
      (∑ α : AKey V, if α.1 = w then (r * (y α).1) * arrowLeft K V α else 0) =
      r * ((∑ α : AKey V, if α.2.1 = w then (y α).1 * arrowRight K V α else 0) -
           (∑ α : AKey V, if α.1 = w then (y α).1 * arrowLeft K V α else 0))
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => ?_ <;>
      split_ifs <;> simp [mul_assoc]
theorem stdMu_comp_stdD [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] :
    (stdMu K V).comp (stdD K V) = 0 := by
  ext y
  change ∑ w : V, ((stdD K V y w).1 • (⟨idemp K w⟩ : BimoduleA K V)) = 0
  have hterm : ∀ w : V, (stdD K V y w).1 • (⟨idemp K w⟩ : BimoduleA K V) =
      (∑ α : AKey V, if α.2.1 = w then ((y α).1 * arrowRight K V α) • ⟨idemp K w⟩ else 0) -
      (∑ α : AKey V, if α.1 = w then ((y α).1 * arrowLeft K V α) • ⟨idemp K w⟩ else 0) := by
    intro w
    change ((∑ α : AKey V, if α.2.1 = w then (y α).1 * arrowRight K V α else 0) -
            (∑ α : AKey V, if α.1 = w then (y α).1 * arrowLeft K V α else 0)) •
            (⟨idemp K w⟩ : BimoduleA K V) = _
    rw [sub_smul, Finset.sum_smul, Finset.sum_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => ?_
    · split_ifs
      · rfl
      · exact zero_smul (EA K V) (⟨idemp K w⟩ : BimoduleA K V)
    · split_ifs
      · rfl
      · exact zero_smul (EA K V) (⟨idemp K w⟩ : BimoduleA K V)
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, mul_smul]
  congr 1
  unfold arrowRight arrowLeft
  rw [bimoduleA_tmul_smul, bimoduleA_tmul_smul]
  apply congrArg BimoduleA.mk
  unfold aElem
  rw [single_mul_idemp, if_pos rfl, single_mul_idemp, if_pos rfl,
    idemp_mul_self, idemp_mul_single, if_pos rfl]
noncomputable def mkP0 [DecidableEq V] (v : V) :
    EA K V →ₗ[EA K V] StdP0 K V :=
  (LinearMap.single (EA K V)
    (fun w : V => ProjIdemp (EA K V) (eV K V w)) v).comp
    (projIdempMk (eV K V v))
noncomputable def mkP1 [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)] (α : AKey V) :
    EA K V →ₗ[EA K V] StdP1 K V :=
  (LinearMap.single (EA K V)
    (fun β : AKey V => ProjIdemp (EA K V) (eA K V β)) α).comp
    (projIdempMk (eA K V α))
noncomputable def stdP0Basis [DecidableEq V]
    {u v w : V} (p : Path u v) (q : Path v w) : StdP0 K V :=
  mkP0 K V v (single p 1 ⊗ₜ[K] op (single q 1))
noncomputable def stdP1Basis [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    {u x v w : V} (a : x ⟶ v) (p : Path u x) (q : Path v w) : StdP1 K V :=
  mkP1 K V ⟨x, v, a⟩ (single p 1 ⊗ₜ[K] op (single q 1))
theorem mkP0_apply_same [DecidableEq V] (v : V) (r : EA K V) :
    (mkP0 K V v r v).1 = r * eV K V v := by
  simp only [mkP0, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same,
    projIdempMk, LinearMap.rangeRestrict, LinearMap.codRestrict_apply]
  rfl
theorem mkP0_apply_ne [DecidableEq V] {v z : V} (h : z ≠ v) (r : EA K V) :
    (mkP0 K V v r z).1 = 0 := by
  simp only [mkP0, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne h]
  rfl
theorem mkP1_apply_same [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    (α : AKey V) (r : EA K V) :
    (mkP1 K V α r α).1 = r * eA K V α := by
  simp only [mkP1, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same,
    projIdempMk, LinearMap.rangeRestrict, LinearMap.codRestrict_apply]
  rfl
theorem mkP1_apply_ne [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    {α β : AKey V} (h : β ≠ α) (r : EA K V) :
    (mkP1 K V α r β).1 = 0 := by
  simp only [mkP1, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_of_ne h]
  rfl
theorem stdP0Basis_val_same [DecidableEq V]
    {u v w : V} (p : Path u v) (q : Path v w) :
    (stdP0Basis K V p q v).1 =
      single p 1 ⊗ₜ[K] op (single q 1) := by
  unfold stdP0Basis
  rw [mkP0_apply_same]
  unfold eV
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    single_mul_idemp, if_pos rfl, idemp_mul_single, if_pos rfl]
theorem stdP1Basis_val_same [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    {u x v w : V} (a : x ⟶ v) (p : Path u x) (q : Path v w) :
    (stdP1Basis K V a p q ⟨x, v, a⟩).1 =
      single p 1 ⊗ₜ[K] op (single q 1) := by
  unfold stdP1Basis
  rw [mkP1_apply_same]
  unfold eA
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
    single_mul_idemp, if_pos rfl, idemp_mul_single, if_pos rfl]
theorem stdD_stdP1Basis [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    [∀ u v : V, DecidableEq (u ⟶ v)]
    {u x v w : V} (a : x ⟶ v) (p : Path u x) (q : Path v w) :
    stdD K V (stdP1Basis K V a p q) =
      stdP0Basis K V (p.cons a) q - stdP0Basis K V p ((Path.nil.cons a).comp q) := by
  ext z
  have hR : (∑ β : AKey V, if β.2.1 = z then (stdP1Basis K V a p q β).1 * arrowRight K V β else 0) =
      (stdP0Basis K V (p.cons a) q z).1 := by
    rw [Finset.sum_eq_single (⟨x, v, a⟩ : AKey V)]
    · by_cases hzv : z = v
      · subst hzv
        rw [if_pos rfl, stdP1Basis_val_same, stdP0Basis_val_same]
        unfold arrowRight aElem
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          single_mul_single_eq, one_mul, idemp_mul_single, if_pos rfl]
        rfl
      · rw [if_neg (Ne.symm hzv)]
        unfold stdP0Basis
        rw [mkP0_apply_ne K V hzv]
    · intro β _ hne
      split_ifs
      · unfold stdP1Basis; rw [mkP1_apply_ne K V hne, zero_mul]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hL : (∑ β : AKey V, if β.1 = z then (stdP1Basis K V a p q β).1 * arrowLeft K V β else 0) =
      (stdP0Basis K V p ((Path.nil.cons a).comp q) z).1 := by
    rw [Finset.sum_eq_single (⟨x, v, a⟩ : AKey V)]
    · by_cases hzx : z = x
      · subst hzx
        rw [if_pos rfl, stdP1Basis_val_same, stdP0Basis_val_same]
        unfold arrowLeft aElem
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
          single_mul_idemp, if_pos rfl, single_mul_single_eq, one_mul]
      · rw [if_neg (Ne.symm hzx)]
        unfold stdP0Basis
        rw [mkP0_apply_ne K V hzx]
    · intro β _ hne
      split_ifs
      · unfold stdP1Basis; rw [mkP1_apply_ne K V hne, zero_mul]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (∑ β : AKey V, if β.2.1 = z then (stdP1Basis K V a p q β).1 * arrowRight K V β else 0) -
    (∑ β : AKey V, if β.1 = z then (stdP1Basis K V a p q β).1 * arrowLeft K V β else 0) =
    (stdP0Basis K V (p.cons a) q z).1 - (stdP0Basis K V p ((Path.nil.cons a).comp q) z).1
  rw [hR, hL]
noncomputable def stdHElem [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)] :
    ∀ {u v w : V}, Path u v → Path v w → StdP1 K V
  | _, _, _, .nil, _ => 0
  | _, _, _, .cons p a, q =>
      stdP1Basis K V a p q + stdHElem p ((Path.nil.cons a).comp q)
theorem stdD_stdHElem [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    [∀ u v : V, DecidableEq (u ⟶ v)]
    {u v w : V} (p : Path u v) (q : Path v w) :
    stdD K V (stdHElem K V p q) =
      stdP0Basis K V p q - stdP0Basis K V (Path.nil : Path u u) (p.comp q) := by
  induction p with
  | nil => simp [stdHElem]
  | cons p a ih =>
    simp only [stdHElem, map_add, stdD_stdP1Basis, ih]
    have hcomp : (p.cons a).comp q = p.comp ((Path.nil.cons a).comp q) := by
      have h1 : p.cons a = p.comp (Path.nil.cons a) := rfl
      rw [h1, Path.comp_assoc]
    rw [hcomp]
    abel
noncomputable def stdHKey [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    (v : V) (p q : PathKey V) : StdP1 K V :=
  if hp : p.2.1 = v then
    if hq : q.1 = v then
      stdHElem K V (pathCastRight hp p.2.2) (pathCastLeft hq.symm q.2.2)
    else 0
  else 0
noncomputable def stdHLiftOne [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)] (v : V) :
    EA K V →ₗ[K] StdP1 K V :=
  let bilin : (PathKey V →₀ K) →ₗ[K] (PathKey V →₀ K) →ₗ[K] StdP1 K V :=
    Finsupp.lsum K fun p =>
      LinearMap.toSpanSingleton K ((PathKey V →₀ K) →ₗ[K] StdP1 K V)
        (Finsupp.lsum K fun q => LinearMap.toSpanSingleton K (StdP1 K V) (stdHKey K V v p q))
  let toA : PA K V →ₗ[K] (PathKey V →₀ K) := (paEquiv K V).toLinearMap
  let toB : (PA K V)ᵐᵒᵖ →ₗ[K] (PathKey V →₀ K) :=
    toA.comp (MulOpposite.opLinearEquiv K).symm.toLinearMap
  TensorProduct.lift (LinearMap.compl₁₂ bilin toA toB)
noncomputable def stdH [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)] :
    StdP0 K V →ₗ[K] StdP1 K V :=
  ∑ v : V, (stdHLiftOne K V v).comp
    (((LinearMap.range (rightMulLin (EA K V) (eV K V v))).subtype.restrictScalars K).comp
      (LinearMap.proj (R := K) v : StdP0 K V →ₗ[K] _))
theorem stdH_stdP0Basis [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    {u v w : V} (p : Path u v) (q : Path v w) :
    stdH K V (stdP0Basis K V p q) = stdHElem K V p q := by
  unfold stdH
  rw [LinearMap.sum_apply]
  rw [Finset.sum_eq_single v]
  · change stdHLiftOne K V v (stdP0Basis K V p q v).1 = stdHElem K V p q
    rw [stdP0Basis_val_same]
    unfold stdHLiftOne
    dsimp only
    rw [TensorProduct.lift.tmul]
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change (Finsupp.lsum K fun p' : PathKey V =>
      LinearMap.toSpanSingleton K ((PathKey V →₀ K) →ₗ[K] StdP1 K V)
        (Finsupp.lsum K fun q' => LinearMap.toSpanSingleton K (StdP1 K V) (stdHKey K V v p' q')))
      (single p (1 : K)).toFinsupp
      (single q (1 : K)).toFinsupp = stdHElem K V p q
    rw [toFinsupp_single, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    rw [one_smul K _, toFinsupp_single, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    rw [one_smul K _]
    simp only [stdHKey, ↓reduceDIte]
    rfl
  · intro x _ hxv
    change stdHLiftOne K V x (stdP0Basis K V p q x).1 = 0
    have h0 : (stdP0Basis K V p q x).1 = 0 := mkP0_apply_ne K V hxv _
    rw [h0, map_zero]
  · intro h; exact (h (Finset.mem_univ v)).elim
theorem op_sum {ι α : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → α) :
    op (∑ i ∈ s, f i) = ∑ i ∈ s, op (f i) :=
  map_sum (MulOpposite.opAddEquiv (α := α)) f s
theorem mem_span_stdP0Basis [DecidableEq V] (x : StdP0 K V) :
    x ∈ Submodule.span K {z : StdP0 K V |
      ∃ (u v w : V) (p : Path u v) (q : Path v w), z = stdP0Basis K V p q} := by
  classical
  let S : Submodule K (StdP0 K V) := Submodule.span K {z : StdP0 K V |
    ∃ (u v w : V) (p : Path u v) (q : Path v w), z = stdP0Basis K V p q}
  change x ∈ S
  have hpi : x = ∑ v : V, mkP0 K V v (x v).1 := by
    ext v
    simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single v]
    · rw [mkP0_apply_same]
      exact ((mem_projIdemp_iff (envIdempV_mul_self K V v)).mp (x v).2).symm
    · intro w _ hwv; exact mkP0_apply_ne K V (Ne.symm hwv) _
    · intro h; exact (h (Finset.mem_univ v)).elim
  rw [hpi]
  refine Submodule.sum_mem S fun v _ => ?_
  have hmk : ∀ r : EA K V, mkP0 K V v r ∈ S := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem S
    | add r₁ r₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem S ih₁ ih₂
    | tmul a b =>
      rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
      rw [sum_single_eq a, sum_single_eq b', TensorProduct.sum_tmul, map_sum]
      refine Submodule.sum_mem S fun p _ => ?_
      rw [op_sum, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem S fun q _ => ?_
      have hsm : single p.2.2 (a.toFinsupp p) ⊗ₜ[K]
          op (single q.2.2 (b'.toFinsupp q)) =
          (a.toFinsupp p * b'.toFinsupp q) •
            (single p.2.2 (1 : K) ⊗ₜ[K]
              op (single q.2.2 (1 : K))) := by
        have h1 : single p.2.2 (a.toFinsupp p) =
            a.toFinsupp p • single p.2.2 (1 : K) := by rw [smul_single, mul_one]
        have h2 : single q.2.2 (b'.toFinsupp q) =
            b'.toFinsupp q • single q.2.2 (1 : K) := by rw [smul_single, mul_one]
        rw [h1, h2, MulOpposite.op_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_smul, mul_comm, ← TensorProduct.smul_tmul']
      rw [hsm, LinearMap.map_smul_of_tower]
      refine Submodule.smul_mem S _ ?_
      by_cases hpv : p.2.1 = v
      · by_cases hqv : q.1 = v
        · cases p with | mk u₁ p' => cases p' with | mk v₁ pp =>
          cases q with | mk u₂ q' => cases q' with | mk v₂ qq =>
          dsimp at hpv hqv; subst hpv; subst hqv
          exact Submodule.subset_span ⟨u₁, _, v₂, pp, qq, rfl⟩
        · have h0 : mkP0 K V v (single p.2.2 (1 : K) ⊗ₜ[K]
              op (single q.2.2 (1 : K))) = 0 := by
            ext w
            by_cases hwv : w = v
            · subst hwv
              rw [mkP0_apply_same]
              unfold eV
              rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
                idemp_mul_single, if_neg (Ne.symm hqv), MulOpposite.op_zero,
                TensorProduct.tmul_zero]; rfl
            · rw [mkP0_apply_ne K V hwv]; rfl
          rw [h0]; exact Submodule.zero_mem S
      · have h0 : mkP0 K V v (single p.2.2 (1 : K) ⊗ₜ[K]
            op (single q.2.2 (1 : K))) = 0 := by
          ext w
          by_cases hwv : w = v
          · subst hwv
            rw [mkP0_apply_same]
            unfold eV
            rw [Algebra.TensorProduct.tmul_mul_tmul, single_mul_idemp,
              if_neg hpv, TensorProduct.zero_tmul]; rfl
          · rw [mkP0_apply_ne K V hwv]; rfl
        rw [h0]; exact Submodule.zero_mem S
  exact hmk (x v).1
theorem mem_span_stdP1Basis [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    [∀ u v : V, DecidableEq (u ⟶ v)] (y : StdP1 K V) :
    y ∈ Submodule.span K {z : StdP1 K V |
      ∃ (u x v w : V) (a : x ⟶ v) (p : Path u x) (q : Path v w),
        z = stdP1Basis K V a p q} := by
  classical
  let S : Submodule K (StdP1 K V) := Submodule.span K {z : StdP1 K V |
    ∃ (u x v w : V) (a : x ⟶ v) (p : Path u x) (q : Path v w),
      z = stdP1Basis K V a p q}
  change y ∈ S
  have hpi : y = ∑ α : AKey V, mkP1 K V α (y α).1 := by
    ext α
    simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single α]
    · rw [mkP1_apply_same]
      exact ((mem_projIdemp_iff (envIdempA_mul_self K V α)).mp (y α).2).symm
    · intro β _ hβα; exact mkP1_apply_ne K V (Ne.symm hβα) _
    · intro h; exact (h (Finset.mem_univ α)).elim
  rw [hpi]
  refine Submodule.sum_mem S fun α _ => ?_
  rcases α with ⟨x, v, a⟩
  have hmk : ∀ r : EA K V, mkP1 K V ⟨x, v, a⟩ r ∈ S := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem S
    | add r₁ r₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem S ih₁ ih₂
    | tmul b₁ b₂ =>
      rcases MulOpposite.op_surjective b₂ with ⟨b₂', rfl⟩
      rw [sum_single_eq b₁, sum_single_eq b₂', TensorProduct.sum_tmul, map_sum]
      refine Submodule.sum_mem S fun p _ => ?_
      rw [op_sum, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem S fun q _ => ?_
      have hsm : single p.2.2 (b₁.toFinsupp p) ⊗ₜ[K]
          op (single q.2.2 (b₂'.toFinsupp q)) =
          (b₁.toFinsupp p * b₂'.toFinsupp q) •
            (single p.2.2 (1 : K) ⊗ₜ[K]
              op (single q.2.2 (1 : K))) := by
        have h1 : single p.2.2 (b₁.toFinsupp p) =
            b₁.toFinsupp p • single p.2.2 (1 : K) := by rw [smul_single, mul_one]
        have h2 : single q.2.2 (b₂'.toFinsupp q) =
            b₂'.toFinsupp q • single q.2.2 (1 : K) := by rw [smul_single, mul_one]
        rw [h1, h2, MulOpposite.op_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          smul_smul, mul_comm, ← TensorProduct.smul_tmul']
      rw [hsm, LinearMap.map_smul_of_tower]
      refine Submodule.smul_mem S _ ?_
      by_cases hpx : p.2.1 = x
      · by_cases hqv : q.1 = v
        · cases p with | mk u₁ p' => cases p' with | mk v₁ pp =>
          cases q with | mk u₂ q' => cases q' with | mk v₂ qq =>
          dsimp at hpx hqv; subst hpx; subst hqv
          exact Submodule.subset_span ⟨u₁, _, _, v₂, a, pp, qq, rfl⟩
        · have h0 : mkP1 K V ⟨x, v, a⟩ (single p.2.2 (1 : K) ⊗ₜ[K]
              op (single q.2.2 (1 : K))) = 0 := by
            ext β
            by_cases hβ : β = ⟨x, v, a⟩
            · subst hβ
              rw [mkP1_apply_same]
              unfold eA
              rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
                idemp_mul_single, if_neg (Ne.symm hqv), MulOpposite.op_zero,
                TensorProduct.tmul_zero]; rfl
            · rw [mkP1_apply_ne K V hβ]; rfl
          rw [h0]; exact Submodule.zero_mem S
      · have h0 : mkP1 K V ⟨x, v, a⟩ (single p.2.2 (1 : K) ⊗ₜ[K]
            op (single q.2.2 (1 : K))) = 0 := by
          ext β
          by_cases hβ : β = ⟨x, v, a⟩
          · subst hβ
            rw [mkP1_apply_same]
            unfold eA
            rw [Algebra.TensorProduct.tmul_mul_tmul, single_mul_idemp,
              if_neg hpx, TensorProduct.zero_tmul]; rfl
          · rw [mkP1_apply_ne K V hβ]; rfl
        rw [h0]; exact Submodule.zero_mem S
  exact hmk (y ⟨x, v, a⟩).1
theorem stdH_comp_stdD [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    [∀ u v : V, DecidableEq (u ⟶ v)] (y : StdP1 K V) :
    stdH K V (stdD K V y) = y := by
  refine Submodule.span_induction ?_ (by rw [map_zero, map_zero])
    (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [map_add, map_add, ih₁, ih₂])
    (fun c y₁ _ ih => by rw [LinearMap.map_smul_of_tower, map_smul, ih])
    (mem_span_stdP1Basis K V y)
  rintro _ ⟨u, x, v, w, a, p, q, rfl⟩
  rw [stdD_stdP1Basis, map_sub, stdH_stdP0Basis, stdH_stdP0Basis]
  simp [stdHElem]
theorem stdD_injective [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] :
    Function.Injective (stdD K V) := by
  classical
  intro y₁ y₂ h
  have h' := congrArg (stdH K V) h
  rwa [stdH_comp_stdD, stdH_comp_stdD] at h'
theorem stdMu_stdP0Basis [DecidableEq V]
    {u v w : V} (p : Path u v) (q : Path v w) :
    stdMu K V (stdP0Basis K V p q) = ⟨single (p.comp q) 1⟩ := by
  unfold stdMu
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single v]
  · rw [stdP0Basis_val_same, bimoduleA_tmul_smul]
    apply congrArg BimoduleA.mk
    rw [single_mul_idemp, if_pos rfl, single_mul_single_eq, one_mul]
  · intro x _ hxv
    have h0 : (stdP0Basis K V p q x).1 = 0 := mkP0_apply_ne K V hxv _
    rw [h0]
    exact zero_smul (EA K V) (⟨idemp K x⟩ : BimoduleA K V)
  · intro h; exact (h (Finset.mem_univ v)).elim
noncomputable def stdSection [DecidableEq V] : PA K V →ₗ[K] StdP0 K V :=
  (Finsupp.lsum K fun p : PathKey V =>
    LinearMap.toSpanSingleton K (StdP0 K V)
      (stdP0Basis K V (Path.nil : Path p.1 p.1) p.2.2)).comp
    (paEquiv K V).toLinearMap
theorem stdSection_single [DecidableEq V] {u w : V} (p : Path u w) :
    stdSection K V (single p 1) =
      stdP0Basis K V (Path.nil : Path u u) p := by
  change (Finsupp.lsum K fun p : PathKey V =>
    LinearMap.toSpanSingleton K (StdP0 K V)
      (stdP0Basis K V (Path.nil : Path p.1 p.1) p.2.2))
      (Finsupp.single ⟨u, w, p⟩ (1 : K)) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  exact one_smul K _
theorem stdMu_smul_K (c : K) (x : StdP0 K V) :
    (stdMu K V (c • x)).val = c • (stdMu K V x).val := by
  have h1 : stdMu K V (c • x) = (algebraMap K (EA K V) c) • stdMu K V x := by
    rw [← LinearMap.map_smul]
    congr 1
    ext v
    change c • (x v).1 = algebraMap K (EA K V) c * (x v).1
    exact Algebra.smul_def c (x v).1
  rw [h1]
  change BimoduleA.actionHom K V (algebraMap K (EA K V) c) (stdMu K V x).val = _
  rw [AlgHom.commutes]
  rfl
theorem stdD_stdH_eq_sub [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)]
    [∀ u v : V, DecidableEq (u ⟶ v)] (x : StdP0 K V) :
    stdD K V (stdH K V x) = x - stdSection K V (stdMu K V x).val := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (mem_span_stdP0Basis K V x)
  · rintro _ ⟨u, v, w, p, q, rfl⟩
    rw [stdH_stdP0Basis, stdD_stdHElem, stdMu_stdP0Basis, stdSection_single]
  · rw [map_zero, map_zero, map_zero]
    change (0 : StdP0 K V) = 0 - stdSection K V 0
    rw [map_zero, sub_zero]
  · intro x₁ x₂ _ _ ih₁ ih₂
    rw [map_add, map_add, map_add, ih₁, ih₂]
    have hval : (stdMu K V x₁ + stdMu K V x₂).val = (stdMu K V x₁).val + (stdMu K V x₂).val := rfl
    rw [hval, map_add]
    abel
  · intro c x₁ _ ih
    rw [map_smul, LinearMap.map_smul_of_tower, ih, stdMu_smul_K, map_smul]
    exact smul_sub c x₁ (stdSection K V (stdMu K V x₁).val)
theorem range_stdD_eq_ker_stdMu [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] :
    LinearMap.range (stdD K V) = LinearMap.ker (stdMu K V) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (stdMu_comp_stdD K V) y
  · intro hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨stdH K V x, ?_⟩
    rw [stdD_stdH_eq_sub, hx]
    change x - stdSection K V 0 = x
    rw [map_zero, sub_zero]
theorem stdD_mem_envLenGe_span [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] (y : StdP1 K V) :
    stdD K V y ∈ Submodule.span (EA K V)
      {m : StdP0 K V | ∃ a ∈ (envLenGe K V 1 : Set (EA K V)), ∃ z : StdP0 K V, m = a • z} := by
  have hpi : stdD K V y = ∑ w : V, Pi.single w (stdD K V y w) := by
    ext w; simp [Finset.sum_apply]
  rw [hpi]
  refine Submodule.sum_mem _ fun w _ => ?_
  have hmem1 : (stdD K V y w).1 ∈ envLenGe K V 1 := by
    change (∑ α : AKey V, if α.2.1 = w then (y α).1 * arrowRight K V α else 0) -
      (∑ α : AKey V, if α.1 = w then (y α).1 * arrowLeft K V α else 0) ∈ envLenGe K V 1
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun α _ => ?_)
      (Submodule.sum_mem _ fun α _ => ?_)
    · split_ifs
      · have h0 : (y α).1 ∈ envLenGe K V 0 := by rw [envLenGe_zero_top]; trivial
        have h1 : arrowRight K V α ∈ envLenGe K V 1 :=
          tmul_mem_envLenGe (k₁ := 1) (k₂ := 0) (arrowElem_mem_lenGe_one α.2.2)
            (fun _ _ => Nat.zero_le _)
        simpa using envLenGe_mul_mem h0 h1
      · exact Submodule.zero_mem _
    · split_ifs
      · have h0 : (y α).1 ∈ envLenGe K V 0 := by rw [envLenGe_zero_top]; trivial
        have h1 : arrowLeft K V α ∈ envLenGe K V 1 :=
          tmul_mem_envLenGe (k₁ := 0) (k₂ := 1) (fun _ _ => Nat.zero_le _)
            (arrowElem_mem_lenGe_one α.2.2)
        simpa using envLenGe_mul_mem h0 h1
      · exact Submodule.zero_mem _
  have hgen : (Pi.single w (stdD K V y w) : StdP0 K V) =
      (stdD K V y w).1 • (Pi.single w
        (projIdempGen (E := eV K V w) (envIdempV_mul_self K V w)) : StdP0 K V) := by
    ext z
    by_cases hzw : z = w
    · subst hzw
      simp only [Pi.single_eq_same, Pi.smul_apply]
      change (stdD K V y z).1 = (stdD K V y z).1 * eV K V z
      exact ((mem_projIdemp_iff (envIdempV_mul_self K V z)).mp (stdD K V y z).2).symm
    · simp [Pi.single_eq_of_ne hzw]
  rw [hgen]
  exact Submodule.subset_span ⟨(stdD K V y w).1, hmem1, _, rfl⟩
theorem std_isMinimalProjPres [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] (hacyc : IsAcyclic V) :
    IsMinimalProjPres (EA K V) (BimoduleA K V)
      (StdP1 K V) (StdP0 K V) (stdD K V) (stdMu K V) := by
  refine ⟨projective_stdP0 K V, finite_stdP0 K V,
    projective_stdP1 K V, finite_stdP1 K V,
    stdMu_surjective K V, range_stdD_eq_ker_stdMu K V, ?_, ?_⟩
  · apply isSuperfluous_of_le_envLenGe_one hacyc
    rw [← range_stdD_eq_ker_stdMu]
    rintro _ ⟨y, rfl⟩
    exact stdD_mem_envLenGe_span K V y
  · have hbot : LinearMap.ker (stdD K V) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (stdD_injective K V)
    rw [hbot]
    intro L hL
    simpa using hL
end StandardResolution
section UniquenessOfMinimalPres
theorem arTranslate_iso_of_minimal_inj {K Λ M : Type} [Field K] [Ring Λ] [Algebra K Λ]
    [FiniteDimensional K Λ] [AddCommGroup M] [Module Λ M]
    {Q₁ Q₀ P₁ P₀ : Type}
    [AddCommGroup Q₁] [Module Λ Q₁] [AddCommGroup Q₀] [Module Λ Q₀]
    [AddCommGroup P₁] [Module Λ P₁] [AddCommGroup P₀] [Module Λ P₀]
    (d : Q₁ →ₗ[Λ] Q₀) (μ : Q₀ →ₗ[Λ] M)
    (f : P₁ →ₗ[Λ] P₀) (p : P₀ →ₗ[Λ] M)
    (hQ : IsMinimalProjPres Λ M Q₁ Q₀ d μ) (hd_inj : Function.Injective d)
    (hP : IsMinimalProjPres Λ M P₁ P₀ f p) :
    Nonempty (ARTranslate K Λ f ≃ₗ[Λ] ARTranslate K Λ d) := by
  rcases hQ with ⟨hQ0P, hQ0F, hQ1P, _, hμS, hrangeD, hsupμ, _⟩
  rcases hP with ⟨hP0P, hP0F, hP1P, _, hpS, hrangeF, hsupp, hsupf⟩
  let _ : Module K Q₀ := Module.compHom Q₀ (algebraMap K Λ)
  let _ : Module K P₀ := Module.compHom P₀ (algebraMap K Λ)
  have _ : IsScalarTower K Λ Q₀ := ⟨fun c r x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : IsScalarTower K Λ P₀ := ⟨fun c r x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : FiniteDimensional K Q₀ := Module.Finite.trans Λ Q₀
  have _ : FiniteDimensional K P₀ := Module.Finite.trans Λ P₀
  obtain ⟨g₀, hg₀⟩ := Module.projective_lifting_property p μ hpS
  obtain ⟨h₀, hh₀⟩ := Module.projective_lifting_property μ p hμS
  have hg₀' : ∀ x, p (g₀ x) = μ x := fun x => LinearMap.congr_fun hg₀ x
  have hh₀' : ∀ x, μ (h₀ x) = p x := fun x => LinearMap.congr_fun hh₀ x
  have hgh_surj : Function.Surjective (g₀.comp h₀) := by
    rw [← LinearMap.range_eq_top]
    apply hsupp
    rw [eq_top_iff]
    intro x _
    have hmem : x - g₀ (h₀ x) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, hg₀', hh₀', sub_self]
    have hx : x = g₀ (h₀ x) + (x - g₀ (h₀ x)) := by abel
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right hmem)
  have hhg_surj : Function.Surjective (h₀.comp g₀) := by
    rw [← LinearMap.range_eq_top]
    apply hsupμ
    rw [eq_top_iff]
    intro x _
    have hmem : x - h₀ (g₀ x) ∈ LinearMap.ker μ := by
      rw [LinearMap.mem_ker, map_sub, hh₀', hg₀', sub_self]
    have hx : x = h₀ (g₀ x) + (x - h₀ (g₀ x)) := by abel
    rw [hx]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right hmem)
  have hgh_bij : Function.Bijective (g₀.comp h₀) :=
    ⟨(LinearMap.injective_iff_surjective (f := (g₀.comp h₀).restrictScalars K)).mpr hgh_surj, hgh_surj⟩
  have hhg_bij : Function.Bijective (h₀.comp g₀) :=
    ⟨(LinearMap.injective_iff_surjective (f := (h₀.comp g₀).restrictScalars K)).mpr hhg_surj, hhg_surj⟩
  have hg₀_bij : Function.Bijective g₀ :=
    ⟨Function.Injective.of_comp hhg_bij.1, Function.Surjective.of_comp hgh_bij.2⟩
  let e₀ : Q₀ ≃ₗ[Λ] P₀ := LinearEquiv.ofBijective g₀ hg₀_bij
  have hf_ker : ∀ x : P₁, e₀.symm (f x) ∈ LinearMap.range d := by
    intro x
    rw [hrangeD, LinearMap.mem_ker]
    have h1 : p (e₀ (e₀.symm (f x))) = 0 := by
      rw [e₀.apply_symm_apply]
      have : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [hrangeF] at this
      exact this
    rw [← hg₀' (e₀.symm (f x))]
    exact h1
  let dEquiv : Q₁ ≃ₗ[Λ] LinearMap.range d := LinearEquiv.ofInjective d hd_inj
  let f' : P₁ →ₗ[Λ] Q₁ :=
    { toFun := fun x => dEquiv.symm ⟨e₀.symm (f x), hf_ker x⟩
      map_add' := fun x y => by
        have : (⟨e₀.symm (f (x + y)), hf_ker (x + y)⟩ : LinearMap.range d) =
            ⟨e₀.symm (f x), hf_ker x⟩ + ⟨e₀.symm (f y), hf_ker y⟩ := by
          apply Subtype.ext; simp
        rw [this, map_add]
      map_smul' := fun r x => by
        have : (⟨e₀.symm (f (r • x)), hf_ker (r • x)⟩ : LinearMap.range d) =
            r • ⟨e₀.symm (f x), hf_ker x⟩ := by
          apply Subtype.ext; simp
        rw [this, map_smul]; rfl }
  have hdf' : ∀ x : P₁, e₀ (d (f' x)) = f x := by
    intro x
    have h1 : d (f' x) = e₀.symm (f x) := congrArg Subtype.val (dEquiv.apply_symm_apply _)
    rw [h1, e₀.apply_symm_apply]
  have hf'_surj : Function.Surjective f' := by
    intro q
    have hmem : e₀ (d q) ∈ LinearMap.range f := by
      rw [hrangeF, LinearMap.mem_ker]
      change p (g₀ (d q)) = 0
      rw [hg₀']
      have : d q ∈ LinearMap.range d := ⟨q, rfl⟩
      rw [hrangeD] at this
      exact this
    rcases hmem with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply hd_inj
    have h1 : e₀ (d (f' x)) = e₀ (d q) := by rw [hdf', hx]
    exact e₀.injective h1
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f' LinearMap.id hf'_surj
  have hs' : ∀ q, f' (s q) = q := fun q => LinearMap.congr_fun hs q
  have hker_eq : LinearMap.ker f' = LinearMap.ker f := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro h; rw [← hdf', h, map_zero, map_zero]
    · intro h
      apply hd_inj
      apply e₀.injective
      rw [hdf', h, map_zero, map_zero]
  have hf'_inj : Function.Injective f' := by
    rw [← LinearMap.ker_eq_bot]
    have htop : LinearMap.range s = ⊤ := by
      apply hsupf
      rw [← hker_eq, eq_top_iff]
      intro x _
      have hmem : x - s (f' x) ∈ LinearMap.ker f' := by
        rw [LinearMap.mem_ker, map_sub, hs', sub_self]
      have hx : x = s (f' x) + (x - s (f' x)) := by abel
      rw [hx]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨f' x, rfl⟩) (Submodule.mem_sup_right hmem)
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxs : x ∈ LinearMap.range s := by rw [htop]; trivial
    rcases hxs with ⟨q, rfl⟩
    have hq : q = 0 := by rw [← hs' q]; exact hx
    rw [hq, map_zero]
  let e₁ : P₁ ≃ₗ[Λ] Q₁ := LinearEquiv.ofBijective f' ⟨hf'_inj, hf'_surj⟩
  let d₁ : DualHom Λ Q₁ ≃ₗ[Λᵐᵒᵖ] DualHom Λ P₁ :=
    { toFun := fun φ => ⟨φ.toLinearMap.comp e₁.toLinearMap⟩
      invFun := fun ψ => ⟨ψ.toLinearMap.comp e₁.symm.toLinearMap⟩
      left_inv := fun φ => by apply congrArg DualHom.mk; ext q; simp
      right_inv := fun ψ => by apply congrArg DualHom.mk; ext x; simp
      map_add' := fun _ _ => by apply congrArg DualHom.mk; ext _; rfl
      map_smul' := fun _ _ => by apply congrArg DualHom.mk; ext _; rfl }
  have hrange_map : (LinearMap.range (dualMap Λ d)).map d₁.toLinearMap =
      LinearMap.range (dualMap Λ f) := by
    ext ψ
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨⟨φ.toLinearMap.comp e₀.symm.toLinearMap⟩, ?_⟩
      apply congrArg DualHom.mk; ext x
      change φ.toLinearMap (e₀.symm (f x)) = φ.toLinearMap (d (e₁ x))
      rw [← hdf' x, e₀.symm_apply_apply]
      rfl
    · rintro ⟨φ, rfl⟩
      refine ⟨dualMap Λ d ⟨φ.toLinearMap.comp e₀.toLinearMap⟩, ⟨_, rfl⟩, ?_⟩
      apply congrArg DualHom.mk; ext x
      change φ.toLinearMap (e₀ (d (e₁ x))) = φ.toLinearMap (f x)
      exact congrArg φ.toLinearMap (hdf' x)
  let trEquiv : Transpose Λ d ≃ₗ[Λᵐᵒᵖ] Transpose Λ f :=
    Submodule.Quotient.equiv (LinearMap.range (dualMap Λ d)) (LinearMap.range (dualMap Λ f))
      d₁ hrange_map
  refine ⟨{
    toFun := fun α => ⟨{
      toFun := fun y => α.toLinearMap (trEquiv y)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c y => by
        have hc : trEquiv (c • y) = c • trEquiv y := by
          induction y using Submodule.Quotient.induction_on with
          | _ z =>
            change Submodule.Quotient.mk (d₁ (c • z)) = c • Submodule.Quotient.mk (d₁ z)
            have hcz : d₁ (c • z) = c • d₁ z := by
              apply congrArg DualHom.mk; ext _; rfl
            rw [hcz]; rfl
        rw [hc, map_smul]; rfl }⟩
    invFun := fun β => ⟨{
      toFun := fun y => β.toLinearMap (trEquiv.symm y)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c y => by
        have hc : trEquiv.symm (c • y) = c • trEquiv.symm y := by
          induction y using Submodule.Quotient.induction_on with
          | _ z =>
            change Submodule.Quotient.mk (d₁.symm (c • z)) = c • Submodule.Quotient.mk (d₁.symm z)
            have hcz : d₁.symm (c • z) = c • d₁.symm z := by
              apply congrArg DualHom.mk; ext _; rfl
            rw [hcz]; rfl
        rw [hc, map_smul]; rfl }⟩
    left_inv := fun α => congrArg ARTranslate.mk (LinearMap.ext fun y =>
      congrArg α.toLinearMap (trEquiv.apply_symm_apply y))
    right_inv := fun β => congrArg ARTranslate.mk (LinearMap.ext fun y =>
      congrArg β.toLinearMap (trEquiv.symm_apply_apply y))
    map_add' := fun _ _ => congrArg ARTranslate.mk (LinearMap.ext fun _ => rfl)
    map_smul' := fun a α => congrArg ARTranslate.mk (LinearMap.ext fun y => by
      change α.toLinearMap (op a • trEquiv y) =
        α.toLinearMap (trEquiv (op a • y))
      exact congrArg α.toLinearMap (trEquiv.map_smul (op a) y).symm) }⟩
end UniquenessOfMinimalPres
section InjLeftModule
variable (K V : Type) [Field K] [Fintype V] [Quiver.{0} V]
structure InjLeft (w : V) where
  toLinearMap : RightIdemp (PA K V) (idemp K w) →ₗ[K] K
namespace InjLeft
variable {K V : Type} [Field K] [Fintype V] [Quiver.{0} V] {w : V}
noncomputable instance : Zero (InjLeft K V w) := ⟨⟨0⟩⟩
noncomputable instance : Add (InjLeft K V w) := ⟨fun φ ψ => ⟨φ.toLinearMap + ψ.toLinearMap⟩⟩
noncomputable instance : Neg (InjLeft K V w) := ⟨fun φ => ⟨-φ.toLinearMap⟩⟩
noncomputable instance : Sub (InjLeft K V w) := ⟨fun φ ψ => ⟨φ.toLinearMap - ψ.toLinearMap⟩⟩
noncomputable instance : SMul ℕ (InjLeft K V w) := ⟨fun n φ => ⟨n • φ.toLinearMap⟩⟩
noncomputable instance : SMul ℤ (InjLeft K V w) := ⟨fun n φ => ⟨n • φ.toLinearMap⟩⟩
noncomputable instance : AddCommGroup (InjLeft K V w) :=
  Function.Injective.addCommGroup InjLeft.toLinearMap
    (fun ⟨_⟩ ⟨_⟩ h => congrArg InjLeft.mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
noncomputable def injSmul (a : PA K V) (φ : InjLeft K V w) : InjLeft K V w :=
  ⟨{ toFun := fun y => φ.toLinearMap (op a • y)
     map_add' := fun x y => by rw [smul_add, map_add]
     map_smul' := fun c y => by
       have hc : op a • (c • y) = c • (op a • y) := by
         apply Subtype.ext
         change (c • y.1) * a = c • (y.1 * a)
         exact smul_mul_assoc c y.1 a
       rw [hc, map_smul]; rfl }⟩
noncomputable instance : Module (PA K V) (InjLeft K V w) where
  smul := injSmul
  one_smul φ := congrArg InjLeft.mk (LinearMap.ext fun y => by
    change φ.toLinearMap (op (1 : PA K V) • y) = φ.toLinearMap y
    rw [MulOpposite.op_one, one_smul])
  mul_smul a b φ := congrArg InjLeft.mk (LinearMap.ext fun y => by
    change φ.toLinearMap (op (a * b) • y) =
      φ.toLinearMap (op b • (op a • y))
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero a := congrArg InjLeft.mk (LinearMap.ext fun _ => rfl)
  smul_add a φ₁ φ₂ := congrArg InjLeft.mk (LinearMap.ext fun _ => rfl)
  add_smul a b φ := congrArg InjLeft.mk (LinearMap.ext fun y => by
    change φ.toLinearMap (op (a + b) • y) =
      φ.toLinearMap (op a • y) + φ.toLinearMap (op b • y)
    rw [MulOpposite.op_add, add_smul, map_add])
  zero_smul φ := congrArg InjLeft.mk (LinearMap.ext fun y => by
    change φ.toLinearMap (op (0 : PA K V) • y) = 0
    rw [MulOpposite.op_zero, zero_smul, map_zero])
noncomputable instance : Module K (InjLeft K V w) where
  smul c φ := ⟨c • φ.toLinearMap⟩
  one_smul φ := congrArg InjLeft.mk (one_smul K φ.toLinearMap)
  mul_smul c d φ := congrArg InjLeft.mk (mul_smul c d φ.toLinearMap)
  smul_zero c := congrArg InjLeft.mk (smul_zero c)
  smul_add c φ₁ φ₂ := congrArg InjLeft.mk (smul_add c φ₁.toLinearMap φ₂.toLinearMap)
  add_smul c d φ := congrArg InjLeft.mk (add_smul c d φ.toLinearMap)
  zero_smul φ := congrArg InjLeft.mk (zero_smul K φ.toLinearMap)
instance : IsScalarTower K (PA K V) (InjLeft K V w) where
  smul_assoc c a φ := congrArg InjLeft.mk (LinearMap.ext fun y => by
    change φ.toLinearMap (op (c • a) • y) =
      c * φ.toLinearMap (op a • y)
    have hsm : op (c • a) • y = c • (op a • y) := by
      apply Subtype.ext
      change y.1 * (c • a) = c • (y.1 * a)
      exact mul_smul_comm c y.1 a
    rw [hsm, map_smul]; rfl)
end InjLeft
noncomputable def rightIdempPath {w v : V} (p : Path w v) :
    RightIdemp (PA K V) (idemp K w) :=
  ⟨single p 1, by
    classical
    change idemp K w * single p 1 = single p 1
    rw [idemp_mul_single, if_pos rfl]⟩
noncomputable def injDelta (w : V) {v : V} (p : Path w v) : InjLeft K V w :=
  ⟨{ toFun := fun y => y.1.toFinsupp ⟨w, v, p⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }⟩
theorem injDelta_apply (w : V) {v : V} (p : Path w v)
    (y : RightIdemp (PA K V) (idemp K w)) :
    (injDelta K V w p).toLinearMap y = y.1.toFinsupp ⟨w, v, p⟩ := rfl
theorem idemp_smul_injDelta [DecidableEq V] (w v : V) {v' : V} (p : Path w v') :
    idemp K v • injDelta K V w p =
      if v' = v then injDelta K V w p else 0 := by
  classical
  by_cases hv : v' = v
  · rw [if_pos hv]
    subst hv
    apply congrArg InjLeft.mk
    refine LinearMap.ext fun y => ?_
    change (y.1 * idemp K v').toFinsupp ⟨w, v', p⟩ = y.1.toFinsupp ⟨w, v', p⟩
    conv_lhs => rw [sum_single_eq y.1, Finset.sum_mul]
    have hterm : ∀ q : PathKey V,
        single q.2.2 (y.1.toFinsupp q) * idemp K v' =
          if q.2.1 = v' then single q.2.2 (y.1.toFinsupp q) else 0 :=
      fun q => single_mul_idemp q.2.2 (y.1.toFinsupp q)
    simp_rw [hterm]
    change ((paEquiv K V) (∑ q ∈ y.1.toFinsupp.support, _)) ⟨w, v', p⟩ = _
    rw [map_sum, Finsupp.finsetSum_apply]
    have heq : ∀ q ∈ y.1.toFinsupp.support,
        ((paEquiv K V)
          (if q.2.1 = v' then single q.2.2 (y.1.toFinsupp q) else 0)) ⟨w, v', p⟩ =
          if q = ⟨w, v', p⟩ then y.1.toFinsupp q else 0 := by
      intro q _
      by_cases hq : q = ⟨w, v', p⟩
      · subst hq; simp [paEquiv, toFinsupp_single]
      · rw [if_neg hq]
        split_ifs
        · change (single q.2.2 _).toFinsupp ⟨w, v', p⟩ = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hq)]
        · rfl
    rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
    by_cases hmem : (⟨w, v', p⟩ : PathKey V) ∈ y.1.toFinsupp.support
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      exact (Finsupp.notMem_support_iff.mp hmem).symm
  · rw [if_neg hv]
    apply congrArg InjLeft.mk
    refine LinearMap.ext fun y => ?_
    change (y.1 * idemp K v).toFinsupp ⟨w, v', p⟩ = 0
    rw [sum_single_eq y.1, Finset.sum_mul]
    have hterm : ∀ q : PathKey V,
        single q.2.2 (y.1.toFinsupp q) * idemp K v =
          if q.2.1 = v then single q.2.2 (y.1.toFinsupp q) else 0 :=
      fun q => single_mul_idemp q.2.2 (y.1.toFinsupp q)
    simp_rw [hterm]
    change ((paEquiv K V) (∑ q ∈ y.1.toFinsupp.support, _)) ⟨w, v', p⟩ = 0
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hqv
    · change (single q.2.2 _).toFinsupp ⟨w, v', p⟩ = 0
      have hne : (⟨q.1, q.2.1, q.2.2⟩ : PathKey V) ≠ ⟨w, v', p⟩ := by
        intro heq
        have : q.2.1 = v' := congrArg (fun k : PathKey V => k.2.1) heq
        exact hv (this.symm.trans hqv)
      rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hne)]
    · rfl
theorem arrowElem_smul_injDelta [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) {u v : V} (a : u ⟶ v) {v' : V} (p : Path w v') :
    aElem K a • injDelta K V w p =
      match p with
      | .nil => 0
      | .cons q b =>
          if h : v' = v then
            if h' : (⟨_, h ▸ b⟩ : Σ x : V, x ⟶ v) = ⟨u, a⟩ then
              injDelta K V w (pathCastRight (congrArg Sigma.fst h') q)
            else 0
          else 0 := by
  classical
  apply congrArg InjLeft.mk
  refine LinearMap.ext fun y => ?_
  change (y.1 * aElem K a).toFinsupp ⟨w, v', p⟩ = _
  rw [sum_single_eq y.1, Finset.sum_mul]
  have hsum : (∑ r ∈ y.1.toFinsupp.support,
      single r.2.2 (y.1.toFinsupp r) * aElem K a).toFinsupp ⟨w, v', p⟩ =
      ∑ r ∈ y.1.toFinsupp.support,
        (single r.2.2 (y.1.toFinsupp r) * aElem K a).toFinsupp ⟨w, v', p⟩ := by
    change ((paEquiv K V) (∑ r ∈ y.1.toFinsupp.support, _)) ⟨w, v', p⟩ = _
    rw [map_sum, Finsupp.finsetSum_apply]
    rfl
  rw [hsum]
  have hmul : ∀ r : PathKey V,
      single r.2.2 (y.1.toFinsupp r) * aElem K a =
        if h : r.2.1 = u then
          single ((pathCastRight h r.2.2).cons a) (y.1.toFinsupp r)
        else 0 := by
    intro r
    rcases r with ⟨x, z, r'⟩
    dsimp only
    by_cases hzu : z = u
    · subst hzu
      rw [dif_pos rfl]
      unfold aElem
      rw [single_mul_single_eq, mul_one]
      rfl
    · rw [dif_neg hzu]
      unfold aElem
      rw [single_mul_single, dif_neg hzu]
  simp_rw [hmul]
  cases p with
  | nil =>
    have hzero : ∀ r ∈ y.1.toFinsupp.support,
        (if h : r.2.1 = u then
          single ((pathCastRight h r.2.2).cons a) (y.1.toFinsupp r)
        else 0).toFinsupp ⟨w, w, Path.nil⟩ = 0 := by
      intro r _
      split_ifs with hru
      · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
        intro heq
        have hlen := congrArg (fun k : PathKey V => k.2.2.length) heq
        simp at hlen
      · rfl
    rw [Finset.sum_eq_zero hzero]; rfl
  | @cons x v' q b =>
    dsimp only
    split_ifs with hv h'
    · subst hv
      have hxu : x = u := congrArg Sigma.fst h'
      subst hxu
      have hba : b = a := eq_of_heq (Sigma.mk.inj h').2
      subst hba
      have heq : ∀ r ∈ y.1.toFinsupp.support,
          (if h : r.2.1 = x then
            single ((pathCastRight h r.2.2).cons b) (y.1.toFinsupp r)
          else 0).toFinsupp ⟨w, v', q.cons b⟩ =
            if r = ⟨w, x, q⟩ then y.1.toFinsupp r else 0 := by
        intro r _
        rcases r with ⟨r1, r2, r3⟩
        dsimp only
        by_cases hreq : (⟨r1, r2, r3⟩ : PathKey V) = ⟨w, x, q⟩
        · cases hreq
          simp [toFinsupp_single, pathCastRight]
        · rw [if_neg hreq]
          split_ifs with hr2
          · subst hr2
            rw [toFinsupp_single, Finsupp.single_eq_of_ne]
            intro hcons
            apply hreq
            cases hcons
            rfl
          · rfl
      rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
      by_cases hmem : (⟨w, x, q⟩ : PathKey V) ∈ y.1.toFinsupp.support
      · rw [if_pos hmem]; rfl
      · rw [if_neg hmem]
        exact (Finsupp.notMem_support_iff.mp hmem).symm
    · have hzero : ∀ r ∈ y.1.toFinsupp.support,
          (if h : r.2.1 = u then
            single ((pathCastRight h r.2.2).cons a) (y.1.toFinsupp r)
          else 0).toFinsupp ⟨w, v', q.cons b⟩ = 0 := by
        intro r _
        rcases r with ⟨r1, r2, r3⟩
        dsimp only
        split_ifs with hr2
        · subst hr2
          rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro hcons
          apply h'
          subst hv
          cases hcons
          rfl
        · rfl
      rw [Finset.sum_eq_zero hzero]; rfl
    · have hzero : ∀ r ∈ y.1.toFinsupp.support,
          (if h : r.2.1 = u then
            single ((pathCastRight h r.2.2).cons a) (y.1.toFinsupp r)
          else 0).toFinsupp ⟨w, v', q.cons b⟩ = 0 := by
        intro r _
        split_ifs with hr2
        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro hcons
          exact hv (congrArg (fun k : PathKey V => k.2.1) hcons)
        · rfl
      rw [Finset.sum_eq_zero hzero]; rfl
theorem arrowElem_smul_injDelta_cons [DecidableEq V] [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) {u v : V} (a : u ⟶ v) (q : Path w u) :
    aElem K a • injDelta K V w (q.cons a) = injDelta K V w q := by
  rw [arrowElem_smul_injDelta]
  simp [pathCastRight]
theorem injLeft_end_eq_smul_id (hacyc : IsAcyclic V) (w : V)
    (F : InjLeft K V w →ₗ[PA K V] InjLeft K V w) :
    ∃ c : K, F = c • LinearMap.id := by
  classical
  let ew : RightIdemp (PA K V) (idemp K w) :=
    ⟨idemp K w, idemp_mul_self (K := K) w⟩
  refine ⟨(F (injDelta K V w (Path.nil : Path w w))).toLinearMap ew, ?_⟩
  refine LinearMap.ext fun φ => congrArg InjLeft.mk (LinearMap.ext fun y => ?_)
  have h1 : (F φ).toLinearMap y = (F (y.1 • φ)).toLinearMap ew := by
    have hy : y = op y.1 • ew := Subtype.ext y.2.symm
    conv_lhs => rw [hy]
    change (y.1 • F φ).toLinearMap ew = _
    rw [← LinearMap.map_smul]
  have h2 : ∀ μ : InjLeft K V w, idemp K w • μ = μ.toLinearMap ew •
      injDelta K V w (Path.nil : Path w w) := by
    intro μ
    apply congrArg InjLeft.mk
    refine LinearMap.ext fun z => ?_
    change μ.toLinearMap (op (idemp K w) • z) =
      μ.toLinearMap ew * z.1.toFinsupp ⟨w, w, Path.nil⟩
    have hz : op (idemp K w) • z =
        z.1.toFinsupp ⟨w, w, Path.nil⟩ • ew := by
      apply Subtype.ext
      change z.1 * idemp K w = z.1.toFinsupp ⟨w, w, Path.nil⟩ • idemp K w
      have hzw : idemp K w * z.1 * idemp K w =
          z.1.toFinsupp ⟨w, w, Path.nil⟩ • idemp K w := by
        conv_lhs => rw [sum_single_eq z.1, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_eq_single (⟨w, w, Path.nil⟩ : PathKey V)]
        · rw [idemp_mul_single, if_pos rfl, single_mul_idemp, if_pos rfl]
          unfold idemp
          rw [smul_single, mul_one]
        · intro k _ hkne
          rw [idemp_mul_single]
          split_ifs with hk1
          · rw [single_mul_idemp]
            split_ifs with hk2
            · rcases k with ⟨u₁, u₂, p⟩
              dsimp at hk1 hk2; subst hk1; subst hk2
              have hlen : p.length = 0 := hacyc _ p
              cases p with
              | nil => exact (hkne rfl).elim
              | cons _ _ => simp at hlen
            · rfl
          · exact zero_mul _
        · intro hnot
          have h0 : z.1.toFinsupp ⟨w, w, Path.nil⟩ = 0 :=
            Finsupp.notMem_support_iff.mp hnot
          rw [h0]
          have hzero : single (Path.nil : Path w w) (0 : K) = 0 :=
            pathAlgebra_ext (Finsupp.single_zero _)
          change idemp K w * single (Path.nil : Path w w) (0 : K) * idemp K w = 0
          rw [hzero, mul_zero, zero_mul]
      rw [z.2] at hzw
      exact hzw
    rw [hz, map_smul, smul_eq_mul, mul_comm]
  have h3 : (F (y.1 • φ)).toLinearMap ew =
      (F (idemp K w • (y.1 • φ))).toLinearMap ew := by
    have hew : ew = op (idemp K w) • ew := Subtype.ext (idemp_mul_self (K := K) w).symm
    conv_lhs => rw [hew]
    change (idemp K w • F (y.1 • φ)).toLinearMap ew = _
    rw [← LinearMap.map_smul]
  change (F φ).toLinearMap y =
    (F (injDelta K V w Path.nil)).toLinearMap ew * φ.toLinearMap y
  rw [h1, h3, h2 (y.1 • φ), LinearMap.map_smul_of_tower]
  have hyval : (y.1 • φ).toLinearMap ew = φ.toLinearMap y := by
    change φ.toLinearMap (op y.1 • ew) = φ.toLinearMap y
    congr 1
    exact Subtype.ext y.2
  rw [hyval]
  change φ.toLinearMap y * (F (injDelta K V w Path.nil)).toLinearMap ew = _
  rw [mul_comm]
end InjLeftModule
section StandardInjResolution
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
abbrev ResQ0 (w : V) : Type :=
  (v : V) → Path w v → ProjIdemp (PA K V) (idemp K v)
abbrev ResQ1 (w : V) : Type :=
  (α : AKey V) → Path w α.2.1 → ProjIdemp (PA K V) (idemp K α.1)
omit [DecidableEq V] in
theorem projective_resQ0 (hacyc : IsAcyclic V) (w : V) :
    Module.Projective (PA K V) (ResQ0 K V w) := by
  classical
  have _ : ∀ v : V, Finite (Path w v) := fun v => finite_path hacyc w v
  have _ : ∀ v : V, Fintype (Path w v) := fun v => Fintype.ofFinite _
  let e : ResQ0 K V w ≃ₗ[PA K V]
      ((k : Σ v : V, Path w v) → ProjIdemp (PA K V) (idemp K k.1)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y v p => y ⟨v, p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : ∀ k : Σ v : V, Path w v,
      Module.Projective (PA K V) (ProjIdemp (PA K V) (idemp K k.1)) :=
    fun k => projective_projIdemp (idemp_mul_self (K := K) k.1)
  let lin : (Π₀ k : Σ v : V, Path w v, ProjIdemp (PA K V) (idemp K k.1)) ≃ₗ[PA K V]
      ((k : Σ v : V, Path w v) → ProjIdemp (PA K V) (idemp K k.1)) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (lin.trans e.symm)
omit [DecidableEq V] in
theorem finite_resQ0 (hacyc : IsAcyclic V) (w : V) :
    Module.Finite (PA K V) (ResQ0 K V w) := by
  classical
  have _ : ∀ v : V, Finite (Path w v) := fun v => finite_path hacyc w v
  have _ : ∀ v : V, Fintype (Path w v) := fun v => Fintype.ofFinite _
  have : ∀ v : V, Module.Finite (PA K V) (ProjIdemp (PA K V) (idemp K v)) :=
    fun v => finite_projIdemp (idemp_mul_self (K := K) v)
  infer_instance
omit [DecidableEq V] in
theorem projective_resQ1 (hacyc : IsAcyclic V) (w : V) :
    Module.Projective (PA K V) (ResQ1 K V w) := by
  classical
  have _ : ∀ α : AKey V, Finite (Path w α.2.1) := fun α => finite_path hacyc w α.2.1
  have _ : ∀ α : AKey V, Fintype (Path w α.2.1) := fun α => Fintype.ofFinite _
  let e : ResQ1 K V w ≃ₗ[PA K V]
      ((k : Σ α : AKey V, Path w α.2.1) → ProjIdemp (PA K V) (idemp K k.1.1)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α p => y ⟨α, p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : ∀ k : Σ α : AKey V, Path w α.2.1,
      Module.Projective (PA K V) (ProjIdemp (PA K V) (idemp K k.1.1)) :=
    fun k => projective_projIdemp (idemp_mul_self (K := K) k.1.1)
  let lin : (Π₀ k : Σ α : AKey V, Path w α.2.1,
      ProjIdemp (PA K V) (idemp K k.1.1)) ≃ₗ[PA K V]
      ((k : Σ α : AKey V, Path w α.2.1) →
        ProjIdemp (PA K V) (idemp K k.1.1)) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (lin.trans e.symm)
omit [DecidableEq V] in
theorem finite_resQ1 (hacyc : IsAcyclic V) (w : V) :
    Module.Finite (PA K V) (ResQ1 K V w) := by
  classical
  have _ : ∀ α : AKey V, Finite (Path w α.2.1) := fun α => finite_path hacyc w α.2.1
  have _ : ∀ α : AKey V, Fintype (Path w α.2.1) := fun α => Fintype.ofFinite _
  have : ∀ α : AKey V, Module.Finite (PA K V) (ProjIdemp (PA K V) (idemp K α.1)) :=
    fun α => finite_projIdemp (idemp_mul_self (K := K) α.1)
  infer_instance
noncomputable def resD (w : V) : ResQ1 K V w →ₗ[PA K V] ResQ0 K V w where
  toFun y v p :=
    ⟨(∑ α : AKey V, if h : α.2.1 = v then
        (y α (pathCastRight h.symm p)).1 * aElem K α.2.2 else 0) -
     (∑ α : AKey V, if h : α.1 = v then
        (y α ((pathCastRight h.symm p).cons α.2.2)).1 else 0), by
      rw [mem_projIdemp_iff (idemp_mul_self (K := K) v), sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h
          rw [mul_assoc]
          unfold aElem
          rw [single_mul_idemp, if_pos rfl]
        · exact zero_mul _
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h
          exact (mem_projIdemp_iff (idemp_mul_self (K := K) α.1)).mp (y α _).2
        · exact zero_mul _⟩
  map_add' y₁ y₂ := by
    ext v p
    change (∑ α : AKey V, if h : α.2.1 = v then
        ((y₁ α (pathCastRight h.symm p)).1 + (y₂ α (pathCastRight h.symm p)).1) * aElem K α.2.2 else 0) -
      (∑ α : AKey V, if h : α.1 = v then
        ((y₁ α ((pathCastRight h.symm p).cons α.2.2)).1 +
         (y₂ α ((pathCastRight h.symm p).cons α.2.2)).1) else 0) =
      ((∑ α : AKey V, if h : α.2.1 = v then
          (y₁ α (pathCastRight h.symm p)).1 * aElem K α.2.2 else 0) -
       (∑ α : AKey V, if h : α.1 = v then
          (y₁ α ((pathCastRight h.symm p).cons α.2.2)).1 else 0)) +
      ((∑ α : AKey V, if h : α.2.1 = v then
          (y₂ α (pathCastRight h.symm p)).1 * aElem K α.2.2 else 0) -
       (∑ α : AKey V, if h : α.1 = v then
          (y₂ α ((pathCastRight h.symm p).cons α.2.2)).1 else 0))
    have h1 : (∑ α : AKey V, if h : α.2.1 = v then
        ((y₁ α (pathCastRight h.symm p)).1 + (y₂ α (pathCastRight h.symm p)).1) * aElem K α.2.2 else 0) =
        (∑ α : AKey V, if h : α.2.1 = v then
          (y₁ α (pathCastRight h.symm p)).1 * aElem K α.2.2 else 0) +
        (∑ α : AKey V, if h : α.2.1 = v then
          (y₂ α (pathCastRight h.symm p)).1 * aElem K α.2.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [add_mul]
    have h2 : (∑ α : AKey V, if h : α.1 = v then
        ((y₁ α ((pathCastRight h.symm p).cons α.2.2)).1 +
         (y₂ α ((pathCastRight h.symm p).cons α.2.2)).1) else 0) =
        (∑ α : AKey V, if h : α.1 = v then
          (y₁ α ((pathCastRight h.symm p).cons α.2.2)).1 else 0) +
        (∑ α : AKey V, if h : α.1 = v then
          (y₂ α ((pathCastRight h.symm p).cons α.2.2)).1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
    rw [h1, h2]; abel
  map_smul' r y := by
    ext v p
    change (∑ α : AKey V, if h : α.2.1 = v then
        (r * (y α (pathCastRight h.symm p)).1) * aElem K α.2.2 else 0) -
      (∑ α : AKey V, if h : α.1 = v then
        r * (y α ((pathCastRight h.symm p).cons α.2.2)).1 else 0) =
      r * ((∑ α : AKey V, if h : α.2.1 = v then
          (y α (pathCastRight h.symm p)).1 * aElem K α.2.2 else 0) -
       (∑ α : AKey V, if h : α.1 = v then
          (y α ((pathCastRight h.symm p).cons α.2.2)).1 else 0))
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun α _ => ?_ <;> split_ifs <;> simp [mul_assoc]
noncomputable def resMu (hacyc : IsAcyclic V) (w : V) :
    ResQ0 K V w →ₗ[PA K V] InjLeft K V w :=
  letI : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  { toFun := fun x => ∑ v : V, ∑ p : Path w v, (x v p).1 • injDelta K V w p
    map_add' := fun x₁ x₂ => by
      simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
        RingHom.id_apply] }
noncomputable def mkQ0 (w v : V) (p : Path w v) :
    PA K V →ₗ[PA K V] ResQ0 K V w := by
  classical
  exact
    { toFun := fun a v' p' =>
        if h : v' = v then
          if pathCastRight h p' = p then
            ⟨a * idemp K v', ⟨a, rfl⟩⟩
          else 0
        else 0
      map_add' := fun a b => by
        ext v' p'
        by_cases h1 : v' = v
        · by_cases h2 : pathCastRight h1 p' = p <;> simp [h1, h2, add_mul]
        · simp [h1]
      map_smul' := fun r a => by
        ext v' p'
        by_cases h1 : v' = v
        · by_cases h2 : pathCastRight h1 p' = p <;> simp [h1, h2, mul_assoc]
        · simp [h1] }
noncomputable def mkQ1 [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) (α : AKey V) (p : Path w α.2.1) :
    PA K V →ₗ[PA K V] ResQ1 K V w := by
  classical
  exact
    { toFun := fun a β q =>
        if h : β = α then
          if pathCastRight (congrArg (fun k : AKey V => k.2.1) h) q = p then
            ⟨a * idemp K β.1, ⟨a, rfl⟩⟩
          else 0
        else 0
      map_add' := fun a b => by
        ext β q
        by_cases h1 : β = α
        · by_cases h2 : pathCastRight (congrArg (fun k : AKey V => k.2.1) h1) q = p <;>
            simp [h1, h2, add_mul]
        · simp [h1]
      map_smul' := fun r a => by
        ext β q
        by_cases h1 : β = α
        · by_cases h2 : pathCastRight (congrArg (fun k : AKey V => k.2.1) h1) q = p <;>
            simp [h1, h2, mul_assoc]
        · simp [h1] }
noncomputable def resQ0Basis (w : V) {x v : V} (r : Path x v) (p : Path w v) :
    ResQ0 K V w :=
  mkQ0 K V w v p (single r 1)
noncomputable def resQ1Basis [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) {x u v : V} (a : u ⟶ v) (r : Path x u) (p : Path w v) :
    ResQ1 K V w :=
  mkQ1 K V w ⟨u, v, a⟩ p (single r 1)
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem mkQ0_apply_same (w v : V) (p : Path w v) (a : PA K V) :
    (mkQ0 K V w v p a v p).1 = a * idemp K v := by
  simp [mkQ0, pathCastRight]
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem mkQ0_apply_ne (w v : V) (p : Path w v) {v' : V} {p' : Path w v'}
    (hne : (⟨v', p'⟩ : Σ z : V, Path w z) ≠ ⟨v, p⟩) (a : PA K V) :
    (mkQ0 K V w v p a v' p').1 = 0 := by
  by_cases hv : v' = v
  · subst hv
    by_cases hp : pathCastRight rfl p' = p
    · exact (hne (by subst hp; rfl)).elim
    · simp [mkQ0, hp]
  · simp [mkQ0, hv]
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem mkQ1_apply_same [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) (α : AKey V) (p : Path w α.2.1) (a : PA K V) :
    (mkQ1 K V w α p a α p).1 = a * idemp K α.1 := by
  simp [mkQ1, pathCastRight]
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem mkQ1_apply_ne [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) (α : AKey V) (p : Path w α.2.1) {β : AKey V} {q : Path w β.2.1}
    (hne : (⟨β, q⟩ : Σ γ : AKey V, Path w γ.2.1) ≠ ⟨α, p⟩) (a : PA K V) :
    (mkQ1 K V w α p a β q).1 = 0 := by
  by_cases hβ : β = α
  · subst hβ
    by_cases hq : pathCastRight rfl q = p
    · exact (hne (by subst hq; rfl)).elim
    · simp [mkQ1, hq]
  · simp [mkQ1, hβ]
theorem resD_resQ1Basis [∀ u v : V, DecidableEq (u ⟶ v)]
    (w : V) {x u v : V} (a : u ⟶ v) (r : Path x u) (p : Path w v) :
    resD K V w (resQ1Basis K V w a r p) =
      resQ0Basis K V w (r.cons a) p -
        match v, p, a with
        | _, .nil, _ => 0
        | _, .cons q b, a =>
            if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = ⟨u, a⟩ then
              resQ0Basis K V w r (pathCastRight (congrArg Sigma.fst h) q)
            else 0 := by
  classical
  ext v' p'
  have h1 : (∑ α : AKey V, if h : α.2.1 = v' then
      (resQ1Basis K V w a r p α (pathCastRight h.symm p')).1 * aElem K α.2.2 else 0) =
      (resQ0Basis K V w (r.cons a) p v' p').1 := by
    rw [Finset.sum_eq_single (⟨u, v, a⟩ : AKey V)]
    · by_cases hv : v = v'
      · subst hv
        rw [dif_pos rfl]
        by_cases hp : p' = p
        · subst hp
          unfold resQ1Basis resQ0Basis
          rw [show pathCastRight rfl p' = p' from rfl, mkQ1_apply_same, mkQ0_apply_same]
          rw [single_mul_idemp, if_pos rfl, single_mul_idemp, if_pos rfl]
          unfold aElem
          rw [single_mul_single_eq, mul_one]; rfl
        · unfold resQ1Basis resQ0Basis
          rw [show pathCastRight rfl p' = p' from rfl]
          rw [mkQ1_apply_ne K V w ⟨u, v, a⟩ p (by intro h; cases h; exact hp rfl)]
          rw [mkQ0_apply_ne K V w v p (by intro h; cases h; exact hp rfl), zero_mul]
      · rw [dif_neg hv]
        unfold resQ0Basis
        rw [mkQ0_apply_ne K V w v p (by intro h; exact hv (congrArg Sigma.fst h).symm)]
    · intro β _ hne
      split_ifs with hβ
      · unfold resQ1Basis
        rw [mkQ1_apply_ne K V w ⟨u, v, a⟩ p (by intro h; exact hne (congrArg Sigma.fst h)), zero_mul]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : (∑ α : AKey V, if h : α.1 = v' then
      (resQ1Basis K V w a r p α ((pathCastRight h.symm p').cons α.2.2)).1 else 0) =
      ((match v, p, a with
        | _, .nil, _ => (0 : ResQ0 K V w)
        | _, .cons q b, a =>
            if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = (⟨u, a⟩ : Σ z : V, z ⟶ _) then
              resQ0Basis K V w r (pathCastRight (congrArg Sigma.fst h) q)
            else 0) v' p').1 := by
    rw [Finset.sum_eq_single (⟨u, v, a⟩ : AKey V)]
    · by_cases hu : u = v'
      · subst hu
        rw [dif_pos rfl]
        change (mkQ1 K V w ⟨u, v, a⟩ p (single r 1) ⟨u, v, a⟩ (p'.cons a)).1 = _
        cases p with
        | nil =>
          rw [mkQ1_apply_ne K V w ⟨u, w, a⟩ Path.nil (by
            intro h
            have hlen := congrArg (fun k : Σ γ : AKey V, Path w γ.2.1 => k.2.length) h
            simp at hlen)]
          rfl
        | @cons y _ q b =>
          dsimp only
          by_cases hba : (⟨y, b⟩ : Σ z : V, z ⟶ _) = ⟨u, a⟩
          · rw [dif_pos hba]
            cases hba
            by_cases hpq : p' = q
            · subst hpq
              unfold resQ0Basis
              rw [mkQ1_apply_same, show pathCastRight _ p' = p' from rfl, mkQ0_apply_same]
            · unfold resQ0Basis
              rw [show pathCastRight _ q = q from rfl]
              rw [mkQ1_apply_ne K V w ⟨u, _, a⟩ (q.cons a) (by
                intro h; cases h; exact hpq rfl)]
              rw [mkQ0_apply_ne K V w u q (by intro h; cases h; exact hpq rfl)]
          · rw [dif_neg hba]
            rw [mkQ1_apply_ne K V w ⟨u, _, a⟩ (q.cons b) (by
              intro h; cases h; exact hba rfl)]
            rfl
      · rw [dif_neg hu]
        cases p with
        | nil => rfl
        | @cons y v₀ q b =>
          dsimp only
          split_ifs with hba
          · unfold resQ0Basis
            rw [mkQ0_apply_ne K V w u _ (by intro h; exact hu (congrArg Sigma.fst h).symm)]
          · rfl
    · intro β _ hne
      split_ifs with hβ
      · unfold resQ1Basis
        rw [mkQ1_apply_ne K V w ⟨u, v, a⟩ p (by intro h; exact hne (congrArg Sigma.fst h))]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (∑ α : AKey V, if h : α.2.1 = v' then
      (resQ1Basis K V w a r p α (pathCastRight h.symm p')).1 * aElem K α.2.2 else 0) -
    (∑ α : AKey V, if h : α.1 = v' then
      (resQ1Basis K V w a r p α ((pathCastRight h.symm p').cons α.2.2)).1 else 0) =
    (resQ0Basis K V w (r.cons a) p v' p').1 -
      ((match v, p, a with
        | _, .nil, _ => (0 : ResQ0 K V w)
        | _, .cons q b, a =>
            if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = (⟨u, a⟩ : Σ z : V, z ⟶ _) then
              resQ0Basis K V w r (pathCastRight (congrArg Sigma.fst h) q)
            else 0) v' p').1
  rw [h1, h2]
noncomputable def resHElem [∀ u v : V, DecidableEq (u ⟶ v)] (w : V) :
    ∀ {x v : V}, Path x v → Path w v → ResQ1 K V w
  | _, _, .nil, _ => 0
  | _, _, .cons r a, p =>
      resQ1Basis K V w a r p +
        match p with
        | .nil => 0
        | .cons q b =>
            if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = ⟨_, a⟩ then
              resHElem w r (pathCastRight (congrArg Sigma.fst h) q)
            else 0
noncomputable def resH [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V) :
    ResQ0 K V w →ₗ[K] ResQ1 K V w :=
  letI : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  ∑ v : V, ∑ p : Path w v,
    ((Finsupp.lsum K fun r : PathKey V =>
        LinearMap.toSpanSingleton K (ResQ1 K V w)
          (if h : r.2.1 = v then resHElem K V w (pathCastRight h r.2.2) p else 0)).comp
      (paEquiv K V).toLinearMap).comp
      (((LinearMap.range (rightMulLin (PA K V) (idemp K v))).subtype.restrictScalars K).comp
        ((LinearMap.proj (R := K) p).comp (LinearMap.proj (R := K) v : ResQ0 K V w →ₗ[K] _)))
theorem resH_resQ0Basis [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V)
    {x v : V} (r : Path x v) (p : Path w v) :
    resH K V hacyc w (resQ0Basis K V w r p) = resHElem K V w r p := by
  classical
  let _ : ∀ z : V, Fintype (Path w z) := fun z => @Fintype.ofFinite _ (finite_path hacyc w z)
  unfold resH
  rw [LinearMap.sum_apply, Finset.sum_eq_single v]
  · rw [LinearMap.sum_apply, Finset.sum_eq_single p]
    · change (Finsupp.lsum K fun r' : PathKey V =>
        LinearMap.toSpanSingleton K (ResQ1 K V w)
          (if h : r'.2.1 = v then resHElem K V w (pathCastRight h r'.2.2) p else 0))
        (resQ0Basis K V w r p v p).1.toFinsupp = resHElem K V w r p
      unfold resQ0Basis
      rw [mkQ0_apply_same, single_mul_idemp, if_pos rfl, toFinsupp_single, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul K _, dif_pos rfl]
      rfl
    · intro q _ hqp
      change (Finsupp.lsum K _) (resQ0Basis K V w r p v q).1.toFinsupp = 0
      unfold resQ0Basis
      rw [mkQ0_apply_ne K V w v p (by intro h; cases h; exact hqp rfl)]
      change (Finsupp.lsum K _) 0 = 0
      rw [map_zero]
    · intro h; exact (h (Finset.mem_univ p)).elim
  · intro v' _ hv'
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    change (Finsupp.lsum K _) (resQ0Basis K V w r p v' q).1.toFinsupp = 0
    unfold resQ0Basis
    rw [mkQ0_apply_ne K V w v p (by intro h; exact hv' (congrArg Sigma.fst h))]
    change (Finsupp.lsum K _) 0 = 0
    rw [map_zero]
  · intro h; exact (h (Finset.mem_univ v)).elim
theorem mem_span_resQ1Basis [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V)
    (y : ResQ1 K V w) :
    y ∈ Submodule.span K {z : ResQ1 K V w |
      ∃ (x u v : V) (a : u ⟶ v) (r : Path x u) (p : Path w v),
        z = resQ1Basis K V w a r p} := by
  classical
  let _ : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  let S : Submodule K (ResQ1 K V w) := Submodule.span K {z : ResQ1 K V w |
    ∃ (x u v : V) (a : u ⟶ v) (r : Path x u) (p : Path w v),
      z = resQ1Basis K V w a r p}
  change y ∈ S
  have hpi : y = ∑ α : AKey V, ∑ p : Path w α.2.1, mkQ1 K V w α p (y α p).1 := by
    ext β q
    simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single q]
      · rw [mkQ1_apply_same]
        exact ((mem_projIdemp_iff (idemp_mul_self (K := K) β.1)).mp (y β q).2).symm
      · intro p _ hpq; exact mkQ1_apply_ne K V w β p (by intro h; cases h; exact hpq rfl) _
      · intro h; exact (h (Finset.mem_univ q)).elim
    · intro α _ hαβ
      refine Finset.sum_eq_zero fun p _ => ?_
      exact mkQ1_apply_ne K V w α p (by intro h; exact hαβ (congrArg Sigma.fst h).symm) _
    · intro h; exact (h (Finset.mem_univ β)).elim
  rw [hpi]
  refine Submodule.sum_mem S fun α _ => Submodule.sum_mem S fun p _ => ?_
  rcases α with ⟨u, v, a⟩
  rw [sum_single_eq (y ⟨u, v, a⟩ p).1, map_sum]
  refine Submodule.sum_mem S fun r _ => ?_
  have hsm : single r.2.2 ((y ⟨u, v, a⟩ p).1.toFinsupp r) =
      (y ⟨u, v, a⟩ p).1.toFinsupp r • single r.2.2 (1 : K) := by
    rw [smul_single, mul_one]
  rw [hsm, LinearMap.map_smul_of_tower]
  refine Submodule.smul_mem S _ ?_
  by_cases hru : r.2.1 = u
  · rcases r with ⟨x, u', rr⟩
    dsimp at hru; subst hru
    exact Submodule.subset_span ⟨x, u', v, a, rr, p, rfl⟩
  · have h0 : mkQ1 K V w ⟨u, v, a⟩ p (single r.2.2 (1 : K)) = 0 := by
      ext β q
      by_cases hβ : (⟨β, q⟩ : Σ γ : AKey V, Path w γ.2.1) = ⟨⟨u, v, a⟩, p⟩
      · cases hβ
        rw [mkQ1_apply_same, single_mul_idemp, if_neg hru]; rfl
      · rw [mkQ1_apply_ne K V w ⟨u, v, a⟩ p hβ]; rfl
    rw [h0]; exact Submodule.zero_mem S
theorem resH_comp_resD [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V)
    (y : ResQ1 K V w) :
    resH K V hacyc w (resD K V w y) = y := by
  refine Submodule.span_induction ?_
    (by rw [map_zero, map_zero])
    (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [map_add, map_add, ih₁, ih₂])
    (fun c y₁ _ ih => by rw [LinearMap.map_smul_of_tower, map_smul, ih])
    (mem_span_resQ1Basis K V hacyc w y)
  rintro _ ⟨x, u, v, a, r, p, rfl⟩
  rw [resD_resQ1Basis, map_sub, resH_resQ0Basis]
  cases p with
  | nil =>
    rw [map_zero, sub_zero]
    simp [resHElem]
  | @cons z v q b =>
    dsimp only
    split_ifs with h
    · rw [resH_resQ0Basis]
      simp [resHElem, h]
    · rw [map_zero, sub_zero]
      simp [resHElem, h]
theorem resD_injective (hacyc : IsAcyclic V) (w : V) :
    Function.Injective (resD K V w) := by
  classical
  intro y₁ y₂ h
  have h' := congrArg (resH K V hacyc w) h
  rwa [resH_comp_resD, resH_comp_resD] at h'
theorem resMu_resQ0Basis (hacyc : IsAcyclic V) (w : V)
    {x v : V} (r : Path x v) (p : Path w v) :
    resMu K V hacyc w (resQ0Basis K V w r p) =
      single r (1 : K) • injDelta K V w p := by
  classical
  let _ : ∀ z : V, Fintype (Path w z) := fun z => @Fintype.ofFinite _ (finite_path hacyc w z)
  change (∑ v' : V, ∑ p' : Path w v',
    (resQ0Basis K V w r p v' p').1 • injDelta K V w p') = _
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single p]
    · unfold resQ0Basis
      rw [mkQ0_apply_same, single_mul_idemp, if_pos rfl]
    · intro q _ hqp
      unfold resQ0Basis
      rw [mkQ0_apply_ne K V w v p (by intro h; cases h; exact hqp rfl)]
      exact zero_smul (PA K V) (injDelta K V w q)
    · intro h; exact (h (Finset.mem_univ p)).elim
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun q _ => ?_
    unfold resQ0Basis
    rw [mkQ0_apply_ne K V w v p (by intro h; exact hv' (congrArg Sigma.fst h))]
    exact zero_smul (PA K V) (injDelta K V w q)
  · intro h; exact (h (Finset.mem_univ v)).elim
theorem mem_span_resQ0Basis (hacyc : IsAcyclic V) (w : V) (x : ResQ0 K V w) :
    x ∈ Submodule.span K {z : ResQ0 K V w |
      ∃ (u v : V) (r : Path u v) (p : Path w v), z = resQ0Basis K V w r p} := by
  classical
  let _ : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  let S : Submodule K (ResQ0 K V w) := Submodule.span K {z : ResQ0 K V w |
    ∃ (u v : V) (r : Path u v) (p : Path w v), z = resQ0Basis K V w r p}
  change x ∈ S
  have hpi : x = ∑ v : V, ∑ p : Path w v, mkQ0 K V w v p (x v p).1 := by
    ext v' p'
    simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single v']
    · rw [Finset.sum_eq_single p']
      · rw [mkQ0_apply_same]
        exact ((mem_projIdemp_iff (idemp_mul_self (K := K) v')).mp (x v' p').2).symm
      · intro q _ hqp; exact mkQ0_apply_ne K V w v' q (by intro h; cases h; exact hqp rfl) _
      · intro h; exact (h (Finset.mem_univ p')).elim
    · intro v _ hvv'
      refine Finset.sum_eq_zero fun q _ => ?_
      exact mkQ0_apply_ne K V w v q (by intro h; exact hvv' (congrArg Sigma.fst h).symm) _
    · intro h; exact (h (Finset.mem_univ v')).elim
  rw [hpi]
  refine Submodule.sum_mem S fun v _ => Submodule.sum_mem S fun p _ => ?_
  rw [sum_single_eq (x v p).1, map_sum]
  refine Submodule.sum_mem S fun r _ => ?_
  have hsm : single r.2.2 ((x v p).1.toFinsupp r) =
      (x v p).1.toFinsupp r • single r.2.2 (1 : K) := by
    rw [smul_single, mul_one]
  rw [hsm, LinearMap.map_smul_of_tower]
  refine Submodule.smul_mem S _ ?_
  by_cases hrv : r.2.1 = v
  · rcases r with ⟨u, v', rr⟩
    dsimp at hrv; subst hrv
    exact Submodule.subset_span ⟨u, v', rr, p, rfl⟩
  · have h0 : mkQ0 K V w v p (single r.2.2 (1 : K)) = 0 := by
      ext z q
      by_cases hz : (⟨z, q⟩ : Σ y : V, Path w y) = ⟨v, p⟩
      · cases hz
        rw [mkQ0_apply_same, single_mul_idemp, if_neg hrv]; rfl
      · rw [mkQ0_apply_ne K V w v p hz]; rfl
    rw [h0]; exact Submodule.zero_mem S
theorem resMu_comp_resD (hacyc : IsAcyclic V) (w : V) :
    (resMu K V hacyc w).comp (resD K V w) = 0 := by
  classical
  refine LinearMap.ext fun y => ?_
  change resMu K V hacyc w (resD K V w y) = 0
  refine Submodule.span_induction ?_
    (by rw [map_zero, map_zero])
    (fun y₁ y₂ _ _ ih₁ ih₂ => by rw [map_add, map_add, ih₁, ih₂, add_zero])
    (fun c y₁ _ ih => by
      rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, ih, smul_zero])
    (mem_span_resQ1Basis K V hacyc w y)
  rintro _ ⟨x, u, v, a, r, p, rfl⟩
  rw [resD_resQ1Basis, map_sub, resMu_resQ0Basis]
  have hrcons : single (r.cons a) (1 : K) =
      single r 1 * aElem K a := by
    unfold aElem
    rw [single_mul_single_eq, one_mul]; rfl
  rw [hrcons, mul_smul, arrowElem_smul_injDelta]
  cases p with
  | nil => rw [smul_zero, map_zero, sub_self]
  | @cons z v q b =>
    dsimp only
    rw [dif_pos rfl]
    split_ifs with h
    · rw [resMu_resQ0Basis, sub_self]
    · rw [smul_zero, map_zero, sub_self]
noncomputable def resSection (hacyc : IsAcyclic V) (w : V) :
    InjLeft K V w →ₗ[K] ResQ0 K V w :=
  letI : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  { toFun := fun φ => ∑ v : V, ∑ p : Path w v,
      φ.toLinearMap (rightIdempPath K V p) •
        resQ0Basis K V w (Path.nil : Path v v) p
    map_add' := fun φ₁ φ₂ => by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
      ext v' p'
      exact add_smul _ _ _
    map_smul' := fun c φ => by
      simp only [Finset.smul_sum, RingHom.id_apply]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
      ext v' p'
      exact mul_smul _ _ _ }
theorem resSection_injDelta (hacyc : IsAcyclic V) (w : V) {v : V} (p : Path w v) :
    resSection K V hacyc w (injDelta K V w p) =
      resQ0Basis K V w (Path.nil : Path v v) p := by
  classical
  let _ : ∀ z : V, Fintype (Path w z) := fun z => @Fintype.ofFinite _ (finite_path hacyc w z)
  change (∑ v' : V, ∑ p' : Path w v',
    (injDelta K V w p).toLinearMap (rightIdempPath K V p') •
      resQ0Basis K V w (Path.nil : Path v' v') p') = _
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single p]
    · change (single p (1 : K)).toFinsupp ⟨w, v, p⟩ •
        resQ0Basis K V w (Path.nil : Path v v) p = _
      rw [toFinsupp_single, Finsupp.single_eq_same]
      exact one_smul K (resQ0Basis K V w (Path.nil : Path v v) p)
    · intro q _ hqp
      change (single q (1 : K)).toFinsupp ⟨w, v, p⟩ •
        resQ0Basis K V w (Path.nil : Path v v) q = 0
      rw [toFinsupp_single, Finsupp.single_eq_of_ne (by intro h; cases h; exact hqp rfl)]
      exact zero_smul K (resQ0Basis K V w (Path.nil : Path v v) q)
    · intro h; exact (h (Finset.mem_univ p)).elim
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun q _ => ?_
    change (single q (1 : K)).toFinsupp ⟨w, v, p⟩ •
      resQ0Basis K V w (Path.nil : Path v' v') q = 0
    rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
      intro h; exact hv' (congrArg (fun k : PathKey V => k.2.1) h).symm)]
    exact zero_smul K (resQ0Basis K V w (Path.nil : Path v' v') q)
  · intro h; exact (h (Finset.mem_univ v)).elim
theorem resD_resHElem [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V) :
    ∀ {x v : V} (r : Path x v) (p : Path w v),
      resD K V w (resHElem K V w r p) =
        resQ0Basis K V w r p -
          resSection K V hacyc w (single r (1 : K) • injDelta K V w p)
  | x, _, .nil, p => by
    rw [resHElem, map_zero, show single (Path.nil : Path x x) (1 : K) =
      idemp K x from rfl, idemp_smul_injDelta, if_pos rfl, resSection_injDelta, sub_self]
  | x, v, .cons r a, p => by
    have hrcons : single (r.cons a) (1 : K) =
        single r (1 : K) * aElem K a := by
      unfold aElem
      rw [single_mul_single_eq, one_mul]; rfl
    rw [hrcons, mul_smul, arrowElem_smul_injDelta]
    cases p with
    | nil =>
      simp only [resHElem, add_zero, resD_resQ1Basis, sub_zero, smul_zero, map_zero]
    | @cons z v q b =>
      dsimp only
      rw [dif_pos rfl]
      split_ifs with h
      · simp only [resHElem, h, ↓reduceDIte, map_add, resD_resQ1Basis]
        rw [resD_resHElem hacyc w r (pathCastRight (congrArg Sigma.fst h) q)]
        abel
      · simp only [resHElem, h, ↓reduceDIte, add_zero, resD_resQ1Basis, sub_zero, smul_zero,
          map_zero]
theorem resD_resH_eq_sub [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V)
    (x : ResQ0 K V w) :
    resD K V w (resH K V hacyc w x) = x - resSection K V hacyc w (resMu K V hacyc w x) := by
  refine Submodule.span_induction ?_
    (by rw [map_zero, map_zero, map_zero, map_zero, sub_zero])
    (fun x₁ x₂ _ _ ih₁ ih₂ => by rw [map_add, map_add, map_add, map_add, ih₁, ih₂]; abel)
    (fun c x₁ _ ih => by
      rw [map_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_smul, ih]
      exact smul_sub c x₁ (resSection K V hacyc w (resMu K V hacyc w x₁)))
    (mem_span_resQ0Basis K V hacyc w x)
  rintro _ ⟨u, v, r, p, rfl⟩
  rw [resH_resQ0Basis, resMu_resQ0Basis, resD_resHElem]
theorem range_resD_eq_ker_resMu (hacyc : IsAcyclic V) (w : V) :
    LinearMap.range (resD K V w) = LinearMap.ker (resMu K V hacyc w) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (resMu_comp_resD K V hacyc w) y
  · intro hx
    rw [LinearMap.mem_ker] at hx
    refine ⟨resH K V hacyc w x, ?_⟩
    rw [resD_resH_eq_sub, hx, map_zero, sub_zero]
theorem resMu_surjective (hacyc : IsAcyclic V) (w : V) :
    Function.Surjective (resMu K V hacyc w) := by
  classical
  let _ : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  intro φ
  refine ⟨resSection K V hacyc w φ, ?_⟩
  apply congrArg InjLeft.mk
  refine LinearMap.ext fun y => ?_
  have h1 : resMu K V hacyc w (resSection K V hacyc w φ) =
      ∑ v : V, ∑ p : Path w v,
        φ.toLinearMap (rightIdempPath K V p) • injDelta K V w p := by
    change resMu K V hacyc w (∑ v : V, ∑ p : Path w v,
      φ.toLinearMap (rightIdempPath K V p) •
        resQ0Basis K V w (Path.nil : Path v v) p) = _
    simp only [map_sum, LinearMap.map_smul_of_tower]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
    rw [resMu_resQ0Basis]
    change φ.toLinearMap (rightIdempPath K V p) •
      (idemp K v • injDelta K V w p) = _
    rw [idemp_smul_injDelta, if_pos rfl]
  change (resMu K V hacyc w (resSection K V hacyc w φ)).toLinearMap y = φ.toLinearMap y
  rw [h1]
  have hy : y = ∑ v : V, ∑ p : Path w v,
      y.1.toFinsupp ⟨w, v, p⟩ • rightIdempPath K V p := by
    apply Subtype.ext
    have hsum : y.1 = idemp K w * y.1 := y.2.symm
    conv_lhs => rw [hsum, sum_single_eq y.1, Finset.mul_sum]
    have hRHS : (∑ v : V, ∑ p : Path w v,
        y.1.toFinsupp ⟨w, v, p⟩ • rightIdempPath K V p).1 =
        ∑ v : V, ∑ p : Path w v,
          single p (y.1.toFinsupp ⟨w, v, p⟩) := by
      simp only [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
      change y.1.toFinsupp ⟨w, v, p⟩ • single p (1 : K) = _
      rw [smul_single, mul_one]
    rw [hRHS]
    apply pathAlgebra_ext
    ext k
    change ((paEquiv K V) (∑ r ∈ y.1.toFinsupp.support, _)) k =
      ((paEquiv K V) (∑ v : V, ∑ p : Path w v, _)) k
    simp only [map_sum, Finsupp.finsetSum_apply]
    rcases k with ⟨u₁, u₂, q⟩
    by_cases hu : u₁ = w
    · subst hu
      rw [Finset.sum_eq_single u₂]
      · rw [Finset.sum_eq_single q]
        · have hlhs : ∀ r ∈ y.1.toFinsupp.support,
              ((paEquiv K V) (idemp K u₁ *
                single r.2.2 (y.1.toFinsupp r))) ⟨u₁, u₂, q⟩ =
                if r = ⟨u₁, u₂, q⟩ then y.1.toFinsupp r else 0 := by
            intro r _
            rw [idemp_mul_single]
            by_cases hr : r = ⟨u₁, u₂, q⟩
            · subst hr; simp [paEquiv, toFinsupp_single]
            · rw [if_neg hr]
              split_ifs
              · change (single r.2.2 _).toFinsupp ⟨u₁, u₂, q⟩ = 0
                rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hr)]
              · rfl
          rw [Finset.sum_congr rfl hlhs, Finset.sum_ite_eq']
          change (if (⟨u₁, u₂, q⟩ : PathKey V) ∈ y.1.toFinsupp.support then _ else 0) =
            (single q (y.1.toFinsupp ⟨u₁, u₂, q⟩)).toFinsupp ⟨u₁, u₂, q⟩
          rw [toFinsupp_single, Finsupp.single_eq_same]
          by_cases hmem : (⟨u₁, u₂, q⟩ : PathKey V) ∈ y.1.toFinsupp.support
          · rw [if_pos hmem]
          · rw [if_neg hmem]; exact (Finsupp.notMem_support_iff.mp hmem).symm
        · intro p _ hpq
          change (single p _).toFinsupp ⟨u₁, u₂, q⟩ = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne (by intro h; cases h; exact hpq rfl)]
        · intro h; exact (h (Finset.mem_univ q)).elim
      · intro v _ hvu
        refine Finset.sum_eq_zero fun p _ => ?_
        change (single p _).toFinsupp ⟨u₁, u₂, q⟩ = 0
        rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
          intro h; exact hvu (congrArg (fun k : PathKey V => k.2.1) h).symm)]
      · intro h; exact (h (Finset.mem_univ u₂)).elim
    · have hl : ∀ r ∈ y.1.toFinsupp.support,
          ((paEquiv K V) (idemp K w *
            single r.2.2 (y.1.toFinsupp r))) ⟨u₁, u₂, q⟩ = 0 := by
        intro r _
        rw [idemp_mul_single]
        split_ifs with hrw
        · change (single r.2.2 _).toFinsupp ⟨u₁, u₂, q⟩ = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
            intro h; exact hu ((congrArg Sigma.fst h).trans hrw.symm))]
        · rfl
      have hr : ∀ v ∈ (Finset.univ : Finset V), ∀ p ∈ (Finset.univ : Finset (Path w v)),
          ((paEquiv K V) (single p (y.1.toFinsupp ⟨w, v, p⟩)))
            ⟨u₁, u₂, q⟩ = 0 := by
        intro v _ p _
        change (single p _).toFinsupp ⟨u₁, u₂, q⟩ = 0
        rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
          intro h; exact hu (congrArg Sigma.fst h))]
      rw [Finset.sum_eq_zero hl, Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero (hr v hv)]
  conv_rhs => rw [hy, map_sum]
  have hsum : (∑ v : V, ∑ p : Path w v,
      φ.toLinearMap (rightIdempPath K V p) • injDelta K V w p).toLinearMap y =
      ∑ v : V, ∑ p : Path w v,
        φ.toLinearMap (rightIdempPath K V p) * y.1.toFinsupp ⟨w, v, p⟩ := by
    let ev : InjLeft K V w →+ K :=
      { toFun := fun μ => μ.toLinearMap y, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (∑ v : V, ∑ p : Path w v, _) = _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
end StandardInjResolution
section LeftDecomposition
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
noncomputable def envOpLeftRingHom : (PA K V)ᵐᵒᵖ →+* (EA K V)ᵐᵒᵖ where
  toFun a := op (a.unop ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ))
  map_one' := by
    change op ((1 : PA K V) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) = 1
    rw [← Algebra.TensorProduct.one_def, MulOpposite.op_one]
  map_mul' a b := by
    change op ((b.unop * a.unop) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) =
      op (a.unop ⊗ₜ[K] 1) * op (b.unop ⊗ₜ[K] 1)
    rw [← MulOpposite.op_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  map_zero' := by simp
  map_add' a b := by
    change op ((a.unop + b.unop) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) =
      op (a.unop ⊗ₜ[K] 1) + op (b.unop ⊗ₜ[K] 1)
    rw [TensorProduct.add_tmul, MulOpposite.op_add]
noncomputable def extractRight (p : PathKey V) :
    EA K V →ₗ[K] PA K V :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => (unop b).toFinsupp p • a
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun c b => by
            change (c * (unop b).toFinsupp p) • a =
              c • ((unop b).toFinsupp p • a)
            rw [mul_smul] }
      map_add' := fun a₁ a₂ => by ext b; exact smul_add _ a₁ a₂
      map_smul' := fun c a => by
        ext b
        change (unop b).toFinsupp p • (c • a) =
          c • ((unop b).toFinsupp p • a)
        rw [smul_comm] }
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem extractRight_tmul (p : PathKey V) (a b : PA K V) :
    extractRight K V p (a ⊗ₜ[K] op b) = b.toFinsupp p • a := rfl
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem extractRight_mul_left (p : PathKey V) (z : EA K V) (c : PA K V) :
    extractRight K V p (z * (c ⊗ₜ[K] 1)) = extractRight K V p z * c := by
  induction z using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add z₁ z₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
  | tmul a b =>
    rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, extractRight_tmul, extractRight_tmul,
      smul_mul_assoc]
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem extractRight_mul_envIdemp (u v : V) {w : V} (p : Path w v)
    (z : EA K V) :
    extractRight K V ⟨w, v, p⟩ ((idemp K u ⊗ₜ[K] op (idemp K v)) * z) =
      idemp K u * extractRight K V ⟨w, v, p⟩ z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add z₁ z₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
  | tmul a b =>
    rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      extractRight_tmul, extractRight_tmul, mul_smul_comm]
    congr 1
    have hmul : (b' * idemp K v).toFinsupp ⟨w, v, p⟩ = b'.toFinsupp ⟨w, v, p⟩ := by
      conv_lhs => rw [sum_single_eq b', Finset.sum_mul]
      change ((paEquiv K V) (∑ r ∈ b'.toFinsupp.support, _)) ⟨w, v, p⟩ = _
      rw [map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ r ∈ b'.toFinsupp.support,
          ((paEquiv K V) (single r.2.2 (b'.toFinsupp r) * idemp K v))
            ⟨w, v, p⟩ = if r = ⟨w, v, p⟩ then b'.toFinsupp r else 0 := by
        intro r _
        rw [single_mul_idemp]
        by_cases hr : r = ⟨w, v, p⟩
        · subst hr; simp [paEquiv, toFinsupp_single]
        · rw [if_neg hr]
          split_ifs
          · change (single r.2.2 _).toFinsupp ⟨w, v, p⟩ = 0
            rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hr)]
          · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : (⟨w, v, p⟩ : PathKey V) ∈ b'.toFinsupp.support
      · rw [if_pos hmem]
      · rw [if_neg hmem]; exact (Finsupp.notMem_support_iff.mp hmem).symm
    rw [hmul]
noncomputable def envRightIdempEquiv (hacyc : IsAcyclic V) (u v : V) :
    letI : Module (PA K V)ᵐᵒᵖ
        (RightIdemp (EA K V) (idemp K u ⊗ₜ[K] op (idemp K v))) :=
      Module.compHom _ (envOpLeftRingHom K V)
    RightIdemp (EA K V) (idemp K u ⊗ₜ[K] op (idemp K v)) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → Path w v → RightIdemp (PA K V) (idemp K u)) := by
  classical
  letI : ∀ w : V, Fintype (Path w v) := fun w => @Fintype.ofFinite _ (finite_path hacyc w v)
  letI : Module (PA K V)ᵐᵒᵖ
      (RightIdemp (EA K V) (idemp K u ⊗ₜ[K] op (idemp K v))) :=
    Module.compHom _ (envOpLeftRingHom K V)
  refine
    { toFun := fun z w p => ⟨extractRight K V ⟨w, v, p⟩ z.1, by
        change idemp K u * extractRight K V ⟨w, v, p⟩ z.1 = extractRight K V ⟨w, v, p⟩ z.1
        rw [← extractRight_mul_envIdemp, z.2]⟩
      invFun := fun f =>
        ⟨∑ w : V, ∑ p : Path w v,
          (f w p).1 ⊗ₜ[K] op (single p 1), by
          change (idemp K u ⊗ₜ[K] op (idemp K v)) * _ = _
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p _ => ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
            (f w p).2, single_mul_idemp, if_pos rfl]⟩
      left_inv := fun z => ?_
      right_inv := fun f => ?_
      map_add' := fun z₁ z₂ => by
        funext w p; apply Subtype.ext; exact map_add (extractRight K V ⟨w, v, p⟩) z₁.1 z₂.1
      map_smul' := fun a z => by
        funext w p; apply Subtype.ext
        change extractRight K V ⟨w, v, p⟩ (z.1 * (unop a ⊗ₜ[K] 1)) =
          extractRight K V ⟨w, v, p⟩ z.1 * unop a
        exact extractRight_mul_left K V ⟨w, v, p⟩ z.1 (unop a) }
  · apply Subtype.ext
    have hgen : ∀ r : EA K V,
        ∑ w : V, ∑ p : Path w v,
          extractRight K V ⟨w, v, p⟩ ((idemp K u ⊗ₜ[K] op (idemp K v)) * r) ⊗ₜ[K]
            op (single p 1) =
        (idemp K u ⊗ₜ[K] op (idemp K v)) * r := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ =>
        simp only [mul_add, map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ih₁, ih₂]
      | tmul a b =>
        rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
        have hsum : ∀ w : V, ∀ p : Path w v,
            extractRight K V ⟨w, v, p⟩ ((idemp K u * a) ⊗ₜ[K] op (b' * idemp K v)) ⊗ₜ[K]
              op (single p 1) =
            (idemp K u * a) ⊗ₜ[K] op (single p ((b' * idemp K v).toFinsupp ⟨w, v, p⟩)) := by
          intro w p
          rw [extractRight_tmul, TensorProduct.smul_tmul, ← MulOpposite.op_smul, smul_single, mul_one]
        simp_rw [hsum, ← TensorProduct.tmul_sum, ← op_sum]
        congr 2
        conv_rhs => rw [sum_single_eq (b' * idemp K v)]
        apply pathAlgebra_ext
        ext k
        change ((paEquiv K V) (∑ w : V, ∑ p : Path w v, _)) k =
          ((paEquiv K V) (∑ r ∈ (b' * idemp K v).toFinsupp.support, _)) k
        simp only [map_sum, Finsupp.finsetSum_apply]
        rcases k with ⟨w₀, v₀, q⟩
        by_cases hv0 : v₀ = v
        · subst hv0
          rw [Finset.sum_eq_single w₀]
          · rw [Finset.sum_eq_single q]
            · change (single q _).toFinsupp ⟨w₀, v₀, q⟩ = _
              rw [toFinsupp_single, Finsupp.single_eq_same]
              have hl : ∀ r ∈ (b' * idemp K v₀).toFinsupp.support,
                  ((paEquiv K V) (single r.2.2
                    ((b' * idemp K v₀).toFinsupp r))) ⟨w₀, v₀, q⟩ =
                    if r = ⟨w₀, v₀, q⟩ then (b' * idemp K v₀).toFinsupp r else 0 := by
                intro r _
                change (single r.2.2 _).toFinsupp ⟨w₀, v₀, q⟩ = _
                by_cases hr : r = ⟨w₀, v₀, q⟩
                · subst hr; simp [toFinsupp_single]
                · rw [if_neg hr, toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hr)]
              rw [Finset.sum_congr rfl hl, Finset.sum_ite_eq']
              by_cases hmem : (⟨w₀, v₀, q⟩ : PathKey V) ∈ (b' * idemp K v₀).toFinsupp.support
              · rw [if_pos hmem]
              · rw [if_neg hmem]; exact Finsupp.notMem_support_iff.mp hmem
            · intro p _ hpq
              change (single p _).toFinsupp ⟨w₀, v₀, q⟩ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne (by intro h; cases h; exact hpq rfl)]
            · intro h; exact (h (Finset.mem_univ q)).elim
          · intro w _ hww0
            refine Finset.sum_eq_zero fun p _ => ?_
            change (single p _).toFinsupp ⟨w₀, v₀, q⟩ = 0
            rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
              intro h; exact hww0 (congrArg Sigma.fst h).symm)]
          · intro h; exact (h (Finset.mem_univ w₀)).elim
        · have hl : ∀ w ∈ (Finset.univ : Finset V), ∀ p ∈ (Finset.univ : Finset (Path w v)),
              ((paEquiv K V) (single p
                ((b' * idemp K v).toFinsupp ⟨w, v, p⟩))) ⟨w₀, v₀, q⟩ = 0 := by
            intro w _ p _
            change (single p _).toFinsupp ⟨w₀, v₀, q⟩ = 0
            rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
              intro h; exact hv0 (congrArg (fun k : PathKey V => k.2.1) h))]
          have hr : (b' * idemp K v).toFinsupp ⟨w₀, v₀, q⟩ = 0 := by
            rw [sum_single_eq b', Finset.sum_mul]
            change ((paEquiv K V) (∑ r ∈ b'.toFinsupp.support, _)) ⟨w₀, v₀, q⟩ = 0
            rw [map_sum, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            rw [single_mul_idemp]
            split_ifs with hrv
            · change (single r.2.2 _).toFinsupp ⟨w₀, v₀, q⟩ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
                intro h; exact hv0 ((congrArg (fun k : PathKey V => k.2.1) h).trans hrv))]
            · rfl
          have hr2 : ∀ r ∈ (b' * idemp K v).toFinsupp.support,
              ((paEquiv K V) (single r.2.2
                ((b' * idemp K v).toFinsupp r))) ⟨w₀, v₀, q⟩ = 0 := by
            intro r _
            change (single r.2.2 _).toFinsupp ⟨w₀, v₀, q⟩ = 0
            by_cases hreq : r = ⟨w₀, v₀, q⟩
            · subst hreq; rw [hr, toFinsupp_single, Finsupp.single_zero]; rfl
            · rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hreq)]
          rw [Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero (hl w hw), Finset.sum_eq_zero hr2]
    have h0 := hgen z.1
    have hz : (idemp K u ⊗ₜ[K] op (idemp K v)) * z.1 = z.1 := z.2
    simpa only [hz] using h0
  · funext w p
    apply Subtype.ext
    change extractRight K V ⟨w, v, p⟩ (∑ w' : V, ∑ p' : Path w' v,
      (f w' p').1 ⊗ₜ[K] op (single p' 1)) = (f w p).1
    simp only [map_sum, extractRight_tmul]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single p]
      · rw [toFinsupp_single, Finsupp.single_eq_same, one_smul]
      · intro q _ hqp
        rw [toFinsupp_single, Finsupp.single_eq_of_ne (by intro h; cases h; exact hqp rfl), zero_smul]
      · intro h; exact (h (Finset.mem_univ p)).elim
    · intro w' _ hww'
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [toFinsupp_single, Finsupp.single_eq_of_ne (by
        intro h; exact hww' (congrArg Sigma.fst h).symm), zero_smul]
    · intro h; exact (h (Finset.mem_univ w)).elim
noncomputable def dualResQ0Equiv (hacyc : IsAcyclic V) (w : V) :
    DualHom (PA K V) (ResQ0 K V w) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((v : V) → Path w v → RightIdemp (PA K V) (idemp K v)) := by
  letI : ∀ v : V, Fintype (Path w v) := fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  let e1 : ResQ0 K V w ≃ₗ[PA K V]
      ((k : Σ v : V, Path w v) → ProjIdemp (PA K V) (idemp K k.1)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y v p => y ⟨v, p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine
    { toFun := fun φ v p =>
        ⟨φ.toLinearMap (mkQ0 K V w v p (idemp K v)), by
          change idemp K v * φ.toLinearMap (mkQ0 K V w v p (idemp K v)) = _
          have hsm : idemp K v • mkQ0 K V w v p (idemp K v) = mkQ0 K V w v p (idemp K v) := by
            rw [← map_smul]; congr 1; exact idemp_mul_self (K := K) v
          rw [← smul_eq_mul, ← LinearMap.map_smul, hsm]⟩
      invFun := fun f =>
        ⟨{ toFun := fun x => ∑ v : V, ∑ p : Path w v, (x v p).1 * (f v p).1
           map_add' := fun x₁ x₂ => by
             simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
           map_smul' := fun r x => by
             simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_assoc, Finset.mul_sum,
               RingHom.id_apply] }⟩
      left_inv := fun φ => by
        apply congrArg DualHom.mk
        refine LinearMap.ext fun x => ?_
        have hpi : x = ∑ v : V, ∑ p : Path w v,
            (x v p).1 • mkQ0 K V w v p (idemp K v) := by
          ext v' p'
          simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum,
            SetLike.val_smul, smul_eq_mul]
          rw [Finset.sum_eq_single v']
          · rw [Finset.sum_eq_single p']
            · rw [mkQ0_apply_same, idemp_mul_self]
              exact ((mem_projIdemp_iff (idemp_mul_self (K := K) v')).mp (x v' p').2).symm
            · intro q _ hqp
              rw [mkQ0_apply_ne K V w v' q (by intro h; cases h; exact hqp rfl), mul_zero]
            · intro h; exact (h (Finset.mem_univ p')).elim
          · intro v _ hvv'
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [mkQ0_apply_ne K V w v q (by intro h; exact hvv' (congrArg Sigma.fst h).symm), mul_zero]
          · intro h; exact (h (Finset.mem_univ v')).elim
        conv_rhs => rw [hpi, map_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [LinearMap.map_smul]; rfl
      right_inv := fun f => by
        funext v p; apply Subtype.ext
        change (∑ v' : V, ∑ p' : Path w v',
          (mkQ0 K V w v p (idemp K v) v' p').1 * (f v' p').1) = (f v p).1
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single p]
          · rw [mkQ0_apply_same, idemp_mul_self]; exact (f v p).2
          · intro q _ hqp
            rw [mkQ0_apply_ne K V w v p (by intro h; cases h; exact hqp rfl), zero_mul]
          · intro h; exact (h (Finset.mem_univ p)).elim
        · intro v' _ hv'
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [mkQ0_apply_ne K V w v p (by intro h; exact hv' (congrArg Sigma.fst h)), zero_mul]
        · intro h; exact (h (Finset.mem_univ v)).elim
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
noncomputable def dualResQ1Equiv [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) (w : V) :
    DualHom (PA K V) (ResQ1 K V w) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((α : AKey V) → Path w α.2.1 → RightIdemp (PA K V) (idemp K α.1)) := by
  letI : ∀ α : AKey V, Fintype (Path w α.2.1) :=
    fun α => @Fintype.ofFinite _ (finite_path hacyc w α.2.1)
  refine
    { toFun := fun φ α p =>
        ⟨φ.toLinearMap (mkQ1 K V w α p (idemp K α.1)), by
          change idemp K α.1 * φ.toLinearMap (mkQ1 K V w α p (idemp K α.1)) = _
          have hsm : idemp K α.1 • mkQ1 K V w α p (idemp K α.1) =
              mkQ1 K V w α p (idemp K α.1) := by
            rw [← map_smul]; congr 1; exact idemp_mul_self (K := K) α.1
          rw [← smul_eq_mul, ← LinearMap.map_smul, hsm]⟩
      invFun := fun f =>
        ⟨{ toFun := fun y => ∑ α : AKey V, ∑ p : Path w α.2.1, (y α p).1 * (f α p).1
           map_add' := fun y₁ y₂ => by
             simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
           map_smul' := fun r y => by
             simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_assoc, Finset.mul_sum,
               RingHom.id_apply] }⟩
      left_inv := fun φ => by
        apply congrArg DualHom.mk
        refine LinearMap.ext fun y => ?_
        have hpi : y = ∑ α : AKey V, ∑ p : Path w α.2.1,
            (y α p).1 • mkQ1 K V w α p (idemp K α.1) := by
          ext β q
          simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum,
            SetLike.val_smul, smul_eq_mul]
          rw [Finset.sum_eq_single β]
          · rw [Finset.sum_eq_single q]
            · rw [mkQ1_apply_same, idemp_mul_self]
              exact ((mem_projIdemp_iff (idemp_mul_self (K := K) β.1)).mp (y β q).2).symm
            · intro p _ hpq
              rw [mkQ1_apply_ne K V w β p (by intro h; cases h; exact hpq rfl), mul_zero]
            · intro h; exact (h (Finset.mem_univ q)).elim
          · intro α _ hαβ
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [mkQ1_apply_ne K V w α p (by intro h; exact hαβ (congrArg Sigma.fst h).symm), mul_zero]
          · intro h; exact (h (Finset.mem_univ β)).elim
        conv_rhs => rw [hpi, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [LinearMap.map_smul]; rfl
      right_inv := fun f => by
        funext α p; apply Subtype.ext
        change (∑ β : AKey V, ∑ q : Path w β.2.1,
          (mkQ1 K V w α p (idemp K α.1) β q).1 * (f β q).1) = (f α p).1
        rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single p]
          · rw [mkQ1_apply_same, idemp_mul_self]; exact (f α p).2
          · intro q _ hqp
            rw [mkQ1_apply_ne K V w α p (by intro h; cases h; exact hqp rfl), zero_mul]
          · intro h; exact (h (Finset.mem_univ p)).elim
        · intro β _ hβα
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [mkQ1_apply_ne K V w α p (by intro h; exact hβα (congrArg Sigma.fst h)), zero_mul]
        · intro h; exact (h (Finset.mem_univ α)).elim
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
noncomputable def envDualP0Equiv (hacyc : IsAcyclic V) :
    letI : Module (PA K V)ᵐᵒᵖ (DualHom (EA K V) (StdP0 K V)) :=
      Module.compHom _ (envOpLeftRingHom K V)
    DualHom (EA K V) (StdP0 K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → DualHom (PA K V) (ResQ0 K V w)) := by
  classical
  letI : Module (PA K V)ᵐᵒᵖ (DualHom (EA K V) (StdP0 K V)) :=
    Module.compHom _ (envOpLeftRingHom K V)
  letI : ∀ (u v : V), Module (PA K V)ᵐᵒᵖ
      (RightIdemp (EA K V) (idemp K u ⊗ₜ[K] op (idemp K v))) :=
    fun _ _ => Module.compHom _ (envOpLeftRingHom K V)
  let F0 : V → Type := fun v => ProjIdemp (EA K V) (eV K V v)
  let pi0 := dualHomPiEquiv (Λ := EA K V) F0
  let pV : ∀ v : V, DualHom (EA K V) (F0 v) ≃ₗ[(EA K V)ᵐᵒᵖ]
      RightIdemp (EA K V) (idemp K v ⊗ₜ[K] op (idemp K v)) :=
    fun v => dualHomProjIdempEquiv (envIdempV_mul_self K V v)
  let eMid : DualHom (EA K V) (StdP0 K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → (v : V) → Path w v → RightIdemp (PA K V) (idemp K v)) :=
    { toFun := fun φ w v p => envRightIdempEquiv K V hacyc v v (pV v (pi0 φ v)) w p
      invFun := fun g => pi0.symm fun v =>
        (pV v).symm ((envRightIdempEquiv K V hacyc v v).symm (fun w p => g w v p))
      left_inv := fun φ => by
        apply pi0.injective
        funext v
        change (pi0 (pi0.symm fun v =>
          (pV v).symm ((envRightIdempEquiv K V hacyc v v).symm
            (fun w p => envRightIdempEquiv K V hacyc v v (pV v (pi0 φ v)) w p)))) v = pi0 φ v
        rw [pi0.apply_symm_apply]
        have h1 : (envRightIdempEquiv K V hacyc v v).symm
            (envRightIdempEquiv K V hacyc v v (pV v (pi0 φ v))) = pV v (pi0 φ v) :=
          (envRightIdempEquiv K V hacyc v v).symm_apply_apply _
        change (pV v).symm ((envRightIdempEquiv K V hacyc v v).symm
          (envRightIdempEquiv K V hacyc v v (pV v (pi0 φ v)))) = pi0 φ v
        rw [h1, (pV v).symm_apply_apply]
      right_inv := fun g => by
        funext w v p
        change envRightIdempEquiv K V hacyc v v
          (pV v ((pi0 (pi0.symm fun v =>
            (pV v).symm ((envRightIdempEquiv K V hacyc v v).symm (fun w p => g w v p)))) v)) w p =
          g w v p
        rw [pi0.apply_symm_apply, (pV v).apply_symm_apply,
          (envRightIdempEquiv K V hacyc v v).apply_symm_apply]
      map_add' := fun φ₁ φ₂ => by
        funext w v p
        have h1 : pV v (pi0 (φ₁ + φ₂) v) = pV v (pi0 φ₁ v) + pV v (pi0 φ₂ v) := by
          rw [map_add, Pi.add_apply, map_add]
        exact congrFun (congrFun ((congrArg (envRightIdempEquiv K V hacyc v v) h1).trans
          ((envRightIdempEquiv K V hacyc v v).map_add _ _)) w) p
      map_smul' := fun a φ => by
        funext w v p
        have h1 : pV v (pi0 (envOpLeftRingHom K V a • φ) v) =
            envOpLeftRingHom K V a • pV v (pi0 φ v) := by
          rw [map_smul, Pi.smul_apply, map_smul]
        exact congrFun (congrFun ((congrArg (envRightIdempEquiv K V hacyc v v) h1).trans
          ((envRightIdempEquiv K V hacyc v v).map_smul a (pV v (pi0 φ v)))) w) p }
  exact eMid.trans
    { toFun := fun g w => (dualResQ0Equiv K V hacyc w).symm (g w)
      invFun := fun ψ w => dualResQ0Equiv K V hacyc w (ψ w)
      left_inv := fun g => by funext w; exact (dualResQ0Equiv K V hacyc w).apply_symm_apply (g w)
      right_inv := fun ψ => by funext w; exact (dualResQ0Equiv K V hacyc w).symm_apply_apply (ψ w)
      map_add' := fun g₁ g₂ => by funext w; exact map_add (dualResQ0Equiv K V hacyc w).symm (g₁ w) (g₂ w)
      map_smul' := fun a g => by funext w; exact (dualResQ0Equiv K V hacyc w).symm.map_smul a (g w) }
noncomputable def envDualP1Equiv [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V) :
    letI : Module (PA K V)ᵐᵒᵖ (DualHom (EA K V) (StdP1 K V)) :=
      Module.compHom _ (envOpLeftRingHom K V)
    DualHom (EA K V) (StdP1 K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → DualHom (PA K V) (ResQ1 K V w)) := by
  classical
  letI : Module (PA K V)ᵐᵒᵖ (DualHom (EA K V) (StdP1 K V)) :=
    Module.compHom _ (envOpLeftRingHom K V)
  letI : ∀ (u v : V), Module (PA K V)ᵐᵒᵖ
      (RightIdemp (EA K V) (idemp K u ⊗ₜ[K] op (idemp K v))) :=
    fun _ _ => Module.compHom _ (envOpLeftRingHom K V)
  let F1 : AKey V → Type := fun α => ProjIdemp (EA K V) (eA K V α)
  let pi1 := dualHomPiEquiv (Λ := EA K V) F1
  let pA : ∀ α : AKey V, DualHom (EA K V) (F1 α) ≃ₗ[(EA K V)ᵐᵒᵖ]
      RightIdemp (EA K V) (idemp K α.1 ⊗ₜ[K] op (idemp K α.2.1)) :=
    fun α => dualHomProjIdempEquiv (envIdempA_mul_self K V α)
  let eMid : DualHom (EA K V) (StdP1 K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → (α : AKey V) → Path w α.2.1 → RightIdemp (PA K V) (idemp K α.1)) :=
    { toFun := fun φ w α p => envRightIdempEquiv K V hacyc α.1 α.2.1 (pA α (pi1 φ α)) w p
      invFun := fun g => pi1.symm fun α =>
        (pA α).symm ((envRightIdempEquiv K V hacyc α.1 α.2.1).symm (fun w p => g w α p))
      left_inv := fun φ => by
        apply pi1.injective
        funext α
        change (pi1 (pi1.symm fun α =>
          (pA α).symm ((envRightIdempEquiv K V hacyc α.1 α.2.1).symm
            (fun w p => envRightIdempEquiv K V hacyc α.1 α.2.1 (pA α (pi1 φ α)) w p)))) α =
          pi1 φ α
        rw [pi1.apply_symm_apply]
        have h1 : (envRightIdempEquiv K V hacyc α.1 α.2.1).symm
            (envRightIdempEquiv K V hacyc α.1 α.2.1 (pA α (pi1 φ α))) = pA α (pi1 φ α) :=
          (envRightIdempEquiv K V hacyc α.1 α.2.1).symm_apply_apply _
        change (pA α).symm ((envRightIdempEquiv K V hacyc α.1 α.2.1).symm
          (envRightIdempEquiv K V hacyc α.1 α.2.1 (pA α (pi1 φ α)))) = pi1 φ α
        rw [h1, (pA α).symm_apply_apply]
      right_inv := fun g => by
        funext w α p
        change envRightIdempEquiv K V hacyc α.1 α.2.1
          (pA α ((pi1 (pi1.symm fun α =>
            (pA α).symm ((envRightIdempEquiv K V hacyc α.1 α.2.1).symm (fun w p => g w α p)))) α)) w p =
          g w α p
        rw [pi1.apply_symm_apply, (pA α).apply_symm_apply,
          (envRightIdempEquiv K V hacyc α.1 α.2.1).apply_symm_apply]
      map_add' := fun φ₁ φ₂ => by
        funext w α p
        have h1 : pA α (pi1 (φ₁ + φ₂) α) = pA α (pi1 φ₁ α) + pA α (pi1 φ₂ α) := by
          rw [map_add, Pi.add_apply, map_add]
        exact congrFun (congrFun ((congrArg (envRightIdempEquiv K V hacyc α.1 α.2.1) h1).trans
          ((envRightIdempEquiv K V hacyc α.1 α.2.1).map_add _ _)) w) p
      map_smul' := fun a φ => by
        funext w α p
        have h1 : pA α (pi1 (envOpLeftRingHom K V a • φ) α) =
            envOpLeftRingHom K V a • pA α (pi1 φ α) := by
          rw [map_smul, Pi.smul_apply, map_smul]
        exact congrFun (congrFun ((congrArg (envRightIdempEquiv K V hacyc α.1 α.2.1) h1).trans
          ((envRightIdempEquiv K V hacyc α.1 α.2.1).map_smul a (pA α (pi1 φ α)))) w) p }
  exact eMid.trans
    { toFun := fun g w => (dualResQ1Equiv K V hacyc w).symm (g w)
      invFun := fun ψ w => dualResQ1Equiv K V hacyc w (ψ w)
      left_inv := fun g => by funext w; exact (dualResQ1Equiv K V hacyc w).apply_symm_apply (g w)
      right_inv := fun ψ => by funext w; exact (dualResQ1Equiv K V hacyc w).symm_apply_apply (ψ w)
      map_add' := fun g₁ g₂ => by funext w; exact map_add (dualResQ1Equiv K V hacyc w).symm (g₁ w) (g₂ w)
      map_smul' := fun a g => by funext w; exact (dualResQ1Equiv K V hacyc w).symm.map_smul a (g w) }
theorem envDualP0Equiv_apply_val (hacyc : IsAcyclic V)
    (φ : DualHom (EA K V) (StdP0 K V)) (w v : V) (p : Path w v) :
    (envDualP0Equiv K V hacyc φ w).toLinearMap (mkQ0 K V w v p (idemp K v)) =
      extractRight K V ⟨w, v, p⟩
        (φ.toLinearMap (LinearMap.single (EA K V)
          (fun z : V => ProjIdemp (EA K V) (eV K V z)) v
          (projIdempGen (envIdempV_mul_self K V v)))) := by
  change (dualResQ0Equiv K V hacyc w (envDualP0Equiv K V hacyc φ w) v p).1 = _
  unfold envDualP0Equiv
  dsimp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(dualResQ0Equiv K V hacyc w).apply_symm_apply]
  rfl
theorem envDualP1Equiv_apply_val [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V)
    (φ : DualHom (EA K V) (StdP1 K V)) (w : V) (α : AKey V)
    (p : Path w α.2.1) :
    (envDualP1Equiv K V hacyc φ w).toLinearMap (mkQ1 K V w α p (idemp K α.1)) =
      extractRight K V ⟨w, α.2.1, p⟩
        (φ.toLinearMap (LinearMap.single (EA K V)
          (fun β : AKey V => ProjIdemp (EA K V) (eA K V β)) α
          (projIdempGen (envIdempA_mul_self K V α)))) := by
  change (dualResQ1Equiv K V hacyc w (envDualP1Equiv K V hacyc φ w) α p).1 = _
  unfold envDualP1Equiv
  dsimp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(dualResQ1Equiv K V hacyc w).apply_symm_apply]
  rfl
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem extractRight_arrowRight_mul {u v w : V} (a : u ⟶ v) (p : Path w v)
    (z : EA K V) :
    extractRight K V ⟨w, v, p⟩ (arrowRight K V ⟨u, v, a⟩ * z) =
      aElem K a * extractRight K V ⟨w, v, p⟩ z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add z₁ z₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
  | tmul c d =>
    rcases MulOpposite.op_surjective d with ⟨d', rfl⟩
    unfold arrowRight
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
      extractRight_tmul, extractRight_tmul, mul_smul_comm]
    congr 1
    have h := extractRight_mul_envIdemp K V v v p (idemp K v ⊗ₜ[K] op d')
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, idemp_mul_self,
      extractRight_tmul, extractRight_tmul, mul_smul_comm, idemp_mul_self] at h
    have hid : (idemp K v).toFinsupp ⟨v, v, Path.nil⟩ = 1 := by
      unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_same]
    have hcoef := congrArg (fun x : PA K V => x.toFinsupp ⟨v, v, Path.nil⟩) h
    simp only [toFinsupp_smul, Finsupp.smul_apply, hid, smul_eq_mul, mul_one] at hcoef
    exact hcoef
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem extractRight_arrowLeft_mul [∀ u v : V, DecidableEq (u ⟶ v)]
    {u v w : V} (a : u ⟶ v) (p : Path w v)
    (z : EA K V) (hz : eV K V u * z = z) :
    extractRight K V ⟨w, v, p⟩ (arrowLeft K V ⟨u, v, a⟩ * z) =
      match v, p, a with
      | _, .nil, _ => 0
      | _, .cons q b, a =>
          if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = ⟨u, a⟩ then
            extractRight K V ⟨w, u, pathCastRight (congrArg Sigma.fst h) q⟩ z
          else 0 := by
  classical
  have hgen : ∀ r : EA K V,
      extractRight K V ⟨w, v, p⟩ ((idemp K u ⊗ₜ[K] op (aElem K a)) * (eV K V u * r)) =
      match v, p, a with
      | _, .nil, _ => 0
      | _, .cons q b, a =>
          if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = ⟨u, a⟩ then
            extractRight K V ⟨w, u, pathCastRight (congrArg Sigma.fst h) q⟩ (eV K V u * r)
          else 0 := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [mul_zero, map_zero]
      cases p with
      | nil => rfl
      | cons q b => dsimp only; split_ifs <;> rfl
    | add r₁ r₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂]
      cases p with
      | nil => simp
      | cons q b => dsimp only; split_ifs <;> simp
    | tmul c d =>
      rcases MulOpposite.op_surjective d with ⟨d', rfl⟩
      unfold eV
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
        ← mul_assoc, idemp_mul_self, extractRight_tmul]
      have hcoef : (d' * idemp K u * aElem K a).toFinsupp ⟨w, v, p⟩ =
          match v, p, a with
          | _, .nil, _ => 0
          | _, .cons q b, a =>
              if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = ⟨u, a⟩ then
                (d' * idemp K u).toFinsupp ⟨w, u, pathCastRight (congrArg Sigma.fst h) q⟩
              else 0 := by
        have hid_left : ∀ {v' : V} (q' : Path w v') (t : PA K V),
            (idemp K w * t).toFinsupp ⟨w, v', q'⟩ = t.toFinsupp ⟨w, v', q'⟩ := by
          intro v' q' t
          conv_lhs => rw [sum_single_eq t, Finset.mul_sum]
          change ((paEquiv K V) (∑ k ∈ t.toFinsupp.support, _)) ⟨w, v', q'⟩ = _
          rw [map_sum, Finsupp.finsetSum_apply]
          have hterm : ∀ k ∈ t.toFinsupp.support,
              ((paEquiv K V) (idemp K w * single k.2.2 (t.toFinsupp k)))
                ⟨w, v', q'⟩ = if k = ⟨w, v', q'⟩ then t.toFinsupp k else 0 := by
            intro k _
            rw [idemp_mul_single]
            by_cases hk : k = ⟨w, v', q'⟩
            · subst hk; simp [paEquiv, toFinsupp_single]
            · rw [if_neg hk]
              split_ifs
              · change (single k.2.2 _).toFinsupp ⟨w, v', q'⟩ = 0
                rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hk)]
              · rfl
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hmem : (⟨w, v', q'⟩ : PathKey V) ∈ t.toFinsupp.support
          · rw [if_pos hmem]
          · rw [if_neg hmem]; exact (Finsupp.notMem_support_iff.mp hmem).symm
        have hda : (d' * idemp K u * aElem K a).toFinsupp ⟨w, v, p⟩ =
            ((aElem K a • injDelta K V w p).toLinearMap
              ⟨idemp K w * (d' * idemp K u), by
                change idemp K w * (idemp K w * (d' * idemp K u)) = idemp K w * (d' * idemp K u)
                rw [← mul_assoc, idemp_mul_self]⟩) := by
          change _ = ((idemp K w * (d' * idemp K u)) * aElem K a).toFinsupp ⟨w, v, p⟩
          rw [mul_assoc (idemp K w), hid_left]
        rw [hda, arrowElem_smul_injDelta]
        cases p with
        | nil => rfl
        | @cons y v₀ q b =>
          dsimp only
          rw [dif_pos rfl]
          split_ifs with h
          · exact hid_left _ _
          · rfl
      rw [hcoef]
      cases p with
      | nil => exact zero_smul K _
      | @cons y v₀ q b =>
        dsimp only
        split_ifs with h
        · rw [extractRight_tmul]
        · exact zero_smul K _
  have h0 := hgen z
  change extractRight K V ⟨w, v, p⟩ ((idemp K u ⊗ₜ[K] op (aElem K a)) * z) = _
  rw [← hz]
  exact h0
theorem envDualMap_comm [∀ u v : V, DecidableEq (u ⟶ v)] (hacyc : IsAcyclic V)
    (φ : DualHom (EA K V) (StdP0 K V)) (w : V) :
    envDualP1Equiv K V hacyc (dualMap (EA K V) (stdD K V) φ) w =
      dualMap (PA K V) (resD K V w) (envDualP0Equiv K V hacyc φ w) := by
  apply (dualResQ1Equiv K V hacyc w).injective
  funext α p
  apply Subtype.ext
  rcases α with ⟨u, v, a⟩
  dsimp only at p
  change (envDualP1Equiv K V hacyc (dualMap (EA K V) (stdD K V) φ) w).toLinearMap
      (mkQ1 K V w ⟨u, v, a⟩ p (idemp K u)) =
    (envDualP0Equiv K V hacyc φ w).toLinearMap
      (resD K V w (mkQ1 K V w ⟨u, v, a⟩ p (idemp K u)))
  rw [envDualP1Equiv_apply_val]
  have hresD : resD K V w (mkQ1 K V w ⟨u, v, a⟩ p (idemp K u)) =
      aElem K a • mkQ0 K V w v p (idemp K v) -
      match v, p, a with
      | _, .nil, _ => 0
      | _, .cons q b, a =>
          if h : (⟨_, b⟩ : Σ z : V, z ⟶ _) = ⟨u, a⟩ then
            mkQ0 K V w u (pathCastRight (congrArg Sigma.fst h) q) (idemp K u)
          else 0 := by
    have h1 : mkQ1 K V w ⟨u, v, a⟩ p (idemp K u) =
        resQ1Basis K V w a (Path.nil : Path u u) p := rfl
    rw [h1, resD_resQ1Basis]
    congr 1
    ext z q'
    unfold resQ0Basis
    by_cases hzv : (⟨z, q'⟩ : Σ y : V, Path w y) = ⟨v, p⟩
    · cases hzv
      simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, mkQ0_apply_same, idemp_mul_self]
      rfl
    · simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, mkQ0_apply_ne K V w v p hzv,
        mul_zero]
  let singleA : StdP1 K V :=
    LinearMap.single (EA K V)
      (fun β : AKey V => ProjIdemp (EA K V) (eA K V β))
      ⟨u, v, a⟩ (projIdempGen (envIdempA_mul_self K V ⟨u, v, a⟩))
  let singleVv : StdP0 K V :=
    LinearMap.single (EA K V)
      (fun z : V => ProjIdemp (EA K V) (eV K V z)) v
      (projIdempGen (envIdempV_mul_self K V v))
  let singleVu : StdP0 K V :=
    LinearMap.single (EA K V)
      (fun z : V => ProjIdemp (EA K V) (eV K V z)) u
      (projIdempGen (envIdempV_mul_self K V u))
  have hstdD : stdD K V singleA =
      arrowRight K V ⟨u, v, a⟩ • singleVv - arrowLeft K V ⟨u, v, a⟩ • singleVu := by
    have harg : singleA =
        stdP1Basis K V a (Path.nil : Path u u) (Path.nil : Path v v) := by
      ext β
      by_cases hβ : β = ⟨u, v, a⟩
      · subst hβ
        rw [stdP1Basis_val_same]
        simp only [singleA, LinearMap.single_apply, Pi.single_eq_same, projIdempGen,
          eA, idemp]
      · unfold stdP1Basis
        rw [mkP1_apply_ne K V hβ]
        simp only [singleA, LinearMap.single_apply, Pi.single_eq_of_ne hβ, ZeroMemClass.coe_zero]
    rw [harg, stdD_stdP1Basis]
    congr 1
    · ext z
      by_cases hzv : z = v
      · subst hzv
        rw [stdP0Basis_val_same]
        simp only [singleVv, Pi.smul_apply, LinearMap.single_apply, Pi.single_eq_same,
          SetLike.val_smul, smul_eq_mul]
        change _ = arrowRight K V ⟨u, z, a⟩ * eV K V z
        rw [arrowRight_mul_envIdempV]; rfl
      · unfold stdP0Basis
        rw [mkP0_apply_ne K V hzv]
        simp only [singleVv, Pi.smul_apply, LinearMap.single_apply, Pi.single_eq_of_ne hzv,
          smul_zero, ZeroMemClass.coe_zero]
    · ext z
      by_cases hzu : z = u
      · subst hzu
        rw [stdP0Basis_val_same]
        simp only [singleVu, Pi.smul_apply, LinearMap.single_apply, Pi.single_eq_same,
          SetLike.val_smul, smul_eq_mul]
        change _ = arrowLeft K V ⟨z, v, a⟩ * eV K V z
        rw [arrowLeft_mul_envIdempV]; rfl
      · unfold stdP0Basis
        rw [mkP0_apply_ne K V hzu]
        simp only [singleVu, Pi.smul_apply, LinearMap.single_apply, Pi.single_eq_of_ne hzu,
          smul_zero, ZeroMemClass.coe_zero]
  change extractRight K V ⟨w, v, p⟩ (φ.toLinearMap (stdD K V singleA)) = _
  rw [hstdD, map_sub, LinearMap.map_smul, LinearMap.map_smul, map_sub]
  rw [hresD, map_sub, LinearMap.map_smul]
  congr 1
  · rw [envDualP0Equiv_apply_val, smul_eq_mul]
    exact extractRight_arrowRight_mul K V a p (φ.toLinearMap singleVv)
  · have hzu : eV K V u * φ.toLinearMap singleVu = φ.toLinearMap singleVu := by
      have hsm : eV K V u • singleVu = singleVu := by
        ext z
        by_cases hz : z = u
        · subst hz; simp [singleVu, projIdempGen, envIdempV_mul_self]
        · simp [singleVu, Pi.single_eq_of_ne hz]
      rw [← smul_eq_mul, ← LinearMap.map_smul, hsm]
    rw [smul_eq_mul, extractRight_arrowLeft_mul K V a p (φ.toLinearMap singleVu) hzu]
    cases p with
    | nil => exact (map_zero _).symm
    | @cons y v₀ q b =>
      dsimp only
      split_ifs with h
      · exact (envDualP0Equiv_apply_val K V hacyc φ w u _).symm
      · exact (map_zero _).symm
noncomputable def transposeStdDSplit (hacyc : IsAcyclic V) :
    letI : Module (PA K V)ᵐᵒᵖ (Transpose (EA K V) (stdD K V)) :=
      Module.compHom _ (envOpLeftRingHom K V)
    Transpose (EA K V) (stdD K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → Transpose (PA K V) (resD K V w)) := by
  classical
  letI : Module (PA K V)ᵐᵒᵖ (DualHom (EA K V) (StdP0 K V)) :=
    Module.compHom _ (envOpLeftRingHom K V)
  letI : Module (PA K V)ᵐᵒᵖ (DualHom (EA K V) (StdP1 K V)) :=
    Module.compHom _ (envOpLeftRingHom K V)
  letI : Module (PA K V)ᵐᵒᵖ (Transpose (EA K V) (stdD K V)) :=
    Module.compHom _ (envOpLeftRingHom K V)
  let e0 := envDualP0Equiv K V hacyc
  let e1 := envDualP1Equiv K V hacyc
  let N : Submodule (PA K V)ᵐᵒᵖ ((w : V) → DualHom (PA K V) (ResQ1 K V w)) :=
    Submodule.pi Set.univ fun w => LinearMap.range (dualMap (PA K V) (resD K V w))
  have hmem_e1 : ∀ ψ ∈ LinearMap.range (dualMap (EA K V) (stdD K V)),
      e1 ψ ∈ N := by
    rintro _ ⟨φ, rfl⟩ w _
    exact ⟨e0 φ w, (envDualMap_comm K V hacyc φ w).symm⟩
  have hmem_e1_symm : ∀ ψ ∈ N,
      e1.symm ψ ∈ LinearMap.range (dualMap (EA K V) (stdD K V)) := by
    intro ψ hψ
    have hex : ∀ w : V, ∃ φ : DualHom (PA K V) (ResQ0 K V w),
        dualMap (PA K V) (resD K V w) φ = ψ w := fun w => hψ w trivial
    choose g hg using hex
    refine ⟨e0.symm g, ?_⟩
    apply e1.injective
    rw [e1.apply_symm_apply]
    funext w
    rw [envDualMap_comm K V hacyc (e0.symm g) w, e0.apply_symm_apply]
    exact hg w
  let trMid : Transpose (EA K V) (stdD K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      (((w : V) → DualHom (PA K V) (ResQ1 K V w)) ⧸ N) :=
    { toFun := Quotient.lift (fun ψ => Submodule.Quotient.mk (e1 ψ))
        (fun ψ₁ ψ₂ h => by
          have hsub : ψ₁ - ψ₂ ∈ LinearMap.range (dualMap (EA K V) (stdD K V)) :=
            (Submodule.Quotient.eq _).mp (Quotient.sound h)
          apply (Submodule.Quotient.eq N).mpr
          rw [← map_sub]
          exact hmem_e1 _ hsub)
      invFun := Submodule.liftQ N
        ({ toFun := fun ψ => Submodule.Quotient.mk (e1.symm ψ)
           map_add' := fun ψ₁ ψ₂ => by rw [map_add]; rfl
           map_smul' := fun a ψ => by rw [map_smul]; rfl } :
          ((w : V) → DualHom (PA K V) (ResQ1 K V w)) →ₗ[(PA K V)ᵐᵒᵖ]
            Transpose (EA K V) (stdD K V))
        (fun ψ hψ => (Submodule.Quotient.mk_eq_zero _).mpr (hmem_e1_symm ψ hψ))
      left_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | _ ψ =>
          change Submodule.Quotient.mk (e1.symm (e1 ψ)) = Submodule.Quotient.mk ψ
          rw [e1.symm_apply_apply]
      right_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | _ ψ =>
          change Submodule.Quotient.mk (e1 (e1.symm ψ)) = Submodule.Quotient.mk ψ
          rw [e1.apply_symm_apply]
      map_add' := fun q₁ q₂ => by
        induction q₁ using Submodule.Quotient.induction_on with
        | _ ψ₁ =>
          induction q₂ using Submodule.Quotient.induction_on with
          | _ ψ₂ =>
            change Submodule.Quotient.mk (e1 (ψ₁ + ψ₂)) =
              Submodule.Quotient.mk (e1 ψ₁) + Submodule.Quotient.mk (e1 ψ₂)
            rw [map_add]; rfl
      map_smul' := fun a q => by
        induction q using Submodule.Quotient.induction_on with
        | _ ψ =>
          change Submodule.Quotient.mk (e1 (a • ψ)) = a • Submodule.Quotient.mk (e1 ψ)
          rw [map_smul]; rfl }
  let qTo : (((w : V) → DualHom (PA K V) (ResQ1 K V w)) ⧸ N) →ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → Transpose (PA K V) (resD K V w)) :=
    Submodule.liftQ N
      { toFun := fun ψ w => Submodule.Quotient.mk (ψ w)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun ψ hψ => by
        funext w
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hψ w trivial))
  let qSplit : (((w : V) → DualHom (PA K V) (ResQ1 K V w)) ⧸ N) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((w : V) → Transpose (PA K V) (resD K V w)) :=
    { toFun := qTo
      invFun := fun f => ∑ w : V,
        Submodule.liftQ (LinearMap.range (dualMap (PA K V) (resD K V w)))
          ((Submodule.mkQ N).comp
            (LinearMap.single (PA K V)ᵐᵒᵖ
              (fun w' : V => DualHom (PA K V) (ResQ1 K V w')) w))
          (fun ψ hψ => by
            change Submodule.Quotient.mk
              (Pi.single (M := fun w' : V => DualHom (PA K V) (ResQ1 K V w')) w ψ) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            intro w' _
            by_cases hw : w' = w
            · subst hw; simpa using hψ
            · simp [Pi.single_eq_of_ne hw]) (f w)
      left_inv := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | _ ψ =>
          change (∑ w : V, Submodule.mkQ N
            (Pi.single (M := fun w' : V => DualHom (PA K V) (ResQ1 K V w')) w (ψ w))) =
            Submodule.mkQ N ψ
          rw [← map_sum (Submodule.mkQ N)]
          congr 1
          ext w
          simp [Finset.sum_apply]
      right_inv := fun f => by
        funext w
        change qTo (∑ w' : V, _) w = f w
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
        · induction (f w) using Submodule.Quotient.induction_on with
          | _ ψ =>
            change Submodule.Quotient.mk
              (Pi.single (M := fun w' : V => DualHom (PA K V) (ResQ1 K V w')) w ψ w) =
              Submodule.Quotient.mk ψ
            rw [Pi.single_eq_same]
        · intro w' _ hw'
          induction (f w') using Submodule.Quotient.induction_on with
          | _ ψ =>
            change Submodule.Quotient.mk
              (Pi.single (M := fun z : V => DualHom (PA K V) (ResQ1 K V z)) w' ψ w) = 0
            rw [Pi.single_eq_of_ne (Ne.symm hw')]
            rfl
        · intro h; exact (h (Finset.mem_univ w)).elim
      map_add' := fun _ _ => map_add qTo _ _
      map_smul' := fun _ _ => map_smul qTo _ _ }
  exact trMid.trans qSplit
theorem arTranslate_split_abstract {K A B : Type} [Field K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (ι : A →ₐ[K] B)
    {P₁ P₀ : Type} [AddCommGroup P₁] [Module B P₁] [AddCommGroup P₀] [Module B P₀]
    (f : P₁ →ₗ[B] P₀)
    {W : Type} [Fintype W] [DecidableEq W]
    {Q₁ Q₀ : W → Type} [∀ w, AddCommGroup (Q₁ w)] [∀ w, Module A (Q₁ w)]
    [∀ w, AddCommGroup (Q₀ w)] [∀ w, Module A (Q₀ w)]
    (g : ∀ w : W, Q₁ w →ₗ[A] Q₀ w)
    (e : Transpose B f ≃+ ((w : W) → Transpose A (g w)))
    (heK : ∀ (c : K) (y : Transpose B f), e (c • y) = c • e y)
    (heA : ∀ (a : A) (y : Transpose B f),
      e (op (ι a) • y) = op a • e y) :
    letI : Module A (ARTranslate K B f) := Module.compHom (ARTranslate K B f) ι.toRingHom
    Nonempty (ARTranslate K B f ≃ₗ[A] ((w : W) → ARTranslate K A (g w))) := by
  let _ : Module A (ARTranslate K B f) := Module.compHom (ARTranslate K B f) ι.toRingHom
  have heK_symm : ∀ (c : K) (z : (w : W) → Transpose A (g w)), e.symm (c • z) = c • e.symm z := by
    intro c z; apply e.injective; rw [e.apply_symm_apply, heK, e.apply_symm_apply]
  have heA_symm : ∀ (a : A) (z : (w : W) → Transpose A (g w)),
      e.symm (op a • z) = op (ι a) • e.symm z := by
    intro a z; apply e.injective; rw [e.apply_symm_apply, heA, e.apply_symm_apply]
  have hpiK : ∀ (w : W) (c : K) (y : Transpose A (g w)),
      Pi.single (M := fun z : W => Transpose A (g z)) w (c • y) =
        c • Pi.single (M := fun z : W => Transpose A (g z)) w y := by
    intro w c y; funext w'
    by_cases hw : w' = w
    · subst hw; rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw, smul_zero]
  have hpiA : ∀ (w : W) (a : A) (y : Transpose A (g w)),
      Pi.single (M := fun z : W => Transpose A (g z)) w (op a • y) =
        op a • Pi.single (M := fun z : W => Transpose A (g z)) w y := by
    intro w a y; funext w'
    by_cases hw : w' = w
    · subst hw; rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw, smul_zero]
  refine ⟨{
    toFun := fun α w => ⟨{
      toFun := fun y => α.toLinearMap (e.symm (Pi.single w y))
      map_add' := fun y₁ y₂ => by rw [Pi.single_add, map_add, map_add]
      map_smul' := fun c y => by rw [hpiK, heK_symm, map_smul]; rfl }⟩
    invFun := fun β => ⟨{
      toFun := fun y => ∑ w : W, (β w).toLinearMap (e y w)
      map_add' := fun y₁ y₂ => by
        rw [map_add e]; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        rw [heK]; simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }⟩
    left_inv := fun α => congrArg ARTranslate.mk (LinearMap.ext fun y => by
      change ∑ w : W, α.toLinearMap (e.symm (Pi.single w (e y w))) = α.toLinearMap y
      rw [← map_sum α.toLinearMap, ← map_sum e.symm]
      have hpi : (∑ w : W, Pi.single (M := fun z : W => Transpose A (g z)) w (e y w)) = e y := by
        funext w
        rw [Finset.sum_apply, Finset.sum_eq_single w]
        · exact Pi.single_eq_same (M := fun z : W => Transpose A (g z)) w (e y w)
        · intro w' _ hw'; exact Pi.single_eq_of_ne (M := fun z : W => Transpose A (g z)) (Ne.symm hw') _
        · intro h; exact (h (Finset.mem_univ w)).elim
      rw [hpi, e.symm_apply_apply])
    right_inv := fun β => by
      funext w
      apply congrArg ARTranslate.mk
      refine LinearMap.ext fun y => ?_
      change ∑ w' : W, (β w').toLinearMap (e (e.symm (Pi.single w y)) w') = (β w).toLinearMap y
      rw [e.apply_symm_apply, Finset.sum_eq_single w]
      · rw [Pi.single_eq_same]
      · intro w' _ hw'; rw [Pi.single_eq_of_ne hw', map_zero]
      · intro h; exact (h (Finset.mem_univ w)).elim
    map_add' := fun _ _ => by funext w; exact congrArg ARTranslate.mk (LinearMap.ext fun _ => rfl)
    map_smul' := fun a α => by
      funext w
      apply congrArg ARTranslate.mk
      refine LinearMap.ext fun y => ?_
      change α.toLinearMap (op (ι a) • e.symm (Pi.single w y)) =
        α.toLinearMap (e.symm (Pi.single w (op a • y)))
      rw [← heA_symm, hpiA] }⟩
theorem arTranslate_stdD_left_split (hacyc : IsAcyclic V) :
    letI : Module (PA K V) (ARTranslate K (EA K V) (stdD K V)) :=
      Module.compHom (ARTranslate K (EA K V) (stdD K V))
        (Algebra.TensorProduct.includeLeft : PA K V →ₐ[K] EA K V).toRingHom
    Nonempty (ARTranslate K (EA K V) (stdD K V) ≃ₗ[PA K V]
      ((w : V) → ARTranslate K (PA K V) (resD K V w))) := by
  let _ : Module (PA K V)ᵐᵒᵖ (Transpose (EA K V) (stdD K V)) :=
    Module.compHom _ (envOpLeftRingHom K V)
  let trEquiv := transposeStdDSplit K V hacyc
  refine arTranslate_split_abstract
    (Algebra.TensorProduct.includeLeft : PA K V →ₐ[K] EA K V)
    (stdD K V) (resD K V) trEquiv.toAddEquiv ?_ ?_
  · intro c y
    have hsm : c • y = op (algebraMap K (PA K V) c) • y := by
      induction y using Submodule.Quotient.induction_on with
      | _ φ =>
        apply congrArg Submodule.Quotient.mk
        apply congrArg DualHom.mk
        refine LinearMap.ext fun x => ?_
        change φ.toLinearMap x * algebraMap K (EA K V) c =
          φ.toLinearMap x * (algebraMap K (PA K V) c ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ))
        rw [Algebra.TensorProduct.algebraMap_apply]
    have hsmR : ∀ z : (w : V) → Transpose (PA K V) (resD K V w),
        c • z = op (algebraMap K (PA K V) c) • z := by
      intro z; funext w
      change c • z w = op (algebraMap K (PA K V) c) • z w
      induction (z w) using Submodule.Quotient.induction_on with
      | _ ψ =>
        apply congrArg Submodule.Quotient.mk
        apply congrArg DualHom.mk
        refine LinearMap.ext fun _ => rfl
    change trEquiv (c • y) = c • trEquiv y
    rw [hsm, trEquiv.map_smul, ← hsmR]
  · intro a y
    change trEquiv (op ((Algebra.TensorProduct.includeLeft :
      PA K V →ₐ[K] EA K V) a) • y) = op a • trEquiv y
    rw [Algebra.TensorProduct.includeLeft_apply]
    exact trEquiv.map_smul (op a) y
end LeftDecomposition
section QuiverClassification
variable {V : Type} [Quiver.{0} V]
def arrowCard [∀ u v : V, Fintype (u ⟶ v)] (u v : V) : ℤ :=
  (Fintype.card (u ⟶ v) : ℤ)
noncomputable def pathCard [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) (u v : V) : ℤ :=
  letI : Fintype (Path u v) := @Fintype.ofFinite _ (finite_path hacyc u v)
  (Fintype.card (Path u v) : ℤ)
theorem arrowCard_nonneg [∀ u v : V, Fintype (u ⟶ v)] (u v : V) : 0 ≤ arrowCard u v :=
  Nat.cast_nonneg _
theorem pathCard_nonneg [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) (u v : V) : 0 ≤ pathCard hacyc u v :=
  Nat.cast_nonneg _
theorem arrowCard_pos_iff [∀ u v : V, Fintype (u ⟶ v)] (u v : V) :
    0 < arrowCard u v ↔ Nonempty (u ⟶ v) := by
  unfold arrowCard
  rw [Nat.cast_pos, Fintype.card_pos_iff]
theorem arrowCard_eq_zero_iff [∀ u v : V, Fintype (u ⟶ v)] (u v : V) :
    arrowCard u v = 0 ↔ IsEmpty (u ⟶ v) := by
  unfold arrowCard
  rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
theorem pathCard_pos_iff [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) (u v : V) :
    0 < pathCard hacyc u v ↔ Nonempty (Path u v) := by
  unfold pathCard
  let _ : Fintype (Path u v) := @Fintype.ofFinite _ (finite_path hacyc u v)
  rw [Nat.cast_pos, Fintype.card_pos_iff]
theorem pathCard_eq_zero_iff [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (hacyc : IsAcyclic V) (u v : V) :
    pathCard hacyc u v = 0 ↔ IsEmpty (Path u v) := by
  unfold pathCard
  let _ : Fintype (Path u v) := @Fintype.ofFinite _ (finite_path hacyc u v)
  rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
variable [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
theorem pathCard_self (hacyc : IsAcyclic V) (v : V) : pathCard hacyc v v = 1 := by
  unfold pathCard
  norm_cast
  let _ : Fintype (Path v v) := @Fintype.ofFinite _ (finite_path hacyc v v)
  have huniq : Unique (Path v v) :=
    { default := Path.nil
      uniq := fun p => by
        have hlen := hacyc v p
        cases p with
        | nil => rfl
        | cons _ _ => simp at hlen }
  exact Fintype.card_unique
omit [Fintype V] in
theorem arrowCard_self (hacyc : IsAcyclic V) (v : V) : arrowCard v v = 0 := by
  rw [arrowCard_eq_zero_iff]
  refine ⟨fun a => ?_⟩
  have h := hacyc v (Path.nil.cons a)
  simp at h
theorem pathCard_anti (hacyc : IsAcyclic V) {u v : V} (hne : u ≠ v)
    (huv : 0 < pathCard hacyc u v) : pathCard hacyc v u = 0 := by
  rw [pathCard_pos_iff] at huv
  rw [pathCard_eq_zero_iff]
  rcases huv with ⟨p⟩
  refine ⟨fun q => ?_⟩
  have hlen := hacyc u (p.comp q)
  rw [Path.length_comp] at hlen
  have hp : 0 < p.length := by
    cases p with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  omega
theorem arrowCard_le_pathCard (hacyc : IsAcyclic V) (u v : V) :
    arrowCard u v ≤ pathCard hacyc u v := by
  unfold arrowCard pathCard
  norm_cast
  let _ : Fintype (Path u v) := @Fintype.ofFinite _ (finite_path hacyc u v)
  exact Fintype.card_le_of_injective (fun a : u ⟶ v => Path.nil.cons a)
    (fun a b h => by cases h; rfl)
omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem path_cons_inj {u b c : V} {p₁ p₂ : Path u b} {a : b ⟶ c}
    (h : p₁.cons a = p₂.cons a) : p₁ = p₂ := by
  cases h; rfl
theorem pathCard_mul_le (hacyc : IsAcyclic V) (u v w : V)
    (hvw : 0 < pathCard hacyc v w) :
    pathCard hacyc u v ≤ pathCard hacyc u w := by
  rw [pathCard_pos_iff] at hvw
  rcases hvw with ⟨q⟩
  unfold pathCard
  norm_cast
  let _ : Fintype (Path u v) := @Fintype.ofFinite _ (finite_path hacyc u v)
  let _ : Fintype (Path u w) := @Fintype.ofFinite _ (finite_path hacyc u w)
  have hinj : Function.Injective (fun p : Path u v => p.comp q) := by
    intro p₁ p₂ h
    induction q with
    | nil => exact h
    | cons q' a ih =>
      exact ih (path_cons_inj h)
  exact Fintype.card_le_of_injective _ hinj
def pathRightToSum {u v : V} : Path u v → PLift (u = v) ⊕ (Σ z : V, Path u z × (z ⟶ v))
  | .nil => Sum.inl ⟨rfl⟩
  | .cons q a => Sum.inr ⟨_, q, a⟩
def pathRightOfSum {u v : V} : PLift (u = v) ⊕ (Σ z : V, Path u z × (z ⟶ v)) → Path u v
  | Sum.inl ⟨h⟩ => h ▸ Path.nil
  | Sum.inr ⟨_, q, a⟩ => q.cons a
theorem pathCard_right_split [DecidableEq V] (hacyc : IsAcyclic V) (u v : V) :
    pathCard hacyc u v = (if u = v then 1 else 0) + ∑ z : V, pathCard hacyc u z * arrowCard z v := by
  classical
  let _ : ∀ a b : V, Fintype (Path a b) := fun a b => @Fintype.ofFinite _ (finite_path hacyc a b)
  unfold pathCard arrowCard
  norm_cast
  let S := Σ z : V, Path u z × (z ⟶ v)
  have hcardS : Fintype.card S = ∑ z : V, Fintype.card (Path u z) * Fintype.card (z ⟶ v) := by
    simp [S, Fintype.card_sigma, Fintype.card_prod]
  rw [← hcardS]
  let e : Path u v ≃ PLift (u = v) ⊕ S :=
    { toFun := pathRightToSum
      invFun := pathRightOfSum
      left_inv := fun p => by cases p <;> rfl
      right_inv := fun s => by
        rcases s with ⟨⟨h⟩⟩ | ⟨_, q, a⟩
        · subst h; rfl
        · rfl }
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    let _ : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unique]
  · rw [if_neg huv, zero_add]
    have _ : IsEmpty (PLift (u = v)) := ⟨fun ⟨h⟩ => huv h⟩
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_eq_zero, zero_add]
def pathLeftToSum : ∀ {u v : V}, Path u v → PLift (u = v) ⊕ (Σ z : V, (u ⟶ z) × Path z v)
  | _, _, .nil => Sum.inl ⟨rfl⟩
  | _, _, .cons p a =>
      match pathLeftToSum p with
      | Sum.inl ⟨h⟩ => Sum.inr ⟨_, h ▸ a, Path.nil⟩
      | Sum.inr ⟨z, b, q⟩ => Sum.inr ⟨z, b, q.cons a⟩
def pathLeftOfSum {u v : V} : PLift (u = v) ⊕ (Σ z : V, (u ⟶ z) × Path z v) → Path u v
  | Sum.inl ⟨h⟩ => h ▸ Path.nil
  | Sum.inr ⟨_, a, q⟩ => (Path.nil.cons a).comp q
omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem pathLeftOfSum_toSum : ∀ {u v : V} (p : Path u v),
    pathLeftOfSum (pathLeftToSum p) = p
  | _, _, .nil => by simp [pathLeftToSum, pathLeftOfSum]
  | _, _, .cons p a => by
      have ih := pathLeftOfSum_toSum p
      unfold pathLeftToSum
      cases hp : pathLeftToSum p with
      | inl h =>
        rcases h with ⟨h⟩
        subst h
        rw [hp] at ih
        change (Path.nil.cons a).comp Path.nil = p.cons a
        change Path.nil = p at ih
        rw [← ih]; rfl
      | inr s =>
        rcases s with ⟨z, b, q⟩
        rw [hp] at ih
        change ((Path.nil.cons b).comp q).cons a = p.cons a
        change (Path.nil.cons b).comp q = p at ih
        rw [ih]
omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem pathLeftToSum_comp {u z v : V} (a : u ⟶ z) (q : Path z v) :
    pathLeftToSum ((Path.nil.cons a).comp q) = Sum.inr ⟨z, a, q⟩ := by
  induction q with
  | nil => simp [pathLeftToSum]
  | cons q b ih =>
    change pathLeftToSum (((Path.nil.cons a).comp q).cons b) = _
    unfold pathLeftToSum
    rw [ih]
theorem pathCard_left_split [DecidableEq V] (hacyc : IsAcyclic V) (u v : V) :
    pathCard hacyc u v = (if u = v then 1 else 0) + ∑ z : V, arrowCard u z * pathCard hacyc z v := by
  classical
  let _ : ∀ a b : V, Fintype (Path a b) := fun a b => @Fintype.ofFinite _ (finite_path hacyc a b)
  unfold pathCard arrowCard
  norm_cast
  let S := Σ z : V, (u ⟶ z) × Path z v
  have hcardS : Fintype.card S = ∑ z : V, Fintype.card (u ⟶ z) * Fintype.card (Path z v) := by
    simp [S, Fintype.card_sigma, Fintype.card_prod]
  rw [← hcardS]
  let e : Path u v ≃ PLift (u = v) ⊕ S :=
    { toFun := pathLeftToSum
      invFun := pathLeftOfSum
      left_inv := pathLeftOfSum_toSum
      right_inv := fun s => by
        rcases s with ⟨⟨h⟩⟩ | ⟨z, a, q⟩
        · subst h; simp [pathLeftToSum, pathLeftOfSum]
        · exact pathLeftToSum_comp a q }
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl]
    let _ : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unique]
  · rw [if_neg huv, zero_add]
    have _ : IsEmpty (PLift (u = v)) := ⟨fun ⟨h⟩ => huv h⟩
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_eq_zero, zero_add]
variable [DecidableEq V]
theorem cartan_eq_left (hacyc : IsAcyclic V) (π : V ≃ V)
    (hcart : ∀ w u : V,
      (∑ x : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x u) -
      (∑ v : V, pathCard hacyc w v * pathCard hacyc v u) = pathCard hacyc u (π w))
    (w u : V) :
    (∑ x : V, arrowCard x w * pathCard hacyc x u) - pathCard hacyc w u =
      pathCard hacyc u (π w) - ∑ z : V, arrowCard w z * pathCard hacyc u (π z) := by
  have hleft : ∀ y : V,
      pathCard hacyc w y - ∑ z : V, arrowCard w z * pathCard hacyc z y =
        if w = y then 1 else 0 := by
    intro y; linarith [pathCard_left_split hacyc w y]
  have hsum :
      (∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
        ((∑ x : V, ∑ y : V, pathCard hacyc z y * arrowCard x y * pathCard hacyc x u) -
         (∑ v : V, pathCard hacyc z v * pathCard hacyc v u))) =
      ∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) * pathCard hacyc u (π z) :=
    Finset.sum_congr rfl fun z _ => by rw [hcart z u]
  have hRHS : (∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) * pathCard hacyc u (π z)) =
      pathCard hacyc u (π w) - ∑ z : V, arrowCard w z * pathCard hacyc u (π z) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hT1 : (∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
      (∑ x : V, ∑ y : V, pathCard hacyc z y * arrowCard x y * pathCard hacyc x u)) =
      ∑ x : V, arrowCard x w * pathCard hacyc x u := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ y : V,
        (∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
          (pathCard hacyc z y * arrowCard x y * pathCard hacyc x u)) =
        (if w = y then (1 : ℤ) else 0) * (arrowCard x y * pathCard hacyc x u) := by
      intro y
      have hf : ∀ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
          (pathCard hacyc z y * arrowCard x y * pathCard hacyc x u) =
          (((if w = z then (1 : ℤ) else 0) - arrowCard w z) * pathCard hacyc z y) *
          (arrowCard x y * pathCard hacyc x u) := fun z => by ring
      simp_rw [hf, ← Finset.sum_mul]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact hleft y
    simp_rw [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hT2 : (∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
      (∑ v : V, pathCard hacyc z v * pathCard hacyc v u)) = pathCard hacyc w u := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        (∑ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
          (pathCard hacyc z v * pathCard hacyc v u)) =
        (if w = v then (1 : ℤ) else 0) * pathCard hacyc v u := by
      intro v
      have hf : ∀ z : V, ((if w = z then (1 : ℤ) else 0) - arrowCard w z) *
          (pathCard hacyc z v * pathCard hacyc v u) =
          (((if w = z then (1 : ℤ) else 0) - arrowCard w z) * pathCard hacyc z v) *
          pathCard hacyc v u := fun z => by ring
      simp_rw [hf, ← Finset.sum_mul]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact hleft v
    simp_rw [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  rw [hT1, hT2, hRHS] at hsum
  exact hsum
theorem cartan_eq_right (hacyc : IsAcyclic V) (π : V ≃ V)
    (hcart : ∀ w u : V,
      (∑ x : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x u) -
      (∑ v : V, pathCard hacyc w v * pathCard hacyc v u) = pathCard hacyc u (π w))
    (w u : V) :
    (∑ y : V, pathCard hacyc w y * arrowCard u y) - pathCard hacyc w u =
      pathCard hacyc u (π w) - ∑ z : V, pathCard hacyc z (π w) * arrowCard z u := by
  have hright : ∀ x : V,
      pathCard hacyc x u - ∑ z : V, pathCard hacyc x z * arrowCard z u =
        if x = u then 1 else 0 := by
    intro x; linarith [pathCard_right_split hacyc x u]
  have hsum :
      (∑ z : V, ((∑ x : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x z) -
         (∑ v : V, pathCard hacyc w v * pathCard hacyc v z)) *
        ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) =
      ∑ z : V, pathCard hacyc z (π w) * ((if z = u then (1 : ℤ) else 0) - arrowCard z u) :=
    Finset.sum_congr rfl fun z _ => by rw [hcart w z]
  have hRHS : (∑ z : V, pathCard hacyc z (π w) * ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) =
      pathCard hacyc u (π w) - ∑ z : V, pathCard hacyc z (π w) * arrowCard z u := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hT1 : (∑ z : V, (∑ x : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x z) *
      ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) =
      ∑ y : V, pathCard hacyc w y * arrowCard u y := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have houter : ∀ x : V,
        (∑ z : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x z *
          ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) =
        ∑ y : V, (pathCard hacyc w y * arrowCard x y) * (if x = u then (1 : ℤ) else 0) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hf : ∀ z : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x z *
          ((if z = u then (1 : ℤ) else 0) - arrowCard z u) =
          (pathCard hacyc w y * arrowCard x y) *
            (pathCard hacyc x z * ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) := fun z => by ring
      simp_rw [hf, ← Finset.mul_sum]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact hright x
    simp_rw [houter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hT2 : (∑ z : V, (∑ v : V, pathCard hacyc w v * pathCard hacyc v z) *
      ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) = pathCard hacyc w u := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        (∑ z : V, pathCard hacyc w v * pathCard hacyc v z *
          ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) =
        pathCard hacyc w v * (if v = u then (1 : ℤ) else 0) := by
      intro v
      have hf : ∀ z : V, pathCard hacyc w v * pathCard hacyc v z *
          ((if z = u then (1 : ℤ) else 0) - arrowCard z u) =
          pathCard hacyc w v * (pathCard hacyc v z *
            ((if z = u then (1 : ℤ) else 0) - arrowCard z u)) := fun z => by ring
      simp_rw [hf, ← Finset.mul_sum]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      exact hright v
    simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  simp only [sub_mul, Finset.sum_sub_distrib] at hsum
  rw [hT1, hT2, hRHS] at hsum
  exact hsum
omit [DecidableEq V] in
theorem exists_sink_in_component (hacyc : IsAcyclic V) (v₀ : V) :
    ∃ w : V, SameComponent v₀ w ∧ ∀ z : V, arrowCard w z = 0 := by
  classical
  have hstep : ∀ n : ℕ, ∀ v : V, SameComponent v₀ v →
      (∃ w : V, SameComponent v₀ w ∧ ∀ z : V, arrowCard w z = 0) ∨
      ∃ w : V, SameComponent v₀ w ∧ ∃ p : Path v₀ w, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro _ _
      exact Or.inr ⟨v₀, Relation.ReflTransGen.refl, Path.nil, rfl⟩
    | succ k ih =>
      intro v hv
      rcases ih v hv with hsink | ⟨w, hw, p, hp⟩
      · exact Or.inl hsink
      · by_cases hzero : ∀ z : V, arrowCard w z = 0
        · exact Or.inl ⟨w, hw, hzero⟩
        · push Not at hzero
          rcases hzero with ⟨z, hz⟩
          have hpos : 0 < arrowCard w z :=
            lt_of_le_of_ne (arrowCard_nonneg w z) (Ne.symm hz)
          rw [arrowCard_pos_iff] at hpos
          rcases hpos with ⟨a⟩
          exact Or.inr ⟨z, hw.tail (Or.inl ⟨a⟩), p.cons a, by simp [hp]⟩
  rcases hstep (Fintype.card V) v₀ Relation.ReflTransGen.refl with hsink | ⟨w, _, p, hp⟩
  · exact hsink
  · exfalso
    have hlt := path_length_lt_card hacyc p
    omega
omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] in
theorem sameComponent_symm {u v : V} (h : SameComponent u v) : SameComponent v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hrev : UndirAdj _ _ := hstep.symm
    exact Relation.ReflTransGen.head hrev ih
omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] in
theorem sameComponent_trans {u v w : V} (h1 : SameComponent u v) (h2 : SameComponent v w) :
    SameComponent u w :=
  Relation.ReflTransGen.trans h1 h2
omit [Fintype V] in
theorem quiverIso_A3Sink_of_isolated {v₁ w v₂ : V}
    (h1w : v₁ ≠ w) (h2w : v₂ ≠ w) (h12 : v₁ ≠ v₂)
    (ha1 : arrowCard v₁ w = 1) (ha2 : arrowCard v₂ w = 1)
    (hdir : ∀ x y : V, Nonempty (x ⟶ y) →
      ((x = v₁ ∨ x = w ∨ x = v₂) ∨ (y = v₁ ∨ y = w ∨ y = v₂)) →
      (x = v₁ ∧ y = w) ∨ (x = v₂ ∧ y = w)) :
    QuiverIso {v : V // SameComponent w v} A3Sink := by
  classical
  have hmem : ∀ v : V, SameComponent w v ↔ v = v₁ ∨ v = w ∨ v = v₂ := by
    intro v
    constructor
    · intro h
      induction h with
      | refl => exact Or.inr (Or.inl rfl)
      | @tail x y _ hadj ih =>
        rcases hadj with hxy | hyx
        · rcases hdir x y hxy (Or.inl ih) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
        · rcases hdir y x hyx (Or.inr ih) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    · rintro (hv | hv | hv)
      · subst v
        have hpos : 0 < arrowCard v₁ w := by omega
        rw [arrowCard_pos_iff] at hpos
        exact Relation.ReflTransGen.single (Or.inr hpos)
      · subst v; exact Relation.ReflTransGen.refl
      · subst v
        have hpos : 0 < arrowCard v₂ w := by omega
        rw [arrowCard_pos_iff] at hpos
        exact Relation.ReflTransGen.single (Or.inr hpos)
  have hcard1 : Fintype.card (v₁ ⟶ w) = 1 := Int.ofNat.inj ha1
  have hcard2 : Fintype.card (v₂ ⟶ w) = 1 := Int.ofNat.inj ha2
  let eFin : {v : V // SameComponent w v} ≃ Fin 3 :=
    { toFun := fun x =>
        if x.1 = v₁ then (0 : Fin 3)
        else if x.1 = w then (1 : Fin 3)
        else (2 : Fin 3)
      invFun := fun i =>
        if i = (0 : Fin 3) then ⟨v₁, (hmem v₁).mpr (Or.inl rfl)⟩
        else if i = (1 : Fin 3) then ⟨w, Relation.ReflTransGen.refl⟩
        else ⟨v₂, (hmem v₂).mpr (Or.inr (Or.inr rfl))⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        rcases (hmem x).mp hx with hx1 | hxw | hx2
        · subst x; simp
        · subst x; simp [h1w.symm]
        · subst x; simp [h12.symm, h2w]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [h1w.symm]
        · simp [h12.symm, h2w] }
  let e : {v : V // SameComponent w v} ≃ A3Sink := eFin
  have he_v1 : ∀ hx, eFin ⟨v₁, hx⟩ = (0 : Fin 3) := fun _ => by simp [eFin]
  have he_w : ∀ hx, eFin ⟨w, hx⟩ = (1 : Fin 3) := fun _ => by simp [eFin, h1w.symm]
  have he_v2 : ∀ hx, eFin ⟨v₂, hx⟩ = (2 : Fin 3) := fun _ => by simp [eFin, h12.symm, h2w]
  refine ⟨e, fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  by_cases hxy : (x = v₁ ∧ y = w) ∨ (x = v₂ ∧ y = w)
  · rcases hxy with ⟨hx1, hyw⟩ | ⟨hx2, hyw⟩
    · subst x; subst y
      have hU : Nonempty (v₁ ⟶ w) := Fintype.card_pos_iff.mp (by omega)
      have _ : Subsingleton (v₁ ⟶ w) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hU' : Nonempty (e ⟨v₁, hx⟩ ⟶ e ⟨w, hy⟩) := ⟨⟨Or.inl ⟨he_v1 hx, he_w hy⟩⟩⟩
      exact ⟨({ toFun := fun _ => hU'.some, invFun := fun _ => hU.some,
                left_inv := fun _ => Subsingleton.elim _ _,
                right_inv := fun ⟨_⟩ => rfl } : (v₁ ⟶ w) ≃ (e ⟨v₁, hx⟩ ⟶ e ⟨w, hy⟩))⟩
    · subst x; subst y
      have hU : Nonempty (v₂ ⟶ w) := Fintype.card_pos_iff.mp (by omega)
      have _ : Subsingleton (v₂ ⟶ w) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hU' : Nonempty (e ⟨v₂, hx⟩ ⟶ e ⟨w, hy⟩) := ⟨⟨Or.inr ⟨he_v2 hx, he_w hy⟩⟩⟩
      exact ⟨({ toFun := fun _ => hU'.some, invFun := fun _ => hU.some,
                left_inv := fun _ => Subsingleton.elim _ _,
                right_inv := fun ⟨_⟩ => rfl } : (v₂ ⟶ w) ≃ (e ⟨v₂, hx⟩ ⟶ e ⟨w, hy⟩))⟩
  · have hE : IsEmpty (x ⟶ y) := ⟨fun a => hxy (hdir x y ⟨a⟩ (Or.inl ((hmem x).mp hx)))⟩
    have hE' : IsEmpty (e ⟨x, hx⟩ ⟶ e ⟨y, hy⟩) := ⟨fun ⟨h⟩ => by
      change (eFin ⟨x, hx⟩ = (0 : Fin 3) ∧ eFin ⟨y, hy⟩ = (1 : Fin 3)) ∨
        (eFin ⟨x, hx⟩ = (2 : Fin 3) ∧ eFin ⟨y, hy⟩ = (1 : Fin 3)) at h
      rcases (hmem x).mp hx with hx1 | hxw | hx2 <;>
      rcases (hmem y).mp hy with hy1 | hyw | hy2 <;>
      (try subst x) <;> (try subst y)
      · rw [he_v1 hx] at h; exact absurd h (by decide)
      · exact hxy (Or.inl ⟨rfl, rfl⟩)
      · rw [he_v1 hx, he_v2 hy] at h; exact absurd h (by decide)
      · rw [he_w hx, he_v1 hy] at h; exact absurd h (by decide)
      · rw [he_w hx] at h; exact absurd h (by decide)
      · rw [he_w hx, he_v2 hy] at h; exact absurd h (by decide)
      · rw [he_v2 hx, he_v1 hy] at h; exact absurd h (by decide)
      · exact hxy (Or.inr ⟨rfl, rfl⟩)
      · rw [he_v2 hx] at h; exact absurd h (by decide)⟩
    exact ⟨@Equiv.equivOfIsEmpty (x ⟶ y) (e ⟨x, hx⟩ ⟶ e ⟨y, hy⟩) hE hE'⟩
omit [Fintype V] in
theorem quiverIso_A3Source_of_isolated {w v w' : V}
    (hwv : w ≠ v) (hw'v : w' ≠ v) (hww' : w ≠ w')
    (ha1 : arrowCard v w = 1) (ha2 : arrowCard v w' = 1)
    (hdir : ∀ x y : V, Nonempty (x ⟶ y) →
      ((x = w ∨ x = v ∨ x = w') ∨ (y = w ∨ y = v ∨ y = w')) →
      (x = v ∧ y = w) ∨ (x = v ∧ y = w')) :
    QuiverIso {u : V // SameComponent w u} A3Source := by
  classical
  have hmem : ∀ u : V, SameComponent w u ↔ u = w ∨ u = v ∨ u = w' := by
    intro u
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl rfl
      | @tail x y _ hadj ih =>
        rcases hadj with hxy | hyx
        · rcases hdir x y hxy (Or.inl ih) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> tauto
        · rcases hdir y x hyx (Or.inr ih) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    · rintro (hu | hu | hu)
      · subst u; exact Relation.ReflTransGen.refl
      · subst u
        have hpos : 0 < arrowCard v w := by omega
        rw [arrowCard_pos_iff] at hpos
        exact Relation.ReflTransGen.single (Or.inr hpos)
      · subst u
        have hpos1 : 0 < arrowCard v w := by omega
        have hpos2 : 0 < arrowCard v w' := by omega
        rw [arrowCard_pos_iff] at hpos1 hpos2
        exact sameComponent_trans (Relation.ReflTransGen.single (Or.inr hpos1))
          (Relation.ReflTransGen.single (Or.inl hpos2))
  have hcard1 : Fintype.card (v ⟶ w) = 1 := Int.ofNat.inj ha1
  have hcard2 : Fintype.card (v ⟶ w') = 1 := Int.ofNat.inj ha2
  let eFin : {u : V // SameComponent w u} ≃ Fin 3 :=
    { toFun := fun x =>
        if x.1 = w then (0 : Fin 3)
        else if x.1 = v then (1 : Fin 3)
        else (2 : Fin 3)
      invFun := fun i =>
        if i = (0 : Fin 3) then ⟨w, Relation.ReflTransGen.refl⟩
        else if i = (1 : Fin 3) then ⟨v, (hmem v).mpr (Or.inr (Or.inl rfl))⟩
        else ⟨w', (hmem w').mpr (Or.inr (Or.inr rfl))⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        rcases (hmem x).mp hx with hxw | hxv | hxw'
        · subst x; simp
        · subst x; simp [hwv.symm]
        · subst x; simp [hww'.symm, hw'v]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [hwv.symm]
        · simp [hww'.symm, hw'v] }
  let e : {u : V // SameComponent w u} ≃ A3Source := eFin
  have he_w : ∀ hx, eFin ⟨w, hx⟩ = (0 : Fin 3) := fun _ => by simp [eFin]
  have he_v : ∀ hx, eFin ⟨v, hx⟩ = (1 : Fin 3) := fun _ => by simp [eFin, hwv.symm]
  have he_w' : ∀ hx, eFin ⟨w', hx⟩ = (2 : Fin 3) := fun _ => by simp [eFin, hww'.symm, hw'v]
  refine ⟨e, fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  by_cases hxy : (x = v ∧ y = w) ∨ (x = v ∧ y = w')
  · rcases hxy with ⟨hxv, hyw⟩ | ⟨hxv, hyw'⟩
    · subst x; subst y
      have hU : Nonempty (v ⟶ w) := Fintype.card_pos_iff.mp (by omega)
      have _ : Subsingleton (v ⟶ w) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hU' : Nonempty (e ⟨v, hx⟩ ⟶ e ⟨w, hy⟩) := ⟨⟨Or.inl ⟨he_v hx, he_w hy⟩⟩⟩
      exact ⟨({ toFun := fun _ => hU'.some, invFun := fun _ => hU.some,
                left_inv := fun _ => Subsingleton.elim _ _,
                right_inv := fun ⟨_⟩ => rfl } : (v ⟶ w) ≃ (e ⟨v, hx⟩ ⟶ e ⟨w, hy⟩))⟩
    · subst x; subst y
      have hU : Nonempty (v ⟶ w') := Fintype.card_pos_iff.mp (by omega)
      have _ : Subsingleton (v ⟶ w') := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hU' : Nonempty (e ⟨v, hx⟩ ⟶ e ⟨w', hy⟩) := ⟨⟨Or.inr ⟨he_v hx, he_w' hy⟩⟩⟩
      exact ⟨({ toFun := fun _ => hU'.some, invFun := fun _ => hU.some,
                left_inv := fun _ => Subsingleton.elim _ _,
                right_inv := fun ⟨_⟩ => rfl } : (v ⟶ w') ≃ (e ⟨v, hx⟩ ⟶ e ⟨w', hy⟩))⟩
  · have hE : IsEmpty (x ⟶ y) := ⟨fun a => hxy (hdir x y ⟨a⟩ (Or.inl ((hmem x).mp hx)))⟩
    have hE' : IsEmpty (e ⟨x, hx⟩ ⟶ e ⟨y, hy⟩) := ⟨fun ⟨h⟩ => by
      change (eFin ⟨x, hx⟩ = (1 : Fin 3) ∧ eFin ⟨y, hy⟩ = (0 : Fin 3)) ∨
        (eFin ⟨x, hx⟩ = (1 : Fin 3) ∧ eFin ⟨y, hy⟩ = (2 : Fin 3)) at h
      rcases (hmem x).mp hx with hxw | hxv | hxw' <;>
      rcases (hmem y).mp hy with hyw | hyv | hyw' <;>
      (try subst x) <;> (try subst y)
      · rw [he_w hx] at h; exact absurd h (by decide)
      · rw [he_w hx, he_v hy] at h; exact absurd h (by decide)
      · rw [he_w hx, he_w' hy] at h; exact absurd h (by decide)
      · exact hxy (Or.inl ⟨rfl, rfl⟩)
      · rw [he_v hx] at h; exact absurd h (by decide)
      · exact hxy (Or.inr ⟨rfl, rfl⟩)
      · rw [he_w' hx, he_w hy] at h; exact absurd h (by decide)
      · rw [he_w' hx, he_v hy] at h; exact absurd h (by decide)
      · rw [he_w' hx] at h; exact absurd h (by decide)⟩
    exact ⟨@Equiv.equivOfIsEmpty (x ⟶ y) (e ⟨x, hx⟩ ⟶ e ⟨y, hy⟩) hE hE'⟩
omit [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq V] in
theorem quiverIso_of_sameComponent {v₀ w : V} {W : Type} [Quiver.{0} W]
    (hvw : SameComponent v₀ w) (hiso : QuiverIso {u : V // SameComponent w u} W) :
    QuiverIso {u : V // SameComponent v₀ u} W := by
  rcases hiso with ⟨e, he⟩
  let f : {u : V // SameComponent v₀ u} ≃ {u : V // SameComponent w u} :=
    { toFun := fun ⟨u, hu⟩ => ⟨u, sameComponent_trans (sameComponent_symm hvw) hu⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, sameComponent_trans hvw hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨f.trans e, fun x y => he (f x) (f y)⟩
theorem classify_components_of_cartan_eq (hacyc : IsAcyclic V) (π : V ≃ V)
    (hcart : ∀ w u : V,
      (∑ x : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x u) -
      (∑ v : V, pathCard hacyc w v * pathCard hacyc v u) = pathCard hacyc u (π w)) :
    ∀ v₀ : V, QuiverIso {v : V // SameComponent v₀ v} A3Sink ∨
      QuiverIso {v : V // SameComponent v₀ v} A3Source := by
  classical
  have hEq1 := cartan_eq_left hacyc π hcart
  have hEq2 := cartan_eq_right hacyc π hcart
  have hpath_of_sink : ∀ w : V, (∀ z : V, arrowCard w z = 0) →
      ∀ u : V, pathCard hacyc w u = if w = u then 1 else 0 := by
    intro w hsink u
    rw [pathCard_left_split hacyc w u]
    have h0 : (∑ z : V, arrowCard w z * pathCard hacyc z u) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hsink z, zero_mul]
    rw [h0, add_zero]
  have hpath_of_source : ∀ u : V, (∀ z : V, arrowCard z u = 0) →
      ∀ w : V, pathCard hacyc w u = if w = u then 1 else 0 := by
    intro u hsrc w
    rw [pathCard_right_split hacyc w u]
    have h0 : (∑ z : V, pathCard hacyc w z * arrowCard z u) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hsrc z, mul_zero]
    rw [h0, add_zero]
  have hK : ∀ w : V, (∀ z : V, arrowCard w z = 0) →
      ∀ u : V, (∑ x : V, arrowCard x w * pathCard hacyc x u) =
        (if w = u then 1 else 0) + pathCard hacyc u (π w) := by
    intro w hsink u
    have h1 := hEq1 w u
    have h0 : (∑ z : V, arrowCard w z * pathCard hacyc u (π z)) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hsink z, zero_mul]
    rw [h0, sub_zero, hpath_of_sink w hsink u] at h1
    linarith
  have hS : ∀ u : V, (∀ z : V, arrowCard z u = 0) →
      ∀ w : V, (∑ y : V, pathCard hacyc w y * arrowCard u y) =
        (if w = u then 1 else 0) + pathCard hacyc u (π w) := by
    intro u hsrc w
    have h2 := hEq2 w u
    have h0 : (∑ z : V, pathCard hacyc z (π w) * arrowCard z u) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hsrc z, mul_zero]
    rw [h0, sub_zero, hpath_of_source u hsrc w] at h2
    linarith
  intro v₀
  obtain ⟨w, hvw, hsink⟩ := exists_sink_in_component hacyc v₀
  suffices hcomp : QuiverIso {v : V // SameComponent w v} A3Sink ∨
      QuiverIso {v : V // SameComponent w v} A3Source by
    rcases hcomp with h1 | h2
    · exact Or.inl (quiverIso_of_sameComponent hvw h1)
    · exact Or.inr (quiverIso_of_sameComponent hvw h2)
  have hKw : (∑ x : V, arrowCard x w * pathCard hacyc x w) =
      1 + if w = π w then 1 else 0 := by
    have h1 := hK w hsink w
    rw [if_pos rfl, hpath_of_sink w hsink (π w)] at h1
    exact h1
  have hsq_le : (∑ x : V, arrowCard x w * arrowCard x w) ≤
      ∑ x : V, arrowCard x w * pathCard hacyc x w :=
    Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (arrowCard_le_pathCard hacyc x w) (arrowCard_nonneg x w)
  have hsum_le_sq : (∑ x : V, arrowCard x w) ≤ ∑ x : V, arrowCard x w * arrowCard x w := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hx := arrowCard_nonneg x w
    nlinarith
  have hbound : (∑ x : V, arrowCard x w * pathCard hacyc x w) ≤ 2 := by
    rw [hKw]; split_ifs <;> omega
  have hterm_le : ∀ x : V, arrowCard x w * pathCard hacyc x w ≤
      ∑ y : V, arrowCard y w * pathCard hacyc y w := fun x =>
    Finset.single_le_sum (fun y _ => mul_nonneg (arrowCard_nonneg y w) (pathCard_nonneg hacyc y w))
      (Finset.mem_univ x)
  have hM_le_one : ∀ x : V, arrowCard x w ≤ 1 := by
    intro x
    have h1 : arrowCard x w * arrowCard x w ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (arrowCard_le_pathCard hacyc x w) (arrowCard_nonneg x w))
        (le_trans (hterm_le x) hbound)
    have hx := arrowCard_nonneg x w
    nlinarith
  have hsum_pos : 1 ≤ ∑ x : V, arrowCard x w := by
    by_contra h0
    have hall : ∀ x : V, arrowCard x w = 0 := by
      intro x
      have hx := arrowCard_nonneg x w
      have hle : arrowCard x w ≤ ∑ y : V, arrowCard y w :=
        Finset.single_le_sum (fun y _ => arrowCard_nonneg y w) (Finset.mem_univ x)
      omega
    have hzero : (∑ x : V, arrowCard x w * pathCard hacyc x w) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hall x, zero_mul]
    rw [hzero] at hKw
    split_ifs at hKw <;> omega
  have hsum_le_two : (∑ x : V, arrowCard x w) ≤ 2 :=
    le_trans hsum_le_sq (le_trans hsq_le hbound)
  by_cases hindeg2 : (∑ x : V, arrowCard x w) = 2
  ·
    left
    have hpiw : π w = w := by
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hKw
      linarith
    have hMC_eq : ∀ x : V, arrowCard x w * pathCard hacyc x w = arrowCard x w := by
      have heq : (∑ x : V, (arrowCard x w * pathCard hacyc x w - arrowCard x w)) = 0 := by
        rw [Finset.sum_sub_distrib, hKw, if_pos hpiw.symm, hindeg2]; ring
      intro x
      have hnn : ∀ y : V, 0 ≤ arrowCard y w * pathCard hacyc y w - arrowCard y w := by
        intro y
        have h1 := arrowCard_nonneg y w
        have h2 := arrowCard_le_pathCard hacyc y w
        have h3 := hM_le_one y
        nlinarith
      have h0 : arrowCard x w * pathCard hacyc x w - arrowCard x w = 0 := by
        have hle := Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
        have hx := hnn x
        omega
      linarith
    have hex1 : ∃ v₁ : V, arrowCard v₁ w = 1 := by
      by_contra hall
      push Not at hall
      have hz : (∑ x : V, arrowCard x w) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have h1 := arrowCard_nonneg x w
          have h2 := hM_le_one x
          have h3 := hall x
          omega
      omega
    rcases hex1 with ⟨v₁, hv1⟩
    have hex2 : ∃ v₂ : V, v₂ ≠ v₁ ∧ arrowCard v₂ w = 1 := by
      by_contra hall
      push Not at hall
      have hsum1 : (∑ x : V, arrowCard x w) = arrowCard v₁ w := by
        rw [Finset.sum_eq_single v₁]
        · intro x _ hne
          have h1 := arrowCard_nonneg x w
          have h2 := hM_le_one x
          have h3 := hall x hne
          omega
        · intro h; exact (h (Finset.mem_univ v₁)).elim
      omega
    rcases hex2 with ⟨v₂, hv2ne, hv2⟩
    have hother : ∀ x : V, x ≠ v₁ → x ≠ v₂ → arrowCard x w = 0 := by
      intro x hx1 hx2
      have hsum2 : arrowCard v₁ w + arrowCard v₂ w + arrowCard x w ≤ ∑ y : V, arrowCard y w := by
        have hsub : ({v₁, v₂, x} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun y _ _ => arrowCard_nonneg y w)
        have h3 : ∑ y ∈ ({v₁, v₂, x} : Finset V), arrowCard y w =
            arrowCard v₁ w + arrowCard v₂ w + arrowCard x w := by
          rw [Finset.sum_insert (by simp [hv2ne.symm, hx1.symm]),
            Finset.sum_insert (by simp [hx2.symm]), Finset.sum_singleton]
          ring
        linarith
      have hnn := arrowCard_nonneg x w
      omega
    have h1w : v₁ ≠ w := by intro h; subst h; rw [arrowCard_self hacyc] at hv1; omega
    have h2w : v₂ ≠ w := by intro h; subst h; rw [arrowCard_self hacyc] at hv2; omega
    have hC1w : pathCard hacyc v₁ w = 1 := by
      have := hMC_eq v₁; rw [hv1, one_mul] at this; exact this
    have hC2w : pathCard hacyc v₂ w = 1 := by
      have := hMC_eq v₂; rw [hv2, one_mul] at this; exact this
    have hK2 : ∀ u : V, pathCard hacyc v₁ u + pathCard hacyc v₂ u =
        (if w = u then 1 else 0) + pathCard hacyc u w := by
      intro u
      have h1 := hK w hsink u
      rw [hpiw] at h1
      have hsum2 : (∑ x : V, arrowCard x w * pathCard hacyc x u) =
          pathCard hacyc v₁ u + pathCard hacyc v₂ u := by
        have hsub : (∑ x : V, arrowCard x w * pathCard hacyc x u) =
            ∑ x ∈ ({v₁, v₂} : Finset V), arrowCard x w * pathCard hacyc x u := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          rw [hother x hx.1 hx.2, zero_mul]
        rw [hsub, Finset.sum_pair hv2ne.symm, hv1, hv2, one_mul, one_mul]
      linarith
    have hC21 : pathCard hacyc v₂ v₁ = 0 := by
      have := hK2 v₁
      rw [pathCard_self hacyc, if_neg h1w.symm, hC1w] at this
      linarith
    have hC12 : pathCard hacyc v₁ v₂ = 0 := by
      have := hK2 v₂
      rw [pathCard_self hacyc, if_neg h2w.symm, hC2w] at this
      linarith
    refine quiverIso_A3Sink_of_isolated h1w h2w hv2ne.symm hv1 hv2 ?_
    intro x y hxy htouch
    have hMxy : 0 < arrowCard x y := (arrowCard_pos_iff x y).mpr hxy
    have hCxy : 0 < pathCard hacyc x y := lt_of_lt_of_le hMxy (arrowCard_le_pathCard hacyc x y)
    have hxne : x ≠ y := by intro h; subst h; rw [arrowCard_self hacyc] at hMxy; omega
    have hxw : x ≠ w := by intro h; subst h; rw [hsink y] at hMxy; omega
    by_cases hyw : y = w
    · subst hyw
      by_cases hx1 : x = v₁
      · exact Or.inl ⟨hx1, rfl⟩
      · by_cases hx2 : x = v₂
        · exact Or.inr ⟨hx2, rfl⟩
        · exfalso; rw [hother x hx1 hx2] at hMxy; omega
    ·
      exfalso
      rcases htouch with (hx | hx | hx) | (hy | hy | hy)
      ·
        subst x
        have hKy := hK2 y
        rw [if_neg (Ne.symm hyw)] at hKy
        have hCyw : 0 < pathCard hacyc y w := by
          have := pathCard_nonneg hacyc v₂ y; omega
        have hlen2 : 2 ≤ pathCard hacyc v₁ w := by
          rw [pathCard_left_split hacyc v₁ w, if_neg h1w, zero_add]
          have hsub : ({w, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun z _ _ => mul_nonneg (arrowCard_nonneg v₁ z) (pathCard_nonneg hacyc z w))
          rw [Finset.sum_pair (Ne.symm hyw), hv1, pathCard_self hacyc] at hle
          nlinarith
        omega
      · exact hxw hx
      ·
        subst x
        have hKy := hK2 y
        rw [if_neg (Ne.symm hyw)] at hKy
        have hCyw : 0 < pathCard hacyc y w := by
          have := pathCard_nonneg hacyc v₁ y; omega
        have hlen2 : 2 ≤ pathCard hacyc v₂ w := by
          rw [pathCard_left_split hacyc v₂ w, if_neg h2w, zero_add]
          have hsub : ({w, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun z _ _ => mul_nonneg (arrowCard_nonneg v₂ z) (pathCard_nonneg hacyc z w))
          rw [Finset.sum_pair (Ne.symm hyw), hv2, pathCard_self hacyc] at hle
          nlinarith
        omega
      ·
        subst y
        have hCxw : 0 < pathCard hacyc x w := lt_of_lt_of_le hCxy (pathCard_mul_le hacyc x v₁ w (by omega))
        have hKx := hK2 x
        rw [if_neg hxw.symm] at hKx
        have hCv1x : pathCard hacyc v₁ x = 0 := pathCard_anti hacyc hxne hCxy
        have hCv2x : 0 < pathCard hacyc v₂ x := by omega
        have hCv2v1 : 0 < pathCard hacyc v₂ v₁ :=
          lt_of_lt_of_le hCv2x (pathCard_mul_le hacyc v₂ x v₁ hCxy)
        omega
      · exact hyw hy
      ·
        subst y
        have hCxw : 0 < pathCard hacyc x w := lt_of_lt_of_le hCxy (pathCard_mul_le hacyc x v₂ w (by omega))
        have hKx := hK2 x
        rw [if_neg hxw.symm] at hKx
        have hCv2x : pathCard hacyc v₂ x = 0 := pathCard_anti hacyc hxne hCxy
        have hCv1x : 0 < pathCard hacyc v₁ x := by omega
        have hCv1v2 : 0 < pathCard hacyc v₁ v₂ :=
          lt_of_lt_of_le hCv1x (pathCard_mul_le hacyc v₁ x v₂ hCxy)
        omega
  ·
    right
    have hindeg1 : (∑ x : V, arrowCard x w) = 1 := by omega
    have hex1 : ∃ v : V, arrowCard v w = 1 := by
      by_contra hall
      push Not at hall
      have hz : (∑ x : V, arrowCard x w) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have h1 := arrowCard_nonneg x w
          have h2 := hM_le_one x
          have h3 := hall x
          omega
      omega
    rcases hex1 with ⟨v, hvw1⟩
    have hother : ∀ x : V, x ≠ v → arrowCard x w = 0 := by
      intro x hxv
      have hsub : ({v, x} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun y _ _ => arrowCard_nonneg y w)
      rw [Finset.sum_pair (Ne.symm hxv)] at hle
      have hx := arrowCard_nonneg x w
      omega
    have hvw_ne : v ≠ w := by intro h; subst h; rw [arrowCard_self hacyc] at hvw1; omega
    have hKw' : pathCard hacyc v w = 1 + if w = π w then 1 else 0 := by
      have hsum1 : (∑ x : V, arrowCard x w * pathCard hacyc x w) = pathCard hacyc v w := by
        rw [Finset.sum_eq_single v]
        · rw [hvw1, one_mul]
        · intro x _ hne; rw [hother x hne, zero_mul]
        · intro h; exact (h (Finset.mem_univ v)).elim
      linarith
    let w' : V := π w
    have hK1 : ∀ u : V, pathCard hacyc v u = (if w = u then 1 else 0) + pathCard hacyc u w' := by
      intro u
      have h1 := hK w hsink u
      have hsum1 : (∑ x : V, arrowCard x w * pathCard hacyc x u) = pathCard hacyc v u := by
        rw [Finset.sum_eq_single v]
        · rw [hvw1, one_mul]
        · intro x _ hne; rw [hother x hne, zero_mul]
        · intro h; exact (h (Finset.mem_univ v)).elim
      linarith
    have hw'ne : w' ≠ w := by
      intro heq
      have hCvv := hK1 v
      rw [pathCard_self hacyc, if_neg hvw_ne.symm, zero_add, heq] at hCvv
      have h2 : pathCard hacyc v w = 2 := by
        rw [hKw', if_pos heq.symm]; norm_num
      omega
    have hCvw : pathCard hacyc v w = 1 := by
      rw [hKw', if_neg hw'ne.symm]; omega
    have hCvw' : pathCard hacyc v w' = 1 := by
      have := hK1 w'
      rw [if_neg hw'ne.symm, zero_add, pathCard_self hacyc] at this
      exact this
    have hEq2_ww' : arrowCard w' w + ∑ z : V, pathCard hacyc z w' * arrowCard z w' = 1 := by
      have h2 := hEq2 w w'
      have hsum_y : (∑ y : V, pathCard hacyc w y * arrowCard w' y) = arrowCard w' w := by
        rw [Finset.sum_eq_single w]
        · rw [pathCard_self hacyc, one_mul]
        · intro y _ hyw; rw [hpath_of_sink w hsink y, if_neg (Ne.symm hyw), zero_mul]
        · intro h; exact (h (Finset.mem_univ w)).elim
      rw [hsum_y, hpath_of_sink w hsink w', if_neg hw'ne.symm, sub_zero,
        pathCard_self hacyc] at h2
      linarith
    have hw'nev : w' ≠ v := by
      intro heqv
      have hMw'w : arrowCard w' w = 1 := by rw [heqv]; exact hvw1
      have hsumz0 : (∑ z : V, pathCard hacyc z v * arrowCard z v) = 0 := by
        rw [heqv] at hEq2_ww'
        linarith
      have hvsrc : ∀ z : V, arrowCard z v = 0 := by
        intro z
        have hnn : ∀ y : V, 0 ≤ pathCard hacyc y v * arrowCard y v :=
          fun y => mul_nonneg (pathCard_nonneg hacyc y v) (arrowCard_nonneg y v)
        have hle := Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ z)
        have h1 := arrowCard_nonneg z v
        have h2 := arrowCard_le_pathCard hacyc z v
        nlinarith
      have hv_only_out : ∀ y : V, y ≠ w → arrowCard v y = 0 := by
        intro y hyw
        by_contra hne0
        have hpos : 0 < arrowCard v y := lt_of_le_of_ne (arrowCard_nonneg v y) (Ne.symm hne0)
        have hvy : y ≠ v := by intro h; subst h; rw [arrowCard_self hacyc] at hpos; omega
        have hCvy : 0 < pathCard hacyc v y := lt_of_lt_of_le hpos (arrowCard_le_pathCard hacyc v y)
        have hKy := hK1 y
        rw [if_neg (Ne.symm hyw), zero_add, heqv] at hKy
        have hanti := pathCard_anti hacyc hvy.symm hCvy
        omega
      have hSvv := hS v hvsrc v
      have hsumy : (∑ y : V, pathCard hacyc v y * arrowCard v y) = 1 := by
        rw [Finset.sum_eq_single w]
        · rw [hCvw, hvw1, one_mul]
        · intro y _ hyw; rw [hv_only_out y hyw, mul_zero]
        · intro h; exact (h (Finset.mem_univ w)).elim
      rw [hsumy, if_pos rfl] at hSvv
      have hCv_piv : pathCard hacyc v (π v) = 0 := by linarith
      have hpiv_new : π v ≠ w := by intro h; rw [h, hCvw] at hCv_piv; omega
      have hCw_piv : pathCard hacyc w (π v) = 0 := by
        rw [hpath_of_sink w hsink (π v), if_neg hpiv_new.symm]
      have h2vw := hEq2 v w
      have hL1 : (∑ y : V, pathCard hacyc v y * arrowCard w y) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [hsink y, mul_zero]
      have hR2 : (∑ z : V, pathCard hacyc z (π v) * arrowCard z w) = 0 := by
        rw [Finset.sum_eq_single v]
        · rw [hCv_piv, zero_mul]
        · intro z _ hzv; rw [hother z hzv, mul_zero]
        · intro h; exact (h (Finset.mem_univ v)).elim
      rw [hL1, hCvw, hCw_piv, hR2] at h2vw
      omega
    have hMw'w0 : arrowCard w' w = 0 := hother w' hw'nev
    have hsum_in_w' : (∑ z : V, pathCard hacyc z w' * arrowCard z w') = 1 := by linarith
    have hw'sink : ∀ z : V, arrowCard w' z = 0 := by
      intro z
      by_contra hne0
      have hpos : 0 < arrowCard w' z := lt_of_le_of_ne (arrowCard_nonneg w' z) (Ne.symm hne0)
      have hz_ne : w' ≠ z := by intro h; subst h; rw [arrowCard_self hacyc] at hpos; omega
      have hCw'z : 0 < pathCard hacyc w' z := lt_of_lt_of_le hpos (arrowCard_le_pathCard hacyc w' z)
      have hCvz : 0 < pathCard hacyc v z :=
        lt_of_lt_of_le (by omega : 0 < pathCard hacyc v w') (pathCard_mul_le hacyc v w' z hCw'z)
      have hKz := hK1 z
      have hCzw' : pathCard hacyc z w' = 0 := pathCard_anti hacyc hz_ne hCw'z
      rw [hCzw', add_zero] at hKz
      have hzw : z = w := by
        by_contra hzw; rw [if_neg (Ne.symm hzw)] at hKz; omega
      subst hzw
      exact hne0 hMw'w0
    have hvsrc : ∀ x : V, arrowCard x v = 0 := by
      intro x
      by_contra hne0
      have hpos : 0 < arrowCard x v := lt_of_le_of_ne (arrowCard_nonneg x v) (Ne.symm hne0)
      have hxv : x ≠ v := by intro h; subst h; rw [arrowCard_self hacyc] at hpos; omega
      have hCxv : 0 < pathCard hacyc x v := lt_of_lt_of_le hpos (arrowCard_le_pathCard hacyc x v)
      have hCxw' : 0 < pathCard hacyc x w' :=
        lt_of_lt_of_le hCxv (pathCard_mul_le hacyc x v w' (by omega))
      have hKx := hK1 x
      have hCvx : pathCard hacyc v x = 0 := pathCard_anti hacyc hxv hCxv
      rw [hCvx] at hKx
      split_ifs at hKx <;> omega
    have hsplit_vw' : (∑ y : V, arrowCard v y * pathCard hacyc y w') = 1 := by
      have h := pathCard_left_split hacyc v w'
      rw [if_neg hw'nev.symm, zero_add, hCvw'] at h
      linarith
    have hterm_vw' : ∀ y : V, y ≠ w → 0 < arrowCard v y →
        1 ≤ arrowCard v y * pathCard hacyc y w' := by
      intro y hyw hpos
      have hCvy : 0 < pathCard hacyc v y := lt_of_lt_of_le hpos (arrowCard_le_pathCard hacyc v y)
      have hKy := hK1 y
      rw [if_neg (Ne.symm hyw), zero_add] at hKy
      nlinarith
    have hex_y0 : ∃ y₀ : V, y₀ ≠ w ∧ arrowCard v y₀ = 1 ∧ pathCard hacyc y₀ w' = 1 := by
      have hex : ∃ y₀ : V, arrowCard v y₀ * pathCard hacyc y₀ w' ≥ 1 := by
        by_contra hall
        push Not at hall
        have hz : (∑ y : V, arrowCard v y * pathCard hacyc y w') = 0 :=
          Finset.sum_eq_zero fun y _ => by
            have h1 := mul_nonneg (arrowCard_nonneg v y) (pathCard_nonneg hacyc y w')
            have h2 := hall y
            omega
        omega
      rcases hex with ⟨y₀, hy0⟩
      have hy0w : y₀ ≠ w := by
        intro h; rw [h, hpath_of_sink w hsink w', if_neg hw'ne.symm, mul_zero] at hy0; omega
      have hle1 : arrowCard v y₀ * pathCard hacyc y₀ w' ≤ 1 := by
        have hle := Finset.single_le_sum
          (fun y _ => mul_nonneg (arrowCard_nonneg v y) (pathCard_nonneg hacyc y w'))
          (Finset.mem_univ y₀)
        linarith
      have hprod1 : arrowCard v y₀ * pathCard hacyc y₀ w' = 1 := by omega
      have ha_nn := arrowCard_nonneg v y₀
      have hc_nn := pathCard_nonneg hacyc y₀ w'
      have ha_pos : 1 ≤ arrowCard v y₀ := by nlinarith
      have hc_pos : 1 ≤ pathCard hacyc y₀ w' := by nlinarith
      have ha1 : arrowCard v y₀ = 1 := by nlinarith
      have hc1 : pathCard hacyc y₀ w' = 1 := by nlinarith
      exact ⟨y₀, hy0w, ha1, hc1⟩
    rcases hex_y0 with ⟨y₀, hy0w, hvy0_1, hCy0w'⟩
    have hv_out_other : ∀ y : V, y ≠ w → y ≠ y₀ → arrowCard v y = 0 := by
      intro y hyw hyy0
      by_contra hne0
      have hpos : 0 < arrowCard v y := lt_of_le_of_ne (arrowCard_nonneg v y) (Ne.symm hne0)
      have ht1 := hterm_vw' y hyw hpos
      have hsub : ({y₀, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun z _ _ => mul_nonneg (arrowCard_nonneg v z) (pathCard_nonneg hacyc z w'))
      rw [Finset.sum_pair (Ne.symm hyy0), hvy0_1, hCy0w', one_mul] at hle
      linarith
    have hCxw_formula : ∀ x : V,
        pathCard hacyc x w = (if x = w then 1 else 0) + (if x = v then 1 else 0) := by
      intro x
      rw [pathCard_right_split hacyc x w]
      have hsum : (∑ z : V, pathCard hacyc x z * arrowCard z w) = pathCard hacyc x v := by
        rw [Finset.sum_eq_single v]
        · rw [hvw1, mul_one]
        · intro z _ hzv; rw [hother z hzv, mul_zero]
        · intro h; exact (h (Finset.mem_univ v)).elim
      rw [hsum, hpath_of_source v hvsrc x]
    have hSv_all : ∀ x : V,
        (if x = w then (1 : ℤ) else 0) + pathCard hacyc x y₀ = pathCard hacyc v (π x) := by
      intro x
      have h1 := hS v hvsrc x
      have hsum : (∑ y : V, pathCard hacyc x y * arrowCard v y) =
          pathCard hacyc x w + pathCard hacyc x y₀ := by
        have hsub : (∑ y : V, pathCard hacyc x y * arrowCard v y) =
            ∑ y ∈ ({w, y₀} : Finset V), pathCard hacyc x y * arrowCard v y := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          rw [hv_out_other y hy.1 hy.2, mul_zero]
        rw [hsub, Finset.sum_pair hy0w.symm, hvw1, hvy0_1, mul_one, mul_one]
      rw [hsum, hCxw_formula x] at h1
      linarith
    have hsum_eq : (∑ x : V, pathCard hacyc x y₀) = ∑ x : V, pathCard hacyc x w' := by
      have h1 : (∑ x : V, ((if x = w then (1 : ℤ) else 0) + pathCard hacyc x y₀)) =
          ∑ x : V, pathCard hacyc v (π x) :=
        Finset.sum_congr rfl fun x _ => hSv_all x
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w)] at h1
      have hbij : (∑ x : V, pathCard hacyc v (π x)) = ∑ u : V, pathCard hacyc v u :=
        Equiv.sum_comp π (fun u => pathCard hacyc v u)
      have h2 : (∑ u : V, pathCard hacyc v u) =
          ∑ u : V, ((if w = u then (1 : ℤ) else 0) + pathCard hacyc u w') :=
        Finset.sum_congr rfl fun u _ => hK1 u
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ w)] at h2
      linarith
    have hy0_eq_w' : y₀ = w' := by
      by_contra hne
      have hle_each : ∀ x : V, pathCard hacyc x y₀ ≤ pathCard hacyc x w' :=
        fun x => pathCard_mul_le hacyc x y₀ w' (by omega)
      have hlt_at : pathCard hacyc w' y₀ < pathCard hacyc w' w' := by
        rw [hpath_of_sink w' hw'sink y₀, if_neg (Ne.symm hne), pathCard_self hacyc]
        omega
      have hlt_sum : (∑ x : V, pathCard hacyc x y₀) < ∑ x : V, pathCard hacyc x w' :=
        Finset.sum_lt_sum (fun x _ => hle_each x) ⟨w', Finset.mem_univ w', hlt_at⟩
      omega
    subst hy0_eq_w'
    have hw'_in_other : ∀ z : V, z ≠ v → arrowCard z w' = 0 := by
      intro z hzv
      by_contra hne0
      have hpos : 0 < arrowCard z w' := lt_of_le_of_ne (arrowCard_nonneg z w') (Ne.symm hne0)
      have hCzw' : 0 < pathCard hacyc z w' := lt_of_lt_of_le hpos (arrowCard_le_pathCard hacyc z w')
      have hsub : ({v, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => mul_nonneg (pathCard_nonneg hacyc x w') (arrowCard_nonneg x w'))
      rw [Finset.sum_pair (Ne.symm hzv), hCvw', hvy0_1, one_mul] at hle
      nlinarith
    refine quiverIso_A3Source_of_isolated hvw_ne.symm hw'nev hw'ne.symm hvw1 hvy0_1 ?_
    intro x y hxy htouch
    have hMxy : 0 < arrowCard x y := (arrowCard_pos_iff x y).mpr hxy
    rcases htouch with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exfalso; rw [hsink y] at hMxy; omega
    · by_cases hyw : y = w
      · exact Or.inl ⟨rfl, hyw⟩
      · by_cases hyw' : y = w'
        · exact Or.inr ⟨rfl, hyw'⟩
        · exfalso; rw [hv_out_other y hyw hyw'] at hMxy; omega
    · exfalso; rw [hw'sink y] at hMxy; omega
    · by_cases hxv : x = v
      · exact Or.inl ⟨hxv, rfl⟩
      · exfalso; rw [hother x hxv] at hMxy; omega
    · exfalso; rw [hvsrc x] at hMxy; omega
    · by_cases hxv : x = v
      · exact Or.inr ⟨hxv, rfl⟩
      · exfalso; rw [hw'_in_other x hxv] at hMxy; omega
end QuiverClassification
section Schanuel
theorem projective_ker_of_surj {R M P₁ P₂ : Type} [Ring R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    (p₁ : P₁ →ₗ[R] M) (p₂ : P₂ →ₗ[R] M)
    (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂)
    (hker₂ : Module.Projective R (LinearMap.ker p₂)) :
    Module.Projective R (LinearMap.ker p₁) := by
  let Q : Submodule R (P₁ × P₂) :=
    { carrier := {x | p₁ x.1 = p₂ x.2}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change p₁ (x.1 + y.1) = p₂ (x.2 + y.2)
        rw [map_add, map_add, hx, hy]
      smul_mem' := fun r {x} hx => by
        change p₁ (r • x.1) = p₂ (r • x.2)
        rw [map_smul, map_smul, hx] }
  let π₁ : Q →ₗ[R] P₁ :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π₂ : Q →ₗ[R] P₂ :=
    { toFun := fun x => x.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ₁ : Function.Surjective π₁ := fun x₁ => by
    obtain ⟨x₂, hx₂⟩ := hp₂ (p₁ x₁)
    exact ⟨⟨(x₁, x₂), hx₂.symm⟩, rfl⟩
  have hπ₂ : Function.Surjective π₂ := fun x₂ => by
    obtain ⟨x₁, hx₁⟩ := hp₁ (p₂ x₂)
    exact ⟨⟨(x₁, x₂), hx₁⟩, rfl⟩
  obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property π₁ LinearMap.id hπ₁
  obtain ⟨s₂, hs₂⟩ := Module.projective_lifting_property π₂ LinearMap.id hπ₂
  have hs₁' : ∀ x₁, π₁ (s₁ x₁) = x₁ := fun x₁ => LinearMap.congr_fun hs₁ x₁
  have hs₂' : ∀ x₂, π₂ (s₂ x₂) = x₂ := fun x₂ => LinearMap.congr_fun hs₂ x₂
  let e₁ : Q ≃ₗ[R] P₁ × LinearMap.ker p₂ :=
    { toFun := fun q =>
        (q.1.1, ⟨q.1.2 - (s₁ q.1.1).1.2, by
          rw [LinearMap.mem_ker, map_sub, ← q.2, ← (s₁ q.1.1).2]
          have h1 : (s₁ q.1.1).1.1 = q.1.1 := hs₁' q.1.1
          rw [h1, sub_self]⟩)
      invFun := fun y => s₁ y.1 + (⟨(0, y.2.1), by
        change p₁ 0 = p₂ y.2.1
        rw [map_zero, LinearMap.mem_ker.mp y.2.2]⟩ : Q)
      left_inv := fun q => by
        apply Subtype.ext
        ext
        · change (s₁ q.1.1).1.1 + 0 = q.1.1
          rw [add_zero]; exact hs₁' q.1.1
        · change (s₁ q.1.1).1.2 + (q.1.2 - (s₁ q.1.1).1.2) = q.1.2
          abel
      right_inv := fun y => by
        ext
        · change (s₁ y.1).1.1 + 0 = y.1
          rw [add_zero]; exact hs₁' y.1
        · change ((s₁ y.1).1.2 + y.2.1) - (s₁ ((s₁ y.1).1.1 + 0)).1.2 = y.2.1
          have h1 : (s₁ y.1).1.1 = y.1 := hs₁' y.1
          rw [add_zero, h1]
          abel
      map_add' := fun q₁ q₂ => by
        ext
        · rfl
        · change (q₁.1.2 + q₂.1.2) - (s₁ (q₁.1.1 + q₂.1.1)).1.2 =
            (q₁.1.2 - (s₁ q₁.1.1).1.2) + (q₂.1.2 - (s₁ q₂.1.1).1.2)
          rw [map_add, Submodule.coe_add, Prod.snd_add]
          abel
      map_smul' := fun r q => by
        ext
        · rfl
        · change r • q.1.2 - (s₁ (r • q.1.1)).1.2 = r • (q.1.2 - (s₁ q.1.1).1.2)
          rw [map_smul, SetLike.val_smul, Prod.smul_snd, smul_sub] }
  have _ : Module.Projective R (P₁ × LinearMap.ker p₂) := inferInstance
  have _ : Module.Projective R Q := Module.Projective.of_equiv e₁.symm
  let ι : LinearMap.ker p₁ →ₗ[R] Q :=
    { toFun := fun k => ⟨(k.1, 0), by
        change p₁ k.1 = p₂ 0
        rw [LinearMap.mem_ker.mp k.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (by ext <;> simp)
      map_smul' := fun _ _ => Subtype.ext (by ext <;> simp) }
  let ρ : Q →ₗ[R] LinearMap.ker p₁ :=
    { toFun := fun q => ⟨q.1.1 - (s₂ q.1.2).1.1, by
        rw [LinearMap.mem_ker, map_sub, q.2, (s₂ q.1.2).2]
        have h2 : (s₂ q.1.2).1.2 = q.1.2 := hs₂' q.1.2
        rw [h2, sub_self]⟩
      map_add' := fun q₁ q₂ => Subtype.ext (by
        change (q₁.1.1 + q₂.1.1) - (s₂ (q₁.1.2 + q₂.1.2)).1.1 =
          (q₁.1.1 - (s₂ q₁.1.2).1.1) + (q₂.1.1 - (s₂ q₂.1.2).1.1)
        rw [map_add, Submodule.coe_add, Prod.fst_add]
        abel)
      map_smul' := fun r q => Subtype.ext (by
        change r • q.1.1 - (s₂ (r • q.1.2)).1.1 = r • (q.1.1 - (s₂ q.1.2).1.1)
        rw [map_smul, SetLike.val_smul, Prod.smul_fst, smul_sub]) }
  have hρι : ρ.comp ι = LinearMap.id := by
    ext k
    change k.1 - (s₂ 0).1.1 = k.1
    rw [map_zero]; simp
  exact Module.Projective.of_split ι ρ hρι
end Schanuel
section StandardModuleResolution
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
noncomputable def weightSpace {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] (v : V) : Submodule K M where
  carrier := {m : M | idemp K v • m = m}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => by
    change idemp K v • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' := fun c {x} hx => by
    change idemp K v • (c • x) = c • x
    have hcx : c • x = (c • (1 : PA K V)) • x := by
      symm; rw [smul_assoc, one_smul]
    conv_lhs => rw [hcx]
    rw [smul_smul, mul_smul_comm, mul_one, smul_assoc, hx]
noncomputable def weightBasis {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] (v : V) :
    Module.Basis (Fin (Module.finrank K (weightSpace K V (M := M) v))) K
      (weightSpace K V (M := M) v) :=
  Module.finBasis K (weightSpace K V (M := M) v)
abbrev ModP0 (M : Type) [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] : Type :=
  (v : V) → Fin (Module.finrank K (weightSpace K V (M := M) v)) →
    ProjIdemp (PA K V) (idemp K v)
abbrev ModP1 (M : Type) [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] : Type :=
  (α : AKey V) → Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)) →
    ProjIdemp (PA K V) (idemp K α.1)
noncomputable def arrowCoeff {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (α : AKey V)
    (j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)))
    (i : Fin (Module.finrank K (weightSpace K V (M := M) α.1))) : K :=
  (weightBasis K V (M := M) α.1).repr
    ⟨aElem K α.2.2 • (weightBasis K V (M := M) α.2.1 j).1, by
      change idemp K α.1 • (aElem K α.2.2 • (weightBasis K V (M := M) α.2.1 j).1) = _
      rw [smul_smul]; unfold aElem; rw [idemp_mul_single, if_pos rfl]⟩ i
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem arrowElem_smul_weightBasis {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (α : AKey V) (j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1))) :
    aElem K α.2.2 • (weightBasis K V (M := M) α.2.1 j).1 =
      ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) α.1)),
        arrowCoeff K V (M := M) α j i • (weightBasis K V (M := M) α.1 i).1 := by
  let x : weightSpace K V (M := M) α.1 :=
    ⟨aElem K α.2.2 • (weightBasis K V (M := M) α.2.1 j).1, by
      change idemp K α.1 • (aElem K α.2.2 • (weightBasis K V (M := M) α.2.1 j).1) = _
      rw [smul_smul]; unfold aElem; rw [idemp_mul_single, if_pos rfl]⟩
  have hsum := congrArg Subtype.val ((weightBasis K V (M := M) α.1).sum_repr x).symm
  rw [AddSubmonoidClass.coe_finsetSum] at hsum
  exact hsum
def finCastWeight {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    {v₁ v₂ : V} (h : v₁ = v₂)
    (i : Fin (Module.finrank K (weightSpace K V (M := M) v₁))) :
    Fin (Module.finrank K (weightSpace K V (M := M) v₂)) :=
  h ▸ i
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem projective_modP0 {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    Module.Projective (PA K V) (ModP0 K V M) := by
  classical
  let ι := Σ v : V, Fin (Module.finrank K (weightSpace K V (M := M) v))
  let e : ModP0 K V M ≃ₗ[PA K V]
      ((k : ι) → ProjIdemp (PA K V) (idemp K k.1)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y v i => y ⟨v, i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : ∀ k : ι, Module.Projective (PA K V) (ProjIdemp (PA K V) (idemp K k.1)) :=
    fun k => projective_projIdemp (idemp_mul_self (K := K) k.1)
  let lin : (Π₀ k : ι, ProjIdemp (PA K V) (idemp K k.1)) ≃ₗ[PA K V]
      ((k : ι) → ProjIdemp (PA K V) (idemp K k.1)) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (lin.trans e.symm)
omit [DecidableEq V] in
theorem projective_modP1 {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    Module.Projective (PA K V) (ModP1 K V M) := by
  classical
  let ι := Σ α : AKey V, Fin (Module.finrank K (weightSpace K V (M := M) α.2.1))
  let e : ModP1 K V M ≃ₗ[PA K V]
      ((k : ι) → ProjIdemp (PA K V) (idemp K k.1.1)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y ⟨α, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : ∀ k : ι,
      Module.Projective (PA K V) (ProjIdemp (PA K V) (idemp K k.1.1)) :=
    fun k => projective_projIdemp (idemp_mul_self (K := K) k.1.1)
  let lin : (Π₀ k : ι, ProjIdemp (PA K V) (idemp K k.1.1)) ≃ₗ[PA K V]
      ((k : ι) → ProjIdemp (PA K V) (idemp K k.1.1)) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (lin.trans e.symm)
noncomputable def modMu {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    ModP0 K V M →ₗ[PA K V] M where
  toFun x := ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
    (x v i).1 • (weightBasis K V (M := M) v i).1
  map_add' x₁ x₂ := by
    simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]
noncomputable def modD {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    ModP1 K V M →ₗ[PA K V] ModP0 K V M where
  toFun y v i :=
    ⟨(∑ α : AKey V, if h : α.2.1 = v then
        (y α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) -
     (∑ α : AKey V, if h : α.1 = v then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y α j).1 else 0), by
      rw [mem_projIdemp_iff (idemp_mul_self (K := K) v), sub_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h; rw [mul_assoc]; unfold aElem; rw [single_mul_idemp, if_pos rfl]
        · exact zero_mul _
      · refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs with h
        · subst h
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_mul_assoc]
          congr 1
          exact (mem_projIdemp_iff (idemp_mul_self (K := K) α.1)).mp (y α j).2
        · exact zero_mul _⟩
  map_add' y₁ y₂ := by
    ext v i
    change (∑ α : AKey V, if h : α.2.1 = v then
        ((y₁ α (finCastWeight K V h.symm i)).1 + (y₂ α (finCastWeight K V h.symm i)).1) *
          aElem K α.2.2 else 0) -
      (∑ α : AKey V, if h : α.1 = v then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) •
            ((y₁ α j).1 + (y₂ α j).1) else 0) = _
    have h1 : (∑ α : AKey V, if h : α.2.1 = v then
        ((y₁ α (finCastWeight K V h.symm i)).1 + (y₂ α (finCastWeight K V h.symm i)).1) *
          aElem K α.2.2 else 0) =
        (∑ α : AKey V, if h : α.2.1 = v then
          (y₁ α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) +
        (∑ α : AKey V, if h : α.2.1 = v then
          (y₂ α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [add_mul]
    have h2 : (∑ α : AKey V, if h : α.1 = v then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) •
            ((y₁ α j).1 + (y₂ α j).1) else 0) =
        (∑ α : AKey V, if h : α.1 = v then
          ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
            arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y₁ α j).1 else 0) +
        (∑ α : AKey V, if h : α.1 = v then
          ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
            arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y₂ α j).1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by
        split_ifs
        · simp only [smul_add, Finset.sum_add_distrib]
        · simp
    rw [h1, h2]
    change (_ + _) - (_ + _) = (_ - _) + (_ - _)
    abel
  map_smul' r y := by
    ext v i
    change (∑ α : AKey V, if h : α.2.1 = v then
        (r * (y α (finCastWeight K V h.symm i)).1) * aElem K α.2.2 else 0) -
      (∑ α : AKey V, if h : α.1 = v then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (r * (y α j).1) else 0) =
      r * ((∑ α : AKey V, if h : α.2.1 = v then
          (y α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) -
       (∑ α : AKey V, if h : α.1 = v then
          ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
            arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y α j).1 else 0))
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp [mul_assoc]
    · refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      · simp
noncomputable def mkModP0 {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (v : V) (i : Fin (Module.finrank K (weightSpace K V (M := M) v))) :
    PA K V →ₗ[PA K V] ModP0 K V M where
  toFun a v' i' :=
    if h : v' = v then
      if finCastWeight K V h i' = i then ⟨a * idemp K v', ⟨a, rfl⟩⟩ else 0
    else 0
  map_add' a b := by
    ext v' i'
    by_cases h1 : v' = v
    · by_cases h2 : finCastWeight K V h1 i' = i <;> simp [h1, h2, add_mul]
    · simp [h1]
  map_smul' r a := by
    ext v' i'
    by_cases h1 : v' = v
    · by_cases h2 : finCastWeight K V h1 i' = i <;> simp [h1, h2, mul_assoc]
    · simp [h1]
noncomputable def mkModP1 [∀ u v : V, DecidableEq (u ⟶ v)]
    {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (α : AKey V) (j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1))) :
    PA K V →ₗ[PA K V] ModP1 K V M where
  toFun a β k :=
    if h : β = α then
      if finCastWeight K V (congrArg (fun g : AKey V => g.2.1) h) k = j then
        ⟨a * idemp K β.1, ⟨a, rfl⟩⟩
      else 0
    else 0
  map_add' a b := by
    ext β k
    by_cases h1 : β = α
    · by_cases h2 : finCastWeight K V (congrArg (fun g : AKey V => g.2.1) h1) k = j <;>
        simp [h1, h2, add_mul]
    · simp [h1]
  map_smul' r a := by
    ext β k
    by_cases h1 : β = α
    · by_cases h2 : finCastWeight K V (congrArg (fun g : AKey V => g.2.1) h1) k = j <;>
        simp [h1, h2, mul_assoc]
    · simp [h1]
noncomputable def modP0Basis {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    {x v : V} (r : Path x v)
    (i : Fin (Module.finrank K (weightSpace K V (M := M) v))) : ModP0 K V M :=
  mkModP0 K V v i (single r 1)
noncomputable def modP1Basis [∀ u v : V, DecidableEq (u ⟶ v)]
    {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    {x u v : V} (a : u ⟶ v) (r : Path x u)
    (j : Fin (Module.finrank K (weightSpace K V (M := M) v))) : ModP1 K V M :=
  mkModP1 K V ⟨u, v, a⟩ j (single r 1)
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem mkModP0_apply_same {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (v : V) (i : Fin (Module.finrank K (weightSpace K V (M := M) v))) (a : PA K V) :
    (mkModP0 K V (M := M) v i a v i).1 = a * idemp K v := by
  simp [mkModP0, finCastWeight]
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem mkModP1_apply_same [∀ u v : V, DecidableEq (u ⟶ v)]
    {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (α : AKey V) (j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)))
    (a : PA K V) :
    (mkModP1 K V (M := M) α j a α j).1 = a * idemp K α.1 := by
  simp [mkModP1, finCastWeight]
noncomputable def modSection {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    M →ₗ[K] ModP0 K V M where
  toFun m v i :=
    ⟨((weightBasis K V (M := M) v).repr ⟨idemp K v • m, by
        change idemp K v • (idemp K v • m) = idemp K v • m
        rw [smul_smul, idemp_mul_self]⟩ i) • idemp K v,
     ⟨((weightBasis K V (M := M) v).repr ⟨idemp K v • m, by
        change idemp K v • (idemp K v • m) = idemp K v • m
        rw [smul_smul, idemp_mul_self]⟩ i) • idemp K v, by
        change (_ • idemp K v) * idemp K v = _ • idemp K v
        rw [smul_mul_assoc]
        congr 1
        exact idemp_mul_self (K := K) v⟩⟩
  map_add' m₁ m₂ := by
    ext v i
    have hadd : (⟨idemp K v • (m₁ + m₂), by
        change idemp K v • (idemp K v • (m₁ + m₂)) = idemp K v • (m₁ + m₂)
        rw [smul_smul, idemp_mul_self]⟩ : weightSpace K V (M := M) v) =
        ⟨idemp K v • m₁, by
          change idemp K v • (idemp K v • m₁) = idemp K v • m₁
          rw [smul_smul, idemp_mul_self]⟩ +
        ⟨idemp K v • m₂, by
          change idemp K v • (idemp K v • m₂) = idemp K v • m₂
          rw [smul_smul, idemp_mul_self]⟩ := Subtype.ext (smul_add _ _ _)
    change (((weightBasis K V (M := M) v).repr _ i) • idemp K v) =
      (((weightBasis K V (M := M) v).repr _ i) • idemp K v) +
      (((weightBasis K V (M := M) v).repr _ i) • idemp K v)
    rw [hadd, map_add, Finsupp.add_apply, add_smul]
  map_smul' c m := by
    ext v i
    have hsm : (⟨idemp K v • (c • m), by
        change idemp K v • (idemp K v • (c • m)) = idemp K v • (c • m)
        rw [smul_smul, idemp_mul_self]⟩ : weightSpace K V (M := M) v) =
        c • ⟨idemp K v • m, by
          change idemp K v • (idemp K v • m) = idemp K v • m
          rw [smul_smul, idemp_mul_self]⟩ := Subtype.ext (by
      change idemp K v • (c • m) = c • (idemp K v • m)
      have hcm : c • m = (c • (1 : PA K V)) • m := by symm; rw [smul_assoc, one_smul]
      rw [hcm, smul_smul, mul_smul_comm, mul_one, smul_assoc])
    change (((weightBasis K V (M := M) v).repr _ i) • idemp K v) =
      c • (((weightBasis K V (M := M) v).repr _ i) • idemp K v)
    rw [hsm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem modMu_modSection {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] (m : M) :
    modMu K V (modSection K V m) = m := by
  change ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
    (((weightBasis K V (M := M) v).repr ⟨idemp K v • m, _⟩ i) • idemp K v) •
      (weightBasis K V (M := M) v i).1 = m
  have hv : ∀ v : V,
      ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
        (((weightBasis K V (M := M) v).repr ⟨idemp K v • m, by
            change idemp K v • (idemp K v • m) = idemp K v • m
            rw [smul_smul, idemp_mul_self]⟩ i) • idemp K v) •
          (weightBasis K V (M := M) v i).1 = idemp K v • m := by
    intro v
    have hterm : ∀ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
        (((weightBasis K V (M := M) v).repr ⟨idemp K v • m, by
            change idemp K v • (idemp K v • m) = idemp K v • m
            rw [smul_smul, idemp_mul_self]⟩ i) • idemp K v) •
          (weightBasis K V (M := M) v i).1 =
        ((weightBasis K V (M := M) v).repr ⟨idemp K v • m, by
            change idemp K v • (idemp K v • m) = idemp K v • m
            rw [smul_smul, idemp_mul_self]⟩ i) • (weightBasis K V (M := M) v i).1 := by
      intro i
      rw [smul_assoc, (weightBasis K V (M := M) v i).2]
    simp_rw [hterm]
    have hsum := congrArg Subtype.val ((weightBasis K V (M := M) v).sum_repr ⟨idemp K v • m, by
      change idemp K v • (idemp K v • m) = idemp K v • m
      rw [smul_smul, idemp_mul_self]⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at hsum
    exact hsum
  simp_rw [hv, ← Finset.sum_smul, sum_idemp, one_smul]
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem modMu_surjective {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    Function.Surjective (modMu K V (M := M)) :=
  fun m => ⟨modSection K V m, modMu_modSection K V m⟩
theorem modMu_comp_modD {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    (modMu K V (M := M)).comp (modD K V (M := M)) = 0 := by
  ext y
  change ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
    ((∑ α : AKey V, if h : α.2.1 = v then
        (y α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) -
     (∑ α : AKey V, if h : α.1 = v then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y α j).1 else 0)) •
      (weightBasis K V (M := M) v i).1 = 0
  simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have hL : (∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
      (∑ α : AKey V, if h : α.2.1 = v then
        (y α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) •
        (weightBasis K V (M := M) v i).1) =
      ∑ α : AKey V, ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
        ((y α j).1 * aElem K α.2.2) • (weightBasis K V (M := M) α.2.1 j).1 := by
    simp_rw [Finset.sum_smul]
    have hswap : ∀ v : V,
        (∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
          ∑ α : AKey V, (if h : α.2.1 = v then
            (y α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) •
            (weightBasis K V (M := M) v i).1) =
        ∑ α : AKey V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
          (if h : α.2.1 = v then
            (y α (finCastWeight K V h.symm i)).1 * aElem K α.2.2 else 0) •
            (weightBasis K V (M := M) v i).1 := fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α.2.1]
    · simp [finCastWeight]
    · intro v _ hv
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dif_neg (Ne.symm hv), zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : (∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
      (∑ α : AKey V, if h : α.1 = v then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y α j).1 else 0) •
        (weightBasis K V (M := M) v i).1) =
      ∑ α : AKey V, ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
        ((y α j).1 * aElem K α.2.2) • (weightBasis K V (M := M) α.2.1 j).1 := by
    simp_rw [Finset.sum_smul]
    have hswap : ∀ v : V,
        (∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
          ∑ α : AKey V, (if h : α.1 = v then
            ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
              arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y α j).1 else 0) •
            (weightBasis K V (M := M) v i).1) =
        ∑ α : AKey V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
          (if h : α.1 = v then
            ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
              arrowCoeff K V (M := M) α j (finCastWeight K V h.symm i) • (y α j).1 else 0) •
            (weightBasis K V (M := M) v i).1 := fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α.1]
    · simp only [dif_pos rfl, finCastWeight, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul, arrowElem_smul_weightBasis, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_assoc, smul_comm]
    · intro v _ hv
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dif_neg (Ne.symm hv), zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL, hR]
theorem modD_modP1Basis [∀ u v : V, DecidableEq (u ⟶ v)]
    {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    {x u v : V} (a : u ⟶ v) (r : Path x u)
    (j : Fin (Module.finrank K (weightSpace K V (M := M) v))) :
    modD K V (modP1Basis K V (M := M) a r j) =
      modP0Basis K V (M := M) (r.cons a) j -
      ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) u)),
        arrowCoeff K V (M := M) ⟨u, v, a⟩ j i • modP0Basis K V (M := M) r i := by
  ext w k
  have hbasis_mul : single r (1 : K) * idemp K u = single r (1 : K) := by
    rw [single_mul_idemp, if_pos rfl]
  have hcons : single r (1 : K) * aElem K a = single (r.cons a) (1 : K) := by
    unfold aElem
    rw [single_mul_single_eq, one_mul]; rfl
  have hsum1 : (∑ α : AKey V, if h : α.2.1 = w then
      (modP1Basis K V (M := M) a r j α (finCastWeight K V h.symm k)).1 * aElem K α.2.2 else 0) =
      (modP0Basis K V (M := M) (r.cons a) j w k).1 := by
    rw [Finset.sum_eq_single (⟨u, v, a⟩ : AKey V)]
    · by_cases hw : v = w
      · subst w
        rw [dif_pos rfl]
        by_cases hkj : k = j
        · subst k
          change (mkModP1 K V (M := M) ⟨u, v, a⟩ j (single r 1) ⟨u, v, a⟩ j).1 *
              aElem K a =
            (mkModP0 K V (M := M) v j (single (r.cons a) 1) v j).1
          rw [mkModP1_apply_same, mkModP0_apply_same, hbasis_mul, hcons, single_mul_idemp, if_pos rfl]
        · simp [modP1Basis, modP0Basis, mkModP1, mkModP0, finCastWeight, hkj]
      · rw [dif_neg hw]
        simp [modP0Basis, mkModP0, Ne.symm hw]
    · intro α _ hα
      split_ifs with hw
      · simp [modP1Basis, mkModP1, hα]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum2 : (∑ α : AKey V, if h : α.1 = w then
      ∑ j' : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
        arrowCoeff K V (M := M) α j' (finCastWeight K V h.symm k) •
          (modP1Basis K V (M := M) a r j α j').1 else 0) =
      (∑ i : Fin (Module.finrank K (weightSpace K V (M := M) u)),
        arrowCoeff K V (M := M) ⟨u, v, a⟩ j i • modP0Basis K V (M := M) r i) w k := by
    rw [Finset.sum_eq_single (⟨u, v, a⟩ : AKey V)]
    · simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum]
      by_cases hw : u = w
      · subst hw
        rw [dif_pos rfl, Finset.sum_eq_single j, Finset.sum_eq_single k]
        · simp [modP1Basis, modP0Basis, mkModP1, mkModP0, finCastWeight, hbasis_mul]
        · intro i _ hik
          simp [modP0Basis, mkModP0, finCastWeight, Ne.symm hik]
        · intro h; exact (h (Finset.mem_univ k)).elim
        · intro j' _ hj'
          simp [modP1Basis, mkModP1, finCastWeight, hj']
        · intro h; exact (h (Finset.mem_univ j)).elim
      · rw [dif_neg hw]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [modP0Basis, mkModP0, Ne.symm hw]
    · intro α _ hα
      split_ifs with hw
      · refine Finset.sum_eq_zero fun j' _ => ?_
        simp [modP1Basis, mkModP1, hα]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  change (∑ α : AKey V, _) - (∑ α : AKey V, _) = _ - _
  rw [hsum1, hsum2]
noncomputable def modHElem [∀ u v : V, DecidableEq (u ⟶ v)]
    {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    ∀ {x v : V} (_r : Path x v),
      Fin (Module.finrank K (weightSpace K V (M := M) v)) → ModP1 K V M
  | _, _, .nil, _ => 0
  | _, _, .cons r a, i =>
      modP1Basis K V (M := M) a r i +
      ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) _)),
        arrowCoeff K V (M := M) ⟨_, _, a⟩ i j • modHElem r j
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem modSection_weightBasis {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M]
    (v : V) (i : Fin (Module.finrank K (weightSpace K V (M := M) v))) :
    modSection K V (weightBasis K V (M := M) v i).1 =
      modP0Basis K V (M := M) (Path.nil : Path v v) i := by
  ext w k
  by_cases hw : w = v
  · subst hw
    have hid : (⟨idemp K w • (weightBasis K V (M := M) w i).1, by
        change idemp K w • (idemp K w • (weightBasis K V (M := M) w i).1) = _
        rw [smul_smul, idemp_mul_self]⟩ : weightSpace K V (M := M) w) =
        weightBasis K V (M := M) w i := Subtype.ext (weightBasis K V (M := M) w i).2
    change ((weightBasis K V (M := M) w).repr _ k) • idemp K w = _
    rw [hid, Module.Basis.repr_self]
    by_cases hki : k = i
    · subst hki
      rw [Finsupp.single_eq_same, one_smul]
      change idemp K w = (mkModP0 K V (M := M) w k (single Path.nil 1) w k).1
      rw [mkModP0_apply_same]
      exact (idemp_mul_self (K := K) w).symm
    · simp [modP0Basis, mkModP0, finCastWeight, hki]
  · have hzero : idemp K w • (weightBasis K V (M := M) v i).1 = 0 := by
      have h1 := (weightBasis K V (M := M) v i).2
      change idemp K v • (weightBasis K V (M := M) v i).1 = _ at h1
      rw [← h1, smul_smul, idemp_mul_idemp, if_neg hw, zero_smul]
    have hsub : (⟨idemp K w • (weightBasis K V (M := M) v i).1, by
        change idemp K w • (idemp K w • (weightBasis K V (M := M) v i).1) = _
        rw [smul_smul, idemp_mul_self]⟩ : weightSpace K V (M := M) w) = 0 := Subtype.ext hzero
    change ((weightBasis K V (M := M) w).repr _ k) • idemp K w = _
    rw [hsub, map_zero, Finsupp.zero_apply, zero_smul]
    simp [modP0Basis, mkModP0, hw]
theorem modD_modHElem [∀ u v : V, DecidableEq (u ⟶ v)]
    {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    ∀ {x v : V} (r : Path x v)
      (i : Fin (Module.finrank K (weightSpace K V (M := M) v))),
      modD K V (modHElem K V (M := M) r i) =
        modP0Basis K V (M := M) r i -
        modSection K V (single r (1 : K) • (weightBasis K V (M := M) v i).1)
  | x, _, .nil, i => by
    have hnil : single (Path.nil : Path x x) (1 : K) •
        (weightBasis K V (M := M) x i).1 = (weightBasis K V (M := M) x i).1 :=
      (weightBasis K V (M := M) x i).2
    rw [modHElem, map_zero, hnil, modSection_weightBasis, sub_self]
  | x, v, .cons (b := u) r a, i => by
    have hcons : single (r.cons a) (1 : K) =
        single r (1 : K) * aElem K a := by
      unfold aElem; rw [single_mul_single_eq, one_mul]; rfl
    rw [modHElem, map_add, modD_modP1Basis, map_sum]
    have hsum : (∑ j : Fin (Module.finrank K (weightSpace K V (M := M) u)),
        modD K V (arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • modHElem K V (M := M) r j)) =
        (∑ j : Fin (Module.finrank K (weightSpace K V (M := M) u)),
          arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • modP0Basis K V (M := M) r j) -
        modSection K V (single (r.cons a) (1 : K) • (weightBasis K V (M := M) v i).1) := by
      have hterm : ∀ j : Fin (Module.finrank K (weightSpace K V (M := M) u)),
          modD K V (arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • modHElem K V (M := M) r j) =
          arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • modP0Basis K V (M := M) r j -
          arrowCoeff K V (M := M) ⟨u, v, a⟩ i j •
            modSection K V (single r (1 : K) • (weightBasis K V (M := M) u j).1) := by
        intro j
        rw [LinearMap.map_smul_of_tower, modD_modHElem]
        ext z k; exact smul_sub _ _ _
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      rw [hcons, mul_smul, arrowElem_smul_weightBasis K V (α := ⟨u, v, a⟩) (j := i),
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcomm : single r (1 : K) •
          (arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • (weightBasis K V (M := M) u j).1) =
          arrowCoeff K V (M := M) ⟨u, v, a⟩ i j •
            (single r (1 : K) • (weightBasis K V (M := M) u j).1) := by
        have h1 : arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • (weightBasis K V (M := M) u j).1 =
            (arrowCoeff K V (M := M) ⟨u, v, a⟩ i j • (1 : PA K V)) •
              (weightBasis K V (M := M) u j).1 := by
          symm; rw [smul_assoc, one_smul]
        rw [h1, smul_smul, mul_smul_comm, mul_one, smul_assoc]
      rw [hcomm, (modSection K V).map_smul]
    rw [hsum]
    abel
theorem range_modD_eq_ker_modMu {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    LinearMap.range (modD K V (M := M)) = LinearMap.ker (modMu K V (M := M)) := by
  classical
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (modMu_comp_modD K V (M := M)) y
  · intro hx
    rw [LinearMap.mem_ker] at hx
    have hx_eq : x = ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
        ∑ p ∈ (x v i).1.toFinsupp.support,
          if h : p.2.1 = v then
            ((x v i).1.toFinsupp p) • modP0Basis K V (M := M) (pathCastRight h p.2.2) i
          else 0 := by
      ext w k
      simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single k]
        · have hxw : (x w k).1 * idemp K w = (x w k).1 :=
            (mem_projIdemp_iff (idemp_mul_self (K := K) w)).mp (x w k).2
          conv_lhs => rw [← hxw, sum_single_eq (x w k).1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [single_mul_idemp]
          split_ifs with hp
          · rcases p with ⟨u, v', q⟩
            dsimp at hp; subst v'
            change single q ((x w k).1.toFinsupp ⟨u, w, q⟩) =
              ((x w k).1.toFinsupp ⟨u, w, q⟩) • (modP0Basis K V (M := M) q k w k).1
            simp only [modP0Basis, mkModP0, finCastWeight, LinearMap.coe_mk, AddHom.coe_mk,
              ↓reduceDIte, ↓reduceIte, single_mul_idemp, smul_single, mul_one]
          · rfl
        · intro i _ hik
          refine Finset.sum_eq_zero fun p _ => ?_
          split_ifs
          · simp [modP0Basis, mkModP0, finCastWeight, Ne.symm hik]
          · rfl
        · intro h; exact (h (Finset.mem_univ k)).elim
      · intro v _ hvw
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => ?_
        split_ifs
        · simp [modP0Basis, mkModP0, Ne.symm hvw]
        · rfl
      · intro h; exact (h (Finset.mem_univ w)).elim
    let y : ModP1 K V M :=
      ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
        ∑ p ∈ (x v i).1.toFinsupp.support,
          if h : p.2.1 = v then
            ((x v i).1.toFinsupp p) • modHElem K V (M := M) (pathCastRight h p.2.2) i
          else 0
    refine ⟨y, ?_⟩
    have hdy : modD K V y = x - modSection K V (modMu K V x) := by
      have hdy1 : modD K V y =
          ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
            ∑ p ∈ (x v i).1.toFinsupp.support,
              if h : p.2.1 = v then
                ((x v i).1.toFinsupp p) •
                  (modP0Basis K V (M := M) (pathCastRight h p.2.2) i -
                   modSection K V (single (pathCastRight h p.2.2) (1 : K) •
                     (weightBasis K V (M := M) v i).1))
              else 0 := by
        simp only [y, map_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun p _ => ?_
        split_ifs with h
        · rw [LinearMap.map_smul_of_tower, modD_modHElem]
        · exact map_zero _
      rw [hdy1]
      have hsplit : (∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
          ∑ p ∈ (x v i).1.toFinsupp.support,
            if h : p.2.1 = v then
              ((x v i).1.toFinsupp p) •
                (modP0Basis K V (M := M) (pathCastRight h p.2.2) i -
                 modSection K V (single (pathCastRight h p.2.2) (1 : K) •
                   (weightBasis K V (M := M) v i).1))
            else 0) =
          (∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
            ∑ p ∈ (x v i).1.toFinsupp.support,
              if h : p.2.1 = v then
                ((x v i).1.toFinsupp p) • modP0Basis K V (M := M) (pathCastRight h p.2.2) i
              else 0) -
          (∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
            ∑ p ∈ (x v i).1.toFinsupp.support,
              if h : p.2.1 = v then
                ((x v i).1.toFinsupp p) •
                  modSection K V (single (pathCastRight h p.2.2) (1 : K) •
                    (weightBasis K V (M := M) v i).1)
              else 0) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun p _ => ?_
        split_ifs
        · ext z l; exact smul_sub _ _ _
        · rw [sub_self]
      rw [hsplit, ← hx_eq]
      congr 1
      have hmu : modMu K V x =
          ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
            ∑ p ∈ (x v i).1.toFinsupp.support,
              if h : p.2.1 = v then
                ((x v i).1.toFinsupp p) •
                  (single (pathCastRight h p.2.2) (1 : K) •
                    (weightBasis K V (M := M) v i).1)
              else 0 := by
        change ∑ v : V, ∑ i : Fin (Module.finrank K (weightSpace K V (M := M) v)),
          (x v i).1 • (weightBasis K V (M := M) v i).1 = _
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
        have hxv : (x v i).1 * idemp K v = (x v i).1 :=
          (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp (x v i).2
        conv_lhs => rw [← hxv, sum_single_eq (x v i).1, Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [single_mul_idemp]
        split_ifs with hp
        · rcases p with ⟨u, v', q⟩
          dsimp at hp; subst v'
          change single q ((x v i).1.toFinsupp ⟨u, v, q⟩) • _ = _
          have hsq : single q ((x v i).1.toFinsupp ⟨u, v, q⟩) =
              ((x v i).1.toFinsupp ⟨u, v, q⟩) • single q (1 : K) := by
            rw [smul_single, mul_one]
          rw [hsq, smul_assoc]
          rfl
        · exact zero_smul _ _
      rw [hmu, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · exact ((modSection K V).map_smul ((x v i).1.toFinsupp p) _).symm
      · exact (map_zero (modSection K V)).symm
    rw [hdy, hx, map_zero, sub_zero]
theorem modD_injective {M : Type} [AddCommGroup M] [Module (PA K V) M]
    [Module K M] [IsScalarTower K (PA K V) M] [FiniteDimensional K M] :
    Function.Injective (modD K V (M := M)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hne
  let S : Finset (Σ (α : AKey V)
      (_ : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1))), PathKey V) :=
    Finset.univ.biUnion fun α : AKey V =>
      Finset.univ.biUnion fun j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)) =>
        (y α j).1.toFinsupp.support.map
          ⟨fun p => ⟨α, j, p⟩, fun _ _ h => by cases h; rfl⟩
  have hS : S.Nonempty := by
    have hex : ∃ (α : AKey V)
        (j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1))), (y α j).1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext α j
      exact hall α j
    rcases hex with ⟨α, j, hαj⟩
    have hsupp : (y α j).1.toFinsupp.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact hαj (pathAlgebra_ext h0)
    rcases hsupp with ⟨p, hp⟩
    exact ⟨⟨α, j, p⟩, Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩⟩⟩⟩
  obtain ⟨⟨α₀, j₀, p₀⟩, hmem₀, hmax⟩ := Finset.exists_max_image S (fun t => t.2.2.2.2.length) hS
  have hp₀_supp : p₀ ∈ (y α₀ j₀).1.toFinsupp.support := by
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map] at hmem₀
    rcases hmem₀ with ⟨α', j', p', hp', heq⟩
    cases heq
    exact hp'
  have hp₀_ne : (y α₀ j₀).1.toFinsupp p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀_supp
  have hle_max : ∀ (α : AKey V)
      (j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1))) (p : PathKey V),
      (y α j).1.toFinsupp p ≠ 0 → p.2.2.length ≤ p₀.2.2.length := by
    intro α j p hp
    exact hmax ⟨α, j, p⟩ (Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_map.mpr ⟨p, Finsupp.mem_support_iff.mpr hp, rfl⟩⟩⟩)
  have hp₀_end : p₀.2.1 = α₀.1 := by
    have hmul : (y α₀ j₀).1 * idemp K α₀.1 = (y α₀ j₀).1 :=
      (mem_projIdemp_iff (idemp_mul_self (K := K) α₀.1)).mp (y α₀ j₀).2
    by_contra hne_end
    apply hp₀_ne
    rw [← hmul, sum_single_eq (y α₀ j₀).1, Finset.sum_mul]
    change ((paEquiv K V) (∑ r ∈ (y α₀ j₀).1.toFinsupp.support, _)) p₀ = 0
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [single_mul_idemp]
    split_ifs with hr
    · change (single r.2.2 _).toFinsupp p₀ = 0
      rw [toFinsupp_single, Finsupp.single_eq_of_ne]
      intro h; exact hne_end (by rw [h]; exact hr)
    · rfl
  rcases p₀ with ⟨u₀, v₀, q₀⟩
  dsimp at hp₀_end; subst hp₀_end
  let k₀ : PathKey V := ⟨u₀, α₀.2.1, q₀.cons α₀.2.2⟩
  have hzero : ((modD K V y α₀.2.1 j₀).1).toFinsupp k₀ = 0 := by
    rw [hy]; rfl
  have hterm1 : (∑ α : AKey V, if h : α.2.1 = α₀.2.1 then
      (y α (finCastWeight K V h.symm j₀)).1 * aElem K α.2.2 else 0).toFinsupp k₀ =
      (y α₀ j₀).1.toFinsupp ⟨u₀, α₀.1, q₀⟩ := by
    change ((paEquiv K V) (∑ α : AKey V, _)) k₀ = _
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single α₀]
    · rw [dif_pos rfl]
      change ((y α₀ j₀).1 * aElem K α₀.2.2).toFinsupp k₀ = _
      conv_lhs => rw [sum_single_eq (y α₀ j₀).1, Finset.sum_mul]
      change ((paEquiv K V) (∑ r ∈ (y α₀ j₀).1.toFinsupp.support, _)) k₀ = _
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (⟨u₀, α₀.1, q₀⟩ : PathKey V)]
      · unfold aElem
        rw [single_mul_single_eq, mul_one]
        change (single (q₀.cons α₀.2.2) _).toFinsupp k₀ = _
        rw [toFinsupp_single, Finsupp.single_eq_same]
      · intro r _ hr
        unfold aElem
        rcases r with ⟨ur, vr, pr⟩
        by_cases hvr : vr = α₀.1
        · subst hvr
          rw [single_mul_single_eq, mul_one]
          change (single (pr.cons α₀.2.2) _).toFinsupp k₀ = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro heq
          apply hr
          unfold k₀ at heq
          cases heq
          rfl
        · rw [single_mul_single, dif_neg hvr]
          rfl
      · intro hnot; exact (hnot hp₀_supp).elim
    · intro α _ hα
      split_ifs with h
      · change ((y α (finCastWeight K V h.symm j₀)).1 * aElem K α.2.2).toFinsupp k₀ = 0
        rw [sum_single_eq (y α (finCastWeight K V h.symm j₀)).1, Finset.sum_mul]
        change ((paEquiv K V) (∑ r ∈ _, _)) k₀ = 0
        rw [map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        unfold aElem
        rcases r with ⟨ur, vr, pr⟩
        by_cases hvr : vr = α.1
        · subst hvr
          rw [single_mul_single_eq, mul_one]
          change (single (pr.cons α.2.2) _).toFinsupp k₀ = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro heq
          apply hα
          rcases α with ⟨a1, a2, ar⟩
          rcases α₀ with ⟨b1, b2, br⟩
          dsimp at h
          subst h
          unfold k₀ at heq
          cases heq
          rfl
        · rw [single_mul_single, dif_neg hvr]
          rfl
      · rfl
    · intro h; exact (h (Finset.mem_univ α₀)).elim
  have hterm2 : (∑ α : AKey V, if h : α.1 = α₀.2.1 then
      ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
        arrowCoeff K V (M := M) α j (finCastWeight K V h.symm j₀) • (y α j).1 else 0).toFinsupp k₀ = 0 := by
    change ((paEquiv K V) (∑ α : AKey V, _)) k₀ = 0
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h
    · rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      change arrowCoeff K V (M := M) α j (finCastWeight K V h.symm j₀) * (y α j).1.toFinsupp k₀ = 0
      have hk0 : (y α j).1.toFinsupp k₀ = 0 := by
        by_contra hne0
        have hle := hle_max α j k₀ hne0
        simp only [k₀, Path.length_cons] at hle
        omega
      rw [hk0, mul_zero]
    · rfl
  change (((∑ α : AKey V, if h : α.2.1 = α₀.2.1 then
      (y α (finCastWeight K V h.symm j₀)).1 * aElem K α.2.2 else 0) -
    (∑ α : AKey V, if h : α.1 = α₀.2.1 then
      ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
        arrowCoeff K V (M := M) α j (finCastWeight K V h.symm j₀) • (y α j).1 else 0)) :
      PA K V).toFinsupp k₀ = 0 at hzero
  have hsub : ((∑ α : AKey V, if h : α.2.1 = α₀.2.1 then
      (y α (finCastWeight K V h.symm j₀)).1 * aElem K α.2.2 else 0) -
    (∑ α : AKey V, if h : α.1 = α₀.2.1 then
      ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
        arrowCoeff K V (M := M) α j (finCastWeight K V h.symm j₀) • (y α j).1 else 0)).toFinsupp k₀ =
      (∑ α : AKey V, if h : α.2.1 = α₀.2.1 then
        (y α (finCastWeight K V h.symm j₀)).1 * aElem K α.2.2 else 0).toFinsupp k₀ -
      (∑ α : AKey V, if h : α.1 = α₀.2.1 then
        ∑ j : Fin (Module.finrank K (weightSpace K V (M := M) α.2.1)),
          arrowCoeff K V (M := M) α j (finCastWeight K V h.symm j₀) • (y α j).1 else 0).toFinsupp k₀ := rfl
  rw [hsub, hterm1, hterm2, sub_zero] at hzero
  exact hp₀_ne hzero
theorem hereditary_pathAlgebra (hacyc : IsAcyclic V)
    (L : Submodule (PA K V) (PA K V)) :
    Module.Projective (PA K V) L := by
  have _ : FiniteDimensional K (PA K V) := finiteDimensional_pathAlgebra hacyc
  let M := PA K V ⧸ L
  have _ : FiniteDimensional K M := inferInstance
  have _ : Module.Projective (PA K V) (ModP0 K V M) := projective_modP0 K V
  have _ : Module.Projective (PA K V) (ModP1 K V M) := projective_modP1 K V
  have hkerP : Module.Projective (PA K V) (LinearMap.ker (modMu K V (M := M))) := by
    let e1 : ModP1 K V M ≃ₗ[PA K V] LinearMap.range (modD K V (M := M)) :=
      LinearEquiv.ofInjective (modD K V (M := M)) (modD_injective K V)
    let e2 : LinearMap.range (modD K V (M := M)) ≃ₗ[PA K V]
        LinearMap.ker (modMu K V (M := M)) :=
      LinearEquiv.ofEq _ _ (range_modD_eq_ker_modMu K V)
    exact Module.Projective.of_equiv (e1.trans e2)
  have hkerL : Module.Projective (PA K V) (LinearMap.ker (Submodule.mkQ L)) :=
    projective_ker_of_surj (Submodule.mkQ L) (modMu K V (M := M))
      (Submodule.mkQ_surjective L) (modMu_surjective K V) hkerP
  let eL : LinearMap.ker (Submodule.mkQ L) ≃ₗ[PA K V] L :=
    LinearEquiv.ofEq _ _ (Submodule.ker_mkQ L)
  exact Module.Projective.of_equiv eL
end StandardModuleResolution
section ProjAndKS
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
theorem idemp_mul_idemp_eq_smul (hacyc : IsAcyclic V) (v : V) (a : PA K V) :
    idemp K v * a * idemp K v = a.toFinsupp ⟨v, v, Path.nil⟩ • idemp K v := by
  classical
  conv_lhs => rw [sum_single_eq a, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single (⟨v, v, Path.nil⟩ : PathKey V)]
  · rw [idemp_mul_single, if_pos rfl, single_mul_idemp, if_pos rfl]
    unfold idemp
    rw [smul_single, mul_one]
  · intro k _ hkne
    rw [idemp_mul_single]
    split_ifs with hk1
    · rw [single_mul_idemp]
      split_ifs with hk2
      · rcases k with ⟨u₁, u₂, p⟩
        dsimp at hk1 hk2; subst hk1; subst hk2
        have hlen : p.length = 0 := hacyc _ p
        cases p with
        | nil => exact (hkne rfl).elim
        | cons _ _ => simp at hlen
      · rfl
    · exact zero_mul _
  · intro hnot
    have h0 : a.toFinsupp ⟨v, v, Path.nil⟩ = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    rw [h0]
    change idemp K v * single (Path.nil : Path v v) (0 : K) * idemp K v = 0
    rw [single_zero, mul_zero, zero_mul]
theorem projIdemp_end_eq_smul_id (hacyc : IsAcyclic V) (v : V)
    (F : ProjIdemp (PA K V) (idemp K v) →ₗ[PA K V]
         ProjIdemp (PA K V) (idemp K v)) :
    ∃ c : K, ∀ x, F x = algebraMap K (PA K V) c • x := by
  let ev : ProjIdemp (PA K V) (idemp K v) :=
    projIdempGen (idemp_mul_self (K := K) v)
  let c : K := (F ev).1.toFinsupp ⟨v, v, Path.nil⟩
  refine ⟨c, fun x => ?_⟩
  have hev_left : idemp K v * (F ev).1 = (F ev).1 := by
    have hsm : idemp K v • ev = ev := Subtype.ext (idemp_mul_self (K := K) v)
    have hF := congrArg Subtype.val (F.map_smul (idemp K v) ev)
    rw [hsm] at hF
    exact hF.symm
  have hev_right : (F ev).1 * idemp K v = (F ev).1 :=
    (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp (F ev).2
  have hFev : (F ev).1 = c • idemp K v := by
    calc (F ev).1 = idemp K v * (F ev).1 * idemp K v := by rw [hev_left, hev_right]
    _ = c • idemp K v := idemp_mul_idemp_eq_smul K V hacyc v (F ev).1
  have hx_eq : x = x.1 • ev :=
    Subtype.ext ((mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp x.2).symm
  apply Subtype.ext
  conv_lhs => rw [hx_eq, F.map_smul]
  change x.1 * (F ev).1 = algebraMap K (PA K V) c * x.1
  rw [hFev, mul_smul_comm, (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp x.2,
    Algebra.smul_def]
omit [DecidableEq V] in
theorem projIdemp_exists_ne_zero (v : V) :
    ∃ x : ProjIdemp (PA K V) (idemp K v), x ≠ 0 := by
  refine ⟨projIdempGen (idemp_mul_self (K := K) v), ?_⟩
  intro h0
  have h1 : (idemp K v : PA K V) = 0 := congrArg Subtype.val h0
  have h2 : (idemp K v : PA K V).toFinsupp ⟨v, v, Path.nil⟩ = 0 := by
    rw [h1]; rfl
  unfold idemp at h2
  rw [toFinsupp_single, Finsupp.single_eq_same] at h2
  exact one_ne_zero h2
theorem projIdemp_not_iso_of_ne {u v : V} (huv : u ≠ v) :
    IsEmpty (ProjIdemp (PA K V) (idemp K u) ≃ₗ[PA K V]
             ProjIdemp (PA K V) (idemp K v)) := by
  refine ⟨fun e => ?_⟩
  let eu : ProjIdemp (PA K V) (idemp K u) := projIdempGen (idemp_mul_self (K := K) u)
  let ev : ProjIdemp (PA K V) (idemp K v) := projIdempGen (idemp_mul_self (K := K) v)
  let a : PA K V := (e eu).1
  let b : PA K V := (e.symm ev).1
  have ha_left : idemp K u * a = a := by
    have hsm : idemp K u • eu = eu := Subtype.ext (idemp_mul_self (K := K) u)
    have h := congrArg Subtype.val (e.map_smul (idemp K u) eu)
    rw [hsm] at h
    exact h.symm
  have ha_right : a * idemp K v = a := (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp (e eu).2
  have hb_left : idemp K v * b = b := by
    have hsm : idemp K v • ev = ev := Subtype.ext (idemp_mul_self (K := K) v)
    have h := congrArg Subtype.val (e.symm.map_smul (idemp K v) ev)
    rw [hsm] at h
    exact h.symm
  have hb_right : b * idemp K u = b :=
    (mem_projIdemp_iff (idemp_mul_self (K := K) u)).mp (e.symm ev).2
  have hab : a * b = idemp K u := by
    have h1 : e eu = a • ev := Subtype.ext ha_right.symm
    have h2 : eu = e.symm (a • ev) := by rw [← h1, e.symm_apply_apply]
    rw [e.symm.map_smul] at h2
    exact (congrArg Subtype.val h2).symm
  have hmem_len1 : ∀ {x y : V} (z : PA K V), x ≠ y →
      idemp K x * z = z → z * idemp K y = z → z ∈ lenGe K V 1 := by
    intro x y z hxy hzl hzr p hp
    have hkey : z.toFinsupp p = (idemp K x * z * idemp K y).toFinsupp p := by rw [hzl, hzr]
    have hx_eq : p.1 = x ∧ p.2.1 = y := by
      by_contra hne
      apply hp
      rw [hkey, sum_single_eq z, Finset.mul_sum, Finset.sum_mul]
      change ((paEquiv K V) (∑ r ∈ z.toFinsupp.support, _)) p = 0
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [idemp_mul_single]
      split_ifs with hr1
      · rw [single_mul_idemp]
        split_ifs with hr2
        · change (single r.2.2 _).toFinsupp p = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro hpr
          apply hne
          rw [hpr]
          exact ⟨hr1.symm, hr2⟩
        · rfl
      · rw [zero_mul]; rfl
    rcases p with ⟨px, py, pp⟩
    dsimp at hx_eq
    rcases hx_eq with ⟨rfl, rfl⟩
    cases pp with
    | nil => exact (hxy rfl).elim
    | cons _ _ => simp
  have ha1 : a ∈ lenGe K V 1 := hmem_len1 a huv ha_left ha_right
  have hb1 : b ∈ lenGe K V 1 := hmem_len1 b huv.symm hb_left hb_right
  have heu2 : idemp K u ∈ lenGe K V 2 := by
    rw [← hab]
    exact mul_mem_lenGe ha1 hb1
  have hne0 : (idemp K u : PA K V).toFinsupp ⟨u, u, Path.nil⟩ ≠ 0 := by
    unfold idemp
    rw [toFinsupp_single, Finsupp.single_eq_same]
    exact one_ne_zero
  have hle := heu2 ⟨u, u, Path.nil⟩ hne0
  simp at hle
noncomputable def pathAlgebra_peirce_equiv :
    PA K V ≃ₗ[PA K V]
      ((v : V) → ProjIdemp (PA K V) (idemp K v)) where
  toFun a v := ⟨a * idemp K v, ⟨a, rfl⟩⟩
  invFun f := ∑ v : V, (f v).1
  left_inv a := by
    change ∑ v : V, a * idemp K v = a
    rw [← Finset.mul_sum, sum_idemp, mul_one]
  right_inv f := by
    funext u
    apply Subtype.ext
    change (∑ v : V, (f v).1) * idemp K u = (f u).1
    rw [Finset.sum_mul, Finset.sum_eq_single u]
    · exact (mem_projIdemp_iff (idemp_mul_self (K := K) u)).mp (f u).2
    · intro v _ hvu
      have hfv : (f v).1 * idemp K v = (f v).1 :=
        (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp (f v).2
      rw [← hfv, mul_assoc, idemp_mul_ne hvu, mul_zero]
    · intro h; exact (h (Finset.mem_univ u)).elim
  map_add' _ _ := by funext v; exact Subtype.ext (add_mul _ _ _)
  map_smul' _ _ := by funext v; exact Subtype.ext (mul_assoc _ _ _)
theorem local_krull_schmidt {K A V : Type} [Field K] [Ring A] [Algebra K A]
    [Fintype V] [DecidableEq V]
    {M N : V → Type}
    [∀ v, AddCommGroup (M v)] [∀ v, Module A (M v)]
    [∀ w, AddCommGroup (N w)] [∀ w, Module A (N w)]
    (hM_end : ∀ v (F : M v →ₗ[A] M v), ∃ c : K, ∀ x, F x = algebraMap K A c • x)
    (hM_ne : ∀ v, ∃ x : M v, x ≠ 0)
    (hM_dist : ∀ u v, u ≠ v → IsEmpty (M u ≃ₗ[A] M v))
    (hN_end : ∀ w (G : N w →ₗ[A] N w), ∃ c : K, ∀ y, G y = algebraMap K A c • y)
    (Φ : ((w : V) → N w) ≃ₗ[A] ((v : V) → M v)) :
    ∃ π : V ≃ V, ∀ w : V, Nonempty (N w ≃ₗ[A] M (π w)) := by
  classical
  let f : ∀ (v w : V), M v →ₗ[A] N w := fun v w =>
    (LinearMap.proj w).comp (Φ.symm.toLinearMap.comp (LinearMap.single A M v))
  let g : ∀ (v w : V), N w →ₗ[A] M v := fun v w =>
    (LinearMap.proj v).comp (Φ.toLinearMap.comp (LinearMap.single A N w))
  have hdecomp : ∀ (v : V) (x : M v), (∑ w : V, g v w (f v w x)) = x := by
    intro v x
    have hsum : (∑ w : V, LinearMap.single A N w (f v w x)) = Φ.symm (LinearMap.single A M v x) := by
      funext w
      rw [Finset.sum_apply, Finset.sum_eq_single w]
      · simp [f]
      · intro w' _ hw'; simp [Pi.single_eq_of_ne (Ne.symm hw')]
      · intro h; exact (h (Finset.mem_univ w)).elim
    have hΦ : Φ (∑ w : V, LinearMap.single A N w (f v w x)) = LinearMap.single A M v x := by
      rw [hsum, Φ.apply_symm_apply]
    have hv := congrFun hΦ v
    rw [map_sum, Finset.sum_apply] at hv
    simpa [g] using hv
  have hex : ∀ v : V, ∃ w : V, Nonempty (M v ≃ₗ[A] N w) := by
    intro v
    obtain ⟨x₀, hx₀⟩ := hM_ne v
    choose c hc using fun w : V => hM_end v ((g v w).comp (f v w))
    have hc' : ∀ w x, g v w (f v w x) = algebraMap K A (c w) • x := hc
    have hsum_ne : (∑ w : V, c w) ≠ 0 := by
      intro h0
      apply hx₀
      calc x₀ = ∑ w : V, g v w (f v w x₀) := (hdecomp v x₀).symm
      _ = ∑ w : V, algebraMap K A (c w) • x₀ := Finset.sum_congr rfl fun w _ => hc' w x₀
      _ = (∑ w : V, algebraMap K A (c w)) • x₀ := Finset.sum_smul.symm
      _ = algebraMap K A (∑ w : V, c w) • x₀ := by rw [map_sum]
      _ = 0 := by rw [h0, map_zero, zero_smul]
    have hex_w : ∃ w : V, c w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsum_ne (Finset.sum_eq_zero fun w _ => hall w)
    obtain ⟨w, hcw⟩ := hex_w
    let g' : N w →ₗ[A] M v :=
      { toFun := fun y => algebraMap K A (c w)⁻¹ • g v w y
        map_add' := fun y₁ y₂ => by rw [map_add, smul_add]
        map_smul' := fun r y => by
          rw [map_smul, smul_smul, smul_smul, Algebra.commutes]; rfl }
    have hgf : ∀ x : M v, g' (f v w x) = x := by
      intro x
      change algebraMap K A (c w)⁻¹ • g v w (f v w x) = x
      rw [hc' w x, smul_smul, ← map_mul, inv_mul_cancel₀ hcw, map_one, one_smul]
    obtain ⟨d, hd⟩ := hN_end w ((f v w).comp g')
    have hd' : ∀ y : N w, f v w (g' y) = algebraMap K A d • y := hd
    have hd1 : d = 1 := by
      have h1 : g' (f v w (g' (f v w x₀))) = x₀ := by rw [hgf, hgf]
      have h2 : g' (f v w (g' (f v w x₀))) = algebraMap K A d • x₀ := by
        rw [hd' (f v w x₀), g'.map_smul, hgf]
      have hsub : algebraMap K A (d - 1) • x₀ = 0 := by
        rw [map_sub, map_one, sub_smul, one_smul, ← h2, h1, sub_self]
      by_contra hne
      have hdm : d - 1 ≠ 0 := sub_ne_zero.mpr hne
      apply hx₀
      calc x₀ = algebraMap K A (d - 1)⁻¹ • (algebraMap K A (d - 1) • x₀) := by
            rw [smul_smul, ← map_mul, inv_mul_cancel₀ hdm, map_one, one_smul]
      _ = 0 := by rw [hsub, smul_zero]
    have hfg : ∀ y : N w, f v w (g' y) = y := by
      intro y
      rw [hd' y, hd1, map_one, one_smul]
    exact ⟨w, ⟨LinearEquiv.ofLinearMap (f v w) g' (LinearMap.ext hfg) (LinearMap.ext hgf)⟩⟩
  choose σ hσ using hex
  have hσ_inj : Function.Injective σ := by
    intro u v huv
    by_contra hne
    rcases hσ u with ⟨eu⟩
    rcases hσ v with ⟨ev⟩
    have euv : M u ≃ₗ[A] M v := by
      rw [huv] at eu
      exact eu.trans ev.symm
    exact (hM_dist u v hne).elim euv
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  let σEquiv : V ≃ V := Equiv.ofBijective σ hσ_bij
  refine ⟨σEquiv.symm, fun w => ?_⟩
  rcases hσ (σEquiv.symm w) with ⟨e⟩
  have hEq : σ (σEquiv.symm w) = w := σEquiv.apply_symm_apply w
  rw [hEq] at e
  exact ⟨e.symm⟩
end ProjAndKS
section ARTranslateEnd
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
theorem finiteDimensional_dualHom_resQ1 (hacyc : IsAcyclic V) (w : V) :
    FiniteDimensional K (DualHom (PA K V) (ResQ1 K V w)) := by
  classical
  have _ : FiniteDimensional K (PA K V) := finiteDimensional_pathAlgebra hacyc
  have _ : ∀ α : AKey V, Fintype (Path w α.2.1) :=
    fun α => @Fintype.ofFinite _ (finite_path hacyc w α.2.1)
  have _ : ∀ α : AKey V,
      FiniteDimensional K (RightIdemp (PA K V) (idemp K α.1)) := fun α => by
    let subK : Submodule K (PA K V) := (RightIdemp (PA K V) (idemp K α.1)).restrictScalars K
    change FiniteDimensional K subK
    infer_instance
  let e : DualHom (PA K V) (ResQ1 K V w) ≃ₗ[K]
      ((α : AKey V) → Path w α.2.1 → RightIdemp (PA K V) (idemp K α.1)) :=
    (dualResQ1Equiv K V hacyc w).restrictScalars K
  exact Module.Finite.equiv e.symm
theorem finiteDimensional_transpose_resD (hacyc : IsAcyclic V) (w : V) :
    FiniteDimensional K (Transpose (PA K V) (resD K V w)) := by
  have _ : FiniteDimensional K (DualHom (PA K V) (ResQ1 K V w)) :=
    finiteDimensional_dualHom_resQ1 K V hacyc w
  let N := (LinearMap.range (dualMap (PA K V) (resD K V w))).restrictScalars K
  change FiniteDimensional K (DualHom (PA K V) (ResQ1 K V w) ⧸ N)
  infer_instance
theorem dualize_arTranslate_end {K A : Type} [Field K] [Ring A] [Algebra K A]
    {P₁ P₀ : Type} [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    (f : P₁ →ₗ[A] P₀)
    [FiniteDimensional K (Transpose A f)]
    (G : ARTranslate K A f →ₗ[A] ARTranslate K A f) :
    ∃ g : Transpose A f →ₗ[Aᵐᵒᵖ] Transpose A f,
      ∀ (α : ARTranslate K A f) (y : Transpose A f),
        (G α).toLinearMap y = α.toLinearMap (g y) := by
  let T := Transpose A f
  have hKsmul : ∀ (c : K) (φ : Module.Dual K T),
      (⟨c • φ⟩ : ARTranslate K A f) = algebraMap K A c • (⟨φ⟩ : ARTranslate K A f) := by
    intro c φ
    apply congrArg ARTranslate.mk
    refine LinearMap.ext fun y => ?_
    change c * φ y = φ (op (algebraMap K A c) • y)
    have hcy : op (algebraMap K A c) • y = c • y := by
      induction y using Submodule.Quotient.induction_on with
      | _ ψ =>
        apply congrArg Submodule.Quotient.mk
        apply congrArg DualHom.mk
        refine LinearMap.ext fun x => rfl
    rw [hcy, map_smul, smul_eq_mul]
  let GK : Module.Dual K T →ₗ[K] Module.Dual K T :=
    { toFun := fun φ => (G ⟨φ⟩).toLinearMap
      map_add' := fun φ₁ φ₂ => by
        change (G (⟨φ₁⟩ + ⟨φ₂⟩)).toLinearMap = _
        rw [map_add]; rfl
      map_smul' := fun c φ => by
        change (G ⟨c • φ⟩).toLinearMap = c • (G ⟨φ⟩).toLinearMap
        rw [hKsmul, map_smul]
        refine LinearMap.ext fun y => ?_
        change (G ⟨φ⟩).toLinearMap (op (algebraMap K A c) • y) =
          c * (G ⟨φ⟩).toLinearMap y
        have hcy : op (algebraMap K A c) • y = c • y := by
          induction y using Submodule.Quotient.induction_on with
          | _ ψ =>
            apply congrArg Submodule.Quotient.mk
            apply congrArg DualHom.mk
            refine LinearMap.ext fun x => rfl
        rw [hcy, map_smul, smul_eq_mul] }
  let ev : T ≃ₗ[K] Module.Dual K (Module.Dual K T) := Module.evalEquiv K T
  let gK : T →ₗ[K] T := ev.symm.toLinearMap.comp (GK.dualMap.comp ev.toLinearMap)
  have hgK : ∀ (α : ARTranslate K A f) (y : T), (G α).toLinearMap y = α.toLinearMap (gK y) := by
    intro α y
    symm
    change (ev (ev.symm (GK.dualMap (ev y)))) α.toLinearMap = (G α).toLinearMap y
    rw [ev.apply_symm_apply]
    rfl
  have hgK_smul : ∀ (a : Aᵐᵒᵖ) (y : T), gK (a • y) = a • gK y := by
    intro a y
    apply ev.injective
    refine LinearMap.ext fun φ => ?_
    change φ (gK (a • y)) = φ (a • gK y)
    rw [← hgK ⟨φ⟩ (a • y)]
    have hL : (G ⟨φ⟩).toLinearMap (a • y) = (a.unop • G ⟨φ⟩).toLinearMap y := rfl
    have hR : φ (a • gK y) = (a.unop • (⟨φ⟩ : ARTranslate K A f)).toLinearMap (gK y) := rfl
    rw [hL, hR, ← G.map_smul, hgK]
  refine ⟨{ toFun := gK, map_add' := gK.map_add, map_smul' := hgK_smul }, hgK⟩
theorem projective_rightIdemp {Λ : Type} [Ring Λ] {E : Λ} (hE : E * E = E) :
    Module.Projective Λᵐᵒᵖ (RightIdemp Λ E) := by
  let eRing : Λᵐᵒᵖ ≃ₗ[Λᵐᵒᵖ] Λ :=
    { toFun := unop
      invFun := op
      left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change unop (r * x) = unop x * unop r
        exact MulOpposite.unop_mul r x }
  have _ : Module.Projective Λᵐᵒᵖ Λ := Module.Projective.of_equiv eRing
  let ι : RightIdemp Λ E →ₗ[Λᵐᵒᵖ] Λ := (RightIdemp Λ E).subtype
  let ρ : Λ →ₗ[Λᵐᵒᵖ] RightIdemp Λ E :=
    { toFun := fun x => ⟨E * x, by change E * (E * x) = E * x; rw [← mul_assoc, hE]⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (by
        change E * (x * r.unop) = (E * x) * r.unop
        rw [mul_assoc]) }
  have hρι : ρ.comp ι = LinearMap.id := by
    ext x
    exact x.2
  exact Module.Projective.of_split ι ρ hρι
theorem projective_dualHom_resQ0 (hacyc : IsAcyclic V) (w : V) :
    Module.Projective (PA K V)ᵐᵒᵖ (DualHom (PA K V) (ResQ0 K V w)) := by
  classical
  have _ : ∀ v : V, Fintype (Path w v) :=
    fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  let ι := Σ v : V, Path w v
  let e1 : DualHom (PA K V) (ResQ0 K V w) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((k : ι) → RightIdemp (PA K V) (idemp K k.1)) :=
    (dualResQ0Equiv K V hacyc w).trans
      { toFun := fun f k => f k.1 k.2
        invFun := fun g v p => g ⟨v, p⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have : ∀ k : ι,
      Module.Projective (PA K V)ᵐᵒᵖ (RightIdemp (PA K V) (idemp K k.1)) :=
    fun k => projective_rightIdemp (idemp_mul_self (K := K) k.1)
  let lin : (Π₀ k : ι, RightIdemp (PA K V) (idemp K k.1)) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((k : ι) → RightIdemp (PA K V) (idemp K k.1)) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (lin.trans e1.symm)
theorem projective_dualHom_resQ1 (hacyc : IsAcyclic V) (w : V) :
    Module.Projective (PA K V)ᵐᵒᵖ (DualHom (PA K V) (ResQ1 K V w)) := by
  classical
  have _ : ∀ α : AKey V, Fintype (Path w α.2.1) :=
    fun α => @Fintype.ofFinite _ (finite_path hacyc w α.2.1)
  let ι := Σ α : AKey V, Path w α.2.1
  let e1 : DualHom (PA K V) (ResQ1 K V w) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((k : ι) → RightIdemp (PA K V) (idemp K k.1.1)) :=
    (dualResQ1Equiv K V hacyc w).trans
      { toFun := fun f k => f k.1 k.2
        invFun := fun g α p => g ⟨α, p⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have : ∀ k : ι,
      Module.Projective (PA K V)ᵐᵒᵖ (RightIdemp (PA K V) (idemp K k.1.1)) :=
    fun k => projective_rightIdemp (idemp_mul_self (K := K) k.1.1)
  let lin : (Π₀ k : ι, RightIdemp (PA K V) (idemp K k.1.1)) ≃ₗ[(PA K V)ᵐᵒᵖ]
      ((k : ι) → RightIdemp (PA K V) (idemp K k.1.1)) :=
    { toFun := DFinsupp.equivFunOnFintype
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (lin.trans e1.symm)
noncomputable def dualProjQ0 (w v : V) (p : Path w v) :
    DualHom (PA K V) (ResQ0 K V w) :=
  ⟨{ toFun := fun x => (x v p).1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }⟩
noncomputable def dualProjQ1 (w : V) (α : AKey V) (p : Path w α.2.1) :
    DualHom (PA K V) (ResQ1 K V w) :=
  ⟨{ toFun := fun y => (y α p).1
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }⟩
noncomputable def doubleDualQ0 (_hacyc : IsAcyclic V) (w : V)
    (g₀ : DualHom (PA K V) (ResQ0 K V w) →ₗ[(PA K V)ᵐᵒᵖ]
          DualHom (PA K V) (ResQ0 K V w)) :
    ResQ0 K V w →ₗ[PA K V] ResQ0 K V w where
  toFun x v p :=
    ⟨(g₀ (dualProjQ0 K V w v p)).toLinearMap x, by
      rw [mem_projIdemp_iff (idemp_mul_self (K := K) v)]
      have hδ : op (idemp K v) • dualProjQ0 K V w v p = dualProjQ0 K V w v p := by
        apply congrArg DualHom.mk
        refine LinearMap.ext fun z => ?_
        exact (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp (z v p).2
      have hg : op (idemp K v) • g₀ (dualProjQ0 K V w v p) =
          g₀ (dualProjQ0 K V w v p) := by
        rw [← g₀.map_smul, hδ]
      have hval := congrArg (fun φ : DualHom (PA K V) (ResQ0 K V w) => φ.toLinearMap x) hg
      exact hval⟩
  map_add' x₁ x₂ := by
    ext v p
    exact map_add (g₀ (dualProjQ0 K V w v p)).toLinearMap x₁ x₂
  map_smul' r x := by
    ext v p
    exact (g₀ (dualProjQ0 K V w v p)).toLinearMap.map_smul r x
theorem doubleDualQ0_spec (hacyc : IsAcyclic V) (w : V)
    (g₀ : DualHom (PA K V) (ResQ0 K V w) →ₗ[(PA K V)ᵐᵒᵖ]
          DualHom (PA K V) (ResQ0 K V w))
    (φ : DualHom (PA K V) (ResQ0 K V w)) (x : ResQ0 K V w) :
    φ.toLinearMap (doubleDualQ0 K V hacyc w g₀ x) = (g₀ φ).toLinearMap x := by
  let _ : ∀ v : V, Fintype (Path w v) :=
    fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  let e₀ := dualResQ0Equiv K V hacyc w
  have hφ : φ = ∑ v : V, ∑ p : Path w v,
      op (e₀ φ v p).1 • dualProjQ0 K V w v p := by
    conv_lhs => rw [← e₀.symm_apply_apply φ]
    apply congrArg DualHom.mk
    refine LinearMap.ext fun z => ?_
    change (∑ v : V, ∑ p : Path w v, (z v p).1 * (e₀ φ v p).1) = _
    let evZ : DualHom (PA K V) (ResQ0 K V w) →+ PA K V :=
      { toFun := fun ψ => ψ.toLinearMap z, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change _ = evZ (∑ v : V, ∑ p : Path w v, _)
    simp only [map_sum]
    rfl
  conv_lhs => rw [hφ]
  conv_rhs => rw [hφ]
  simp only [map_sum, LinearMap.map_smul]
  let ev1 : DualHom (PA K V) (ResQ0 K V w) →+ PA K V :=
    { toFun := fun ψ => ψ.toLinearMap (doubleDualQ0 K V hacyc w g₀ x),
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ev2 : DualHom (PA K V) (ResQ0 K V w) →+ PA K V :=
    { toFun := fun ψ => ψ.toLinearMap x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev1 (∑ v : V, ∑ p : Path w v, _) = ev2 (∑ v : V, ∑ p : Path w v, _)
  simp only [map_sum]
  rfl
noncomputable def doubleDualQ1 (_hacyc : IsAcyclic V) (w : V)
    (g₁ : DualHom (PA K V) (ResQ1 K V w) →ₗ[(PA K V)ᵐᵒᵖ]
          DualHom (PA K V) (ResQ1 K V w)) :
    ResQ1 K V w →ₗ[PA K V] ResQ1 K V w where
  toFun y α p :=
    ⟨(g₁ (dualProjQ1 K V w α p)).toLinearMap y, by
      rw [mem_projIdemp_iff (idemp_mul_self (K := K) α.1)]
      have hδ : op (idemp K α.1) • dualProjQ1 K V w α p = dualProjQ1 K V w α p := by
        apply congrArg DualHom.mk
        refine LinearMap.ext fun z => ?_
        exact (mem_projIdemp_iff (idemp_mul_self (K := K) α.1)).mp (z α p).2
      have hg : op (idemp K α.1) • g₁ (dualProjQ1 K V w α p) =
          g₁ (dualProjQ1 K V w α p) := by
        rw [← g₁.map_smul, hδ]
      exact congrArg (fun ψ : DualHom (PA K V) (ResQ1 K V w) => ψ.toLinearMap y) hg⟩
  map_add' y₁ y₂ := by
    ext α p
    exact map_add (g₁ (dualProjQ1 K V w α p)).toLinearMap y₁ y₂
  map_smul' r y := by
    ext α p
    exact (g₁ (dualProjQ1 K V w α p)).toLinearMap.map_smul r y
theorem doubleDualQ1_spec (hacyc : IsAcyclic V) (w : V)
    (g₁ : DualHom (PA K V) (ResQ1 K V w) →ₗ[(PA K V)ᵐᵒᵖ]
          DualHom (PA K V) (ResQ1 K V w))
    (ψ : DualHom (PA K V) (ResQ1 K V w)) (y : ResQ1 K V w) :
    ψ.toLinearMap (doubleDualQ1 K V hacyc w g₁ y) = (g₁ ψ).toLinearMap y := by
  classical
  let _ : ∀ α : AKey V, Fintype (Path w α.2.1) :=
    fun α => @Fintype.ofFinite _ (finite_path hacyc w α.2.1)
  let e₁ := dualResQ1Equiv K V hacyc w
  have hψ : ψ = ∑ α : AKey V, ∑ p : Path w α.2.1,
      op (e₁ ψ α p).1 • dualProjQ1 K V w α p := by
    conv_lhs => rw [← e₁.symm_apply_apply ψ]
    apply congrArg DualHom.mk
    refine LinearMap.ext fun z => ?_
    change (∑ α : AKey V, ∑ p : Path w α.2.1, (z α p).1 * (e₁ ψ α p).1) = _
    let evZ : DualHom (PA K V) (ResQ1 K V w) →+ PA K V :=
      { toFun := fun η => η.toLinearMap z, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change _ = evZ (∑ α : AKey V, ∑ p : Path w α.2.1, _)
    simp only [map_sum]
    rfl
  conv_lhs => rw [hψ]
  conv_rhs => rw [hψ]
  simp only [map_sum, LinearMap.map_smul]
  let ev1 : DualHom (PA K V) (ResQ1 K V w) →+ PA K V :=
    { toFun := fun η => η.toLinearMap (doubleDualQ1 K V hacyc w g₁ y),
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ev2 : DualHom (PA K V) (ResQ1 K V w) →+ PA K V :=
    { toFun := fun η => η.toLinearMap y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev1 (∑ α : AKey V, ∑ p : Path w α.2.1, _) =
    ev2 (∑ α : AKey V, ∑ p : Path w α.2.1, _)
  simp only [map_sum]
  rfl
theorem arTranslate_resD_end_eq_smul_id (hacyc : IsAcyclic V) (w : V)
    (G : ARTranslate K (PA K V) (resD K V w) →ₗ[PA K V]
         ARTranslate K (PA K V) (resD K V w)) :
    ∃ c : K, ∀ α, G α = algebraMap K (PA K V) c • α := by
  have _ : FiniteDimensional K (Transpose (PA K V) (resD K V w)) :=
    finiteDimensional_transpose_resD K V hacyc w
  have _ : Module.Projective (PA K V)ᵐᵒᵖ (DualHom (PA K V) (ResQ0 K V w)) :=
    projective_dualHom_resQ0 K V hacyc w
  have _ : Module.Projective (PA K V)ᵐᵒᵖ (DualHom (PA K V) (ResQ1 K V w)) :=
    projective_dualHom_resQ1 K V hacyc w
  obtain ⟨g, hg⟩ := dualize_arTranslate_end (resD K V w) G
  let N := LinearMap.range (dualMap (PA K V) (resD K V w))
  obtain ⟨g₁, hg₁⟩ := Module.projective_lifting_property (Submodule.mkQ N)
    (g.comp (Submodule.mkQ N)) (Submodule.mkQ_surjective N)
  have hg₁' : ∀ ψ : DualHom (PA K V) (ResQ1 K V w),
      Submodule.mkQ N (g₁ ψ) = g (Submodule.mkQ N ψ) :=
    fun ψ => LinearMap.congr_fun hg₁ ψ
  have hg₁_mem : ∀ φ : DualHom (PA K V) (ResQ0 K V w),
      g₁ (dualMap (PA K V) (resD K V w) φ) ∈ N := by
    intro φ
    rw [← Submodule.Quotient.mk_eq_zero]
    change Submodule.mkQ N (g₁ (dualMap (PA K V) (resD K V w) φ)) = 0
    rw [hg₁']
    change g (Submodule.Quotient.mk (dualMap (PA K V) (resD K V w) φ)) = 0
    have hzero : (Submodule.Quotient.mk (dualMap (PA K V) (resD K V w) φ) :
        Transpose (PA K V) (resD K V w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr ⟨φ, rfl⟩
    rw [hzero, map_zero]
  let hMap : DualHom (PA K V) (ResQ0 K V w) →ₗ[(PA K V)ᵐᵒᵖ] N :=
    { toFun := fun φ => ⟨g₁ (dualMap (PA K V) (resD K V w) φ), hg₁_mem φ⟩
      map_add' := fun φ₁ φ₂ => Subtype.ext (by
        change g₁ (dualMap (PA K V) (resD K V w) (φ₁ + φ₂)) =
          g₁ (dualMap (PA K V) (resD K V w) φ₁) +
          g₁ (dualMap (PA K V) (resD K V w) φ₂)
        rw [map_add, map_add])
      map_smul' := fun r φ => Subtype.ext (by
        change g₁ (dualMap (PA K V) (resD K V w) (r • φ)) =
          r • g₁ (dualMap (PA K V) (resD K V w) φ)
        rw [map_smul, map_smul]) }
  obtain ⟨g₀, hg₀⟩ := Module.projective_lifting_property
    (dualMap (PA K V) (resD K V w)).rangeRestrict hMap
    (fun ⟨_, ⟨φ, rfl⟩⟩ => ⟨φ, rfl⟩)
  have hg_comm : ∀ φ : DualHom (PA K V) (ResQ0 K V w),
      dualMap (PA K V) (resD K V w) (g₀ φ) =
        g₁ (dualMap (PA K V) (resD K V w) φ) := fun φ =>
    congrArg Subtype.val (LinearMap.congr_fun hg₀ φ)
  let f₀ := doubleDualQ0 K V hacyc w g₀
  let f₁ := doubleDualQ1 K V hacyc w g₁
  have hf_comm : ∀ y : ResQ1 K V w, f₀ (resD K V w y) = resD K V w (f₁ y) := by
    intro y
    ext v p
    have h1 := doubleDualQ0_spec K V hacyc w g₀ (dualProjQ0 K V w v p) (resD K V w y)
    have h2 := doubleDualQ1_spec K V hacyc w g₁
      (dualMap (PA K V) (resD K V w) (dualProjQ0 K V w v p)) y
    change (dualProjQ0 K V w v p).toLinearMap (f₀ (resD K V w y)) =
      (dualMap (PA K V) (resD K V w) (dualProjQ0 K V w v p)).toLinearMap (f₁ y)
    rw [h1, h2, ← hg_comm]
    rfl
  have hker_map : ∀ x : ResQ0 K V w,
      resMu K V hacyc w x = 0 → resMu K V hacyc w (f₀ x) = 0 := by
    intro x hx
    have hmem : x ∈ LinearMap.range (resD K V w) := by
      rw [range_resD_eq_ker_resMu K V hacyc w]; exact hx
    rcases hmem with ⟨y, rfl⟩
    rw [hf_comm]
    exact LinearMap.congr_fun (resMu_comp_resD K V hacyc w) (f₁ y)
  let qEquiv : (ResQ0 K V w ⧸ LinearMap.ker (resMu K V hacyc w)) ≃ₗ[PA K V]
      InjLeft K V w :=
    Submodule.quotEquivOfEq _ _ rfl |>.trans
      (LinearMap.quotKerEquivOfSurjective (resMu K V hacyc w) (resMu_surjective K V hacyc w))
  let fQuot : (ResQ0 K V w ⧸ LinearMap.ker (resMu K V hacyc w)) →ₗ[PA K V]
      InjLeft K V w :=
    Submodule.liftQ (LinearMap.ker (resMu K V hacyc w))
      ((resMu K V hacyc w).comp f₀)
      (fun x hx => hker_map x hx)
  let F : InjLeft K V w →ₗ[PA K V] InjLeft K V w := fQuot.comp qEquiv.symm.toLinearMap
  have hF_mu : ∀ x : ResQ0 K V w, F (resMu K V hacyc w x) = resMu K V hacyc w (f₀ x) := by
    intro x
    have hq : qEquiv.symm (resMu K V hacyc w x) = Submodule.Quotient.mk x := by
      apply qEquiv.injective
      rw [qEquiv.apply_symm_apply]
      rfl
    change fQuot (qEquiv.symm (resMu K V hacyc w x)) = _
    rw [hq]
    rfl
  obtain ⟨c, hFc⟩ := injLeft_end_eq_smul_id K V hacyc w F
  have hsub_mem : ∀ x : ResQ0 K V w,
      f₀ x - algebraMap K (PA K V) c • x ∈ LinearMap.range (resD K V w) := by
    intro x
    rw [range_resD_eq_ker_resMu K V hacyc w, LinearMap.mem_ker, map_sub, map_smul, ← hF_mu x, hFc]
    change c • resMu K V hacyc w x - algebraMap K (PA K V) c • resMu K V hacyc w x = 0
    have hsm : algebraMap K (PA K V) c • resMu K V hacyc w x =
        c • resMu K V hacyc w x := by
      apply congrArg InjLeft.mk
      refine LinearMap.ext fun y => ?_
      change (resMu K V hacyc w x).toLinearMap (op (algebraMap K (PA K V) c) • y) =
        c * (resMu K V hacyc w x).toLinearMap y
      have hy : op (algebraMap K (PA K V) c) • y = c • y := by
        apply Subtype.ext
        change y.1 * algebraMap K (PA K V) c = c • y.1
        rw [← Algebra.commutes, Algebra.smul_def]
      rw [hy, map_smul, smul_eq_mul]
    rw [hsm, sub_self]
  let dEquiv : ResQ1 K V w ≃ₗ[PA K V] LinearMap.range (resD K V w) :=
    LinearEquiv.ofInjective (resD K V w) (resD_injective K V hacyc w)
  let s : ResQ0 K V w →ₗ[PA K V] ResQ1 K V w :=
    { toFun := fun x => dEquiv.symm ⟨f₀ x - algebraMap K (PA K V) c • x, hsub_mem x⟩
      map_add' := fun x₁ x₂ => by
        apply dEquiv.injective
        rw [dEquiv.apply_symm_apply, dEquiv.map_add, dEquiv.apply_symm_apply, dEquiv.apply_symm_apply]
        apply Subtype.ext
        change f₀ (x₁ + x₂) - algebraMap K (PA K V) c • (x₁ + x₂) =
          (f₀ x₁ - algebraMap K (PA K V) c • x₁) +
          (f₀ x₂ - algebraMap K (PA K V) c • x₂)
        rw [map_add, smul_add]; abel
      map_smul' := fun r x => by
        apply dEquiv.injective
        rw [dEquiv.apply_symm_apply, dEquiv.map_smul, dEquiv.apply_symm_apply]
        apply Subtype.ext
        change f₀ (r • x) - algebraMap K (PA K V) c • (r • x) =
          r • (f₀ x - algebraMap K (PA K V) c • x)
        rw [map_smul, smul_sub, smul_smul, smul_smul, Algebra.commutes] }
  have hs_spec : ∀ x : ResQ0 K V w,
      resD K V w (s x) = f₀ x - algebraMap K (PA K V) c • x := fun x =>
    congrArg Subtype.val (dEquiv.apply_symm_apply _)
  have hf1_eq : ∀ y : ResQ1 K V w,
      f₁ y - algebraMap K (PA K V) c • y = s (resD K V w y) := by
    intro y
    apply resD_injective K V hacyc w
    rw [hs_spec, map_sub, map_smul, hf_comm]
  have hg_eq : ∀ z : Transpose (PA K V) (resD K V w),
      g z = op (algebraMap K (PA K V) c) • z := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ ψ =>
      change g (Submodule.mkQ N ψ) = _
      rw [← hg₁' ψ]
      change Submodule.Quotient.mk (g₁ ψ) =
        Submodule.Quotient.mk (op (algebraMap K (PA K V) c) • ψ)
      rw [Submodule.Quotient.eq]
      refine ⟨⟨ψ.toLinearMap.comp s⟩, ?_⟩
      apply congrArg DualHom.mk
      refine LinearMap.ext fun y => ?_
      change ψ.toLinearMap (s (resD K V w y)) =
        (g₁ ψ).toLinearMap y - ψ.toLinearMap y * algebraMap K (PA K V) c
      rw [← hf1_eq y, map_sub, map_smul, doubleDualQ1_spec]
      change (g₁ ψ).toLinearMap y - algebraMap K (PA K V) c * ψ.toLinearMap y = _
      rw [Algebra.commutes]
  refine ⟨c, fun α => congrArg ARTranslate.mk (LinearMap.ext fun z => ?_)⟩
  change (G α).toLinearMap z =
    α.toLinearMap (op (algebraMap K (PA K V) c) • z)
  rw [hg α z, hg_eq z]
end ARTranslateEnd
section TauPermAndInj
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
def restrictLeftEquiv {A B M₁ M₂ : Type} [Ring A] [Ring B] (ι : A →+* B)
    [AddCommGroup M₁] [Module B M₁] [AddCommGroup M₂] [Module B M₂]
    (e : M₁ ≃ₗ[B] M₂) :
    letI : Module A M₁ := Module.compHom M₁ ι
    letI : Module A M₂ := Module.compHom M₂ ι
    M₁ ≃ₗ[A] M₂ :=
  letI : Module A M₁ := Module.compHom M₁ ι
  letI : Module A M₂ := Module.compHom M₂ ι
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a x => e.map_smul (ι a) x }
theorem exists_perm_tau_iso_proj (hacyc : IsAcyclic V) (htau : HasTauIsoA K V) :
    ∃ π : V ≃ V, ∀ w : V,
      Nonempty (ARTranslate K (PA K V) (resD K V w) ≃ₗ[PA K V]
        ProjIdemp (PA K V) (idemp K (π w))) := by
  rcases htau with ⟨P₁, P₀, _, _, _, _, f, p, hmin, ⟨eLeft⟩, _⟩
  have _ : FiniteDimensional K (EA K V) := finiteDimensional_enveloping hacyc
  obtain ⟨eStd⟩ := arTranslate_iso_of_minimal_inj (K := K) (stdD K V) (stdMu K V) f p
    (std_isMinimalProjPres K V hacyc) (stdD_injective K V) hmin
  let ι := (Algebra.TensorProduct.includeLeft : PA K V →ₐ[K] EA K V).toRingHom
  let _ : Module (PA K V) (ARTranslate K (EA K V) f) :=
    Module.compHom _ ι
  let _ : Module (PA K V) (ARTranslate K (EA K V) (stdD K V)) :=
    Module.compHom _ ι
  let eStdL : ARTranslate K (EA K V) f ≃ₗ[PA K V]
      ARTranslate K (EA K V) (stdD K V) :=
    restrictLeftEquiv ι eStd
  obtain ⟨eSplit⟩ := arTranslate_stdD_left_split K V hacyc
  let Φ : ((w : V) → ARTranslate K (PA K V) (resD K V w)) ≃ₗ[PA K V]
      ((v : V) → ProjIdemp (PA K V) (idemp K v)) :=
    eSplit.symm.trans (eStdL.symm.trans (eLeft.trans (pathAlgebra_peirce_equiv K V)))
  exact local_krull_schmidt
    (projIdemp_end_eq_smul_id K V hacyc)
    (projIdemp_exists_ne_zero K V)
    (fun _ _ huv => projIdemp_not_iso_of_ne K V huv)
    (arTranslate_resD_end_eq_smul_id K V hacyc)
    Φ
theorem dualMap_resD_injective (hacyc : IsAcyclic V) (w v : V)
    (eTau : ARTranslate K (PA K V) (resD K V w) ≃ₗ[PA K V]
            ProjIdemp (PA K V) (idemp K v)) :
    Function.Injective (dualMap (PA K V) (resD K V w)) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  by_contra hne
  have hker : LinearMap.ker (resMu K V hacyc w) ≤ LinearMap.ker φ.toLinearMap := by
    rw [← range_resD_eq_ker_resMu K V hacyc w]
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have h0 := congrArg (fun ψ : DualHom (PA K V) (ResQ1 K V w) => ψ.toLinearMap y) hφ
    exact h0
  let qEquiv : (ResQ0 K V w ⧸ LinearMap.ker (resMu K V hacyc w)) ≃ₗ[PA K V]
      InjLeft K V w :=
    LinearMap.quotKerEquivOfSurjective (resMu K V hacyc w) (resMu_surjective K V hacyc w)
  let ψ : InjLeft K V w →ₗ[PA K V] PA K V :=
    (Submodule.liftQ (LinearMap.ker (resMu K V hacyc w)) φ.toLinearMap hker).comp
      qEquiv.symm.toLinearMap
  have hψ_mu : ∀ x : ResQ0 K V w, ψ (resMu K V hacyc w x) = φ.toLinearMap x := by
    intro x
    have hq : qEquiv.symm (resMu K V hacyc w x) = Submodule.Quotient.mk x := by
      apply qEquiv.injective; rw [qEquiv.apply_symm_apply]; rfl
    change Submodule.liftQ (LinearMap.ker (resMu K V hacyc w)) φ.toLinearMap hker
      (qEquiv.symm (resMu K V hacyc w x)) = _
    rw [hq]; rfl
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    apply hne
    apply congrArg DualHom.mk
    refine LinearMap.ext fun x => ?_
    rw [← hψ_mu x, h0]; rfl
  let L : Submodule (PA K V) (PA K V) := LinearMap.range ψ
  have _ : Module.Projective (PA K V) L := hereditary_pathAlgebra K V hacyc L
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ψ.rangeRestrict LinearMap.id
    (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩)
  have hs' : ∀ y : L, ψ.rangeRestrict (s y) = y := fun y => LinearMap.congr_fun hs y
  let E : InjLeft K V w →ₗ[PA K V] InjLeft K V w := s.comp ψ.rangeRestrict
  obtain ⟨c, hc⟩ := injLeft_end_eq_smul_id K V hacyc w E
  have hEE : E.comp E = E := by
    ext x
    change s (ψ.rangeRestrict (s (ψ.rangeRestrict x))) = s (ψ.rangeRestrict x)
    rw [hs']
  have hc_idem : c * c = c := by
    let δ₀ := injDelta K V w (Path.nil : Path w w)
    have h1 : E (E δ₀) = E δ₀ := LinearMap.congr_fun hEE δ₀
    rw [hc] at h1
    change c • (c • δ₀) = c • δ₀ at h1
    have hval := congrArg (fun μ : InjLeft K V w =>
      μ.toLinearMap ⟨idemp K w, idemp_mul_self (K := K) w⟩) h1
    change c * (c * (single (Path.nil : Path w w) (1 : K)).toFinsupp
      ⟨w, w, Path.nil⟩) =
      c * (single (Path.nil : Path w w) (1 : K)).toFinsupp
        ⟨w, w, Path.nil⟩ at hval
    rw [toFinsupp_single, Finsupp.single_eq_same, mul_one] at hval
    exact hval
  have hc01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hc_idem
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc01 with rfl | rfl
  ·
    apply hψ_ne
    ext x
    have hE0 : s (ψ.rangeRestrict x) = 0 := by
      change E x = 0; rw [hc]; simp
    have h1 := congrArg ψ.rangeRestrict hE0
    rw [hs', map_zero] at h1
    exact congrArg Subtype.val h1
  ·
    have hsψ : s.comp ψ.rangeRestrict = LinearMap.id := by
      ext x; change E x = x; rw [hc]; simp
    let eIL : InjLeft K V w ≃ₗ[PA K V] L :=
      LinearEquiv.ofLinearMap ψ.rangeRestrict s hs hsψ
    have _ : Module.Projective (PA K V) (InjLeft K V w) :=
      Module.Projective.of_equiv eIL.symm
    obtain ⟨t, ht⟩ := Module.projective_lifting_property (resMu K V hacyc w) LinearMap.id
      (resMu_surjective K V hacyc w)
    have ht' : ∀ m, resMu K V hacyc w (t m) = m := fun m => LinearMap.congr_fun ht m
    have hmem_d : ∀ x : ResQ0 K V w,
        x - t (resMu K V hacyc w x) ∈ LinearMap.range (resD K V w) := by
      intro x
      rw [range_resD_eq_ker_resMu K V hacyc w, LinearMap.mem_ker, map_sub, ht', sub_self]
    let dEquiv : ResQ1 K V w ≃ₗ[PA K V] LinearMap.range (resD K V w) :=
      LinearEquiv.ofInjective (resD K V w) (resD_injective K V hacyc w)
    let r : ResQ0 K V w →ₗ[PA K V] ResQ1 K V w :=
      { toFun := fun x => dEquiv.symm ⟨x - t (resMu K V hacyc w x), hmem_d x⟩
        map_add' := fun x₁ x₂ => by
          apply dEquiv.injective
          rw [dEquiv.apply_symm_apply, dEquiv.map_add, dEquiv.apply_symm_apply, dEquiv.apply_symm_apply]
          apply Subtype.ext
          change (x₁ + x₂) - t (resMu K V hacyc w (x₁ + x₂)) =
            (x₁ - t (resMu K V hacyc w x₁)) + (x₂ - t (resMu K V hacyc w x₂))
          rw [map_add, map_add]; abel
        map_smul' := fun a x => by
          apply dEquiv.injective
          rw [dEquiv.apply_symm_apply, dEquiv.map_smul, dEquiv.apply_symm_apply]
          apply Subtype.ext
          change a • x - t (resMu K V hacyc w (a • x)) =
            a • (x - t (resMu K V hacyc w x))
          rw [map_smul, map_smul, smul_sub] }
    have hrd : ∀ y : ResQ1 K V w, r (resD K V w y) = y := by
      intro y
      apply dEquiv.injective
      change dEquiv (dEquiv.symm ⟨resD K V w y - t (resMu K V hacyc w (resD K V w y)),
        hmem_d (resD K V w y)⟩) = dEquiv y
      rw [dEquiv.apply_symm_apply]
      apply Subtype.ext
      change resD K V w y - t (resMu K V hacyc w (resD K V w y)) = resD K V w y
      have hmd : resMu K V hacyc w (resD K V w y) = 0 :=
        LinearMap.congr_fun (resMu_comp_resD K V hacyc w) y
      rw [hmd, map_zero, sub_zero]
    have htr_zero : ∀ z : Transpose (PA K V) (resD K V w), z = 0 := by
      intro z
      induction z using Submodule.Quotient.induction_on with
      | _ η =>
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨η.toLinearMap.comp r⟩, ?_⟩
        apply congrArg DualHom.mk
        refine LinearMap.ext fun y => ?_
        change η.toLinearMap (r (resD K V w y)) = η.toLinearMap y
        rw [hrd y]
    obtain ⟨x₀, hx₀⟩ := projIdemp_exists_ne_zero K V v
    apply hx₀
    have hα0 : eTau.symm x₀ = 0 :=
      congrArg ARTranslate.mk (LinearMap.ext fun z => by rw [htr_zero z, map_zero]; rfl)
    calc x₀ = eTau (eTau.symm x₀) := (eTau.apply_symm_apply x₀).symm
    _ = eTau 0 := by rw [hα0]
    _ = 0 := map_zero eTau
end TauPermAndInj
section CartanAndForward
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
noncomputable def BiIdemp (a b : V) : Submodule K (PA K V) where
  carrier := {x : PA K V | idemp K a * x = x ∧ x * idemp K b = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  smul_mem' := fun c {x} hx =>
    ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
theorem finrank_biIdemp (hacyc : IsAcyclic V) (a b : V) :
    letI : Fintype (Path a b) := @Fintype.ofFinite _ (finite_path hacyc a b)
    Module.finrank K (BiIdemp K V a b) = Fintype.card (Path a b) := by
  let _ : Fintype (Path a b) := @Fintype.ofFinite _ (finite_path hacyc a b)
  let e : BiIdemp K V a b ≃ₗ[K] (Path a b → K) :=
    { toFun := fun x p => x.1.toFinsupp ⟨a, b, p⟩
      invFun := fun f =>
        ⟨∑ p : Path a b, single p (f p),
         ⟨by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [idemp_mul_single, if_pos rfl],
          by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by rw [single_mul_idemp, if_pos rfl]⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply pathAlgebra_ext
        ext k
        change ((paEquiv K V) (∑ p : Path a b, _)) k = x.1.toFinsupp k
        rw [map_sum, Finsupp.finsetSum_apply]
        rcases k with ⟨u, v, q⟩
        by_cases hu : u = a
        · subst hu
          by_cases hv : v = b
          · subst hv
            rw [Finset.sum_eq_single q]
            · change (single q _).toFinsupp ⟨u, v, q⟩ = _
              rw [toFinsupp_single, Finsupp.single_eq_same]
            · intro p _ hpq
              change (single p _).toFinsupp ⟨u, v, q⟩ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne (by intro h; cases h; exact hpq rfl)]
            · intro h; exact (h (Finset.mem_univ q)).elim
          · have hL : ∀ p ∈ (Finset.univ : Finset (Path u b)),
                ((paEquiv K V) (single p (x.1.toFinsupp ⟨u, b, p⟩)))
                  ⟨u, v, q⟩ = 0 := by
              intro p _
              change (single p _).toFinsupp ⟨u, v, q⟩ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne
                (by intro h; exact hv (congrArg (fun t : PathKey V => t.2.1) h))]
            rw [Finset.sum_eq_zero hL]
            symm
            rw [← x.2.2, sum_single_eq x.1, Finset.sum_mul]
            change ((paEquiv K V) (∑ r ∈ x.1.toFinsupp.support, _)) ⟨u, v, q⟩ = 0
            rw [map_sum, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            rw [single_mul_idemp]
            split_ifs with hrb
            · change (single r.2.2 _).toFinsupp ⟨u, v, q⟩ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne
                (by intro h; exact hv ((congrArg (fun t : PathKey V => t.2.1) h).trans hrb))]
            · rfl
        · have hL : ∀ p ∈ (Finset.univ : Finset (Path a b)),
              ((paEquiv K V) (single p (x.1.toFinsupp ⟨a, b, p⟩)))
                ⟨u, v, q⟩ = 0 := by
            intro p _
            change (single p _).toFinsupp ⟨u, v, q⟩ = 0
            rw [toFinsupp_single, Finsupp.single_eq_of_ne
              (by intro h; exact hu (congrArg Sigma.fst h))]
          rw [Finset.sum_eq_zero hL]
          symm
          rw [← x.2.1, sum_single_eq x.1, Finset.mul_sum]
          change ((paEquiv K V) (∑ r ∈ x.1.toFinsupp.support, _)) ⟨u, v, q⟩ = 0
          rw [map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [idemp_mul_single]
          split_ifs with hra
          · change (single r.2.2 _).toFinsupp ⟨u, v, q⟩ = 0
            rw [toFinsupp_single, Finsupp.single_eq_of_ne
              (by intro h; exact hu ((congrArg Sigma.fst h).trans hra.symm))]
          · rfl
      right_inv := fun f => by
        funext p
        change ((paEquiv K V) (∑ q : Path a b, _)) ⟨a, b, p⟩ = f p
        rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
        · change (single p (f p)).toFinsupp ⟨a, b, p⟩ = f p
          rw [toFinsupp_single, Finsupp.single_eq_same]
        · intro q _ hqp
          change (single q (f q)).toFinsupp ⟨a, b, p⟩ = 0
          rw [toFinsupp_single, Finsupp.single_eq_of_ne (by intro h; cases h; exact hqp rfl)]
        · intro h; exact (h (Finset.mem_univ p)).elim
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi]
noncomputable def opWeight {X : Type} [AddCommGroup X] [Module (PA K V)ᵐᵒᵖ X]
    [Module K X] [IsScalarTower K (PA K V)ᵐᵒᵖ X] (u : V) : Submodule K X where
  carrier := {x : X | op (idemp K u) • x = x}
  zero_mem' := smul_zero _
  add_mem' := fun {x y} hx hy => by
    change op (idemp K u) • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' := fun c {x} hx => by
    change op (idemp K u) • (c • x) = c • x
    have hcx : c • x = (c • (1 : (PA K V)ᵐᵒᵖ)) • x := by
      symm; rw [smul_assoc, one_smul]
    conv_lhs => rw [hcx]
    rw [smul_smul, mul_smul_comm, mul_one, smul_assoc, hx]
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem finrank_opWeight_exact
    {X₀ X₁ X₂ : Type}
    [AddCommGroup X₀] [Module (PA K V)ᵐᵒᵖ X₀] [Module K X₀]
    [IsScalarTower K (PA K V)ᵐᵒᵖ X₀] [FiniteDimensional K X₀]
    [AddCommGroup X₁] [Module (PA K V)ᵐᵒᵖ X₁] [Module K X₁]
    [IsScalarTower K (PA K V)ᵐᵒᵖ X₁] [FiniteDimensional K X₁]
    [AddCommGroup X₂] [Module (PA K V)ᵐᵒᵖ X₂] [Module K X₂]
    [IsScalarTower K (PA K V)ᵐᵒᵖ X₂] [FiniteDimensional K X₂]
    (i : X₀ →ₗ[(PA K V)ᵐᵒᵖ] X₁) (q : X₁ →ₗ[(PA K V)ᵐᵒᵖ] X₂)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hexact : LinearMap.range i = LinearMap.ker q) (u : V) :
    Module.finrank K (opWeight K V (X := X₁) u) =
      Module.finrank K (opWeight K V (X := X₀) u) +
      Module.finrank K (opWeight K V (X := X₂) u) := by
  let iu : opWeight K V (X := X₀) u →ₗ[K] opWeight K V (X := X₁) u :=
    { toFun := fun x => ⟨i x.1, by
        change op (idemp K u) • i x.1 = i x.1
        rw [← i.map_smul, x.2]⟩
      map_add' := fun _ _ => Subtype.ext (i.map_add _ _)
      map_smul' := fun c x => Subtype.ext (by
        change i (c • x.1) = c • i x.1
        have h1 : c • x.1 = (c • (1 : (PA K V)ᵐᵒᵖ)) • x.1 := by
          symm; rw [smul_assoc, one_smul]
        rw [h1, i.map_smul, smul_assoc, one_smul]) }
  let qu : opWeight K V (X := X₁) u →ₗ[K] opWeight K V (X := X₂) u :=
    { toFun := fun y => ⟨q y.1, by
        change op (idemp K u) • q y.1 = q y.1
        rw [← q.map_smul, y.2]⟩
      map_add' := fun _ _ => Subtype.ext (q.map_add _ _)
      map_smul' := fun c y => Subtype.ext (by
        change q (c • y.1) = c • q y.1
        have h1 : c • y.1 = (c • (1 : (PA K V)ᵐᵒᵖ)) • y.1 := by
          symm; rw [smul_assoc, one_smul]
        rw [h1, q.map_smul, smul_assoc, one_smul]) }
  have hiu_inj : Function.Injective iu := fun x₁ x₂ h =>
    Subtype.ext (hi (congrArg Subtype.val h))
  have hqu_surj : Function.Surjective qu := fun z => by
    obtain ⟨y, hy⟩ := hq z.1
    refine ⟨⟨op (idemp K u) • y, by
      change op (idemp K u) • (op (idemp K u) • y) = _
      rw [smul_smul, ← MulOpposite.op_mul, idemp_mul_self]⟩, Subtype.ext ?_⟩
    change q (op (idemp K u) • y) = z.1
    rw [q.map_smul, hy, z.2]
  have hrange_ker : LinearMap.range iu = LinearMap.ker qu := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change q (i x.1) = 0
      have hmem : i x.1 ∈ LinearMap.ker q := by rw [← hexact]; exact ⟨x.1, rfl⟩
      exact hmem
    · intro hy
      have hy_ker : y.1 ∈ LinearMap.ker q := congrArg Subtype.val hy
      rw [← hexact] at hy_ker
      rcases hy_ker with ⟨x, hx⟩
      refine ⟨⟨op (idemp K u) • x, by
        change op (idemp K u) • (op (idemp K u) • x) = _
        rw [smul_smul, ← MulOpposite.op_mul, idemp_mul_self]⟩, Subtype.ext ?_⟩
      change i (op (idemp K u) • x) = y.1
      rw [i.map_smul, hx, y.2]
  have hrn := LinearMap.finrank_range_add_finrank_ker qu
  rw [LinearMap.range_eq_top.mpr hqu_surj, finrank_top] at hrn
  have hker_eq : Module.finrank K (LinearMap.ker qu) =
      Module.finrank K (opWeight K V (X := X₀) u) := by
    rw [← hrange_ker]
    exact (LinearEquiv.ofInjective iu hiu_inj).symm.finrank_eq
  omega
theorem finrank_opWeight_dualResQ0 (hacyc : IsAcyclic V) (w u : V) :
    (Module.finrank K (opWeight K V (X := DualHom (PA K V) (ResQ0 K V w)) u) : ℤ) =
      ∑ v : V, pathCard hacyc w v * pathCard hacyc v u := by
  have _ : FiniteDimensional K (PA K V) := finiteDimensional_pathAlgebra hacyc
  let _ : ∀ v : V, Fintype (Path w v) :=
    fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
  let _ : ∀ v : V, Fintype (Path v u) :=
    fun v => @Fintype.ofFinite _ (finite_path hacyc v u)
  let e₀ := dualResQ0Equiv K V hacyc w
  let eW : opWeight K V (X := DualHom (PA K V) (ResQ0 K V w)) u ≃ₗ[K]
      ((v : V) → Path w v → BiIdemp K V v u) :=
    { toFun := fun φ v p =>
        ⟨(e₀ φ.1 v p).1,
         ⟨(e₀ φ.1 v p).2, by
           have h := congrFun (congrFun (e₀.map_smul (op (idemp K u)) φ.1) v) p
           rw [φ.2] at h
           exact (congrArg Subtype.val h).symm⟩⟩
      invFun := fun f =>
        ⟨e₀.symm (fun v p => ⟨(f v p).1, (f v p).2.1⟩), by
          change op (idemp K u) • e₀.symm _ = e₀.symm _
          rw [← e₀.symm.map_smul]
          congr 1
          funext v p
          exact Subtype.ext (f v p).2.2⟩
      left_inv := fun φ => Subtype.ext (e₀.symm_apply_apply φ.1)
      right_inv := fun f => by
        funext v p
        apply Subtype.ext
        change (e₀ (e₀.symm (fun v p => ⟨(f v p).1, (f v p).2.1⟩)) v p).1 = (f v p).1
        rw [e₀.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => by
        funext v p
        apply Subtype.ext
        have h1 : c • φ.1 = (c • (1 : (PA K V)ᵐᵒᵖ)) • φ.1 := by
          symm; rw [smul_assoc, one_smul]
        change (e₀ (c • φ.1) v p).1 = c • (e₀ φ.1 v p).1
        rw [h1, e₀.map_smul, smul_assoc, one_smul]
        rfl }
  have hfin : Module.finrank K (opWeight K V (X := DualHom (PA K V) (ResQ0 K V w)) u) =
      ∑ v : V, Fintype.card (Path w v) * Fintype.card (Path v u) := by
    rw [eW.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    exact finrank_biIdemp K V hacyc v u
  rw [hfin]
  push_cast
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold pathCard
  rfl
theorem finrank_opWeight_dualResQ1 (hacyc : IsAcyclic V) (w u : V) :
    (Module.finrank K (opWeight K V (X := DualHom (PA K V) (ResQ1 K V w)) u) : ℤ) =
      ∑ x : V, ∑ y : V, pathCard hacyc w y * arrowCard x y * pathCard hacyc x u := by
  classical
  have _ : FiniteDimensional K (PA K V) := finiteDimensional_pathAlgebra hacyc
  let _ : ∀ y : V, Fintype (Path w y) :=
    fun y => @Fintype.ofFinite _ (finite_path hacyc w y)
  let _ : ∀ x : V, Fintype (Path x u) :=
    fun x => @Fintype.ofFinite _ (finite_path hacyc x u)
  let e₁ := dualResQ1Equiv K V hacyc w
  let eW : opWeight K V (X := DualHom (PA K V) (ResQ1 K V w)) u ≃ₗ[K]
      ((α : AKey V) → Path w α.2.1 → BiIdemp K V α.1 u) :=
    { toFun := fun ψ α p =>
        ⟨(e₁ ψ.1 α p).1,
         ⟨(e₁ ψ.1 α p).2, by
           have h := congrFun (congrFun (e₁.map_smul (op (idemp K u)) ψ.1) α) p
           rw [ψ.2] at h
           exact (congrArg Subtype.val h).symm⟩⟩
      invFun := fun f =>
        ⟨e₁.symm (fun α p => ⟨(f α p).1, (f α p).2.1⟩), by
          change op (idemp K u) • e₁.symm _ = e₁.symm _
          rw [← e₁.symm.map_smul]
          congr 1
          funext α p
          exact Subtype.ext (f α p).2.2⟩
      left_inv := fun ψ => Subtype.ext (e₁.symm_apply_apply ψ.1)
      right_inv := fun f => by
        funext α p
        apply Subtype.ext
        change (e₁ (e₁.symm (fun α p => ⟨(f α p).1, (f α p).2.1⟩)) α p).1 = (f α p).1
        rw [e₁.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun c ψ => by
        funext α p
        apply Subtype.ext
        have h1 : c • ψ.1 = (c • (1 : (PA K V)ᵐᵒᵖ)) • ψ.1 := by
          symm; rw [smul_assoc, one_smul]
        change (e₁ (c • ψ.1) α p).1 = c • (e₁ ψ.1 α p).1
        rw [h1, e₁.map_smul, smul_assoc, one_smul]
        rfl }
  have hfin : Module.finrank K (opWeight K V (X := DualHom (PA K V) (ResQ1 K V w)) u) =
      ∑ α : AKey V, Fintype.card (Path w α.2.1) * Fintype.card (Path α.1 u) := by
    rw [eW.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    exact finrank_biIdemp K V hacyc α.1 u
  rw [hfin]
  have hsig : (∑ α : AKey V,
      Fintype.card (Path w α.2.1) * Fintype.card (Path α.1 u)) =
      ∑ x : V, ∑ y : V,
        Fintype.card (Path w y) * Fintype.card (x ⟶ y) * Fintype.card (Path x u) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (∑ _ : x ⟶ y, Fintype.card (Path w y) * Fintype.card (Path x u)) = _
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  rw [hsig]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold pathCard arrowCard
  have h1 : (Fintype.card (Path w y) : ℤ) =
      (@Fintype.card (Path w y) (@Fintype.ofFinite _ (finite_path hacyc w y)) : ℤ) :=
    congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))
  have h2 : (Fintype.card (Path x u) : ℤ) =
      (@Fintype.card (Path x u) (@Fintype.ofFinite _ (finite_path hacyc x u)) : ℤ) :=
    congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))
  rw [h1, h2]
noncomputable def liftOpWeightDual {P₁ P₀ : Type}
    [AddCommGroup P₁] [Module (PA K V) P₁]
    [AddCommGroup P₀] [Module (PA K V) P₀]
    (f : P₁ →ₗ[PA K V] P₀) (u : V)
    (φ : Module.Dual K (opWeight K V (X := Transpose (PA K V) f) u)) :
    ARTranslate K (PA K V) f :=
  let T := Transpose (PA K V) f
  let pr : T → opWeight K V (X := T) u := fun y =>
    ⟨op (idemp K u) • y, by
      change op (idemp K u) • (op (idemp K u) • y) = _
      rw [smul_smul, ← MulOpposite.op_mul, idemp_mul_self]⟩
  ⟨{ toFun := fun y => φ (pr y)
     map_add' := fun y₁ y₂ => by
       have h : pr (y₁ + y₂) = pr y₁ + pr y₂ := Subtype.ext (smul_add _ _ _)
       rw [h, map_add]
     map_smul' := fun c y => by
       have h : pr (c • y) = c • pr y := Subtype.ext (by
         change op (idemp K u) • (c • y) = c • (op (idemp K u) • y)
         have hcy : c • y = (c • (1 : (PA K V)ᵐᵒᵖ)) • y := by
           symm; rw [smul_assoc, one_smul]
         conv_lhs => rw [hcy]
         rw [smul_smul, mul_smul_comm, mul_one, smul_assoc])
       rw [h, map_smul]; rfl }⟩
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem idemp_smul_liftOpWeightDual {P₁ P₀ : Type}
    [AddCommGroup P₁] [Module (PA K V) P₁]
    [AddCommGroup P₀] [Module (PA K V) P₀]
    (f : P₁ →ₗ[PA K V] P₀) (u : V)
    (φ : Module.Dual K (opWeight K V (X := Transpose (PA K V) f) u)) :
    idemp K u • liftOpWeightDual K V f u φ = liftOpWeightDual K V f u φ := by
  apply congrArg ARTranslate.mk
  refine LinearMap.ext fun y => ?_
  change φ ⟨op (idemp K u) • (op (idemp K u) • y), _⟩ =
    φ ⟨op (idemp K u) • y, _⟩
  congr 1
  apply Subtype.ext
  change op (idemp K u) • (op (idemp K u) • y) = _
  rw [smul_smul, ← MulOpposite.op_mul, idemp_mul_self]
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem liftOpWeightDual_add {P₁ P₀ : Type}
    [AddCommGroup P₁] [Module (PA K V) P₁]
    [AddCommGroup P₀] [Module (PA K V) P₀]
    (f : P₁ →ₗ[PA K V] P₀) (u : V)
    (φ₁ φ₂ : Module.Dual K (opWeight K V (X := Transpose (PA K V) f) u)) :
    liftOpWeightDual K V f u (φ₁ + φ₂) =
      liftOpWeightDual K V f u φ₁ + liftOpWeightDual K V f u φ₂ :=
  congrArg ARTranslate.mk (LinearMap.ext fun _ => rfl)
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
theorem liftOpWeightDual_smul {P₁ P₀ : Type}
    [AddCommGroup P₁] [Module (PA K V) P₁]
    [AddCommGroup P₀] [Module (PA K V) P₀]
    (f : P₁ →ₗ[PA K V] P₀) (u : V) (c : K)
    (φ : Module.Dual K (opWeight K V (X := Transpose (PA K V) f) u)) :
    liftOpWeightDual K V f u (c • φ) =
      algebraMap K (PA K V) c • liftOpWeightDual K V f u φ := by
  apply congrArg ARTranslate.mk
  refine LinearMap.ext fun y => ?_
  change c * φ ⟨op (idemp K u) • y, _⟩ =
    φ ⟨op (idemp K u) • (op (algebraMap K (PA K V) c) • y), _⟩
  have h1 : (⟨op (idemp K u) •
        (op (algebraMap K (PA K V) c) • y), by
        change op (idemp K u) • (op (idemp K u) • _) = _
        rw [smul_smul, ← MulOpposite.op_mul, idemp_mul_self]⟩ :
      opWeight K V (X := Transpose (PA K V) f) u) =
      c • ⟨op (idemp K u) • y, by
        change op (idemp K u) • (op (idemp K u) • y) = _
        rw [smul_smul, ← MulOpposite.op_mul, idemp_mul_self]⟩ := by
    apply Subtype.ext
    change op (idemp K u) • (op (algebraMap K (PA K V) c) • y) =
      c • (op (idemp K u) • y)
    have hK : ∀ z : Transpose (PA K V) f,
        op (algebraMap K (PA K V) c) • z = c • z := by
      intro z
      induction z using Submodule.Quotient.induction_on with
      | _ ψ =>
        apply congrArg Submodule.Quotient.mk
        apply congrArg DualHom.mk
        refine LinearMap.ext fun _ => rfl
    rw [smul_smul, ← MulOpposite.op_mul, Algebra.commutes, MulOpposite.op_mul, ← smul_smul, hK]
  rw [h1, map_smul, smul_eq_mul]
theorem finrank_opWeight_transpose (hacyc : IsAcyclic V) (w v u : V)
    (eTau : ARTranslate K (PA K V) (resD K V w) ≃ₗ[PA K V]
            ProjIdemp (PA K V) (idemp K v)) :
    (Module.finrank K (opWeight K V (X := Transpose (PA K V) (resD K V w)) u) : ℤ) =
      pathCard hacyc u v := by
  let _ : Fintype (Path u v) := @Fintype.ofFinite _ (finite_path hacyc u v)
  have _ : FiniteDimensional K (Transpose (PA K V) (resD K V w)) :=
    finiteDimensional_transpose_resD K V hacyc w
  let T := Transpose (PA K V) (resD K V w)
  let eDual : Module.Dual K (opWeight K V (X := T) u) ≃ₗ[K] BiIdemp K V u v :=
    { toFun := fun φ =>
        ⟨(eTau (liftOpWeightDual K V (resD K V w) u φ)).1,
         ⟨by
           have h := congrArg Subtype.val
             (eTau.map_smul (idemp K u) (liftOpWeightDual K V (resD K V w) u φ))
           rw [idemp_smul_liftOpWeightDual] at h
           exact h.symm,
          (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp
            (eTau (liftOpWeightDual K V (resD K V w) u φ)).2⟩⟩
      invFun := fun x =>
        let α := eTau.symm ⟨x.1, (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mpr x.2.2⟩
        { toFun := fun y => α.toLinearMap y.1
          map_add' := fun _ _ => α.toLinearMap.map_add _ _
          map_smul' := fun c y => α.toLinearMap.map_smul c y.1 }
      left_inv := fun φ => by
        refine LinearMap.ext fun y => ?_
        have h : (⟨(eTau (liftOpWeightDual K V (resD K V w) u φ)).1,
            (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mpr
              ((mem_projIdemp_iff (idemp_mul_self (K := K) v)).mp
                (eTau (liftOpWeightDual K V (resD K V w) u φ)).2)⟩ :
            ProjIdemp (PA K V) (idemp K v)) =
            eTau (liftOpWeightDual K V (resD K V w) u φ) := Subtype.ext rfl
        change (eTau.symm _).toLinearMap y.1 = φ y
        rw [h, eTau.symm_apply_apply]
        change φ ⟨op (idemp K u) • y.1, _⟩ = φ y
        congr 1; exact Subtype.ext y.2
      right_inv := fun x => by
        apply Subtype.ext
        let xp : ProjIdemp (PA K V) (idemp K v) :=
          ⟨x.1, (mem_projIdemp_iff (idemp_mul_self (K := K) v)).mpr x.2.2⟩
        have hα : liftOpWeightDual K V (resD K V w) u
            { toFun := fun y => (eTau.symm xp).toLinearMap y.1
              map_add' := fun _ _ => (eTau.symm xp).toLinearMap.map_add _ _
              map_smul' := fun c y => (eTau.symm xp).toLinearMap.map_smul c y.1 } =
            eTau.symm xp := by
          have h1 : idemp K u • xp = xp := Subtype.ext x.2.1
          have h2 : idemp K u • eTau.symm xp = eTau.symm xp := by
            rw [← eTau.symm.map_smul, h1]
          exact h2
        change (eTau _).1 = x.1
        rw [hα, eTau.apply_symm_apply]
      map_add' := fun φ₁ φ₂ => by
        apply Subtype.ext
        change (eTau (liftOpWeightDual K V (resD K V w) u (φ₁ + φ₂))).1 =
          (eTau (liftOpWeightDual K V (resD K V w) u φ₁)).1 +
          (eTau (liftOpWeightDual K V (resD K V w) u φ₂)).1
        rw [liftOpWeightDual_add, eTau.map_add]; rfl
      map_smul' := fun c φ => by
        apply Subtype.ext
        change (eTau (liftOpWeightDual K V (resD K V w) u (c • φ))).1 =
          c • (eTau (liftOpWeightDual K V (resD K V w) u φ)).1
        rw [liftOpWeightDual_smul, eTau.map_smul]
        change algebraMap K (PA K V) c * _ = _
        rw [Algebra.smul_def] }
  have hfin : Module.finrank K (opWeight K V (X := T) u) = Fintype.card (Path u v) := by
    rw [← Subspace.dual_finrank_eq, eDual.finrank_eq, finrank_biIdemp K V hacyc u v]
  rw [hfin]
  unfold pathCard
  exact congrArg Nat.cast (Fintype.card_congr (Equiv.refl _))
theorem forward_main (hacyc : IsAcyclic V) (htau : HasTauIsoA K V) :
    ∀ v₀ : V, QuiverIso {v : V // SameComponent v₀ v} A3Sink ∨
              QuiverIso {v : V // SameComponent v₀ v} A3Source := by
  obtain ⟨π, hπ⟩ := exists_perm_tau_iso_proj K V hacyc htau
  refine classify_components_of_cartan_eq hacyc π ?_
  intro w u
  rcases hπ w with ⟨eTau⟩
  have hfin0 : FiniteDimensional K (DualHom (PA K V) (ResQ0 K V w)) := by
    have _ : FiniteDimensional K (PA K V) := finiteDimensional_pathAlgebra hacyc
    have _ : ∀ v : V, Fintype (Path w v) :=
      fun v => @Fintype.ofFinite _ (finite_path hacyc w v)
    have _ : ∀ v : V,
        FiniteDimensional K (RightIdemp (PA K V) (idemp K v)) := fun v => by
      let subK : Submodule K (PA K V) :=
        (RightIdemp (PA K V) (idemp K v)).restrictScalars K
      change FiniteDimensional K subK
      infer_instance
    exact Module.Finite.equiv ((dualResQ0Equiv K V hacyc w).restrictScalars K).symm
  have hfin1 : FiniteDimensional K (DualHom (PA K V) (ResQ1 K V w)) :=
    finiteDimensional_dualHom_resQ1 K V hacyc w
  have hfin2 : FiniteDimensional K (Transpose (PA K V) (resD K V w)) :=
    finiteDimensional_transpose_resD K V hacyc w
  have hinj := dualMap_resD_injective K V hacyc w (π w) eTau
  have hex := finrank_opWeight_exact K V
    (dualMap (PA K V) (resD K V w))
    (Submodule.mkQ (LinearMap.range (dualMap (PA K V) (resD K V w))))
    hinj (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm u
  have hexZ : (Module.finrank K (opWeight K V (X := DualHom (PA K V) (ResQ1 K V w)) u) : ℤ) =
      (Module.finrank K (opWeight K V (X := DualHom (PA K V) (ResQ0 K V w)) u) : ℤ) +
      (Module.finrank K (opWeight K V (X := Transpose (PA K V) (resD K V w)) u) : ℤ) := by
    exact_mod_cast hex
  rw [finrank_opWeight_dualResQ1 K V hacyc w u,
      finrank_opWeight_dualResQ0 K V hacyc w u,
      finrank_opWeight_transpose K V hacyc w (π w) u eTau] at hexZ
  linarith
end CartanAndForward
section ComponentStructure
variable {V : Type} [Fintype V] [DecidableEq V] [Quiver.{0} V] [∀ u v : V, Fintype (u ⟶ v)]
def cSet (V : Type) [Quiver.{0} V] : Setoid V where
  r := SameComponent
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, sameComponent_symm, sameComponent_trans⟩
def swap02 (i : Fin 3) : Fin 3 :=
  if i = 0 then 2 else if i = 2 then 0 else 1
theorem swap02_invol (i : Fin 3) : swap02 (swap02 i) = i := by
  fin_cases i <;> rfl
structure CompData (V : Type) [Quiver.{0} V] where
  isSink : Quotient (cSet V) → Prop
  idx : V → Fin 3
  vert : Quotient (cSet V) → Fin 3 → V
  vert_comp : ∀ (c : Quotient (cSet V)) (i : Fin 3), Quotient.mk (cSet V) (vert c i) = c
  idx_vert : ∀ (c : Quotient (cSet V)) (i : Fin 3), idx (vert c i) = i
  vert_idx : ∀ v : V, vert (Quotient.mk (cSet V) v) (idx v) = v
  arrow_iff_sink : ∀ {u v : V},
    isSink (Quotient.mk (cSet V) u) →
      (Nonempty (u ⟶ v) ↔
        Quotient.mk (cSet V) u = Quotient.mk (cSet V) v ∧
        ((idx u = 0 ∧ idx v = 1) ∨ (idx u = 2 ∧ idx v = 1)))
  arrow_iff_source : ∀ {u v : V},
    ¬ isSink (Quotient.mk (cSet V) u) →
      (Nonempty (u ⟶ v) ↔
        Quotient.mk (cSet V) u = Quotient.mk (cSet V) v ∧
        ((idx u = 1 ∧ idx v = 0) ∨ (idx u = 1 ∧ idx v = 2)))
  arrow_subsingleton : ∀ u v : V, Subsingleton (u ⟶ v)
omit [Fintype V] [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] in
noncomputable def buildCompData
    (hcomp : ∀ v₀ : V, QuiverIso {v : V // SameComponent v₀ v} A3Sink ∨
                        QuiverIso {v : V // SameComponent v₀ v} A3Source) : CompData V := by
  classical
  let rep : Quotient (cSet V) → V := fun c => Quotient.out c
  have hrep : ∀ c, Quotient.mk (cSet V) (rep c) = c := fun c => Quotient.out_eq c
  have hsame_rep : ∀ v : V, SameComponent (rep (Quotient.mk (cSet V) v)) v := fun v =>
    Quotient.exact (hrep (Quotient.mk (cSet V) v))
  let isSink : Quotient (cSet V) → Prop :=
    fun c => QuiverIso {v : V // SameComponent (rep c) v} A3Sink
  have hsource : ∀ c, ¬ isSink c → QuiverIso {v : V // SameComponent (rep c) v} A3Source :=
    fun c hns => (hcomp (rep c)).resolve_left hns
  let eqFin : ∀ c : Quotient (cSet V), {v : V // SameComponent (rep c) v} ≃ Fin 3 := fun c =>
    if h : isSink c then h.choose else (hsource c h).choose
  have hEdgeSink : ∀ c (h : isSink c) (x y : {v : V // SameComponent (rep c) v}),
      Nonempty ((x.1 ⟶ y.1) ≃
        PLift ((eqFin c x = (0 : Fin 3) ∧ eqFin c y = (1 : Fin 3)) ∨
               (eqFin c x = (2 : Fin 3) ∧ eqFin c y = (1 : Fin 3)))) := by
    intro c h x y
    have heq : eqFin c = h.choose := dif_pos h
    rw [heq]
    exact h.choose_spec x y
  have hEdgeSource : ∀ c (h : ¬ isSink c) (x y : {v : V // SameComponent (rep c) v}),
      Nonempty ((x.1 ⟶ y.1) ≃
        PLift ((eqFin c x = (1 : Fin 3) ∧ eqFin c y = (0 : Fin 3)) ∨
               (eqFin c x = (1 : Fin 3) ∧ eqFin c y = (2 : Fin 3)))) := by
    intro c h x y
    have heq : eqFin c = (hsource c h).choose := dif_neg h
    rw [heq]
    exact (hsource c h).choose_spec x y
  have heqFin_cast : ∀ {c₁ c₂ : Quotient (cSet V)} (hc : c₁ = c₂) (x : V)
      (h1 : SameComponent (rep c₁) x) (h2 : SameComponent (rep c₂) x),
      eqFin c₁ ⟨x, h1⟩ = eqFin c₂ ⟨x, h2⟩ := by
    rintro c₁ _ rfl x h1 h2; rfl
  let idx : V → Fin 3 := fun v => eqFin (Quotient.mk (cSet V) v) ⟨v, hsame_rep v⟩
  let vert : Quotient (cSet V) → Fin 3 → V := fun c i => ((eqFin c).symm i).1
  have hvert_comp : ∀ c i, Quotient.mk (cSet V) (vert c i) = c := fun c i => by
    have hsc : SameComponent (rep c) (vert c i) := ((eqFin c).symm i).2
    exact (Quotient.sound (sameComponent_symm hsc)).trans (hrep c)
  have hidx_vert : ∀ c i, idx (vert c i) = i := by
    intro c i
    have hc : Quotient.mk (cSet V) (vert c i) = c := hvert_comp c i
    dsimp only [idx]
    rw [heqFin_cast hc (vert c i) (hsame_rep (vert c i)) ((eqFin c).symm i).2]
    exact (eqFin c).apply_symm_apply i
  have hvert_idx : ∀ v : V, vert (Quotient.mk (cSet V) v) (idx v) = v := fun v => by
    dsimp only [vert, idx]
    exact congrArg Subtype.val ((eqFin (Quotient.mk (cSet V) v)).symm_apply_apply ⟨v, hsame_rep v⟩)
  refine
    { isSink := isSink
      idx := idx
      vert := vert
      vert_comp := hvert_comp
      idx_vert := hidx_vert
      vert_idx := hvert_idx
      arrow_iff_sink := fun {u v} hs => ?_
      arrow_iff_source := fun {u v} hns => ?_
      arrow_subsingleton := fun u v => ?_ }
  · constructor
    · intro huv
      have hsc : SameComponent u v := Relation.ReflTransGen.single (Or.inl huv)
      have hq : Quotient.mk (cSet V) u = Quotient.mk (cSet V) v := Quotient.sound hsc
      refine ⟨hq, ?_⟩
      let c := Quotient.mk (cSet V) u
      have hv_sc : SameComponent (rep c) v := sameComponent_trans (hsame_rep u) hsc
      rcases hEdgeSink c hs ⟨u, hsame_rep u⟩ ⟨v, hv_sc⟩ with ⟨e⟩
      have hp := (e huv.some).down
      have hiv : eqFin c ⟨v, hv_sc⟩ = idx v := heqFin_cast hq v hv_sc (hsame_rep v)
      rw [hiv] at hp
      exact hp
    · rintro ⟨hq, hidx⟩
      let c := Quotient.mk (cSet V) u
      have hv_sc : SameComponent (rep c) v := by
        have h1 := hsame_rep v; rwa [← hq] at h1
      rcases hEdgeSink c hs ⟨u, hsame_rep u⟩ ⟨v, hv_sc⟩ with ⟨e⟩
      have hiv : eqFin c ⟨v, hv_sc⟩ = idx v := heqFin_cast hq v hv_sc (hsame_rep v)
      rw [← hiv] at hidx
      exact ⟨e.symm ⟨hidx⟩⟩
  · constructor
    · intro huv
      have hsc : SameComponent u v := Relation.ReflTransGen.single (Or.inl huv)
      have hq : Quotient.mk (cSet V) u = Quotient.mk (cSet V) v := Quotient.sound hsc
      refine ⟨hq, ?_⟩
      let c := Quotient.mk (cSet V) u
      have hv_sc : SameComponent (rep c) v := sameComponent_trans (hsame_rep u) hsc
      rcases hEdgeSource c hns ⟨u, hsame_rep u⟩ ⟨v, hv_sc⟩ with ⟨e⟩
      have hp := (e huv.some).down
      have hiv : eqFin c ⟨v, hv_sc⟩ = idx v := heqFin_cast hq v hv_sc (hsame_rep v)
      rw [hiv] at hp
      exact hp
    · rintro ⟨hq, hidx⟩
      let c := Quotient.mk (cSet V) u
      have hv_sc : SameComponent (rep c) v := by
        have h1 := hsame_rep v; rwa [← hq] at h1
      rcases hEdgeSource c hns ⟨u, hsame_rep u⟩ ⟨v, hv_sc⟩ with ⟨e⟩
      have hiv : eqFin c ⟨v, hv_sc⟩ = idx v := heqFin_cast hq v hv_sc (hsame_rep v)
      rw [← hiv] at hidx
      exact ⟨e.symm ⟨hidx⟩⟩
  · refine ⟨fun a b => ?_⟩
    have hsc : SameComponent u v := Relation.ReflTransGen.single (Or.inl ⟨a⟩)
    let c := Quotient.mk (cSet V) u
    have hv_sc : SameComponent (rep c) v := sameComponent_trans (hsame_rep u) hsc
    by_cases hs : isSink c
    · rcases hEdgeSink c hs ⟨u, hsame_rep u⟩ ⟨v, hv_sc⟩ with ⟨e⟩
      exact e.injective (Subsingleton.elim _ _)
    · rcases hEdgeSource c hs ⟨u, hsame_rep u⟩ ⟨v, hv_sc⟩ with ⟨e⟩
      exact e.injective (Subsingleton.elim _ _)
namespace CompData
variable {V : Type} [Quiver.{0} V] (D : CompData V)
def σV : V ≃ V where
  toFun v := D.vert (Quotient.mk (cSet V) v) (swap02 (D.idx v))
  invFun v := D.vert (Quotient.mk (cSet V) v) (swap02 (D.idx v))
  left_inv v := by
    dsimp only
    have hc := D.vert_comp (Quotient.mk (cSet V) v) (swap02 (D.idx v))
    have hi := D.idx_vert (Quotient.mk (cSet V) v) (swap02 (D.idx v))
    rw [hc, hi, swap02_invol, D.vert_idx]
  right_inv v := by
    dsimp only
    have hc := D.vert_comp (Quotient.mk (cSet V) v) (swap02 (D.idx v))
    have hi := D.idx_vert (Quotient.mk (cSet V) v) (swap02 (D.idx v))
    rw [hc, hi, swap02_invol, D.vert_idx]
theorem σV_comp (v : V) :
    Quotient.mk (cSet V) (D.σV v) = Quotient.mk (cSet V) v :=
  D.vert_comp _ _
theorem idx_σV (v : V) : D.idx (D.σV v) = swap02 (D.idx v) :=
  D.idx_vert _ _
theorem σV_invol (v : V) : D.σV (D.σV v) = v :=
  D.σV.left_inv v
theorem vert_eq_iff {c₁ c₂ : Quotient (cSet V)} {i₁ i₂ : Fin 3} :
    D.vert c₁ i₁ = D.vert c₂ i₂ ↔ c₁ = c₂ ∧ i₁ = i₂ := by
  constructor
  · intro h
    have hc : c₁ = c₂ := by
      rw [← D.vert_comp c₁ i₁, ← D.vert_comp c₂ i₂, h]
    have hi : i₁ = i₂ := by
      rw [← D.idx_vert c₁ i₁, ← D.idx_vert c₂ i₂, h]
    exact ⟨hc, hi⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem eq_iff_comp_idx {u v : V} :
    u = v ↔ Quotient.mk (cSet V) u = Quotient.mk (cSet V) v ∧ D.idx u = D.idx v := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hc, hi⟩
    rw [← D.vert_idx u, ← D.vert_idx v, hc, hi]
theorem arrowKey_eq (D : CompData V) {u₁ u₂ v₁ v₂ : V} (a₁ : u₁ ⟶ v₁) (a₂ : u₂ ⟶ v₂)
    (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (⟨u₁, v₁, a₁⟩ : AKey V) = ⟨u₂, v₂, a₂⟩ := by
  subst hu; subst hv
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ((D.arrow_subsingleton _ _).elim _ _))))
theorem pathKey_nil_eq {u₁ u₂ : V} (hu : u₁ = u₂) :
    (⟨u₁, u₁, Path.nil⟩ : PathKey V) = ⟨u₂, u₂, Path.nil⟩ := by
  subst hu; rfl
theorem pathKey_arrow_eq (D : CompData V) {u₁ u₂ v₁ v₂ : V} (a₁ : u₁ ⟶ v₁) (a₂ : u₂ ⟶ v₂)
    (hu : u₁ = u₂) (hv : v₁ = v₂) :
    (⟨u₁, v₁, Path.nil.cons a₁⟩ : PathKey V) = ⟨u₂, v₂, Path.nil.cons a₂⟩ := by
  subst hu; subst hv
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
    (congrArg (Path.cons .nil) ((D.arrow_subsingleton _ _).elim _ _)))))
theorem arrow_comp (_D : CompData V) {u v : V} (a : u ⟶ v) :
    Quotient.mk (cSet V) u = Quotient.mk (cSet V) v :=
  Quotient.sound (Relation.ReflTransGen.single (Or.inl ⟨a⟩))
theorem arrow_ne (D : CompData V) {u v : V} (a : u ⟶ v) : u ≠ v := by
  intro h; subst h
  by_cases hs : D.isSink (Quotient.mk (cSet V) u)
  · have hidx := ((D.arrow_iff_sink hs).mp ⟨a⟩).2
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hidx := ((D.arrow_iff_source hs).mp ⟨a⟩).2
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
theorem no_composable_arrows (D : CompData V) {u v w : V} (a : u ⟶ v) (b : v ⟶ w) : False := by
  have hq : Quotient.mk (cSet V) u = Quotient.mk (cSet V) v := D.arrow_comp a
  by_cases hs : D.isSink (Quotient.mk (cSet V) u)
  · have ha := ((D.arrow_iff_sink hs).mp ⟨a⟩).2
    have hb := ((D.arrow_iff_sink (hq ▸ hs)).mp ⟨b⟩).2
    rcases ha with ⟨_, hv1⟩ | ⟨_, hv1⟩ <;> rcases hb with ⟨hv2, _⟩ | ⟨hv2, _⟩ <;> omega
  · have ha := ((D.arrow_iff_source hs).mp ⟨a⟩).2
    have hb := ((D.arrow_iff_source (hq ▸ hs)).mp ⟨b⟩).2
    rcases ha with ⟨_, hv1⟩ | ⟨_, hv1⟩ <;> rcases hb with ⟨hv2, _⟩ | ⟨hv2, _⟩ <;> omega
theorem path_length_le_one (D : CompData V) : ∀ {u v : V} (p : Path u v), p.length ≤ 1
  | _, _, .nil => by simp
  | _, _, .cons .nil _ => by simp
  | _, _, .cons (.cons _ a) b => (D.no_composable_arrows a b).elim
noncomputable def σHom {u v : V} (a : u ⟶ v) : D.σV u ⟶ D.σV v := by
  have hne : Nonempty (D.σV u ⟶ D.σV v) := by
    by_cases hs : D.isSink (Quotient.mk (cSet V) u)
    · have h1 := (D.arrow_iff_sink hs).mp ⟨a⟩
      have hs' : D.isSink (Quotient.mk (cSet V) (D.σV u)) := by rwa [D.σV_comp]
      rw [D.arrow_iff_sink hs']
      refine ⟨by rw [D.σV_comp, D.σV_comp, h1.1], ?_⟩
      rw [D.idx_σV, D.idx_σV]
      rcases h1.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · right; rw [hu, hv]; decide
      · left; rw [hu, hv]; decide
    · have h1 := (D.arrow_iff_source hs).mp ⟨a⟩
      have hs' : ¬ D.isSink (Quotient.mk (cSet V) (D.σV u)) := by rwa [D.σV_comp]
      rw [D.arrow_iff_source hs']
      refine ⟨by rw [D.σV_comp, D.σV_comp, h1.1], ?_⟩
      rw [D.idx_σV, D.idx_σV]
      rcases h1.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · right; rw [hu, hv]; decide
      · left; rw [hu, hv]; decide
  exact Classical.choice hne
noncomputable def σArrow : AKey V ≃ AKey V where
  toFun α := ⟨D.σV α.1, D.σV α.2.1, D.σHom α.2.2⟩
  invFun α := ⟨D.σV α.1, D.σV α.2.1, D.σHom α.2.2⟩
  left_inv α := D.arrowKey_eq _ _ (D.σV_invol α.1) (D.σV_invol α.2.1)
  right_inv α := D.arrowKey_eq _ _ (D.σV_invol α.1) (D.σV_invol α.2.1)
theorem σArrow_invol (α : AKey V) : D.σArrow (D.σArrow α) = α :=
  D.σArrow.left_inv α
theorem σArrow_ne (α : AKey V) : D.σArrow α ≠ α := by
  intro h
  have h1 : D.σV α.1 = α.1 := congrArg Sigma.fst h
  have h2 : D.σV α.2.1 = α.2.1 := congrArg (fun k : AKey V => k.2.1) h
  have hi1 : swap02 (D.idx α.1) = D.idx α.1 := by rw [← D.idx_σV, h1]
  have hi2 : swap02 (D.idx α.2.1) = D.idx α.2.1 := by rw [← D.idx_σV, h2]
  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
  · rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨hu, _⟩ | ⟨hu, _⟩
    · rw [hu] at hi1; exact absurd hi1 (by decide)
    · rw [hu] at hi1; exact absurd hi1 (by decide)
  · rcases ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2 with ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv] at hi2; exact absurd hi2 (by decide)
    · rw [hv] at hi2; exact absurd hi2 (by decide)
noncomputable def arrowSign (K : Type) [Field K] (α : AKey V) : K := by
  classical
  exact if D.isSink (Quotient.mk (cSet V) α.1) then
    if D.idx α.1 = (0 : Fin 3) then (1 : K) else (-1 : K)
  else
    if D.idx α.2.1 = (0 : Fin 3) then (1 : K) else (-1 : K)
theorem arrowSign_σArrow (K : Type) [Field K] (α : AKey V) :
    D.arrowSign K (D.σArrow α) = -D.arrowSign K α := by
  classical
  unfold arrowSign
  change (if D.isSink (Quotient.mk (cSet V) (D.σV α.1)) then
      if D.idx (D.σV α.1) = (0 : Fin 3) then (1 : K) else (-1 : K)
    else
      if D.idx (D.σV α.2.1) = (0 : Fin 3) then (1 : K) else (-1 : K)) = _
  rw [D.σV_comp, D.idx_σV, D.idx_σV]
  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
  · rw [if_pos hs, if_pos hs]
    rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨hu, _⟩ | ⟨hu, _⟩
    · rw [hu]; simp [swap02]
    · rw [hu]; simp [swap02]
  · rw [if_neg hs, if_neg hs]
    rcases ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2 with ⟨_, hv⟩ | ⟨_, hv⟩
    · rw [hv]; simp [swap02]
    · rw [hv]; simp [swap02]
theorem arrowSign_mul_self (K : Type) [Field K] (α : AKey V) :
    D.arrowSign K α * D.arrowSign K α = 1 := by
  classical
  unfold arrowSign
  split_ifs <;> ring
noncomputable def σPath (D : CompData V) : ∀ {u v : V}, Path u v → Path (D.σV u) (D.σV v)
  | _, _, .nil => .nil
  | _, _, .cons p a => (D.σPath p).cons (D.σHom a)
theorem σPath_comp (D : CompData V) {u v w : V} (p : Path u v) (q : Path v w) :
    D.σPath (p.comp q) = (D.σPath p).comp (D.σPath q) := by
  induction q with
  | nil => simp [σPath]
  | cons q a ih => simp only [Path.comp_cons, σPath, ih]
theorem pathCastLeft_length {u u' v : V} (h : u = u') (p : Path u' v) :
    (pathCastLeft h p).length = p.length := by
  cases h; rfl
theorem σPath_length (D : CompData V) {u v : V} (p : Path u v) :
    (D.σPath p).length = p.length := by
  induction p with
  | nil => simp [σPath]
  | cons _ _ ih => simp only [σPath, Path.length_cons, ih]
theorem σKey_invol (D : CompData V) : ∀ k : PathKey V,
    (⟨D.σV (D.σV k.1), D.σV (D.σV k.2.1), D.σPath (D.σPath k.2.2)⟩ : PathKey V) = k
  | ⟨u, _, .nil⟩ => by simp only [σPath]; exact pathKey_nil_eq (D.σV_invol u)
  | ⟨u, v, .cons .nil a⟩ => by
      simp only [σPath]; exact D.pathKey_arrow_eq (D.σHom (D.σHom a)) a (D.σV_invol u) (D.σV_invol v)
  | ⟨_, _, .cons (.cons _ a) b⟩ => (D.no_composable_arrows a b).elim
noncomputable def σKey (D : CompData V) : PathKey V ≃ PathKey V where
  toFun k := ⟨D.σV k.1, D.σV k.2.1, D.σPath k.2.2⟩
  invFun k := ⟨D.σV k.1, D.σV k.2.1, D.σPath k.2.2⟩
  left_inv k := D.σKey_invol k
  right_inv k := D.σKey_invol k
noncomputable def autσ (K : Type) [Field K] [Fintype V] :
    PA K V ≃ₐ[K] PA K V := by
  classical
  let fLin : PA K V ≃ₗ[K] PA K V :=
    (paEquiv K V).trans
      ((Finsupp.domLCongr (R := K) (M := K) D.σKey).trans (paEquiv K V).symm)
  have hf_single : ∀ {u v : V} (p : Path u v) (c : K),
      fLin (single p c) = single (D.σPath p) c := by
    intro u v p c
    apply pathAlgebra_ext
    change Finsupp.equivMapDomain D.σKey (Finsupp.single ⟨u, v, p⟩ c) =
      Finsupp.single (D.σKey ⟨u, v, p⟩) c
    exact Finsupp.equivMapDomain_single D.σKey ⟨u, v, p⟩ c
  have hf_invol : ∀ x : PA K V, fLin (fLin x) = x := by
    intro x
    apply pathAlgebra_ext
    ext k
    change (Finsupp.equivMapDomain D.σKey (Finsupp.equivMapDomain D.σKey x.toFinsupp)) k =
      x.toFinsupp k
    rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
    have hkk : D.σKey.symm (D.σKey.symm k) = k := D.σKey.left_inv k
    rw [hkk]
  have hf_mul : ∀ x y : PA K V, fLin (x * y) = fLin x * fLin y := by
    intro x y
    conv_lhs => rw [sum_single_eq x, sum_single_eq y]
    conv_rhs => rw [sum_single_eq x, sum_single_eq y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    rw [single_mul_single, hf_single, hf_single, single_mul_single]
    by_cases h : r.2.1 = s.1
    · have hσ : D.σV r.2.1 = D.σV s.1 := congrArg D.σV h
      rw [dif_pos h, dif_pos hσ, hf_single]
      rcases r with ⟨u₁, v₁, p₁⟩; rcases s with ⟨u₂, v₂, p₂⟩
      dsimp at h; subst h
      simp only [pathCastLeft, D.σPath_comp]
    · have hσ : D.σV r.2.1 ≠ D.σV s.1 := fun hEq => h (D.σV.injective hEq)
      rw [dif_neg h, dif_neg hσ, map_zero]
  exact
    { toFun := fLin
      invFun := fLin
      left_inv := hf_invol
      right_inv := hf_invol
      map_add' := fLin.map_add
      map_mul' := hf_mul
      commutes' := fun c => by
        change fLin (c • (1 : PA K V)) = c • (1 : PA K V)
        rw [fLin.map_smul]
        congr 1
        rw [← sum_idemp (K := K) (V := V), map_sum]
        have hterm : ∀ v : V, fLin (idemp K v) = idemp K (D.σV v) := fun v => by
          unfold idemp; rw [hf_single]; simp [σPath]
        simp_rw [hterm]
        exact Equiv.sum_comp D.σV (fun v : V => (idemp K v : PA K V)) }
theorem autσ_single (K : Type) [Field K] [Fintype V] {u v : V} (p : Path u v) (c : K) :
    D.autσ K (single p c) = single (D.σPath p) c := by
  classical
  apply pathAlgebra_ext
  change Finsupp.equivMapDomain D.σKey (Finsupp.single ⟨u, v, p⟩ c) =
    Finsupp.single (D.σKey ⟨u, v, p⟩) c
  exact Finsupp.equivMapDomain_single D.σKey ⟨u, v, p⟩ c
theorem autσ_idemp (K : Type) [Field K] [Fintype V] (v : V) :
    D.autσ K (idemp K v) = idemp K (D.σV v) := by
  unfold idemp; rw [D.autσ_single]; simp [σPath]
theorem autσ_arrowElem (K : Type) [Field K] [Fintype V] {u v : V} (a : u ⟶ v) :
    D.autσ K (aElem K a) = aElem K (D.σHom a) := by
  unfold aElem; rw [D.autσ_single]; simp [σPath]
theorem autσ_invol (K : Type) [Field K] [Fintype V] (x : PA K V) :
    D.autσ K (D.autσ K x) = x :=
  (D.autσ K).left_inv x
end CompData
end ComponentStructure
section ExplicitOmega
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
noncomputable def envCoeff (p q : PathKey V) : EA K V →ₗ[K] K :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b => a.toFinsupp p * (unop b).toFinsupp q
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun c b => by
            change a.toFinsupp p * (c * (unop b).toFinsupp q) =
              c * (a.toFinsupp p * (unop b).toFinsupp q)
            ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => add_mul _ _ _
      map_smul' := fun c a => LinearMap.ext fun b => by
        change (c * a.toFinsupp p) * (unop b).toFinsupp q =
          c * (a.toFinsupp p * (unop b).toFinsupp q)
        ring }
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem envCoeff_tmul (p q : PathKey V) (a b : PA K V) :
    envCoeff K V p q (a ⊗ₜ[K] op b) = a.toFinsupp p * b.toFinsupp q := rfl
noncomputable def stdP1Gen (α : AKey V) : StdP1 K V :=
  Pi.single (M := fun β => ProjIdemp (EA K V) (eA K V β)) α
    (projIdempGen (envIdempA_mul_self K V α))
noncomputable def stdP0Gen (w : V) : StdP0 K V :=
  Pi.single (M := fun v => ProjIdemp (EA K V) (eV K V v)) w
    (projIdempGen (envIdempV_mul_self K V w))
noncomputable def dualP1Val (φ : DualHom (EA K V) (StdP1 K V)) (α : AKey V) :
    EA K V :=
  φ.toLinearMap (stdP1Gen K V α)
noncomputable def dualP0Val (ψ : DualHom (EA K V) (StdP0 K V)) (w : V) :
    EA K V :=
  ψ.toLinearMap (stdP0Gen K V w)
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem envIdempA_mul_dualP1Val (φ : DualHom (EA K V) (StdP1 K V)) (α : AKey V) :
    eA K V α * dualP1Val K V φ α = dualP1Val K V φ α := by
  unfold dualP1Val
  have hsm : eA K V α • stdP1Gen K V α = stdP1Gen K V α := by
    funext β
    by_cases h : β = α
    · subst h
      change eA K V β • stdP1Gen K V β β = stdP1Gen K V β β
      simp only [stdP1Gen, Pi.single_eq_same]
      exact Subtype.ext (envIdempA_mul_self K V β)
    · change eA K V α • stdP1Gen K V α β = stdP1Gen K V α β
      simp only [stdP1Gen, Pi.single_eq_of_ne h, smul_zero]
  rw [← smul_eq_mul, ← φ.toLinearMap.map_smul, hsm]
omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem envIdempV_mul_dualP0Val (ψ : DualHom (EA K V) (StdP0 K V)) (w : V) :
    eV K V w * dualP0Val K V ψ w = dualP0Val K V ψ w := by
  unfold dualP0Val
  have hsm : eV K V w • stdP0Gen K V w = stdP0Gen K V w := by
    funext v
    by_cases h : v = w
    · subst h
      change eV K V v • stdP0Gen K V v v = stdP0Gen K V v v
      simp only [stdP0Gen, Pi.single_eq_same]
      exact Subtype.ext (envIdempV_mul_self K V v)
    · change eV K V w • stdP0Gen K V w v = stdP0Gen K V w v
      simp only [stdP0Gen, Pi.single_eq_of_ne h, smul_zero]
  rw [← smul_eq_mul, ← ψ.toLinearMap.map_smul, hsm]
theorem dualP1Val_dualMap_stdD (ψ : DualHom (EA K V) (StdP0 K V)) (α : AKey V) :
    dualP1Val K V (dualMap (EA K V) (stdD K V) ψ) α =
      arrowRight K V α * dualP0Val K V ψ α.2.1 - arrowLeft K V α * dualP0Val K V ψ α.1 := by
  unfold dualP1Val dualP0Val
  change ψ.toLinearMap (stdD K V (stdP1Gen K V α)) = _
  have hstd : stdD K V (stdP1Gen K V α) =
      arrowRight K V α • stdP0Gen K V α.2.1 - arrowLeft K V α • stdP0Gen K V α.1 := by
    funext w
    apply Subtype.ext
    change ((∑ β : AKey V, if β.2.1 = w then (stdP1Gen K V α β).1 * arrowRight K V β else 0) -
      (∑ β : AKey V, if β.1 = w then (stdP1Gen K V α β).1 * arrowLeft K V β else 0)) =
      (arrowRight K V α • stdP0Gen K V α.2.1 w).1 - (arrowLeft K V α • stdP0Gen K V α.1 w).1
    have h1 : (∑ β : AKey V, if β.2.1 = w then (stdP1Gen K V α β).1 * arrowRight K V β else 0) =
        if α.2.1 = w then arrowRight K V α else 0 := by
      rw [Finset.sum_eq_single α]
      · split_ifs
        · simp only [stdP1Gen, Pi.single_eq_same, projIdempGen]
          unfold eA arrowRight aElem
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
            idemp_mul_single, if_pos rfl, idemp_mul_self]
        · rfl
      · intro β _ hβ
        split_ifs
        · simp only [stdP1Gen, Pi.single_eq_of_ne hβ, ZeroMemClass.coe_zero, zero_mul]
        · rfl
      · intro h; exact (h (Finset.mem_univ α)).elim
    have h2 : (∑ β : AKey V, if β.1 = w then (stdP1Gen K V α β).1 * arrowLeft K V β else 0) =
        if α.1 = w then arrowLeft K V α else 0 := by
      rw [Finset.sum_eq_single α]
      · split_ifs
        · simp only [stdP1Gen, Pi.single_eq_same, projIdempGen]
          unfold eA arrowLeft aElem
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
            idemp_mul_self, single_mul_idemp, if_pos rfl]
        · rfl
      · intro β _ hβ
        split_ifs
        · simp only [stdP1Gen, Pi.single_eq_of_ne hβ, ZeroMemClass.coe_zero, zero_mul]
        · rfl
      · intro h; exact (h (Finset.mem_univ α)).elim
    rw [h1, h2]
    congr 1
    · by_cases hw : α.2.1 = w
      · subst hw; simp only [↓reduceIte, stdP0Gen, Pi.single_eq_same]
        exact (arrowRight_mul_envIdempV K V α).symm
      · simp only [if_neg hw, stdP0Gen, Pi.single_eq_of_ne (Ne.symm hw), smul_zero, ZeroMemClass.coe_zero]
    · by_cases hw : α.1 = w
      · subst hw; simp only [↓reduceIte, stdP0Gen, Pi.single_eq_same]
        exact (arrowLeft_mul_envIdempV K V α).symm
      · simp only [if_neg hw, stdP0Gen, Pi.single_eq_of_ne (Ne.symm hw), smul_zero, ZeroMemClass.coe_zero]
  rw [hstd, map_sub, map_smul, map_smul]
  rfl
noncomputable def mkDualP1 (α : AKey V) (z : EA K V)
    (_hz : eA K V α * z = z) :
    DualHom (EA K V) (StdP1 K V) :=
  ⟨{ toFun := fun y => (y α).1 * z
     map_add' := fun _ _ => add_mul _ _ _
     map_smul' := fun _ _ => mul_assoc _ _ _ }⟩
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem dualP1Val_mkDualP1 (α β : AKey V) (z : EA K V)
    (hz : eA K V α * z = z) :
    dualP1Val K V (mkDualP1 K V α z hz) β = if β = α then z else 0 := by
  unfold dualP1Val mkDualP1 stdP1Gen
  by_cases h : β = α
  · subst h; simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    exact hz
  · simp only [if_neg h, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne (Ne.symm h),
      ZeroMemClass.coe_zero, zero_mul]
noncomputable def mkDualP0 (w : V) (z : EA K V)
    (_hz : eV K V w * z = z) :
    DualHom (EA K V) (StdP0 K V) :=
  ⟨{ toFun := fun x => (x w).1 * z
     map_add' := fun _ _ => add_mul _ _ _
     map_smul' := fun _ _ => mul_assoc _ _ _ }⟩
omit [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem dualP0Val_mkDualP0 (w v : V) (z : EA K V)
    (hz : eV K V w * z = z) :
    dualP0Val K V (mkDualP0 K V w z hz) v = if v = w then z else 0 := by
  unfold dualP0Val mkDualP0 stdP0Gen
  by_cases h : v = w
  · subst h; simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    exact hz
  · simp only [if_neg h, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne (Ne.symm h),
      ZeroMemClass.coe_zero, zero_mul]
theorem dualP1_eq_sum_mkDualP1 (φ : DualHom (EA K V) (StdP1 K V)) :
    φ = ∑ α : AKey V, mkDualP1 K V α (dualP1Val K V φ α) (envIdempA_mul_dualP1Val K V φ α) := by
  apply congrArg DualHom.mk
  refine LinearMap.ext fun y => ?_
  have hy : y = ∑ α : AKey V, (y α).1 • stdP1Gen K V α := by
    funext β
    apply Subtype.ext
    simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      smul_eq_mul]
    rw [Finset.sum_eq_single β]
    · simp only [stdP1Gen, Pi.single_eq_same, projIdempGen]
      exact ((mem_projIdemp_iff (envIdempA_mul_self K V β)).mp (y β).2).symm
    · intro α _ hα
      simp only [stdP1Gen, Pi.single_eq_of_ne (Ne.symm hα), ZeroMemClass.coe_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ β)).elim
  conv_lhs => rw [hy, map_sum]
  let evY : DualHom (EA K V) (StdP1 K V) →+ EA K V :=
    { toFun := fun η => η.toLinearMap y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change _ = evY (∑ α : AKey V, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [φ.toLinearMap.map_smul]
  rfl
noncomputable def ωSlot (D : CompData V) (α : AKey V) : EA K V →ₗ[K] K := by
  classical
  let β := D.σArrow α
  let kNilU : PathKey V := ⟨α.1, α.1, Path.nil⟩
  let kNilV : PathKey V := ⟨α.2.1, α.2.1, Path.nil⟩
  let kArr : PathKey V := ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩
  let kPar : PathKey V := ⟨β.1, β.2.1, Path.nil.cons β.2.2⟩
  exact if D.isSink (Quotient.mk (cSet V) α.1) then
    D.arrowSign K α • (envCoeff K V kNilU kPar + envCoeff K V kArr kNilV)
  else
    D.arrowSign K α • (envCoeff K V kNilU kArr + envCoeff K V kPar kNilV)
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem ωSlot_apply_tmul_sink (D : CompData V) (α : AKey V) (a b : PA K V)
    (hs : D.isSink (Quotient.mk (cSet V) α.1)) :
    ωSlot K V D α (a ⊗ₜ[K] op b) =
      D.arrowSign K α *
        (a.toFinsupp ⟨α.1, α.1, Path.nil⟩ *
          b.toFinsupp ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ +
        a.toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ *
          b.toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩) := by
  unfold ωSlot
  rw [if_pos hs]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
omit [DecidableEq V] [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem ωSlot_apply_tmul_source (D : CompData V) (α : AKey V) (a b : PA K V)
    (hs : ¬ D.isSink (Quotient.mk (cSet V) α.1)) :
    ωSlot K V D α (a ⊗ₜ[K] op b) =
      D.arrowSign K α *
        (a.toFinsupp ⟨α.1, α.1, Path.nil⟩ *
          b.toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ +
        a.toFinsupp ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ *
          b.toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩) := by
  unfold ωSlot
  rw [if_neg hs]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
noncomputable def ωRaw (D : CompData V) :
    DualHom (EA K V) (StdP1 K V) →ₗ[K] K where
  toFun φ := ∑ α : AKey V, ωSlot K V D α (dualP1Val K V φ α)
  map_add' φ₁ φ₂ := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    change ωSlot K V D α (dualP1Val K V φ₁ α + dualP1Val K V φ₂ α) = _
    exact map_add _ _ _
  map_smul' c φ := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsm : dualP1Val K V (c • φ) α = c • dualP1Val K V φ α := by
      change dualP1Val K V φ α * algebraMap K (EA K V) c = c • dualP1Val K V φ α
      rw [← Algebra.commutes, ← Algebra.smul_def]
    rw [hsm, map_smul, smul_eq_mul]
theorem ωRaw_dualMap_stdD (D : CompData V)
    (ψ : DualHom (EA K V) (StdP0 K V)) :
    ωRaw K V D (dualMap (EA K V) (stdD K V) ψ) = 0 := by
  classical
  change (∑ α : AKey V, ωSlot K V D α
    (dualP1Val K V (dualMap (EA K V) (stdD K V) ψ) α)) = 0
  simp_rw [dualP1Val_dualMap_stdD, map_sub, Finset.sum_sub_distrib]
  have hR_zero : ∀ (w : V) (z : EA K V),
      eV K V w * z = z →
      (∑ α : AKey V, if α.2.1 = w then ωSlot K V D α (arrowRight K V α * z) else 0) = 0 := by
    intro w z hz
    have hgen : ∀ r : EA K V,
        (∑ α : AKey V, if α.2.1 = w then
          ωSlot K V D α (arrowRight K V α * (eV K V w * r)) else 0) = 0 := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ =>
        simp only [mul_add, map_add]
        have hsplit : (∑ α : AKey V, if α.2.1 = w then
            ωSlot K V D α (arrowRight K V α * (eV K V w * r₁)) +
            ωSlot K V D α (arrowRight K V α * (eV K V w * r₂)) else 0) =
            (∑ α : AKey V, if α.2.1 = w then
              ωSlot K V D α (arrowRight K V α * (eV K V w * r₁)) else 0) +
            (∑ α : AKey V, if α.2.1 = w then
              ωSlot K V D α (arrowRight K V α * (eV K V w * r₂)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
        rw [hsplit, ih₁, ih₂, add_zero]
      | tmul a b =>
        rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
        have hterm : ∀ α : AKey V, α.2.1 = w →
            ωSlot K V D α (arrowRight K V α * (eV K V w * (a ⊗ₜ[K] op b'))) =
            if D.isSink (Quotient.mk (cSet V) α.1) then
              D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
            else 0 := by
          intro α hαw
          have hmul : arrowRight K V α * (eV K V w * (a ⊗ₜ[K] op b')) =
              (aElem K α.2.2 * a) ⊗ₜ[K] op (b' * idemp K w) := by
            rw [← hαw]
            unfold arrowRight eV aElem
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              ← MulOpposite.op_mul, ← MulOpposite.op_mul,
              ← mul_assoc, single_mul_idemp, if_pos rfl, mul_assoc, idemp_mul_self]
          rw [hmul]
          have hnil0 : (aElem K α.2.2 * a).toFinsupp ⟨α.1, α.1, Path.nil⟩ = 0 := by
            have hlen : aElem K α.2.2 * a ∈ lenGe K V 1 := by
              have h1 := arrowElem_mem_lenGe_one (K := K) α.2.2
              have h0 : a ∈ lenGe K V 0 := fun _ _ => Nat.zero_le _
              simpa using mul_mem_lenGe h1 h0
            by_contra hne0
            have hle := hlen ⟨α.1, α.1, Path.nil⟩ hne0
            simp at hle
          have harr : (aElem K α.2.2 * a).toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ =
              a.toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ := by
            conv_lhs => rw [sum_single_eq a, Finset.mul_sum]
            change ((paEquiv K V) (∑ p ∈ a.toFinsupp.support, _)) _ = _
            rw [map_sum, Finsupp.finsetSum_apply]
            have ht : ∀ p ∈ a.toFinsupp.support,
                ((paEquiv K V) (aElem K α.2.2 * single p.2.2 (a.toFinsupp p)))
                  ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ =
                  if p = ⟨α.2.1, α.2.1, Path.nil⟩ then a.toFinsupp p else 0 := by
              intro p _
              unfold aElem
              rw [single_mul_single]
              by_cases h1 : α.2.1 = p.1
              · rw [dif_pos h1]
                by_cases h2 : p = ⟨α.2.1, α.2.1, Path.nil⟩
                · subst h2; simp [paEquiv, pathCastLeft, toFinsupp_single]
                · rw [if_neg h2]
                  change (single _ _).toFinsupp _ = 0
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                  intro heq
                  rcases p with ⟨pu, pv, pp⟩
                  dsimp at h1; subst h1
                  cases pp with
                  | nil => exact h2 rfl
                  | cons _ _ =>
                    have hlen := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp [pathCastLeft] at hlen
              · rw [dif_neg h1, if_neg (fun h2 => h1 (by rw [h2]))]
                rfl
            rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
            by_cases hm : (⟨α.2.1, α.2.1, Path.nil⟩ : PathKey V) ∈ a.toFinsupp.support
            · rw [if_pos hm]
            · rw [if_neg hm]; exact (Finsupp.notMem_support_iff.mp hm).symm
          have hpar0 : (aElem K α.2.2 * a).toFinsupp
              ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
            conv_lhs => rw [sum_single_eq a, Finset.mul_sum]
            change ((paEquiv K V) (∑ p ∈ a.toFinsupp.support, _)) _ = 0
            rw [map_sum, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun p _ => ?_
            unfold aElem
            rw [single_mul_single]
            split_ifs with h1
            · change (single _ _).toFinsupp _ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne]
              intro heq
              rcases p with ⟨pu, pv, pp⟩
              dsimp at h1; subst h1
              cases pp with
              | nil =>
                have hαeq : α = D.σArrow α := by
                  rcases α with ⟨u, v, ar⟩
                  dsimp [pathCastLeft] at heq
                  exact D.arrowKey_eq ar (D.σArrow ⟨u, v, ar⟩).2.2 (congrArg Sigma.fst heq).symm
                    (congrArg (fun k : PathKey V => k.2.1) heq).symm
                exact D.σArrow_ne α hαeq.symm
              | cons _ _ =>
                have hlen := congrArg (fun k : PathKey V => k.2.2.length) heq
                simp [pathCastLeft] at hlen
            · rfl
          have hb_nil : (b' * idemp K w).toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ =
              b'.toFinsupp ⟨w, w, Path.nil⟩ := by
            rw [hαw]
            conv_lhs => rw [sum_single_eq b', Finset.sum_mul]
            change ((paEquiv K V) (∑ p ∈ b'.toFinsupp.support, _)) _ = _
            rw [map_sum, Finsupp.finsetSum_apply]
            have ht : ∀ p ∈ b'.toFinsupp.support,
                ((paEquiv K V) (single p.2.2 (b'.toFinsupp p) * idemp K w))
                  ⟨w, w, Path.nil⟩ =
                  if ⟨w, w, Path.nil⟩ = p then b'.toFinsupp p else 0 := by
              intro p _
              rw [single_mul_idemp]
              by_cases h1 : p.2.1 = w
              · rw [if_pos h1]
                by_cases h2 : (⟨w, w, Path.nil⟩ : PathKey V) = p
                · subst h2; simp [paEquiv, toFinsupp_single]
                · rw [if_neg h2]
                  change (single _ _).toFinsupp _ = 0
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne h2]
              · rw [if_neg h1, if_neg (fun h2 => h1 (by rw [← h2]))]
                rfl
            rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq]
            by_cases hm : (⟨w, w, Path.nil⟩ : PathKey V) ∈ b'.toFinsupp.support
            · rw [if_pos hm]
            · rw [if_neg hm]; exact (Finsupp.notMem_support_iff.mp hm).symm
          by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
          · rw [if_pos hs, ωSlot_apply_tmul_sink K V D α _ _ hs, hnil0, zero_mul, zero_add,
              harr, hb_nil, hαw]
          · rw [if_neg hs, ωSlot_apply_tmul_source K V D α _ _ hs, hnil0, zero_mul, hpar0,
              zero_mul, add_zero, mul_zero]
        have hsum_eq : (∑ α : AKey V, if α.2.1 = w then
            ωSlot K V D α (arrowRight K V α * (eV K V w * (a ⊗ₜ[K] op b'))) else 0) =
            ∑ α : AKey V, if α.2.1 = w ∧ D.isSink (Quotient.mk (cSet V) α.1) then
              D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
            else 0 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hαw : α.2.1 = w
          · rw [if_pos hαw, hterm α hαw]
            by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
            · rw [if_pos hs, if_pos ⟨hαw, hs⟩]
            · rw [if_neg hs, if_neg (fun h => hs h.2)]
          · rw [if_neg hαw, if_neg (fun h => hαw h.1)]
        rw [hsum_eq]
        by_cases hs : D.isSink (Quotient.mk (cSet V) w) ∧ D.idx w = 1
        · let c := Quotient.mk (cSet V) w
          have h0_arr : Nonempty (D.vert c 0 ⟶ w) := by
            rw [D.arrow_iff_sink (by rw [D.vert_comp]; exact hs.1)]
            exact ⟨by rw [D.vert_comp], Or.inl ⟨D.idx_vert c 0, hs.2⟩⟩
          have h2_arr : Nonempty (D.vert c 2 ⟶ w) := by
            rw [D.arrow_iff_sink (by rw [D.vert_comp]; exact hs.1)]
            exact ⟨by rw [D.vert_comp], Or.inr ⟨D.idx_vert c 2, hs.2⟩⟩
          let α₀ : AKey V := ⟨D.vert c 0, w, Classical.choice h0_arr⟩
          let α₂ : AKey V := ⟨D.vert c 2, w, Classical.choice h2_arr⟩
          have hne02 : α₀ ≠ α₂ := by
            intro h
            have h1 := congrArg (fun k : AKey V => D.idx k.1) h
            dsimp [α₀, α₂] at h1
            rw [D.idx_vert, D.idx_vert] at h1
            exact absurd h1 (by decide)
          have hsub : (∑ α : AKey V, if α.2.1 = w ∧ D.isSink (Quotient.mk (cSet V) α.1) then
              D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
            else 0) =
            ∑ α ∈ ({α₀, α₂} : Finset (AKey V)),
              if α.2.1 = w ∧ D.isSink (Quotient.mk (cSet V) α.1) then
                D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
              else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [if_neg]
            rintro ⟨hαw, hαs⟩
            have hq : Quotient.mk (cSet V) α.1 = c := (D.arrow_comp α.2.2).trans (by rw [hαw])
            have hidx := ((D.arrow_iff_sink hαs).mp ⟨α.2.2⟩).2
            rcases hidx with ⟨hu0, _⟩ | ⟨hu2, _⟩
            · apply hnot.1
              rcases α with ⟨u, v, ar⟩
              dsimp at hαw hq hu0
              have hu : u = D.vert c 0 := by rw [← D.vert_idx u, hq, hu0]
              subst hαw; subst hu
              exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ((D.arrow_subsingleton _ _).elim _ _))))
            · apply hnot.2
              rcases α with ⟨u, v, ar⟩
              dsimp at hαw hq hu2
              have hu : u = D.vert c 2 := by rw [← D.vert_idx u, hq, hu2]
              subst hαw; subst hu
              exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ((D.arrow_subsingleton _ _).elim _ _))))
          rw [hsub, Finset.sum_pair hne02]
          have hcond0 : α₀.2.1 = w ∧ D.isSink (Quotient.mk (cSet V) α₀.1) :=
            ⟨rfl, by rw [D.vert_comp]; exact hs.1⟩
          have hcond2 : α₂.2.1 = w ∧ D.isSink (Quotient.mk (cSet V) α₂.1) :=
            ⟨rfl, by rw [D.vert_comp]; exact hs.1⟩
          rw [if_pos hcond0, if_pos hcond2]
          have hs0 : D.arrowSign K α₀ = 1 := by
            unfold CompData.arrowSign
            dsimp [α₀]; rw [D.vert_comp, if_pos hs.1, D.idx_vert, if_pos rfl]
          have hs2 : D.arrowSign K α₂ = -1 := by
            unfold CompData.arrowSign
            dsimp [α₂]; rw [D.vert_comp, if_pos hs.1, D.idx_vert, if_neg (by decide)]
          rw [hs0, hs2]; ring
        · refine Finset.sum_eq_zero fun α _ => ?_
          rw [if_neg]
          rintro ⟨hαw, hαs⟩
          apply hs
          have hq : Quotient.mk (cSet V) α.1 = Quotient.mk (cSet V) w :=
            (D.arrow_comp α.2.2).trans (by rw [hαw])
          refine ⟨hq ▸ hαs, ?_⟩
          rcases ((D.arrow_iff_sink hαs).mp ⟨α.2.2⟩).2 with ⟨_, hv1⟩ | ⟨_, hv1⟩
          · rwa [hαw] at hv1
          · rwa [hαw] at hv1
    simpa only [hz] using hgen z
  have hL_zero : ∀ (w : V) (z : EA K V),
      eV K V w * z = z →
      (∑ α : AKey V, if α.1 = w then ωSlot K V D α (arrowLeft K V α * z) else 0) = 0 := by
    intro w z hz
    have hgen : ∀ r : EA K V,
        (∑ α : AKey V, if α.1 = w then
          ωSlot K V D α (arrowLeft K V α * (eV K V w * r)) else 0) = 0 := by
      intro r
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add r₁ r₂ ih₁ ih₂ =>
        simp only [mul_add, map_add]
        have hsplit : (∑ α : AKey V, if α.1 = w then
            ωSlot K V D α (arrowLeft K V α * (eV K V w * r₁)) +
            ωSlot K V D α (arrowLeft K V α * (eV K V w * r₂)) else 0) =
            (∑ α : AKey V, if α.1 = w then
              ωSlot K V D α (arrowLeft K V α * (eV K V w * r₁)) else 0) +
            (∑ α : AKey V, if α.1 = w then
              ωSlot K V D α (arrowLeft K V α * (eV K V w * r₂)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
        rw [hsplit, ih₁, ih₂, add_zero]
      | tmul a b =>
        rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
        have hterm : ∀ α : AKey V, α.1 = w →
            ωSlot K V D α (arrowLeft K V α * (eV K V w * (a ⊗ₜ[K] op b'))) =
            if ¬ D.isSink (Quotient.mk (cSet V) α.1) then
              D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
            else 0 := by
          intro α hαw
          have hmul : arrowLeft K V α * (eV K V w * (a ⊗ₜ[K] op b')) =
              (idemp K w * a) ⊗ₜ[K] op (b' * aElem K α.2.2) := by
            rw [← hαw]
            unfold arrowLeft eV aElem
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              ← MulOpposite.op_mul, ← MulOpposite.op_mul,
              ← mul_assoc, idemp_mul_self, mul_assoc, idemp_mul_single, if_pos rfl]
          rw [hmul]
          have hnil0 : (b' * aElem K α.2.2).toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
            have hlen : b' * aElem K α.2.2 ∈ lenGe K V 1 := by
              have h1 := arrowElem_mem_lenGe_one (K := K) α.2.2
              have h0 : b' ∈ lenGe K V 0 := fun _ _ => Nat.zero_le _
              simpa using mul_mem_lenGe h0 h1
            by_contra hne0
            have hle := hlen ⟨α.2.1, α.2.1, Path.nil⟩ hne0
            simp at hle
          have harr : (b' * aElem K α.2.2).toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ =
              b'.toFinsupp ⟨α.1, α.1, Path.nil⟩ := by
            conv_lhs => rw [sum_single_eq b', Finset.sum_mul]
            change ((paEquiv K V) (∑ p ∈ b'.toFinsupp.support, _)) _ = _
            rw [map_sum, Finsupp.finsetSum_apply]
            have ht : ∀ p ∈ b'.toFinsupp.support,
                ((paEquiv K V) (single p.2.2 (b'.toFinsupp p) * aElem K α.2.2))
                  ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ =
                  if p = ⟨α.1, α.1, Path.nil⟩ then b'.toFinsupp p else 0 := by
              intro p _
              unfold aElem
              rw [single_mul_single]
              by_cases h1 : p.2.1 = α.1
              · rw [dif_pos h1]
                by_cases h2 : p = ⟨α.1, α.1, Path.nil⟩
                · subst h2; simp [paEquiv, pathCastLeft, toFinsupp_single]
                · rw [if_neg h2]
                  change (single _ _).toFinsupp _ = 0
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                  intro heq
                  rcases p with ⟨pu, pv, pp⟩
                  dsimp at h1; subst h1
                  cases pp with
                  | nil => exact h2 rfl
                  | cons _ _ =>
                    have hlen := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp [pathCastLeft] at hlen
              · rw [dif_neg h1, if_neg (fun h2 => h1 (by rw [h2]))]
                rfl
            rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
            by_cases hm : (⟨α.1, α.1, Path.nil⟩ : PathKey V) ∈ b'.toFinsupp.support
            · rw [if_pos hm]
            · rw [if_neg hm]; exact (Finsupp.notMem_support_iff.mp hm).symm
          have hpar0 : (b' * aElem K α.2.2).toFinsupp
              ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
            conv_lhs => rw [sum_single_eq b', Finset.sum_mul]
            change ((paEquiv K V) (∑ p ∈ b'.toFinsupp.support, _)) _ = 0
            rw [map_sum, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun p _ => ?_
            unfold aElem
            rw [single_mul_single]
            split_ifs with h1
            · change (single _ _).toFinsupp _ = 0
              rw [toFinsupp_single, Finsupp.single_eq_of_ne]
              intro heq
              rcases p with ⟨pu, pv, pp⟩
              dsimp at h1; subst h1
              cases pp with
              | nil =>
                have hαeq : α = D.σArrow α := by
                  rcases α with ⟨u, v, ar⟩
                  dsimp [pathCastLeft] at heq
                  exact D.arrowKey_eq ar (D.σArrow ⟨u, v, ar⟩).2.2 (congrArg Sigma.fst heq).symm
                    (congrArg (fun k : PathKey V => k.2.1) heq).symm
                exact D.σArrow_ne α hαeq.symm
              | cons _ _ =>
                have hlen := congrArg (fun k : PathKey V => k.2.2.length) heq
                simp [pathCastLeft] at hlen
            · rfl
          have ha_nil : (idemp K w * a).toFinsupp ⟨α.1, α.1, Path.nil⟩ =
              a.toFinsupp ⟨w, w, Path.nil⟩ := by
            rw [hαw]
            conv_lhs => rw [sum_single_eq a, Finset.mul_sum]
            change ((paEquiv K V) (∑ p ∈ a.toFinsupp.support, _)) _ = _
            rw [map_sum, Finsupp.finsetSum_apply]
            have ht : ∀ p ∈ a.toFinsupp.support,
                ((paEquiv K V) (idemp K w * single p.2.2 (a.toFinsupp p)))
                  ⟨w, w, Path.nil⟩ =
                  if p = ⟨w, w, Path.nil⟩ then a.toFinsupp p else 0 := by
              intro p _
              rw [idemp_mul_single]
              by_cases h1 : w = p.1
              · rw [if_pos h1]
                by_cases h2 : p = ⟨w, w, Path.nil⟩
                · subst h2; simp [paEquiv, toFinsupp_single]
                · rw [if_neg h2]
                  change (single _ _).toFinsupp _ = 0
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm h2)]
              · rw [if_neg h1, if_neg (fun h2 => h1 (by rw [h2]))]
                rfl
            rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
            by_cases hm : (⟨w, w, Path.nil⟩ : PathKey V) ∈ a.toFinsupp.support
            · rw [if_pos hm]
            · rw [if_neg hm]; exact (Finsupp.notMem_support_iff.mp hm).symm
          by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
          · rw [if_neg (not_not.mpr hs), ωSlot_apply_tmul_sink K V D α _ _ hs, hpar0, mul_zero,
              hnil0, mul_zero, add_zero, mul_zero]
          · rw [if_pos hs, ωSlot_apply_tmul_source K V D α _ _ hs, hnil0, mul_zero, add_zero,
              ha_nil, harr, hαw]
        have hsum_eq : (∑ α : AKey V, if α.1 = w then
            ωSlot K V D α (arrowLeft K V α * (eV K V w * (a ⊗ₜ[K] op b'))) else 0) =
            ∑ α : AKey V, if α.1 = w ∧ ¬ D.isSink (Quotient.mk (cSet V) α.1) then
              D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
            else 0 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hαw : α.1 = w
          · rw [if_pos hαw, hterm α hαw]
            by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
            · rw [if_neg (not_not.mpr hs), if_neg (fun h => h.2 hs)]
            · rw [if_pos hs, if_pos ⟨hαw, hs⟩]
          · rw [if_neg hαw, if_neg (fun h => hαw h.1)]
        rw [hsum_eq]
        by_cases hns : ¬ D.isSink (Quotient.mk (cSet V) w) ∧ D.idx w = 1
        · let c := Quotient.mk (cSet V) w
          have h0_arr : Nonempty (w ⟶ D.vert c 0) := by
            rw [D.arrow_iff_source hns.1]
            exact ⟨(D.vert_comp c 0).symm, Or.inl ⟨hns.2, D.idx_vert c 0⟩⟩
          have h2_arr : Nonempty (w ⟶ D.vert c 2) := by
            rw [D.arrow_iff_source hns.1]
            exact ⟨(D.vert_comp c 2).symm, Or.inr ⟨hns.2, D.idx_vert c 2⟩⟩
          let α₀ : AKey V := ⟨w, D.vert c 0, Classical.choice h0_arr⟩
          let α₂ : AKey V := ⟨w, D.vert c 2, Classical.choice h2_arr⟩
          have hne02 : α₀ ≠ α₂ := by
            intro h
            have h1 := congrArg (fun k : AKey V => D.idx k.2.1) h
            dsimp [α₀, α₂] at h1
            rw [D.idx_vert, D.idx_vert] at h1
            exact absurd h1 (by decide)
          have hsub : (∑ α : AKey V, if α.1 = w ∧ ¬ D.isSink (Quotient.mk (cSet V) α.1) then
              D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
            else 0) =
            ∑ α ∈ ({α₀, α₂} : Finset (AKey V)),
              if α.1 = w ∧ ¬ D.isSink (Quotient.mk (cSet V) α.1) then
                D.arrowSign K α * (a.toFinsupp ⟨w, w, Path.nil⟩ * b'.toFinsupp ⟨w, w, Path.nil⟩)
              else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [if_neg]
            rintro ⟨hαw, hαns⟩
            have hq : Quotient.mk (cSet V) α.2.1 = c :=
              (D.arrow_comp α.2.2).symm.trans (by rw [hαw])
            have hidx := ((D.arrow_iff_source hαns).mp ⟨α.2.2⟩).2
            rcases hidx with ⟨_, hv0⟩ | ⟨_, hv2⟩
            · apply hnot.1
              rcases α with ⟨u, v, ar⟩
              dsimp at hαw hq hv0
              have hv : v = D.vert c 0 := by rw [← D.vert_idx v, hq, hv0]
              subst hαw; subst hv
              exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ((D.arrow_subsingleton _ _).elim _ _))))
            · apply hnot.2
              rcases α with ⟨u, v, ar⟩
              dsimp at hαw hq hv2
              have hv : v = D.vert c 2 := by rw [← D.vert_idx v, hq, hv2]
              subst hαw; subst hv
              exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ((D.arrow_subsingleton _ _).elim _ _))))
          rw [hsub, Finset.sum_pair hne02]
          have hcond0 : α₀.1 = w ∧ ¬ D.isSink (Quotient.mk (cSet V) α₀.1) := ⟨rfl, hns.1⟩
          have hcond2 : α₂.1 = w ∧ ¬ D.isSink (Quotient.mk (cSet V) α₂.1) := ⟨rfl, hns.1⟩
          rw [if_pos hcond0, if_pos hcond2]
          have hs0 : D.arrowSign K α₀ = 1 := by
            unfold CompData.arrowSign
            dsimp [α₀]; rw [if_neg hns.1, D.idx_vert, if_pos rfl]
          have hs2 : D.arrowSign K α₂ = -1 := by
            unfold CompData.arrowSign
            dsimp [α₂]; rw [if_neg hns.1, D.idx_vert, if_neg (by decide)]
          rw [hs0, hs2]; ring
        · refine Finset.sum_eq_zero fun α _ => ?_
          rw [if_neg]
          rintro ⟨hαw, hαns⟩
          apply hns
          refine ⟨hαw ▸ hαns, ?_⟩
          rcases ((D.arrow_iff_source hαns).mp ⟨α.2.2⟩).2 with ⟨hu1, _⟩ | ⟨hu1, _⟩
          · rwa [hαw] at hu1
          · rwa [hαw] at hu1
    simpa only [hz] using hgen z
  have h1 : (∑ α : AKey V, ωSlot K V D α (arrowRight K V α * dualP0Val K V ψ α.2.1)) = 0 := by
    have hre : (∑ α : AKey V, ωSlot K V D α (arrowRight K V α * dualP0Val K V ψ α.2.1)) =
        ∑ w : V, ∑ α : AKey V,
          if α.2.1 = w then ωSlot K V D α (arrowRight K V α * dualP0Val K V ψ w) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α.2.1]
      · rw [if_pos rfl]
      · intro w _ hw; rw [if_neg (Ne.symm hw)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hre]
    exact Finset.sum_eq_zero fun w _ => hR_zero w (dualP0Val K V ψ w) (envIdempV_mul_dualP0Val K V ψ w)
  have h2 : (∑ α : AKey V, ωSlot K V D α (arrowLeft K V α * dualP0Val K V ψ α.1)) = 0 := by
    have hre : (∑ α : AKey V, ωSlot K V D α (arrowLeft K V α * dualP0Val K V ψ α.1)) =
        ∑ w : V, ∑ α : AKey V,
          if α.1 = w then ωSlot K V D α (arrowLeft K V α * dualP0Val K V ψ w) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α.1]
      · rw [if_pos rfl]
      · intro w _ hw; rw [if_neg (Ne.symm hw)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hre]
    exact Finset.sum_eq_zero fun w _ => hL_zero w (dualP0Val K V ψ w) (envIdempV_mul_dualP0Val K V ψ w)
  rw [h1, h2, sub_zero]
noncomputable def ωElem (D : CompData V) :
    ARTranslate K (EA K V) (stdD K V) :=
  ⟨Submodule.liftQ ((LinearMap.range (dualMap (EA K V) (stdD K V))).restrictScalars K)
    (ωRaw K V D)
    (by
      rintro _ ⟨ψ, rfl⟩
      exact ωRaw_dualMap_stdD K V D ψ)⟩
theorem ωElem_mk (D : CompData V) (φ : DualHom (EA K V) (StdP1 K V)) :
    (ωElem K V D).toLinearMap (Submodule.Quotient.mk φ) = ωRaw K V D φ := rfl
omit [∀ u v : V, Fintype (u ⟶ v)] in
theorem ωSlot_trace_eq (D : CompData V) (α : AKey V) (r : PA K V)
    (z : EA K V) (hz : eA K V α * z = z) :
    ωSlot K V D α (z * (D.autσ K r ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ))) =
    ωSlot K V D α (z * ((1 : PA K V) ⊗ₜ[K] op r)) := by
  classical
  have hgen_r : ∀ (t : PathKey V) (s : EA K V),
      ωSlot K V D α ((eA K V α * s) * (D.autσ K (single t.2.2 1) ⊗ₜ[K] 1)) =
      ωSlot K V D α ((eA K V α * s) * (1 ⊗ₜ[K] op (single t.2.2 1))) := by
    intro t s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s₁ s₂ ih₁ ih₂ =>
      simp only [mul_add, add_mul, map_add, ih₁, ih₂]
    | tmul a b =>
      rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
      have hL : (eA K V α * (a ⊗ₜ[K] op b')) *
          (D.autσ K (single t.2.2 1) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) =
          (idemp K α.1 * a * single (D.σPath t.2.2) 1) ⊗ₜ[K]
            op (b' * idemp K α.2.1) := by
        rw [D.autσ_single]
        unfold eA
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          ← MulOpposite.op_mul, mul_one]
      have hR : (eA K V α * (a ⊗ₜ[K] op b')) *
          ((1 : PA K V) ⊗ₜ[K] op (single t.2.2 1)) =
          (idemp K α.1 * a) ⊗ₜ[K]
            op (single t.2.2 1 * (b' * idemp K α.2.1)) := by
        unfold eA
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_one]
      rw [hL, hR]
      conv_lhs => rw [sum_single_eq a, sum_single_eq b']
      conv_rhs => rw [sum_single_eq a, sum_single_eq b']
      simp only [Finset.mul_sum, Finset.sum_mul, TensorProduct.sum_tmul, op_sum,
        TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      have hp_sc : single p.2.2 (a.toFinsupp p) =
          a.toFinsupp p • single p.2.2 1 := by rw [smul_single, mul_one]
      have hq_sc : single q.2.2 (b'.toFinsupp q) =
          b'.toFinsupp q • single q.2.2 1 := by rw [smul_single, mul_one]
      rw [hp_sc, hq_sc]
      simp only [mul_smul_comm, smul_mul_assoc, MulOpposite.op_smul, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, map_smul]
      congr 2
      rw [idemp_mul_single, single_mul_idemp]
      by_cases hp1 : α.1 = p.1
      · rw [if_pos hp1]
        by_cases hq2 : q.2.1 = α.2.1
        · rw [if_pos hq2]
          rcases p with ⟨pu, pv, pp⟩
          rcases q with ⟨qu, qv, qq⟩
          rcases t with ⟨tu, tv, tt⟩
          dsimp at hp1 hq2
          subst hp1; subst hq2
          dsimp only
          cases pp with
          | nil =>
            cases qq with
            | nil =>
              cases tt with
              | nil =>
                rw [single_mul_single, single_mul_single]
                have hlen0_s : ∀ {x : V} (arr : AKey V),
                    (single (Path.nil : Path x x) (1 : K)).toFinsupp
                      ⟨arr.1, arr.2.1, Path.nil.cons arr.2.2⟩ = 0 := fun arr => by
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                  intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
                have hlen0_L : ∀ (arr : AKey V),
                    (if h : α.1 = D.σV tu then
                      single (Path.nil.comp
                        (pathCastLeft h (D.σPath Path.nil))) (1 * 1 : K)
                    else 0).toFinsupp ⟨arr.1, arr.2.1, Path.nil.cons arr.2.2⟩ = 0 := fun arr => by
                  split_ifs with h
                  · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp only [Path.length_comp, CompData.pathCastLeft_length,
                      CompData.σPath_length, Path.length_nil, Path.length_cons] at hl
                    omega
                  · rfl
                have hlen0_R : ∀ (arr : AKey V),
                    (if h : tu = α.2.1 then
                      single (Path.nil.comp
                        (pathCastLeft h Path.nil)) (1 * 1 : K)
                    else 0).toFinsupp ⟨arr.1, arr.2.1, Path.nil.cons arr.2.2⟩ = 0 := fun arr => by
                  split_ifs with h
                  · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp only [Path.length_comp, CompData.pathCastLeft_length,
                      Path.length_nil, Path.length_cons] at hl
                    omega
                  · rfl
                by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, ωSlot_apply_tmul_sink K V D α _ _ hs]
                  simp only [hlen0_s, hlen0_L, hlen0_R, mul_zero, zero_mul, add_zero]
                · rw [ωSlot_apply_tmul_source K V D α _ _ hs, ωSlot_apply_tmul_source K V D α _ _ hs]
                  simp only [hlen0_s, hlen0_L, hlen0_R, mul_zero, zero_mul, add_zero]
              | cons t' ar =>
                cases t' with
                | cons _ ar' => exact (D.no_composable_arrows ar' ar).elim
                | nil =>
                  rw [single_mul_single, single_mul_single]
                  simp only [mul_one]
                  have hL_term : (if h : α.1 = D.σV tu then
                      single (Path.nil.comp
                        (pathCastLeft h (D.σPath (Path.nil.cons ar)))) (1 : K)
                    else 0).toFinsupp ⟨α.1, α.1, Path.nil⟩ = 0 := by
                    split_ifs with h
                    · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                      intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                      simp only [Path.length_comp, CompData.pathCastLeft_length,
                        CompData.σPath_length, Path.length_nil, Path.length_cons] at hl
                      omega
                    · rfl
                  have hR_term : (if h : tv = α.2.1 then
                      single ((Path.nil.cons ar).comp
                        (pathCastLeft h Path.nil)) (1 : K)
                    else 0).toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                    split_ifs with h
                    · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                      intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                      simp only [Path.length_comp, CompData.pathCastLeft_length,
                        Path.length_nil, Path.length_cons] at hl
                      omega
                    · rfl
                  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                  · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, ωSlot_apply_tmul_sink K V D α _ _ hs]
                    congr 1
                    rw [hL_term, hR_term, zero_mul, mul_zero, zero_add, add_zero]
                    rw [toFinsupp_single, toFinsupp_single, Finsupp.single_eq_same,
                      Finsupp.single_eq_same, mul_one, one_mul]
                    by_cases har : (⟨tu, tv, ar⟩ : AKey V) = D.σArrow α
                    · have htu : D.σV tu = α.1 := by
                        have h1 := congrArg Sigma.fst har; dsimp [CompData.σArrow] at h1
                        rw [h1, D.σV_invol]
                      have htv : tv = α.2.1 := by
                        have h1 := congrArg (fun k : AKey V => k.2.1) har
                        dsimp [CompData.σArrow] at h1
                        have hv1 : D.idx α.2.1 = 1 := by
                          rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
                        have hfix : D.σV α.2.1 = α.2.1 := by
                          rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hv1]; rfl⟩
                        rw [h1, hfix]
                      rw [dif_pos htu.symm, dif_pos htv, toFinsupp_single, toFinsupp_single]
                      have hkeyL : (⟨α.1, D.σV tv, Path.nil.comp
                          (pathCastLeft htu.symm (D.σPath (Path.nil.cons ar)))⟩ : PathKey V) =
                          ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ := by
                        have hσeq : D.σArrow ⟨tu, tv, ar⟩ = α := by rw [har, D.σArrow_invol]
                        have h2 : D.σV tv = α.2.1 := congrArg (fun k : AKey V => k.2.1) hσeq
                        rcases α with ⟨u, v, a0⟩; dsimp at htu htv h2
                        cases h2; cases htu
                        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
                        simp [pathCastLeft, CompData.σPath]
                        exact (D.arrow_subsingleton _ _).elim _ _
                      have hkeyR : (⟨tu, α.2.1, (Path.nil.cons ar).comp
                          (pathCastLeft htv Path.nil)⟩ : PathKey V) =
                          ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ := by
                        have htu' : tu = (D.σArrow α).1 := congrArg Sigma.fst har
                        have htv' : α.2.1 = (D.σArrow α).2.1 := htv.symm.trans (congrArg (fun k : AKey V => k.2.1) har)
                        have hsimp : (⟨tu, α.2.1, (Path.nil.cons ar).comp
                            (pathCastLeft htv Path.nil)⟩ : PathKey V) =
                            ⟨tu, tv, Path.nil.cons ar⟩ := by
                          cases htv; rfl
                        rw [hsimp]
                        exact D.pathKey_arrow_eq ar (D.σArrow α).2.2 htu' (htv.trans htv')
                      rw [hkeyL, hkeyR, Finsupp.single_eq_same, Finsupp.single_eq_same]
                    · have hL0 : (if h : α.1 = D.σV tu then
                          single (Path.nil.comp
                            (pathCastLeft h (D.σPath (Path.nil.cons ar)))) (1 : K)
                        else 0).toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ = 0 := by
                        split_ifs with h
                        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply har
                          have h2 : D.σV tv = α.2.1 := (congrArg (fun k : PathKey V => k.2.1) heq).symm
                          have htu : tu = D.σV α.1 := by rw [h, D.σV_invol]
                          have htv : tv = D.σV α.2.1 := by rw [← h2, D.σV_invol]
                          exact D.arrowKey_eq ar (D.σArrow α).2.2 htu htv
                        · rfl
                      have hR0 : (if h : tv = α.2.1 then
                          single ((Path.nil.cons ar).comp
                            (pathCastLeft h Path.nil)) (1 : K)
                        else 0).toFinsupp ⟨(D.σArrow α).1, (D.σArrow α).2.1,
                          Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
                        split_ifs with h
                        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply har
                          have h1 : tu = (D.σArrow α).1 := (congrArg Sigma.fst heq).symm
                          have h2 : α.2.1 = (D.σArrow α).2.1 := (congrArg (fun k : PathKey V => k.2.1) heq).symm
                          exact D.arrowKey_eq ar (D.σArrow α).2.2 h1 (h.trans h2)
                        · rfl
                      rw [hL0, hR0]
                  · rw [ωSlot_apply_tmul_source K V D α _ _ hs, ωSlot_apply_tmul_source K V D α _ _ hs]
                    congr 1
                    rw [hL_term, hR_term, zero_mul, mul_zero, zero_add, add_zero]
                    rw [toFinsupp_single, toFinsupp_single, Finsupp.single_eq_same,
                      Finsupp.single_eq_same, mul_one, one_mul]
                    by_cases har : (⟨tu, tv, ar⟩ : AKey V) = α
                    · have htu : α.1 = D.σV tu := by
                        have h1 := congrArg Sigma.fst har; dsimp at h1
                        have hu1 : D.idx α.1 = 1 := by
                          rcases ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
                        have hfix : D.σV α.1 = α.1 := by
                          rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hu1]; rfl⟩
                        rw [h1, hfix]
                      have htv : tv = α.2.1 := congrArg (fun k : AKey V => k.2.1) har
                      rw [dif_pos htu, dif_pos htv, toFinsupp_single, toFinsupp_single]
                      have hkeyL : (⟨α.1, D.σV tv, Path.nil.comp
                          (pathCastLeft htu (D.σPath (Path.nil.cons ar)))⟩ : PathKey V) =
                          ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ := by
                        have h1 : tu = α.1 := congrArg Sigma.fst har
                        have hsimp : (⟨α.1, D.σV tv, Path.nil.comp
                            (pathCastLeft htu (D.σPath (Path.nil.cons ar)))⟩ : PathKey V) =
                            ⟨D.σV tu, D.σV tv, Path.nil.cons (D.σHom ar)⟩ := by
                          have hcast : ∀ {x y z : V} (hx : x = y) (q : Path y z),
                              (⟨x, z, Path.nil.comp (pathCastLeft hx q)⟩ : PathKey V) = ⟨y, z, q⟩ := by
                            rintro _ _ _ rfl _; simp [pathCastLeft]
                          rw [hcast]; simp [CompData.σPath]
                        rw [hsimp]
                        exact D.pathKey_arrow_eq (D.σHom ar) (D.σArrow α).2.2
                          (congrArg D.σV h1) (congrArg D.σV htv)
                      have hkeyR : (⟨tu, α.2.1, (Path.nil.cons ar).comp
                          (pathCastLeft htv Path.nil)⟩ : PathKey V) =
                          ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ := by
                        have h1 : tu = α.1 := congrArg Sigma.fst har
                        have hsimp : (⟨tu, α.2.1, (Path.nil.cons ar).comp
                            (pathCastLeft htv Path.nil)⟩ : PathKey V) =
                            ⟨tu, tv, Path.nil.cons ar⟩ := by cases htv; rfl
                        rw [hsimp]
                        exact D.pathKey_arrow_eq ar α.2.2 h1 htv
                      rw [hkeyL, hkeyR, Finsupp.single_eq_same, Finsupp.single_eq_same]
                    · have hL0 : (if h : α.1 = D.σV tu then
                          single (Path.nil.comp
                            (pathCastLeft h (D.σPath (Path.nil.cons ar)))) (1 : K)
                        else 0).toFinsupp ⟨(D.σArrow α).1, (D.σArrow α).2.1,
                          Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
                        split_ifs with h
                        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply har
                          have h1 : α.1 = (D.σArrow α).1 := (congrArg Sigma.fst heq).symm
                          have h2 : D.σV tv = (D.σArrow α).2.1 := (congrArg (fun k : PathKey V => k.2.1) heq).symm
                          have htu : tu = α.1 := D.σV.injective (h.symm.trans h1)
                          have htv : tv = α.2.1 := D.σV.injective h2
                          exact D.arrowKey_eq ar α.2.2 htu htv
                        · rfl
                      have hR0 : (if h : tv = α.2.1 then
                          single ((Path.nil.cons ar).comp
                            (pathCastLeft h Path.nil)) (1 : K)
                        else 0).toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ = 0 := by
                        split_ifs with h
                        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply har
                          have h1 : tu = α.1 := (congrArg Sigma.fst heq).symm
                          exact D.arrowKey_eq ar α.2.2 h1 h
                        · rfl
                      rw [hL0, hR0]
            | cons q' qb =>
              cases q' with
              | cons _ qb' => exact (D.no_composable_arrows qb' qb).elim
              | nil =>
                cases tt with
                | cons t' ar =>
                  rw [single_mul_single, single_mul_single]
                  have hR_zero : (if h : tv = qu then
                      single ((t'.cons ar).comp
                        (pathCastLeft h (Path.nil.cons qb))) (1 * 1 : K)
                    else 0) = 0 := by
                    split_ifs with h
                    · subst h; exact (D.no_composable_arrows ar qb).elim
                    · rfl
                  rw [hR_zero, MulOpposite.op_zero, TensorProduct.tmul_zero, map_zero]
                  have h1 : (if h : α.1 = D.σV tu then
                      single (Path.nil.comp
                        (pathCastLeft h (D.σPath (t'.cons ar)))) (1 * 1 : K)
                    else 0).toFinsupp ⟨α.1, α.1, Path.nil⟩ = 0 := by
                    split_ifs with h
                    · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                      intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                      simp only [Path.length_comp, CompData.pathCastLeft_length,
                        CompData.σPath_length, Path.length_nil, Path.length_cons] at hl
                      omega
                    · rfl
                  have h2 : (single (Path.nil.cons qb) (1 : K)).toFinsupp
                      ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                    rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp at hl
                  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                  · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, h1, h2, zero_mul, mul_zero, add_zero, mul_zero]
                  · rw [ωSlot_apply_tmul_source K V D α _ _ hs, h1, h2, zero_mul, mul_zero, add_zero, mul_zero]
                | nil =>
                  rw [single_mul_single, single_mul_single]
                  simp only [mul_one]
                  have hqnil : (single (Path.nil.cons qb) (1 : K)).toFinsupp
                      ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                    rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp at hl
                  have htqnil : (if h : tu = qu then
                      single (Path.nil.comp
                        (pathCastLeft h (Path.nil.cons qb))) (1 : K)
                    else 0).toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                    split_ifs with h
                    · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                      intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                      simp only [Path.length_comp, CompData.pathCastLeft_length,
                        Path.length_nil, Path.length_cons] at hl
                      omega
                    · rfl
                  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                  · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, ωSlot_apply_tmul_sink K V D α _ _ hs]
                    congr 1
                    rw [hqnil, htqnil, mul_zero, mul_zero, add_zero, add_zero]
                    conv_rhs => rw [toFinsupp_single, Finsupp.single_eq_same, one_mul]
                    by_cases hqb : (⟨qu, α.2.1, qb⟩ : AKey V) = D.σArrow α
                    · have hqu : qu = D.σV α.1 := congrArg Sigma.fst hqb
                      have hcond : (α.1 = D.σV tu) ↔ (tu = qu) := by
                        rw [hqu]; constructor <;> intro h
                        · exact D.σV.injective (h.symm.trans (D.σV_invol α.1).symm)
                        · rw [h, D.σV_invol]
                      by_cases htu : tu = qu
                      · rw [dif_pos (hcond.mpr htu), dif_pos htu, toFinsupp_single, toFinsupp_single,
                          toFinsupp_single]
                        have hL1 : (⟨α.1, D.σV tu, Path.nil.comp
                            (pathCastLeft (hcond.mpr htu) (D.σPath Path.nil))⟩ : PathKey V) =
                            ⟨α.1, α.1, Path.nil⟩ := by
                          have hcast : ∀ {x y : V} (hx : x = y),
                              (⟨x, y, Path.nil.comp (pathCastLeft hx Path.nil)⟩ : PathKey V) =
                              ⟨x, x, Path.nil⟩ := by rintro _ _ rfl; rfl
                          simp only [CompData.σPath]
                          exact hcast (hcond.mpr htu)
                        have hqb2 : α.2.1 = (D.σArrow α).2.1 := by
                          have := congrArg (fun k : AKey V => k.2.1) hqb; exact this
                        have hL2 : (⟨qu, α.2.1, Path.nil.cons qb⟩ : PathKey V) =
                            ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ :=
                          D.pathKey_arrow_eq qb (D.σArrow α).2.2 hqu hqb2
                        have hR1 : (⟨tu, α.2.1, Path.nil.comp
                            (pathCastLeft htu (Path.nil.cons qb))⟩ : PathKey V) =
                            ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ := by
                          cases htu; simpa [pathCastLeft] using hL2
                        rw [hL1, hL2, hR1, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
                      · simp only [dif_neg (mt hcond.mp htu), dif_neg htu, toFinsupp_zero,
                          Finsupp.zero_apply, zero_mul]
                    · have hq0 : (single (Path.nil.cons qb) (1 : K)).toFinsupp
                          ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
                        rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                        intro heq; apply hqb
                        exact D.arrowKey_eq qb (D.σArrow α).2.2
                          (congrArg Sigma.fst heq).symm (congrArg (fun k : PathKey V => k.2.1) heq).symm
                      have htq0 : (if h : tu = qu then
                          single (Path.nil.comp
                            (pathCastLeft h (Path.nil.cons qb))) (1 : K)
                        else 0).toFinsupp
                          ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
                        split_ifs with h
                        · subst h; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply hqb
                          exact D.arrowKey_eq qb (D.σArrow α).2.2
                            (congrArg Sigma.fst heq).symm (congrArg (fun k : PathKey V => k.2.1) heq).symm
                        · rfl
                      rw [hq0, htq0, mul_zero]
                  · rw [ωSlot_apply_tmul_source K V D α _ _ hs, ωSlot_apply_tmul_source K V D α _ _ hs]
                    congr 1
                    rw [hqnil, htqnil, mul_zero, mul_zero, add_zero, add_zero]
                    conv_rhs => rw [toFinsupp_single, Finsupp.single_eq_same, one_mul]
                    by_cases hqb : (⟨qu, α.2.1, qb⟩ : AKey V) = α
                    · have hqu : qu = α.1 := congrArg Sigma.fst hqb
                      have hu1 : D.idx α.1 = 1 := by
                        rcases ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
                      have hfix : D.σV α.1 = α.1 := by
                        rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hu1]; rfl⟩
                      have hcond : (α.1 = D.σV tu) ↔ (tu = qu) := by
                        rw [hqu]; constructor <;> intro h
                        · exact D.σV.injective (h.symm.trans hfix.symm)
                        · rw [h, hfix]
                      by_cases htu : tu = qu
                      · rw [dif_pos (hcond.mpr htu), dif_pos htu, toFinsupp_single, toFinsupp_single,
                          toFinsupp_single]
                        have hL1 : (⟨α.1, D.σV tu, Path.nil.comp
                            (pathCastLeft (hcond.mpr htu) (D.σPath Path.nil))⟩ : PathKey V) =
                            ⟨α.1, α.1, Path.nil⟩ := by
                          have hcast : ∀ {x y : V} (hx : x = y),
                              (⟨x, y, Path.nil.comp (pathCastLeft hx Path.nil)⟩ : PathKey V) =
                              ⟨x, x, Path.nil⟩ := by rintro _ _ rfl; rfl
                          simp only [CompData.σPath]
                          exact hcast (hcond.mpr htu)
                        have hL2 : (⟨qu, α.2.1, Path.nil.cons qb⟩ : PathKey V) =
                            ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ :=
                          D.pathKey_arrow_eq qb α.2.2 hqu rfl
                        have hR1 : (⟨tu, α.2.1, Path.nil.comp
                            (pathCastLeft htu (Path.nil.cons qb))⟩ : PathKey V) =
                            ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ := by
                          cases htu; simpa [pathCastLeft] using hL2
                        rw [hL1, hL2, hR1, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
                      · simp only [dif_neg (mt hcond.mp htu), dif_neg htu, toFinsupp_zero,
                          Finsupp.zero_apply, zero_mul]
                    · have hq0 : (single (Path.nil.cons qb) (1 : K)).toFinsupp
                          ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ = 0 := by
                        rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                        intro heq; apply hqb
                        exact D.arrowKey_eq qb α.2.2 (congrArg Sigma.fst heq).symm rfl
                      have htq0 : (if h : tu = qu then
                          single (Path.nil.comp
                            (pathCastLeft h (Path.nil.cons qb))) (1 : K)
                        else 0).toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ = 0 := by
                        split_ifs with h
                        · subst h; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply hqb
                          exact D.arrowKey_eq qb α.2.2 (congrArg Sigma.fst heq).symm rfl
                        · rfl
                      rw [hq0, htq0, mul_zero]
          | cons p' pa =>
            cases p' with
            | cons _ pa' => exact (D.no_composable_arrows pa' pa).elim
            | nil =>
              cases qq with
              | cons q' qb =>
                rw [single_mul_single, single_mul_single]
                have hL1 : (if h : pv = D.σV tu then
                    single ((Path.nil.cons pa).comp
                      (pathCastLeft h (D.σPath tt))) (1 * 1 : K)
                  else 0).toFinsupp ⟨α.1, α.1, Path.nil⟩ = 0 := by
                  split_ifs with h
                  · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp only [Path.length_comp, CompData.pathCastLeft_length,
                      CompData.σPath_length, Path.length_nil, Path.length_cons] at hl
                    omega
                  · rfl
                have hL2 : (single (q'.cons qb) (1 : K)).toFinsupp
                    ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                  intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                  simp at hl
                have hR1 : (single (Path.nil.cons pa) (1 : K)).toFinsupp
                    ⟨α.1, α.1, Path.nil⟩ = 0 := by
                  rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                  intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                  simp at hl
                have hR2 : (if h : tv = qu then
                    single (tt.comp
                      (pathCastLeft h (q'.cons qb))) (1 * 1 : K)
                  else 0).toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                  split_ifs with h
                  · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp only [Path.length_comp, CompData.pathCastLeft_length,
                      Path.length_nil, Path.length_cons] at hl
                    omega
                  · rfl
                by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, ωSlot_apply_tmul_sink K V D α _ _ hs]
                  simp only [hL1, hL2, hR1, hR2, zero_mul, mul_zero, add_zero]
                · rw [ωSlot_apply_tmul_source K V D α _ _ hs, ωSlot_apply_tmul_source K V D α _ _ hs]
                  simp only [hL1, hL2, hR1, hR2, zero_mul, mul_zero, add_zero]
              | nil =>
                cases tt with
                | cons t' ar =>
                  rw [single_mul_single, single_mul_single]
                  have hL_zero : (if h : pv = D.σV tu then
                      single ((Path.nil.cons pa).comp
                        (pathCastLeft h (D.σPath (t'.cons ar)))) (1 * 1 : K)
                    else 0) = 0 := by
                    split_ifs with h
                    · cases t' with
                      | nil =>
                        have hσa : pv ⟶ D.σV tv := h ▸ D.σHom ar
                        exact (D.no_composable_arrows pa hσa).elim
                      | cons _ ar' => exact (D.no_composable_arrows ar' ar).elim
                    · rfl
                  rw [hL_zero, TensorProduct.zero_tmul, map_zero]
                  have h1 : (single (Path.nil.cons pa) (1 : K)).toFinsupp
                      ⟨α.1, α.1, Path.nil⟩ = 0 := by
                    rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp at hl
                  have h2 : (if h : tv = α.2.1 then
                      single ((t'.cons ar).comp
                        (pathCastLeft h Path.nil)) (1 * 1 : K)
                    else 0).toFinsupp ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
                    split_ifs with h
                    · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                      intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                      simp only [Path.length_comp, CompData.pathCastLeft_length,
                        Path.length_nil, Path.length_cons] at hl
                      omega
                    · rfl
                  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                  · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, h1, h2, zero_mul, mul_zero, add_zero, mul_zero]
                  · rw [ωSlot_apply_tmul_source K V D α _ _ hs, h1, h2, zero_mul, mul_zero, add_zero, mul_zero]
                | nil =>
                  rw [single_mul_single, single_mul_single]
                  simp only [mul_one]
                  have hpnil : (single (Path.nil.cons pa) (1 : K)).toFinsupp
                      ⟨α.1, α.1, Path.nil⟩ = 0 := by
                    rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                    intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                    simp at hl
                  have hptnil : (if h : pv = D.σV tu then
                      single ((Path.nil.cons pa).comp
                        (pathCastLeft h (D.σPath Path.nil))) (1 : K)
                    else 0).toFinsupp ⟨α.1, α.1, Path.nil⟩ = 0 := by
                    split_ifs with h
                    · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                      intro heq; have hl := congrArg (fun k : PathKey V => k.2.2.length) heq
                      simp only [Path.length_comp, CompData.pathCastLeft_length,
                        CompData.σPath_length, Path.length_nil, Path.length_cons] at hl
                      omega
                    · rfl
                  by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
                  · rw [ωSlot_apply_tmul_sink K V D α _ _ hs, ωSlot_apply_tmul_sink K V D α _ _ hs]
                    congr 1
                    rw [hpnil, hptnil, zero_mul, zero_mul, zero_add, zero_add]
                    rw [toFinsupp_single, Finsupp.single_eq_same, mul_one]
                    by_cases hpa : (⟨α.1, pv, pa⟩ : AKey V) = α
                    · have hpv : pv = α.2.1 := congrArg (fun k : AKey V => k.2.1) hpa
                      have hv1 : D.idx α.2.1 = 1 := by
                        rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
                      have hfix : D.σV α.2.1 = α.2.1 := by
                        rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hv1]; rfl⟩
                      have hcond : (pv = D.σV tu) ↔ (tu = α.2.1) := by
                        rw [hpv]; constructor <;> intro h
                        · exact D.σV.injective (h.symm.trans hfix.symm)
                        · rw [h, hfix]
                      by_cases htu : tu = α.2.1
                      · rw [dif_pos (hcond.mpr htu), dif_pos htu, toFinsupp_single, toFinsupp_single,
                          toFinsupp_single]
                        have hR1 : (⟨α.1, pv, Path.nil.cons pa⟩ : PathKey V) =
                            ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ :=
                          D.pathKey_arrow_eq pa α.2.2 rfl hpv
                        have hL1 : (⟨α.1, D.σV tu, (Path.nil.cons pa).comp
                            (pathCastLeft (hcond.mpr htu) (D.σPath Path.nil))⟩ : PathKey V) =
                            ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ := by
                          have hcast : ∀ {u x y : V} (q : Path u x) (hx : x = y),
                              (⟨u, y, q.comp (pathCastLeft hx Path.nil)⟩ : PathKey V) =
                              ⟨u, x, q⟩ := by rintro _ _ _ _ rfl; rfl
                          simp only [CompData.σPath]
                          rw [hcast]; exact hR1
                        have hR2 : (⟨tu, α.2.1, Path.nil.comp
                            (pathCastLeft htu Path.nil)⟩ : PathKey V) =
                            ⟨α.2.1, α.2.1, Path.nil⟩ := by
                          cases htu; rfl
                        rw [hL1, hR1, hR2, Finsupp.single_eq_same, Finsupp.single_eq_same, one_mul]
                      · simp only [dif_neg (mt hcond.mp htu), dif_neg htu, toFinsupp_zero,
                          Finsupp.zero_apply, mul_zero]
                    · have hp0 : (single (Path.nil.cons pa) (1 : K)).toFinsupp
                          ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ = 0 := by
                        rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                        intro heq; apply hpa
                        exact D.arrowKey_eq pa α.2.2 rfl (congrArg (fun k : PathKey V => k.2.1) heq).symm
                      have hpt0 : (if h : pv = D.σV tu then
                          single ((Path.nil.cons pa).comp
                            (pathCastLeft h (D.σPath Path.nil))) (1 : K)
                        else 0).toFinsupp ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩ = 0 := by
                        split_ifs with h
                        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply hpa
                          have h2 : D.σV tu = α.2.1 := (congrArg (fun k : PathKey V => k.2.1) heq).symm
                          exact D.arrowKey_eq pa α.2.2 rfl (h.trans h2)
                        · rfl
                      rw [hp0, hpt0, zero_mul]
                  · rw [ωSlot_apply_tmul_source K V D α _ _ hs, ωSlot_apply_tmul_source K V D α _ _ hs]
                    congr 1
                    rw [hpnil, hptnil, zero_mul, zero_mul, zero_add, zero_add]
                    rw [toFinsupp_single, Finsupp.single_eq_same, mul_one]
                    by_cases hpa : (⟨α.1, pv, pa⟩ : AKey V) = D.σArrow α
                    · have hpv : pv = D.σV α.2.1 := congrArg (fun k : AKey V => k.2.1) hpa
                      have hcond : (pv = D.σV tu) ↔ (tu = α.2.1) := by
                        rw [hpv]; constructor <;> intro h
                        · exact (D.σV.injective h).symm
                        · rw [h]
                      by_cases htu : tu = α.2.1
                      · rw [dif_pos (hcond.mpr htu), dif_pos htu, toFinsupp_single, toFinsupp_single,
                          toFinsupp_single]
                        have h1 : α.1 = (D.σArrow α).1 := by
                          have := congrArg (fun k : AKey V => k.1) hpa; exact this
                        have hR1 : (⟨α.1, pv, Path.nil.cons pa⟩ : PathKey V) =
                            ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ :=
                          D.pathKey_arrow_eq pa (D.σArrow α).2.2 h1 hpv
                        have hL1 : (⟨α.1, D.σV tu, (Path.nil.cons pa).comp
                            (pathCastLeft (hcond.mpr htu) (D.σPath Path.nil))⟩ : PathKey V) =
                            ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ := by
                          have hcast : ∀ {u x y : V} (q : Path u x) (hx : x = y),
                              (⟨u, y, q.comp (pathCastLeft hx Path.nil)⟩ : PathKey V) =
                              ⟨u, x, q⟩ := by rintro _ _ _ _ rfl; rfl
                          simp only [CompData.σPath]
                          rw [hcast]; exact hR1
                        have hR2 : (⟨tu, α.2.1, Path.nil.comp
                            (pathCastLeft htu Path.nil)⟩ : PathKey V) =
                            ⟨α.2.1, α.2.1, Path.nil⟩ := by
                          cases htu; rfl
                        rw [hL1, hR1, hR2, Finsupp.single_eq_same, Finsupp.single_eq_same, one_mul]
                      · simp only [dif_neg (mt hcond.mp htu), dif_neg htu, toFinsupp_zero,
                          Finsupp.zero_apply, mul_zero]
                    · have hp0 : (single (Path.nil.cons pa) (1 : K)).toFinsupp
                          ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
                        rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                        intro heq; apply hpa
                        exact D.arrowKey_eq pa (D.σArrow α).2.2
                          (congrArg Sigma.fst heq).symm (congrArg (fun k : PathKey V => k.2.1) heq).symm
                      have hpt0 : (if h : pv = D.σV tu then
                          single ((Path.nil.cons pa).comp
                            (pathCastLeft h (D.σPath Path.nil))) (1 : K)
                        else 0).toFinsupp
                          ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
                        split_ifs with h
                        · rw [toFinsupp_single, Finsupp.single_eq_of_ne]
                          intro heq; apply hpa
                          have h1 : α.1 = (D.σArrow α).1 := (congrArg Sigma.fst heq).symm
                          have h2 : D.σV tu = (D.σArrow α).2.1 := (congrArg (fun k : PathKey V => k.2.1) heq).symm
                          exact D.arrowKey_eq pa (D.σArrow α).2.2 h1 (h.trans h2)
                        · rfl
                      rw [hp0, hpt0, zero_mul]
        · rw [if_neg hq2, mul_zero, MulOpposite.op_zero, TensorProduct.tmul_zero,
            TensorProduct.tmul_zero]
      · rw [if_neg hp1, zero_mul, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
  conv_lhs => rw [← hz, sum_single_eq r, map_sum, TensorProduct.sum_tmul, Finset.mul_sum, map_sum]
  conv_rhs => rw [← hz, sum_single_eq r, op_sum, TensorProduct.tmul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : single t.2.2 (r.toFinsupp t) =
      r.toFinsupp t • single t.2.2 1 := by rw [smul_single, mul_one]
  rw [ht, map_smul, MulOpposite.op_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, mul_smul_comm, mul_smul_comm, map_smul, map_smul]
  congr 1
  exact hgen_r t z
theorem ωElem_trace_eq (D : CompData V) (r : PA K V) :
    ((D.autσ K r ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ωElem K V D) =
    (((1 : PA K V) ⊗ₜ[K] op r : EA K V) • ωElem K V D) := by
  apply congrArg ARTranslate.mk
  refine LinearMap.ext fun y => ?_
  induction y using Submodule.Quotient.induction_on with
  | _ φ =>
    change ωRaw K V D (op (D.autσ K r ⊗ₜ[K] 1) • φ) =
      ωRaw K V D (op (1 ⊗ₜ[K] op r) • φ)
    change (∑ α : AKey V, ωSlot K V D α (dualP1Val K V φ α * (D.autσ K r ⊗ₜ[K] 1))) =
      ∑ α : AKey V, ωSlot K V D α (dualP1Val K V φ α * (1 ⊗ₜ[K] op r))
    refine Finset.sum_congr rfl fun α _ =>
      ωSlot_trace_eq K V D α r (dualP1Val K V φ α) (envIdempA_mul_dualP1Val K V φ α)
end ExplicitOmega
section ExplicitEquivAndConverse
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
noncomputable def mkTr (α : AKey V) (a b : PA K V)
    (ha : idemp K α.1 * a = a) (hb : b * idemp K α.2.1 = b) :
    Transpose (EA K V) (stdD K V) :=
  Submodule.Quotient.mk (mkDualP1 K V α (a ⊗ₜ[K] op b) (by
    unfold eA
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, ha, hb]))
noncomputable def testSpec (D : CompData V) (k : PathKey V) :
    Transpose (EA K V) (stdD K V) × K := by
  classical
  rcases k with ⟨u, v, p⟩
  cases p with
  | nil =>
    let c := Quotient.mk (cSet V) u
    by_cases hs : D.isSink c
    · by_cases hu1 : D.idx u = 1
      ·
        have h0 : Nonempty (D.vert c 0 ⟶ u) := by
          rw [D.arrow_iff_sink (by rw [D.vert_comp]; exact hs)]
          exact ⟨by rw [D.vert_comp], Or.inl ⟨D.idx_vert c 0, hu1⟩⟩
        let a0 := Classical.choice h0
        let α₀ : AKey V := ⟨D.vert c 0, u, a0⟩
        exact (mkTr K V α₀ (aElem K a0) (idemp K u)
          (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
          (idemp_mul_self (K := K) u), D.arrowSign K α₀)
      ·
        have ha : Nonempty (u ⟶ D.vert c 1) := by
          rw [D.arrow_iff_sink hs]
          refine ⟨(D.vert_comp c 1).symm, ?_⟩
          have h02 : D.idx u = 0 ∨ D.idx u = 2 := by
            have := (D.idx u).isLt; omega
          rcases h02 with h0 | h2
          · exact Or.inl ⟨h0, D.idx_vert c 1⟩
          · exact Or.inr ⟨h2, D.idx_vert c 1⟩
        let a := Classical.choice ha
        let α : AKey V := ⟨u, D.vert c 1, a⟩
        have hfix : D.σV (D.vert c 1) = D.vert c 1 := by
          rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, D.idx_vert]; rfl⟩
        exact (mkTr K V α (idemp K u) (aElem K (D.σHom a))
          (idemp_mul_self (K := K) u)
          (by unfold aElem; rw [single_mul_idemp, if_pos hfix]), D.arrowSign K α)
    · by_cases hu1 : D.idx u = 1
      ·
        have h0 : Nonempty (u ⟶ D.vert c 0) := by
          rw [D.arrow_iff_source hs]
          exact ⟨(D.vert_comp c 0).symm, Or.inl ⟨hu1, D.idx_vert c 0⟩⟩
        let a0 := Classical.choice h0
        let α₀ : AKey V := ⟨u, D.vert c 0, a0⟩
        exact (mkTr K V α₀ (idemp K u) (aElem K a0)
          (idemp_mul_self (K := K) u)
          (by unfold aElem; rw [single_mul_idemp, if_pos rfl]), D.arrowSign K α₀)
      ·
        have ha : Nonempty (D.vert c 1 ⟶ u) := by
          rw [D.arrow_iff_source (by rw [D.vert_comp]; exact hs)]
          refine ⟨by rw [D.vert_comp], ?_⟩
          have h02 : D.idx u = 0 ∨ D.idx u = 2 := by
            have := (D.idx u).isLt; omega
          rcases h02 with h0 | h2
          · exact Or.inl ⟨D.idx_vert c 1, h0⟩
          · exact Or.inr ⟨D.idx_vert c 1, h2⟩
        let a := Classical.choice ha
        let α : AKey V := ⟨D.vert c 1, u, a⟩
        let β : AKey V := D.σArrow α
        have hfix : D.σV (D.vert c 1) = D.vert c 1 := by
          rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, D.idx_vert]; rfl⟩
        exact (mkTr K V β (aElem K a) (idemp K β.2.1)
          (by unfold aElem; dsimp [β, CompData.σArrow]; rw [idemp_mul_single, if_pos hfix])
          (idemp_mul_self (K := K) β.2.1), D.arrowSign K β)
  | cons p' a =>
    cases p' with
    | cons _ a' => exact (D.no_composable_arrows a' a).elim
    | nil =>
      let α : AKey V := ⟨u, v, a⟩
      by_cases hs : D.isSink (Quotient.mk (cSet V) u)
      ·
        exact (mkTr K V α (idemp K u) (idemp K v)
          (idemp_mul_self (K := K) u) (idemp_mul_self (K := K) v), D.arrowSign K α)
      ·
        let β : AKey V := D.σArrow α
        have hu1 : D.idx u = 1 := by
          rcases ((D.arrow_iff_source hs).mp ⟨a⟩).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hfix : D.σV u = u := by
          rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hu1]; rfl⟩
        exact (mkTr K V β (idemp K u) (idemp K β.2.1)
          (by dsimp [β, CompData.σArrow]; rw [hfix, idemp_mul_self])
          (idemp_mul_self (K := K) β.2.1), D.arrowSign K β)
theorem eval_ωElem_mkTrElem (D : CompData V) {pu pv : V} (pp : Path pu pv)
    (α : AKey V) (a b : PA K V)
    (ha : idemp K α.1 * a = a) (hb : b * idemp K α.2.1 = b) :
    (((single pp (1 : K) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) :
        EA K V) • ωElem K V D).toLinearMap (mkTr K V α a b ha hb)) =
    ωSlot K V D α ((a * single pp 1) ⊗ₜ[K] op b) := by
  change ωRaw K V D (op (single pp 1 ⊗ₜ[K] 1) •
    mkDualP1 K V α (a ⊗ₜ[K] op b) _) = _
  change (∑ γ : AKey V, ωSlot K V D γ
    (dualP1Val K V (mkDualP1 K V α (a ⊗ₜ[K] op b) _) γ *
      (single pp 1 ⊗ₜ[K] 1))) = _
  rw [Finset.sum_eq_single α]
  · rw [dualP1Val_mkDualP1, if_pos rfl, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  · intro γ _ hγα
    rw [dualP1Val_mkDualP1, if_neg hγα, zero_mul, map_zero]
  · intro h; exact (h (Finset.mem_univ α)).elim
theorem eval_ωElem_testSpec (D : CompData V) (p q : PathKey V) :
    (((single p.2.2 (1 : K) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) :
        EA K V) • ωElem K V D).toLinearMap (testSpec K V D q).1) =
    if p = q then (testSpec K V D q).2 else 0 := by
  classical
  rcases q with ⟨qu, qv, qp⟩
  rcases p with ⟨pu, pv, pp⟩
  cases qp with
  | nil =>
    dsimp only [testSpec]
    by_cases hs : D.isSink (Quotient.mk (cSet V) qu)
    · rw [dif_pos hs]
      by_cases hqu1 : D.idx qu = 1
      · rw [dif_pos hqu1]
        dsimp only
        rw [eval_ωElem_mkTrElem]
        let c := Quotient.mk (cSet V) qu
        have h0 : Nonempty (D.vert c 0 ⟶ qu) := by
          rw [D.arrow_iff_sink (by rw [D.vert_comp]; exact hs)]
          exact ⟨by rw [D.vert_comp], Or.inl ⟨D.idx_vert c 0, hqu1⟩⟩
        let a0 := Classical.choice h0
        let α₀ : AKey V := ⟨D.vert c 0, qu, a0⟩
        change ωSlot K V D α₀ ((aElem K a0 * single pp 1) ⊗ₜ[K]
          op (idemp K qu)) = _
        have hα0s : D.isSink (Quotient.mk (cSet V) α₀.1) := by
          dsimp [α₀]; rw [D.vert_comp]; exact hs
        unfold ωSlot
        rw [if_pos hα0s]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
        have heq1 : (idemp K qu : PA K V).toFinsupp ⟨qu, qu, Path.nil⟩ = 1 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_same]
        have hpar0 : (idemp K qu : PA K V).toFinsupp
            ⟨(D.σArrow α₀).1, (D.σArrow α₀).2.1, Path.nil.cons (D.σArrow α₀).2.2⟩ = 0 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
        rw [hpar0, mul_zero, zero_add, heq1, mul_one]
        unfold aElem
        rw [single_mul_single]
        by_cases hpu : qu = pu
        · subst hpu
          rw [dif_pos rfl]
          cases pp with
          | nil =>
            rw [toFinsupp_single, mul_one]
            dsimp [α₀, pathCastLeft]
            rw [Finsupp.single_eq_same, mul_one, if_pos rfl]
          | cons p' ar => exact (D.no_composable_arrows a0 (by
              cases p' with
              | nil => exact ar
              | cons _ ar' => exact (D.no_composable_arrows ar' ar).elim)).elim
        · rw [dif_neg hpu, toFinsupp_zero, Finsupp.zero_apply, mul_zero]
          rw [if_neg]; intro h; exact hpu (congrArg Sigma.fst h).symm
      · rw [dif_neg hqu1]
        dsimp only
        rw [eval_ωElem_mkTrElem]
        let c := Quotient.mk (cSet V) qu
        have ha : Nonempty (qu ⟶ D.vert c 1) := by
          rw [D.arrow_iff_sink hs]
          refine ⟨(D.vert_comp c 1).symm, ?_⟩
          have h02 : D.idx qu = 0 ∨ D.idx qu = 2 := by have := (D.idx qu).isLt; omega
          rcases h02 with h0 | h2
          · exact Or.inl ⟨h0, D.idx_vert c 1⟩
          · exact Or.inr ⟨h2, D.idx_vert c 1⟩
        let a := Classical.choice ha
        let α : AKey V := ⟨qu, D.vert c 1, a⟩
        change ωSlot K V D α ((idemp K qu * single pp 1) ⊗ₜ[K]
          op (aElem K (D.σHom a))) = _
        unfold ωSlot
        rw [if_pos hs]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
        have h1 : (aElem K (D.σHom a) : PA K V).toFinsupp
            ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 1 := by
          unfold aElem; rw [toFinsupp_single]; dsimp [α, CompData.σArrow]; rw [Finsupp.single_eq_same]
        have h2 : (aElem K (D.σHom a) : PA K V).toFinsupp
            ⟨α.2.1, α.2.1, Path.nil⟩ = 0 := by
          unfold aElem; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
        rw [h1, h2, mul_one, mul_zero, add_zero, idemp_mul_single]
        by_cases hpu : qu = pu
        · subst hpu
          rw [if_pos rfl, toFinsupp_single]
          cases pp with
          | nil => rw [Finsupp.single_eq_same, mul_one, if_pos rfl]
          | cons _ _ =>
            rw [Finsupp.single_eq_of_ne (by intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl),
              mul_zero, if_neg (by intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl)]
        · rw [if_neg hpu, toFinsupp_zero, Finsupp.zero_apply, mul_zero,
            if_neg (by intro h; exact hpu (congrArg Sigma.fst h).symm)]
    · rw [dif_neg hs]
      by_cases hqu1 : D.idx qu = 1
      · rw [dif_pos hqu1]
        dsimp only
        rw [eval_ωElem_mkTrElem]
        let c := Quotient.mk (cSet V) qu
        have h0 : Nonempty (qu ⟶ D.vert c 0) := by
          rw [D.arrow_iff_source hs]
          exact ⟨(D.vert_comp c 0).symm, Or.inl ⟨hqu1, D.idx_vert c 0⟩⟩
        let a0 := Classical.choice h0
        let α₀ : AKey V := ⟨qu, D.vert c 0, a0⟩
        change ωSlot K V D α₀ ((idemp K qu * single pp 1) ⊗ₜ[K]
          op (aElem K a0)) = _
        unfold ωSlot
        rw [if_neg hs]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
        have h1 : (aElem K a0 : PA K V).toFinsupp
            ⟨α₀.1, α₀.2.1, Path.nil.cons α₀.2.2⟩ = 1 := by
          unfold aElem; rw [toFinsupp_single, Finsupp.single_eq_same]
        have h2 : (aElem K a0 : PA K V).toFinsupp
            ⟨α₀.2.1, α₀.2.1, Path.nil⟩ = 0 := by
          unfold aElem; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
        rw [h1, h2, mul_one, mul_zero, add_zero, idemp_mul_single]
        by_cases hpu : qu = pu
        · subst hpu
          rw [if_pos rfl, toFinsupp_single]
          cases pp with
          | nil => rw [Finsupp.single_eq_same, mul_one, if_pos rfl]
          | cons _ _ =>
            rw [Finsupp.single_eq_of_ne (by intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl),
              mul_zero, if_neg (by intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl)]
        · rw [if_neg hpu, toFinsupp_zero, Finsupp.zero_apply, mul_zero,
            if_neg (by intro h; exact hpu (congrArg Sigma.fst h).symm)]
      · rw [dif_neg hqu1]
        dsimp only
        rw [eval_ωElem_mkTrElem]
        let c := Quotient.mk (cSet V) qu
        have ha : Nonempty (D.vert c 1 ⟶ qu) := by
          rw [D.arrow_iff_source (by rw [D.vert_comp]; exact hs)]
          refine ⟨by rw [D.vert_comp], ?_⟩
          have h02 : D.idx qu = 0 ∨ D.idx qu = 2 := by have := (D.idx qu).isLt; omega
          rcases h02 with h0 | h2
          · exact Or.inl ⟨D.idx_vert c 1, h0⟩
          · exact Or.inr ⟨D.idx_vert c 1, h2⟩
        let a := Classical.choice ha
        let α : AKey V := ⟨D.vert c 1, qu, a⟩
        let β : AKey V := D.σArrow α
        change ωSlot K V D β ((aElem K a * single pp 1) ⊗ₜ[K]
          op (idemp K β.2.1)) = _
        have hβns : ¬ D.isSink (Quotient.mk (cSet V) β.1) := by
          dsimp [β, CompData.σArrow, α]; rw [D.σV_comp, D.vert_comp]; exact hs
        unfold ωSlot
        rw [if_neg hβns]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
        have h1 : (idemp K β.2.1 : PA K V).toFinsupp ⟨β.2.1, β.2.1, Path.nil⟩ = 1 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_same]
        have h2 : (idemp K β.2.1 : PA K V).toFinsupp
            ⟨β.1, β.2.1, Path.nil.cons β.2.2⟩ = 0 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
        rw [h1, h2, mul_one, mul_zero, zero_add]
        have hσβ : D.σArrow β = α := D.σArrow_invol α
        rw [hσβ]
        unfold aElem
        rw [single_mul_single]
        by_cases hpu : qu = pu
        · subst hpu
          rw [dif_pos rfl]
          cases pp with
          | nil =>
            rw [toFinsupp_single, mul_one]
            dsimp [α, pathCastLeft]
            rw [Finsupp.single_eq_same, mul_one, if_pos rfl]
          | cons p' ar => exact (D.no_composable_arrows a (by
              cases p' with
              | nil => exact ar
              | cons _ ar' => exact (D.no_composable_arrows ar' ar).elim)).elim
        · rw [dif_neg hpu, toFinsupp_zero, Finsupp.zero_apply, mul_zero,
            if_neg (by intro h; exact hpu (congrArg Sigma.fst h).symm)]
  | cons q' qa =>
    cases q' with
    | cons _ qa' => exact (D.no_composable_arrows qa' qa).elim
    | nil =>
      dsimp only [testSpec]
      let α : AKey V := ⟨qu, qv, qa⟩
      by_cases hs : D.isSink (Quotient.mk (cSet V) qu)
      · rw [dif_pos hs]
        dsimp only
        rw [eval_ωElem_mkTrElem]
        unfold ωSlot
        rw [if_pos hs]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
        have h1 : (idemp K qv : PA K V).toFinsupp ⟨qv, qv, Path.nil⟩ = 1 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_same]
        have h2 : (idemp K qv : PA K V).toFinsupp
            ⟨(D.σArrow α).1, (D.σArrow α).2.1, Path.nil.cons (D.σArrow α).2.2⟩ = 0 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
        rw [h1, h2, mul_one, mul_zero, zero_add, idemp_mul_single]
        by_cases hpu : qu = pu
        · subst hpu
          rw [if_pos rfl, toFinsupp_single]
          by_cases hkey : (⟨qu, pv, pp⟩ : PathKey V) = ⟨qu, qv, Path.nil.cons qa⟩
          · rw [hkey, Finsupp.single_eq_same, mul_one, if_pos rfl]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hkey), mul_zero, if_neg hkey]
        · rw [if_neg hpu, toFinsupp_zero, Finsupp.zero_apply, mul_zero,
            if_neg (by intro h; exact hpu (congrArg Sigma.fst h).symm)]
      · rw [dif_neg hs]
        dsimp only
        rw [eval_ωElem_mkTrElem]
        let β : AKey V := D.σArrow α
        have hβns : ¬ D.isSink (Quotient.mk (cSet V) β.1) := by
          dsimp [β, CompData.σArrow, α]; rw [D.σV_comp]; exact hs
        unfold ωSlot
        rw [if_neg hβns]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, envCoeff_tmul, smul_eq_mul]
        have h1 : (idemp K β.2.1 : PA K V).toFinsupp ⟨β.2.1, β.2.1, Path.nil⟩ = 1 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_same]
        have h2 : (idemp K β.2.1 : PA K V).toFinsupp
            ⟨β.1, β.2.1, Path.nil.cons β.2.2⟩ = 0 := by
          unfold idemp; rw [toFinsupp_single, Finsupp.single_eq_of_ne]
          intro h; have hl := congrArg (fun k : PathKey V => k.2.2.length) h; simp at hl
        rw [h1, h2, mul_one, mul_zero, zero_add, D.σArrow_invol α, idemp_mul_single]
        by_cases hpu : qu = pu
        · subst hpu
          rw [if_pos rfl, toFinsupp_single]
          by_cases hkey : (⟨qu, pv, pp⟩ : PathKey V) = ⟨qu, qv, Path.nil.cons qa⟩
          · rw [hkey, Finsupp.single_eq_same, mul_one, if_pos rfl]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hkey), mul_zero, if_neg hkey]
        · rw [if_neg hpu, toFinsupp_zero, Finsupp.zero_apply, mul_zero,
            if_neg (by intro h; exact hpu (congrArg Sigma.fst h).symm)]
omit [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem testSpec_sign_sq (D : CompData V) (k : PathKey V) :
    (testSpec K V D k).2 * (testSpec K V D k).2 = 1 := by
  classical
  rcases k with ⟨u, v, p⟩
  cases p with
  | nil =>
    dsimp only [testSpec]
    split_ifs <;> exact D.arrowSign_mul_self K _
  | cons p' a =>
    cases p' with
    | cons _ a' => exact (D.no_composable_arrows a' a).elim
    | nil =>
      dsimp only [testSpec]
      split_ifs <;> exact D.arrowSign_mul_self K _
theorem mkTrElem_rel0 (D : CompData V) (w : V) (a b : PA K V)
    (ha : idemp K w * a = a) (hb : b * idemp K w = b) :
    (∑ β : AKey V,
      if hβ : β.2.1 = w then
        mkTr K V β (aElem K β.2.2 * a) b
          (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
          (by rwa [hβ])
      else 0) -
    (∑ β : AKey V,
      if hβ : β.1 = w then
        mkTr K V β a (b * aElem K β.2.2)
          (by rwa [hβ])
          (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl])
      else 0) = 0 := by
  classical
  let z0 : EA K V := a ⊗ₜ[K] op b
  have hz0 : eV K V w * z0 = z0 := by
    unfold eV z0
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, ha, hb]
  let ψ := mkDualP0 K V w z0 hz0
  have h0 : (Submodule.Quotient.mk (dualMap (EA K V) (stdD K V) ψ) :
      Transpose (EA K V) (stdD K V)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨ψ, rfl⟩
  conv_rhs => rw [← h0]
  rw [dualP1_eq_sum_mkDualP1 K V (dualMap (EA K V) (stdD K V) ψ)]
  change _ = Submodule.mkQ _ (∑ β : AKey V, _)
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hval := dualP1Val_dualMap_stdD K V ψ β
  rw [dualP0Val_mkDualP0, dualP0Val_mkDualP0] at hval
  have hne : ¬ (β.2.1 = w ∧ β.1 = w) := fun ⟨h1, h2⟩ => D.arrow_ne β.2.2 (h2.trans h1.symm)
  by_cases h1 : β.2.1 = w
  · have h2 : β.1 ≠ w := fun h2 => hne ⟨h1, h2⟩
    rw [dif_pos h1, dif_neg h2, sub_zero]
    rw [if_pos h1, if_neg h2, mul_zero, sub_zero] at hval
    apply congrArg Submodule.Quotient.mk
    apply congrArg DualHom.mk
    refine LinearMap.ext fun y => ?_
    change (y β).1 * ((aElem K β.2.2 * a) ⊗ₜ[K] op b) =
      (y β).1 * dualP1Val K V (dualMap (EA K V) (stdD K V) ψ) β
    congr 1; rw [hval]
    unfold arrowRight z0
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    congr 2; rw [h1, hb]
  · by_cases h2 : β.1 = w
    · rw [dif_neg h1, dif_pos h2, zero_sub]
      rw [if_neg h1, if_pos h2, mul_zero, zero_sub] at hval
      change -Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [← Submodule.Quotient.mk_neg]
      apply congrArg Submodule.Quotient.mk
      apply congrArg DualHom.mk
      refine LinearMap.ext fun y => ?_
      change -((y β).1 * (a ⊗ₜ[K] op (b * aElem K β.2.2))) =
        (y β).1 * dualP1Val K V (dualMap (EA K V) (stdD K V) ψ) β
      rw [hval]
      trans -((y β).1 * (arrowLeft K V β * z0))
      · congr 2
        unfold arrowLeft z0
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
        congr 2; rw [h2, ha]
      · exact (mul_neg (y β).1 (arrowLeft K V β * z0)).symm
    · rw [dif_neg h1, dif_neg h2, sub_self]
      rw [if_neg h1, if_neg h2, mul_zero, mul_zero, sub_self] at hval
      symm
      have hz' : mkDualP1 K V β (dualP1Val K V (dualMap (EA K V) (stdD K V) ψ) β)
          (envIdempA_mul_dualP1Val K V _ β) = 0 := by
        apply congrArg DualHom.mk
        refine LinearMap.ext fun y => ?_
        change (y β).1 * dualP1Val K V (dualMap (EA K V) (stdD K V) ψ) β = 0
        rw [hval, mul_zero]
      rw [hz']; rfl
omit [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem mkTrElem_mem_span_sink (D : CompData V) (α : AKey V)
    (hs : D.isSink (Quotient.mk (cSet V) α.1))
    {pu pv qu qv : V} (pp : Path pu pv) (qq : Path qu qv)
    (hp : pu = α.1) (hq : qv = α.2.1) :
    mkTr K V α (single pp 1) (single qq 1)
      (by rw [idemp_mul_single, if_pos hp.symm])
      (by rw [single_mul_idemp, if_pos hq]) ∈
      Submodule.span K (Set.range fun k : PathKey V => (testSpec K V D k).1) := by
  classical
  let S : Submodule K (Transpose (EA K V) (stdD K V)) :=
    Submodule.span K (Set.range fun k : PathKey V => (testSpec K V D k).1)
  change _ ∈ S
  subst hp; subst hq
  have hα_out_uniq : ∀ (β : AKey V), β.1 = α.1 → β = α := by
    intro β hβ
    have h1 := ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2
    have h2 := ((D.arrow_iff_sink (congrArg (Quotient.mk (cSet V)) hβ ▸ hs)).mp ⟨β.2.2⟩).2
    have hv : β.2.1 = α.2.1 := by
      rw [D.eq_iff_comp_idx]
      refine ⟨(D.arrow_comp β.2.2).symm.trans (by rw [hβ]; exact D.arrow_comp α.2.2), ?_⟩
      rcases h1 with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;> rcases h2 with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;> omega
    exact D.arrowKey_eq β.2.2 α.2.2 hβ hv
  have hα_in_empty : ∀ (β : AKey V), β.2.1 ≠ α.1 := by
    intro β hβ
    have h1 := ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2
    have hqβ : Quotient.mk (cSet V) β.1 = Quotient.mk (cSet V) α.1 :=
      (D.arrow_comp β.2.2).trans (congrArg (Quotient.mk (cSet V)) hβ)
    have h2 := ((D.arrow_iff_sink (hqβ ▸ hs)).mp ⟨β.2.2⟩).2
    rcases h1 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rcases h2 with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rw [hβ] at hv <;> omega
  have hkill_arr : ∀ (a : PA K V) (ha : idemp K α.1 * a = a),
      mkTr K V α a (aElem K α.2.2) ha
        (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) = 0 := by
    intro a ha
    have hr := mkTrElem_rel0 K V D α.1 a (idemp K α.1) ha (idemp_mul_self (K := K) α.1)
    have hsum1 : (∑ β : AKey V, if hβ : β.2.1 = α.1 then
        mkTr K V β (aElem K β.2.2 * a) (idemp K α.1)
          (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
          (by rw [hβ]; exact idemp_mul_self (K := K) α.1) else 0) = 0 :=
      Finset.sum_eq_zero fun β _ => dif_neg (hα_in_empty β)
    have hsum2 : (∑ β : AKey V, if hβ : β.1 = α.1 then
        mkTr K V β a (idemp K α.1 * aElem K β.2.2)
          (by rwa [hβ])
          (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) =
        mkTr K V α a (aElem K α.2.2) ha
          (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) := by
      rw [Finset.sum_eq_single α]
      · rw [dif_pos rfl]
        congr 1; unfold aElem; rw [idemp_mul_single, if_pos rfl]
      · intro β _ hβα; rw [dif_neg (fun h => hβα (hα_out_uniq β h))]
      · intro h; exact (h (Finset.mem_univ α)).elim
    rw [hsum1, hsum2, zero_sub, neg_eq_zero] at hr
    exact hr
  have hv1 : D.idx α.2.1 = 1 := by
    rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  have hfix : D.σV α.2.1 = α.2.1 := by
    rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hv1]; rfl⟩
  have hpair_sum : ∀ (b : PA K V) (hb : b * idemp K α.2.1 = b),
      mkTr K V α (aElem K α.2.2) b
        (by unfold aElem; rw [idemp_mul_single, if_pos rfl]) hb +
      mkTr K V (D.σArrow α) (aElem K (D.σArrow α).2.2) b
        (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
        (by dsimp [CompData.σArrow]; rwa [hfix]) = 0 := by
    intro b hb
    have hr := mkTrElem_rel0 K V D α.2.1 (idemp K α.2.1) b (idemp_mul_self (K := K) α.2.1) hb
    have hα_center_out : ∀ β : AKey V, β.1 ≠ α.2.1 := by
      intro β hβ
      have h1 := ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2
      have hqβ : Quotient.mk (cSet V) α.1 = Quotient.mk (cSet V) β.1 :=
        (D.arrow_comp α.2.2).trans (congrArg (Quotient.mk (cSet V)) hβ.symm)
      have h2 := ((D.arrow_iff_sink (hqβ ▸ hs)).mp ⟨β.2.2⟩).2
      rcases h1 with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rcases h2 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hβ] at hu <;> omega
    have hsum2 : (∑ β : AKey V, if hβ : β.1 = α.2.1 then
        mkTr K V β (idemp K α.2.1) (b * aElem K β.2.2)
          (by rw [hβ]; exact idemp_mul_self (K := K) α.2.1)
          (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) = 0 :=
      Finset.sum_eq_zero fun β _ => dif_neg (hα_center_out β)
    have hsum1 : (∑ β : AKey V, if hβ : β.2.1 = α.2.1 then
        mkTr K V β (aElem K β.2.2 * idemp K α.2.1) b
          (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
          (by rwa [hβ]) else 0) =
        mkTr K V α (aElem K α.2.2) b
          (by unfold aElem; rw [idemp_mul_single, if_pos rfl]) hb +
        mkTr K V (D.σArrow α) (aElem K (D.σArrow α).2.2) b
          (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
          (by dsimp [CompData.σArrow]; rwa [hfix]) := by
      have hsub : (∑ β : AKey V, if hβ : β.2.1 = α.2.1 then
          mkTr K V β (aElem K β.2.2 * idemp K α.2.1) b
            (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
            (by rwa [hβ]) else 0) =
          ∑ β ∈ ({α, D.σArrow α} : Finset (AKey V)),
            if hβ : β.2.1 = α.2.1 then
              mkTr K V β (aElem K β.2.2 * idemp K α.2.1) b
                (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
                (by rwa [hβ]) else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [dif_neg]
        intro hβ
        have hq : Quotient.mk (cSet V) β.1 = Quotient.mk (cSet V) α.1 :=
          (D.arrow_comp β.2.2).trans ((congrArg (Quotient.mk (cSet V)) hβ).trans (D.arrow_comp α.2.2).symm)
        have h1 := ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2
        have h2 := ((D.arrow_iff_sink (hq ▸ hs)).mp ⟨β.2.2⟩).2
        have hcases : D.idx β.1 = D.idx α.1 ∨ D.idx β.1 = D.idx (D.σV α.1) := by
          rw [D.idx_σV]
          rcases h1 with ⟨ha0, _⟩ | ⟨ha2, _⟩ <;> rcases h2 with ⟨hb0, _⟩ | ⟨hb2, _⟩
          · left; rw [ha0, hb0]
          · right; rw [ha0, hb2]; rfl
          · right; rw [ha2, hb0]; rfl
          · left; rw [ha2, hb2]
        rcases hcases with hsame | hswap
        · apply hnot.1
          have hu : β.1 = α.1 := D.eq_iff_comp_idx.mpr ⟨hq, hsame⟩
          exact D.arrowKey_eq β.2.2 α.2.2 hu hβ
        · apply hnot.2
          have hu : β.1 = (D.σArrow α).1 := D.eq_iff_comp_idx.mpr
            ⟨hq.trans (D.σV_comp _).symm, hswap⟩
          have hv : β.2.1 = (D.σArrow α).2.1 := hβ.trans hfix.symm
          exact D.arrowKey_eq β.2.2 (D.σArrow α).2.2 hu hv
      rw [hsub, Finset.sum_pair (D.σArrow_ne α).symm]
      have hfix' : (D.σArrow α).2.1 = α.2.1 := hfix
      rw [dif_pos rfl, dif_pos hfix']
      congr 1
      · congr 1; unfold aElem; rw [single_mul_idemp, if_pos rfl]
      · congr 1; unfold aElem; rw [single_mul_idemp, if_pos hfix']
    rw [hsum1, hsum2, sub_zero] at hr
    exact hr
  cases pp with
  | nil =>
    cases qq with
    | nil =>
      have heq : mkTr K V α (idemp K α.1) (idemp K α.2.1)
          (idemp_mul_self (K := K) α.1) (idemp_mul_self (K := K) α.2.1) =
          (testSpec K V D ⟨α.1, α.2.1, Path.nil.cons α.2.2⟩).1 := by
        dsimp [testSpec]; rw [dif_pos hs]
      change mkTr K V α (idemp K α.1) (idemp K α.2.1) _ _ ∈ S
      rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
    | cons q' qb =>
      cases q' with
      | cons _ qb' => exact (D.no_composable_arrows qb' qb).elim
      | nil =>
        by_cases hqα : (⟨qu, α.2.1, qb⟩ : AKey V) = α
        · have hq1 : qu = α.1 := congrArg Sigma.fst hqα
          cases hq1
          have hqb : qb = α.2.2 := (D.arrow_subsingleton _ _).elim _ _
          subst hqb
          have h0 := hkill_arr (idemp K α.1) (idemp_mul_self (K := K) α.1)
          change mkTr K V α (idemp K α.1) (aElem K α.2.2) _ _ ∈ S
          rw [h0]; exact Submodule.zero_mem S
        · have hq_par : (⟨qu, α.2.1, qb⟩ : AKey V) = D.σArrow α := by
            have hq : Quotient.mk (cSet V) qu = Quotient.mk (cSet V) α.1 :=
              (D.arrow_comp qb).trans (D.arrow_comp α.2.2).symm
            have h1 := ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2
            have h2 := ((D.arrow_iff_sink (hq ▸ hs)).mp ⟨qb⟩).2
            have hqu : qu = D.σV α.1 := by
              rw [D.eq_iff_comp_idx]
              refine ⟨hq.trans (D.σV_comp _).symm, ?_⟩
              rw [D.idx_σV]
              rcases h1 with ⟨ha0, _⟩ | ⟨ha2, _⟩ <;> rcases h2 with ⟨hb0, _⟩ | ⟨hb2, _⟩
              · exfalso; apply hqα
                exact D.arrowKey_eq qb α.2.2 (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha0, hb0]⟩) rfl
              · rw [ha0, hb2]; rfl
              · rw [ha2, hb0]; rfl
              · exfalso; apply hqα
                exact D.arrowKey_eq qb α.2.2 (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha2, hb2]⟩) rfl
            exact D.arrowKey_eq qb (D.σArrow α).2.2 hqu hfix.symm
          have hne1 : D.idx α.1 ≠ 1 := by
            rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          have hα_eq : α = ⟨α.1, D.vert (Quotient.mk (cSet V) α.1) 1,
              Classical.choice (by
                rw [D.arrow_iff_sink hs]
                refine ⟨(D.vert_comp _ 1).symm, ?_⟩
                have h02 : D.idx α.1 = 0 ∨ D.idx α.1 = 2 := by have := (D.idx α.1).isLt; omega
                rcases h02 with h0 | h2
                · exact Or.inl ⟨h0, D.idx_vert _ 1⟩
                · exact Or.inr ⟨h2, D.idx_vert _ 1⟩)⟩ := by
            have hv : α.2.1 = D.vert (Quotient.mk (cSet V) α.1) 1 := by
              rw [← D.vert_idx α.2.1, ← D.arrow_comp α.2.2, hv1]
            exact D.arrowKey_eq α.2.2 _ rfl hv
          have heq : mkTr K V α (idemp K α.1) (aElem K qb)
              (idemp_mul_self (K := K) α.1)
              (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) =
              (testSpec K V D ⟨α.1, α.1, Path.nil⟩).1 := by
            dsimp [testSpec]; rw [dif_pos hs, dif_neg hne1]; dsimp only
            have hq_arrow : aElem K qb = aElem K (D.σHom α.2.2) := by
              unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
              congr 1
              have hp1 : qu = D.σV α.1 := by
                have := congrArg (fun k : AKey V => k.1) hq_par; exact this
              have hp2 : α.2.1 = D.σV α.2.1 := by
                have := congrArg (fun k : AKey V => k.2.1) hq_par; exact this
              exact D.pathKey_arrow_eq qb (D.σHom α.2.2) hp1 hp2
            have htr : ∀ (α₁ α₂ : AKey V) (a₁ a₂ b₁ b₂ : PA K V)
                ha₁ hb₁ ha₂ hb₂, α₁ = α₂ → a₁ = a₂ → b₁ = b₂ →
                mkTr K V α₁ a₁ b₁ ha₁ hb₁ = mkTr K V α₂ a₂ b₂ ha₂ hb₂ := by
              rintro α₁ _ a₁ _ b₁ _ ha₁ hb₁ ha₂ hb₂ rfl rfl rfl; rfl
            refine htr _ _ _ _ _ _ _ _ _ _ hα_eq rfl ?_
            rw [hq_arrow]
            unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
            congr 1
            exact D.pathKey_arrow_eq (D.σHom α.2.2) _ rfl
              (congrArg D.σV (congrArg (fun k : AKey V => k.2.1) hα_eq))
          change mkTr K V α (idemp K α.1) (aElem K qb) _ _ ∈ S
          rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
  | cons p' pa =>
    cases p' with
    | cons _ pa' => exact (D.no_composable_arrows pa' pa).elim
    | nil =>
      have hpα : (⟨α.1, pv, pa⟩ : AKey V) = α := hα_out_uniq ⟨α.1, pv, pa⟩ rfl
      have hpv : pv = α.2.1 := congrArg (fun k : AKey V => k.2.1) hpα
      cases hpv
      have hpa : pa = α.2.2 := (D.arrow_subsingleton _ _).elim _ _
      subst hpa
      cases qq with
      | nil =>
        have hvs : D.isSink (Quotient.mk (cSet V) α.2.1) := (D.arrow_comp α.2.2) ▸ hs
        let c := Quotient.mk (cSet V) α.2.1
        have h0_mem : ∀ (γ : AKey V) (hγv : γ.2.1 = α.2.1), D.idx γ.1 = 0 →
            mkTr K V γ (aElem K γ.2.2) (idemp K α.2.1)
              (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
              (by rw [← hγv]; exact idemp_mul_self (K := K) γ.2.1) ∈ S := by
          intro γ hγv hγ0
          have hγ_eq : γ = ⟨D.vert c 0, α.2.1, Classical.choice (by
              rw [D.arrow_iff_sink (by rw [D.vert_comp]; exact hvs)]
              exact ⟨by rw [D.vert_comp], Or.inl ⟨D.idx_vert c 0, hv1⟩⟩)⟩ := by
            have hu : γ.1 = D.vert c 0 := by
              rw [← D.vert_idx γ.1, D.arrow_comp γ.2.2, hγv, hγ0]
            exact D.arrowKey_eq γ.2.2 _ hu hγv
          have heq : mkTr K V γ (aElem K γ.2.2) (idemp K α.2.1)
              (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
              (by rw [← hγv]; exact idemp_mul_self (K := K) γ.2.1) =
              (testSpec K V D ⟨α.2.1, α.2.1, Path.nil⟩).1 := by
            dsimp [testSpec]; rw [dif_pos hvs, dif_pos hv1]; dsimp only
            have htr : ∀ (α₁ α₂ : AKey V) (a₁ a₂ b₁ b₂ : PA K V)
                ha₁ hb₁ ha₂ hb₂, α₁ = α₂ → a₁ = a₂ → b₁ = b₂ →
                mkTr K V α₁ a₁ b₁ ha₁ hb₁ = mkTr K V α₂ a₂ b₂ ha₂ hb₂ := by
              rintro α₁ _ a₁ _ b₁ _ ha₁ hb₁ ha₂ hb₂ rfl rfl rfl; rfl
            refine htr _ _ _ _ _ _ _ _ _ _ hγ_eq ?_ rfl
            unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
            congr 1
            have hp1 : γ.1 = D.vert c 0 := by
              have := congrArg (fun k : AKey V => k.1) hγ_eq; exact this
            exact D.pathKey_arrow_eq γ.2.2 _ hp1 hγv
          rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
        rcases ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2 with ⟨hu0, _⟩ | ⟨hu2, _⟩
        · exact h0_mem α rfl hu0
        · have hsum0 := hpair_sum (idemp K α.2.1) (idemp_mul_self (K := K) α.2.1)
          have hpar0 : D.idx (D.σArrow α).1 = 0 := by
            dsimp [CompData.σArrow]; rw [D.idx_σV, hu2]; rfl
          have hpmem := h0_mem (D.σArrow α) hfix hpar0
          have hneg : mkTr K V α (aElem K α.2.2) (idemp K α.2.1) _ _ =
              -(mkTr K V (D.σArrow α) (aElem K (D.σArrow α).2.2) (idemp K α.2.1) _ _) :=
            eq_neg_of_add_eq_zero_left hsum0
          change mkTr K V α (aElem K α.2.2) (idemp K α.2.1) _ _ ∈ S
          rw [hneg]
          exact Submodule.neg_mem S hpmem
      | cons q' qb =>
        cases q' with
        | cons _ qb' => exact (D.no_composable_arrows qb' qb).elim
        | nil =>
          by_cases hqα : (⟨qu, α.2.1, qb⟩ : AKey V) = α
          · have hq1 : qu = α.1 := congrArg Sigma.fst hqα
            cases hq1
            have hqb : qb = α.2.2 := (D.arrow_subsingleton _ _).elim _ _
            subst hqb
            have h0 := hkill_arr (aElem K α.2.2)
              (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
            change mkTr K V α (aElem K α.2.2) (aElem K α.2.2) _ _ ∈ S
            rw [h0]; exact Submodule.zero_mem S
          · have hsum0 := hpair_sum (aElem K qb)
              (by unfold aElem; rw [single_mul_idemp, if_pos rfl])
            have hpar_eq : (⟨qu, α.2.1, qb⟩ : AKey V) = D.σArrow α := by
              have hq : Quotient.mk (cSet V) qu = Quotient.mk (cSet V) α.1 :=
                (D.arrow_comp qb).trans (D.arrow_comp α.2.2).symm
              have h1 := ((D.arrow_iff_sink hs).mp ⟨α.2.2⟩).2
              have h2 := ((D.arrow_iff_sink (hq ▸ hs)).mp ⟨qb⟩).2
              have hqu : qu = D.σV α.1 := by
                rw [D.eq_iff_comp_idx]
                refine ⟨hq.trans (D.σV_comp _).symm, ?_⟩
                rw [D.idx_σV]
                rcases h1 with ⟨ha0, _⟩ | ⟨ha2, _⟩ <;> rcases h2 with ⟨hb0, _⟩ | ⟨hb2, _⟩
                · exfalso; apply hqα
                  exact D.arrowKey_eq qb α.2.2 (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha0, hb0]⟩) rfl
                · rw [ha0, hb2]; rfl
                · rw [ha2, hb0]; rfl
                · exfalso; apply hqα
                  exact D.arrowKey_eq qb α.2.2 (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha2, hb2]⟩) rfl
              exact D.arrowKey_eq qb (D.σArrow α).2.2 hqu hfix.symm
            have hsecond0 : mkTr K V (D.σArrow α) (aElem K (D.σArrow α).2.2)
                (aElem K qb)
                (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
                (by unfold aElem; dsimp [CompData.σArrow]; rw [single_mul_idemp, if_pos hfix.symm]) = 0 := by
              let γ := D.σArrow α
              have hγs : D.isSink (Quotient.mk (cSet V) γ.1) := by
                dsimp [γ, CompData.σArrow]; rw [D.σV_comp]; exact hs
              have hγ_out : ∀ β : AKey V, β.1 = γ.1 → β = γ := by
                intro β hβ
                have h1 := ((D.arrow_iff_sink hγs).mp ⟨γ.2.2⟩).2
                have h2 := ((D.arrow_iff_sink (congrArg (Quotient.mk (cSet V)) hβ ▸ hγs)).mp ⟨β.2.2⟩).2
                have hv : β.2.1 = γ.2.1 := by
                  rw [D.eq_iff_comp_idx]
                  refine ⟨(D.arrow_comp β.2.2).symm.trans (by rw [hβ]; exact D.arrow_comp γ.2.2), ?_⟩
                  rcases h1 with ⟨_, h1v⟩ | ⟨_, h1v⟩ <;> rcases h2 with ⟨_, h2v⟩ | ⟨_, h2v⟩ <;> omega
                exact D.arrowKey_eq β.2.2 γ.2.2 hβ hv
              have hγ_in : ∀ β : AKey V, β.2.1 ≠ γ.1 := by
                intro β hβ
                have h1 := ((D.arrow_iff_sink hγs).mp ⟨γ.2.2⟩).2
                have hqβ : Quotient.mk (cSet V) β.1 = Quotient.mk (cSet V) γ.1 :=
                  (D.arrow_comp β.2.2).trans (congrArg (Quotient.mk (cSet V)) hβ)
                have h2 := ((D.arrow_iff_sink (hqβ ▸ hγs)).mp ⟨β.2.2⟩).2
                rcases h1 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rcases h2 with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rw [hβ] at hv <;> omega
              have hr := mkTrElem_rel0 K V D γ.1 (aElem K γ.2.2) (idemp K γ.1)
                (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
                (idemp_mul_self (K := K) γ.1)
              have h1 : (∑ β : AKey V, if hβ : β.2.1 = γ.1 then
                  mkTr K V β (aElem K β.2.2 * aElem K γ.2.2) (idemp K γ.1)
                    (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
                    (by rw [hβ]; exact idemp_mul_self (K := K) γ.1) else 0) = 0 :=
                Finset.sum_eq_zero fun β _ => dif_neg (hγ_in β)
              have h2 : (∑ β : AKey V, if hβ : β.1 = γ.1 then
                  mkTr K V β (aElem K γ.2.2) (idemp K γ.1 * aElem K β.2.2)
                    (by rw [hβ]; unfold aElem; rw [idemp_mul_single, if_pos rfl])
                    (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) =
                  mkTr K V γ (aElem K γ.2.2) (aElem K γ.2.2)
                    (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
                    (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) := by
                rw [Finset.sum_eq_single γ]
                · rw [dif_pos rfl]
                  congr 1; unfold aElem; rw [idemp_mul_single, if_pos rfl]
                · intro β _ hβγ; rw [dif_neg (fun h => hβγ (hγ_out β h))]
                · intro h; exact (h (Finset.mem_univ γ)).elim
              rw [h1, h2, zero_sub, neg_eq_zero] at hr
              have hqb_eq : aElem K qb = aElem K γ.2.2 := by
                unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
                congr 1
                have hp1 : qu = γ.1 := by
                  have := congrArg (fun k : AKey V => k.1) hpar_eq; exact this
                have hp2 : α.2.1 = γ.2.1 := by
                  have := congrArg (fun k : AKey V => k.2.1) hpar_eq; exact this
                exact D.pathKey_arrow_eq qb γ.2.2 hp1 hp2
              convert hr using 1
              congr 1
            rw [hsecond0, add_zero] at hsum0
            change mkTr K V α (aElem K α.2.2) (aElem K qb) _ _ ∈ S
            rw [hsum0]; exact Submodule.zero_mem S
omit [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem mkTrElem_mem_span_source (D : CompData V) (α : AKey V)
    (hs : ¬ D.isSink (Quotient.mk (cSet V) α.1))
    {pu pv qu qv : V} (pp : Path pu pv) (qq : Path qu qv)
    (hp : pu = α.1) (hq : qv = α.2.1) :
    mkTr K V α (single pp 1) (single qq 1)
      (by rw [idemp_mul_single, if_pos hp.symm])
      (by rw [single_mul_idemp, if_pos hq]) ∈
      Submodule.span K (Set.range fun k : PathKey V => (testSpec K V D k).1) := by
  classical
  let S : Submodule K (Transpose (EA K V) (stdD K V)) :=
    Submodule.span K (Set.range fun k : PathKey V => (testSpec K V D k).1)
  change _ ∈ S
  subst hp; subst hq
  have hα_in_uniq : ∀ (β : AKey V), β.2.1 = α.2.1 → β = α := by
    intro β hβ
    have h1 := ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2
    have hq : Quotient.mk (cSet V) β.1 = Quotient.mk (cSet V) α.1 :=
      (D.arrow_comp β.2.2).trans ((congrArg (Quotient.mk (cSet V)) hβ).trans (D.arrow_comp α.2.2).symm)
    have h2 := ((D.arrow_iff_source (hq ▸ hs)).mp ⟨β.2.2⟩).2
    have hu : β.1 = α.1 := by
      rw [D.eq_iff_comp_idx]; refine ⟨hq, ?_⟩
      rcases h1 with ⟨h1u, _⟩ | ⟨h1u, _⟩ <;> rcases h2 with ⟨h2u, _⟩ | ⟨h2u, _⟩ <;> omega
    exact D.arrowKey_eq β.2.2 α.2.2 hu hβ
  have hα_out_empty : ∀ (β : AKey V), β.1 ≠ α.2.1 := by
    intro β hβ
    have h1 := ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2
    have hqβ : Quotient.mk (cSet V) α.1 = Quotient.mk (cSet V) β.1 :=
      (D.arrow_comp α.2.2).trans (congrArg (Quotient.mk (cSet V)) hβ.symm)
    have h2 := ((D.arrow_iff_source (hqβ ▸ hs)).mp ⟨β.2.2⟩).2
    rcases h1 with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rcases h2 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hβ] at hu <;> omega
  have hkill_arr : ∀ (b : PA K V) (hb : b * idemp K α.2.1 = b),
      mkTr K V α (aElem K α.2.2) b
        (by unfold aElem; rw [idemp_mul_single, if_pos rfl]) hb = 0 := by
    intro b hb
    have hr := mkTrElem_rel0 K V D α.2.1 (idemp K α.2.1) b (idemp_mul_self (K := K) α.2.1) hb
    have hsum2 : (∑ β : AKey V, if hβ : β.1 = α.2.1 then
        mkTr K V β (idemp K α.2.1) (b * aElem K β.2.2)
          (by rw [hβ]; exact idemp_mul_self (K := K) α.2.1)
          (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) = 0 :=
      Finset.sum_eq_zero fun β _ => dif_neg (hα_out_empty β)
    have hsum1 : (∑ β : AKey V, if hβ : β.2.1 = α.2.1 then
        mkTr K V β (aElem K β.2.2 * idemp K α.2.1) b
          (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
          (by rwa [hβ]) else 0) =
        mkTr K V α (aElem K α.2.2) b
          (by unfold aElem; rw [idemp_mul_single, if_pos rfl]) hb := by
      rw [Finset.sum_eq_single α]
      · rw [dif_pos rfl]
        congr 1; unfold aElem; rw [single_mul_idemp, if_pos rfl]
      · intro β _ hβα; rw [dif_neg (fun h => hβα (hα_in_uniq β h))]
      · intro h; exact (h (Finset.mem_univ α)).elim
    rw [hsum1, hsum2, sub_zero] at hr
    exact hr
  have hu1 : D.idx α.1 = 1 := by
    rcases ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hfix : D.σV α.1 = α.1 := by
    rw [D.eq_iff_comp_idx]; exact ⟨D.σV_comp _, by rw [D.idx_σV, hu1]; rfl⟩
  have hpair_sum : ∀ (a : PA K V) (ha : idemp K α.1 * a = a),
      mkTr K V α a (aElem K α.2.2) ha
        (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) +
      mkTr K V (D.σArrow α) a (aElem K (D.σArrow α).2.2)
        (by dsimp [CompData.σArrow]; rwa [hfix])
        (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) = 0 := by
    intro a ha
    have hr := mkTrElem_rel0 K V D α.1 a (idemp K α.1) ha (idemp_mul_self (K := K) α.1)
    have hα_center_in : ∀ β : AKey V, β.2.1 ≠ α.1 := by
      intro β hβ
      have h1 := ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2
      have hqβ : Quotient.mk (cSet V) β.1 = Quotient.mk (cSet V) α.1 :=
        (D.arrow_comp β.2.2).trans (congrArg (Quotient.mk (cSet V)) hβ)
      have h2 := ((D.arrow_iff_source (hqβ ▸ hs)).mp ⟨β.2.2⟩).2
      rcases h1 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rcases h2 with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rw [hβ] at hv <;> omega
    have hsum1 : (∑ β : AKey V, if hβ : β.2.1 = α.1 then
        mkTr K V β (aElem K β.2.2 * a) (idemp K α.1)
          (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
          (by rw [hβ]; exact idemp_mul_self (K := K) α.1) else 0) = 0 :=
      Finset.sum_eq_zero fun β _ => dif_neg (hα_center_in β)
    have hsum2 : (∑ β : AKey V, if hβ : β.1 = α.1 then
        mkTr K V β a (idemp K α.1 * aElem K β.2.2)
          (by rwa [hβ])
          (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) =
        mkTr K V α a (aElem K α.2.2) ha
          (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) +
        mkTr K V (D.σArrow α) a (aElem K (D.σArrow α).2.2)
          (by dsimp [CompData.σArrow]; rwa [hfix])
          (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) := by
      have hsub : (∑ β : AKey V, if hβ : β.1 = α.1 then
          mkTr K V β a (idemp K α.1 * aElem K β.2.2)
            (by rwa [hβ])
            (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) =
          ∑ β ∈ ({α, D.σArrow α} : Finset (AKey V)),
            if hβ : β.1 = α.1 then
              mkTr K V β a (idemp K α.1 * aElem K β.2.2)
                (by rwa [hβ])
                (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [dif_neg]
        intro hβ
        have h1 := ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2
        have h2 := ((D.arrow_iff_source (congrArg (Quotient.mk (cSet V)) hβ ▸ hs)).mp ⟨β.2.2⟩).2
        have hq : Quotient.mk (cSet V) β.2.1 = Quotient.mk (cSet V) α.2.1 :=
          (D.arrow_comp β.2.2).symm.trans ((congrArg (Quotient.mk (cSet V)) hβ).trans (D.arrow_comp α.2.2))
        have hcases : D.idx β.2.1 = D.idx α.2.1 ∨ D.idx β.2.1 = D.idx (D.σV α.2.1) := by
          rw [D.idx_σV]
          rcases h1 with ⟨_, ha0⟩ | ⟨_, ha2⟩ <;> rcases h2 with ⟨_, hb0⟩ | ⟨_, hb2⟩
          · left; rw [ha0, hb0]
          · right; rw [ha0, hb2]; rfl
          · right; rw [ha2, hb0]; rfl
          · left; rw [ha2, hb2]
        rcases hcases with hsame | hswap
        · apply hnot.1
          have hv : β.2.1 = α.2.1 := D.eq_iff_comp_idx.mpr ⟨hq, hsame⟩
          exact D.arrowKey_eq β.2.2 α.2.2 hβ hv
        · apply hnot.2
          have hv : β.2.1 = (D.σArrow α).2.1 := D.eq_iff_comp_idx.mpr
            ⟨hq.trans (D.σV_comp _).symm, hswap⟩
          have hu : β.1 = (D.σArrow α).1 := hβ.trans hfix.symm
          exact D.arrowKey_eq β.2.2 (D.σArrow α).2.2 hu hv
      rw [hsub, Finset.sum_pair (D.σArrow_ne α).symm]
      have hfix' : (D.σArrow α).1 = α.1 := hfix
      rw [dif_pos rfl, dif_pos hfix']
      congr 1
      · congr 1; unfold aElem; rw [idemp_mul_single, if_pos rfl]
      · congr 1; unfold aElem; rw [idemp_mul_single, if_pos hfix'.symm]
    rw [hsum1, hsum2, zero_sub, neg_eq_zero] at hr
    exact hr
  cases qq with
  | nil =>
    cases pp with
    | nil =>
      let γ := D.σArrow α
      have hγns : ¬ D.isSink (Quotient.mk (cSet V) γ.1) := by
        dsimp [γ, CompData.σArrow]; rw [D.σV_comp]; exact hs
      have heq : mkTr K V α (idemp K α.1) (idemp K α.2.1)
          (idemp_mul_self (K := K) α.1) (idemp_mul_self (K := K) α.2.1) =
          (testSpec K V D ⟨γ.1, γ.2.1, Path.nil.cons γ.2.2⟩).1 := by
        dsimp [testSpec]; rw [dif_neg hγns]; dsimp only
        have hγσ : D.σArrow γ = α := D.σArrow_invol α
        have htr : ∀ (α₁ α₂ : AKey V) (a₁ a₂ b₁ b₂ : PA K V)
            ha₁ hb₁ ha₂ hb₂, α₁ = α₂ → a₁ = a₂ → b₁ = b₂ →
            mkTr K V α₁ a₁ b₁ ha₁ hb₁ = mkTr K V α₂ a₂ b₂ ha₂ hb₂ := by
          rintro α₁ _ a₁ _ b₁ _ ha₁ hb₁ ha₂ hb₂ rfl rfl rfl; rfl
        refine htr _ _ _ _ _ _ _ _ _ _ hγσ.symm ?_ ?_
        · dsimp [γ, CompData.σArrow]; rw [hfix]
        · rw [hγσ]
      change mkTr K V α (idemp K α.1) (idemp K α.2.1) _ _ ∈ S
      rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
    | cons p' pa =>
      cases p' with
      | cons _ pa' => exact (D.no_composable_arrows pa' pa).elim
      | nil =>
        by_cases hpα : (⟨α.1, pv, pa⟩ : AKey V) = α
        · have hpv : pv = α.2.1 := congrArg (fun k : AKey V => k.2.1) hpα
          cases hpv
          have hpa : pa = α.2.2 := (D.arrow_subsingleton _ _).elim _ _
          subst hpa
          have h0 := hkill_arr (idemp K α.2.1) (idemp_mul_self (K := K) α.2.1)
          change mkTr K V α (aElem K α.2.2) (idemp K α.2.1) _ _ ∈ S
          rw [h0]; exact Submodule.zero_mem S
        · have hpar : (⟨α.1, pv, pa⟩ : AKey V) = D.σArrow α := by
            have hq : Quotient.mk (cSet V) pv = Quotient.mk (cSet V) α.2.1 :=
              (D.arrow_comp pa).symm.trans (D.arrow_comp α.2.2)
            have h1 := ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2
            have h2 := ((D.arrow_iff_source hs).mp ⟨pa⟩).2
            have hpv : pv = D.σV α.2.1 := by
              rw [D.eq_iff_comp_idx]
              refine ⟨hq.trans (D.σV_comp _).symm, ?_⟩
              rw [D.idx_σV]
              rcases h1 with ⟨_, ha0⟩ | ⟨_, ha2⟩ <;> rcases h2 with ⟨_, hb0⟩ | ⟨_, hb2⟩
              · exfalso; apply hpα
                exact D.arrowKey_eq pa α.2.2 rfl (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha0, hb0]⟩)
              · rw [ha0, hb2]; rfl
              · rw [ha2, hb0]; rfl
              · exfalso; apply hpα
                exact D.arrowKey_eq pa α.2.2 rfl (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha2, hb2]⟩)
            exact D.arrowKey_eq pa (D.σArrow α).2.2 hfix.symm hpv
          have hpns : ¬ D.isSink (Quotient.mk (cSet V) pv) :=
            (D.arrow_comp pa) ▸ hs
          have hpne1 : D.idx pv ≠ 1 := by
            rcases ((D.arrow_iff_source hs).mp ⟨pa⟩).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          have hu_eq : α.1 = D.vert (Quotient.mk (cSet V) pv) 1 := by
            rw [← D.vert_idx α.1, D.arrow_comp pa, hu1]
          have heq : mkTr K V α (aElem K pa) (idemp K α.2.1)
              (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
              (idemp_mul_self (K := K) α.2.1) =
              (testSpec K V D ⟨pv, pv, Path.nil⟩).1 := by
            dsimp [testSpec]; rw [dif_neg hpns, dif_neg hpne1]; dsimp only
            let a' : D.vert (Quotient.mk (cSet V) pv) 1 ⟶ pv := Classical.choice (by
              rw [D.arrow_iff_source (by rw [D.vert_comp]; exact hpns)]
              refine ⟨by rw [D.vert_comp], ?_⟩
              have h02 : D.idx pv = 0 ∨ D.idx pv = 2 := by have := (D.idx pv).isLt; omega
              rcases h02 with h0 | h2
              · exact Or.inl ⟨D.idx_vert _ 1, h0⟩
              · exact Or.inr ⟨D.idx_vert _ 1, h2⟩)
            have hγeq : (⟨D.vert (Quotient.mk (cSet V) pv) 1, pv, a'⟩ : AKey V) =
                D.σArrow α := by
              rw [← hpar]
              exact D.arrowKey_eq a' pa hu_eq.symm rfl
            have hβeq : D.σArrow ⟨D.vert (Quotient.mk (cSet V) pv) 1, pv, a'⟩ = α := by
              rw [hγeq, D.σArrow_invol]
            have htr : ∀ (α₁ α₂ : AKey V) (a₁ a₂ b₁ b₂ : PA K V)
                ha₁ hb₁ ha₂ hb₂, α₁ = α₂ → a₁ = a₂ → b₁ = b₂ →
                mkTr K V α₁ a₁ b₁ ha₁ hb₁ = mkTr K V α₂ a₂ b₂ ha₂ hb₂ := by
              rintro α₁ _ a₁ _ b₁ _ ha₁ hb₁ ha₂ hb₂ rfl rfl rfl; rfl
            refine htr _ _ _ _ _ _ _ _ _ _ hβeq.symm ?_ ?_
            · unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
              congr 1; exact D.pathKey_arrow_eq pa a' hu_eq rfl
            · rw [hβeq]
          change mkTr K V α (aElem K pa) (idemp K α.2.1) _ _ ∈ S
          rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
  | cons q' qb =>
    cases q' with
    | cons _ qb' => exact (D.no_composable_arrows qb' qb).elim
    | nil =>
      have hqα : (⟨qu, α.2.1, qb⟩ : AKey V) = α := hα_in_uniq ⟨qu, α.2.1, qb⟩ rfl
      have hqu : qu = α.1 := congrArg Sigma.fst hqα
      cases hqu
      have hqb : qb = α.2.2 := (D.arrow_subsingleton _ _).elim _ _
      subst hqb
      cases pp with
      | nil =>
        let c := Quotient.mk (cSet V) α.1
        have h0_mem : ∀ (γ : AKey V) (hγu : γ.1 = α.1), D.idx γ.2.1 = 0 →
            mkTr K V γ (idemp K α.1) (aElem K γ.2.2)
              (by rw [← hγu]; exact idemp_mul_self (K := K) γ.1)
              (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) ∈ S := by
          intro γ hγu hγ0
          have hγ_eq : γ = ⟨α.1, D.vert c 0, Classical.choice (by
              rw [D.arrow_iff_source hs]
              exact ⟨(D.vert_comp c 0).symm, Or.inl ⟨hu1, D.idx_vert c 0⟩⟩)⟩ := by
            have hqc : Quotient.mk (cSet V) γ.2.1 = c :=
              (D.arrow_comp γ.2.2).symm.trans (congrArg (Quotient.mk (cSet V)) hγu)
            have hv : γ.2.1 = D.vert c 0 := by rw [← D.vert_idx γ.2.1, hqc, hγ0]
            exact D.arrowKey_eq γ.2.2 _ hγu hv
          have heq : mkTr K V γ (idemp K α.1) (aElem K γ.2.2)
              (by rw [← hγu]; exact idemp_mul_self (K := K) γ.1)
              (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) =
              (testSpec K V D ⟨α.1, α.1, Path.nil⟩).1 := by
            dsimp [testSpec]; rw [dif_neg hs, dif_pos hu1]; dsimp only
            have htr : ∀ (α₁ α₂ : AKey V) (a₁ a₂ b₁ b₂ : PA K V)
                ha₁ hb₁ ha₂ hb₂, α₁ = α₂ → a₁ = a₂ → b₁ = b₂ →
                mkTr K V α₁ a₁ b₁ ha₁ hb₁ = mkTr K V α₂ a₂ b₂ ha₂ hb₂ := by
              rintro α₁ _ a₁ _ b₁ _ ha₁ hb₁ ha₂ hb₂ rfl rfl rfl; rfl
            refine htr _ _ _ _ _ _ _ _ _ _ hγ_eq rfl ?_
            unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
            congr 1
            have hp2 : γ.2.1 = D.vert c 0 := by
              have := congrArg (fun k : AKey V => k.2.1) hγ_eq; exact this
            exact D.pathKey_arrow_eq γ.2.2 _ hγu hp2
          rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
        rcases ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2 with ⟨_, hv0⟩ | ⟨_, hv2⟩
        · exact h0_mem α rfl hv0
        · have hsum0 := hpair_sum (idemp K α.1) (idemp_mul_self (K := K) α.1)
          have hpar0 : D.idx (D.σArrow α).2.1 = 0 := by
            dsimp [CompData.σArrow]; rw [D.idx_σV, hv2]; rfl
          have hpmem := h0_mem (D.σArrow α) hfix hpar0
          have hneg : mkTr K V α (idemp K α.1) (aElem K α.2.2) _ _ =
              -(mkTr K V (D.σArrow α) (idemp K α.1) (aElem K (D.σArrow α).2.2) _ _) :=
            eq_neg_of_add_eq_zero_left hsum0
          change mkTr K V α (idemp K α.1) (aElem K α.2.2) _ _ ∈ S
          rw [hneg]
          exact Submodule.neg_mem S hpmem
      | cons p' pa =>
        cases p' with
        | cons _ pa' => exact (D.no_composable_arrows pa' pa).elim
        | nil =>
          by_cases hpα : (⟨α.1, pv, pa⟩ : AKey V) = α
          · have hpv : pv = α.2.1 := congrArg (fun k : AKey V => k.2.1) hpα
            cases hpv
            have hpa : pa = α.2.2 := (D.arrow_subsingleton _ _).elim _ _
            subst hpa
            have h0 := hkill_arr (aElem K α.2.2)
              (by unfold aElem; rw [single_mul_idemp, if_pos rfl])
            change mkTr K V α (aElem K α.2.2) (aElem K α.2.2) _ _ ∈ S
            rw [h0]; exact Submodule.zero_mem S
          · have hsum0 := hpair_sum (aElem K pa)
              (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
            have hpar : (⟨α.1, pv, pa⟩ : AKey V) = D.σArrow α := by
              have hq : Quotient.mk (cSet V) pv = Quotient.mk (cSet V) α.2.1 :=
                (D.arrow_comp pa).symm.trans (D.arrow_comp α.2.2)
              have h1 := ((D.arrow_iff_source hs).mp ⟨α.2.2⟩).2
              have h2 := ((D.arrow_iff_source hs).mp ⟨pa⟩).2
              have hpv : pv = D.σV α.2.1 := by
                rw [D.eq_iff_comp_idx]
                refine ⟨hq.trans (D.σV_comp _).symm, ?_⟩
                rw [D.idx_σV]
                rcases h1 with ⟨_, ha0⟩ | ⟨_, ha2⟩ <;> rcases h2 with ⟨_, hb0⟩ | ⟨_, hb2⟩
                · exfalso; apply hpα
                  exact D.arrowKey_eq pa α.2.2 rfl (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha0, hb0]⟩)
                · rw [ha0, hb2]; rfl
                · rw [ha2, hb0]; rfl
                · exfalso; apply hpα
                  exact D.arrowKey_eq pa α.2.2 rfl (D.eq_iff_comp_idx.mpr ⟨hq, by rw [ha2, hb2]⟩)
              exact D.arrowKey_eq pa (D.σArrow α).2.2 hfix.symm hpv
            have hsecond0 : mkTr K V (D.σArrow α) (aElem K pa)
                (aElem K (D.σArrow α).2.2)
                (by unfold aElem; dsimp [CompData.σArrow]; rw [idemp_mul_single, if_pos hfix])
                (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) = 0 := by
              let γ := D.σArrow α
              have hγns : ¬ D.isSink (Quotient.mk (cSet V) γ.1) := by
                dsimp [γ, CompData.σArrow]; rw [D.σV_comp]; exact hs
              have hγ_in : ∀ β : AKey V, β.2.1 = γ.2.1 → β = γ := by
                intro β hβ
                have h1 := ((D.arrow_iff_source hγns).mp ⟨γ.2.2⟩).2
                have hq : Quotient.mk (cSet V) β.1 = Quotient.mk (cSet V) γ.1 :=
                  (D.arrow_comp β.2.2).trans ((congrArg (Quotient.mk (cSet V)) hβ).trans (D.arrow_comp γ.2.2).symm)
                have h2 := ((D.arrow_iff_source (hq ▸ hγns)).mp ⟨β.2.2⟩).2
                have hu : β.1 = γ.1 := by
                  rw [D.eq_iff_comp_idx]; refine ⟨hq, ?_⟩
                  rcases h1 with ⟨h1u, _⟩ | ⟨h1u, _⟩ <;> rcases h2 with ⟨h2u, _⟩ | ⟨h2u, _⟩ <;> omega
                exact D.arrowKey_eq β.2.2 γ.2.2 hu hβ
              have hγ_out : ∀ β : AKey V, β.1 ≠ γ.2.1 := by
                intro β hβ
                have h1 := ((D.arrow_iff_source hγns).mp ⟨γ.2.2⟩).2
                have hqβ : Quotient.mk (cSet V) γ.1 = Quotient.mk (cSet V) β.1 :=
                  (D.arrow_comp γ.2.2).trans (congrArg (Quotient.mk (cSet V)) hβ.symm)
                have h2 := ((D.arrow_iff_source (hqβ ▸ hγns)).mp ⟨β.2.2⟩).2
                rcases h1 with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rcases h2 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hβ] at hu <;> omega
              have hr := mkTrElem_rel0 K V D γ.2.1 (idemp K γ.2.1) (aElem K γ.2.2)
                (idemp_mul_self (K := K) γ.2.1)
                (by unfold aElem; rw [single_mul_idemp, if_pos rfl])
              have h2 : (∑ β : AKey V, if hβ : β.1 = γ.2.1 then
                  mkTr K V β (idemp K γ.2.1) (aElem K γ.2.2 * aElem K β.2.2)
                    (by rw [hβ]; exact idemp_mul_self (K := K) γ.2.1)
                    (by unfold aElem; rw [mul_assoc, single_mul_idemp, if_pos rfl]) else 0) = 0 :=
                Finset.sum_eq_zero fun β _ => dif_neg (hγ_out β)
              have h1 : (∑ β : AKey V, if hβ : β.2.1 = γ.2.1 then
                  mkTr K V β (aElem K β.2.2 * idemp K γ.2.1) (aElem K γ.2.2)
                    (by unfold aElem; rw [← mul_assoc, idemp_mul_single, if_pos rfl])
                    (by rw [hβ]; unfold aElem; rw [single_mul_idemp, if_pos rfl]) else 0) =
                  mkTr K V γ (aElem K γ.2.2) (aElem K γ.2.2)
                    (by unfold aElem; rw [idemp_mul_single, if_pos rfl])
                    (by unfold aElem; rw [single_mul_idemp, if_pos rfl]) := by
                rw [Finset.sum_eq_single γ]
                · rw [dif_pos rfl]
                  congr 1; unfold aElem; rw [single_mul_idemp, if_pos rfl]
                · intro β _ hβγ; rw [dif_neg (fun h => hβγ (hγ_in β h))]
                · intro h; exact (h (Finset.mem_univ γ)).elim
              rw [h1, h2, sub_zero] at hr
              have hpa_eq : aElem K pa = aElem K γ.2.2 := by
                unfold aElem; apply pathAlgebra_ext; rw [toFinsupp_single, toFinsupp_single]
                congr 1
                have hp1 : α.1 = γ.1 := by
                  have := congrArg (fun k : AKey V => k.1) hpar; exact this
                have hp2 : pv = γ.2.1 := by
                  have := congrArg (fun k : AKey V => k.2.1) hpar; exact this
                exact D.pathKey_arrow_eq pa γ.2.2 hp1 hp2
              convert hr using 1
              congr 1
            rw [hsecond0, add_zero] at hsum0
            change mkTr K V α (aElem K pa) (aElem K α.2.2) _ _ ∈ S
            rw [hsum0]; exact Submodule.zero_mem S
omit [∀ u v : V, DecidableEq (u ⟶ v)] in
theorem span_testSpec_eq_top (D : CompData V) :
    Submodule.span K (Set.range fun k : PathKey V => (testSpec K V D k).1) = ⊤ := by
  classical
  let S : Submodule K (Transpose (EA K V) (stdD K V)) :=
    Submodule.span K (Set.range fun k : PathKey V => (testSpec K V D k).1)
  have hmem_single : ∀ (α : AKey V) {pu pv qu qv : V}
      (pp : Path pu pv) (qq : Path qu qv)
      (hp : pu = α.1) (hq : qv = α.2.1),
      mkTr K V α (single pp 1) (single qq 1)
        (by rw [idemp_mul_single, if_pos hp.symm])
        (by rw [single_mul_idemp, if_pos hq]) ∈ S := by
    intro α pu pv qu qv pp qq hp hq
    by_cases hs : D.isSink (Quotient.mk (cSet V) α.1)
    · exact mkTrElem_mem_span_sink K V D α hs pp qq hp hq
    · exact mkTrElem_mem_span_source K V D α hs pp qq hp hq
  rw [eq_top_iff]
  intro y _
  induction y using Submodule.Quotient.induction_on with
  | _ φ =>
    rw [dualP1_eq_sum_mkDualP1 K V φ]
    change Submodule.mkQ _ (∑ α : AKey V, _) ∈ S
    rw [map_sum]
    refine Submodule.sum_mem S fun α _ => ?_
    have hgen : ∀ z : EA K V,
        (Submodule.Quotient.mk (mkDualP1 K V α (eA K V α * z) (by
          rw [← mul_assoc, envIdempA_mul_self])) :
          Transpose (EA K V) (stdD K V)) ∈ S := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero =>
        have h0 : mkDualP1 K V α (eA K V α * 0) (by rw [← mul_assoc, envIdempA_mul_self]) = 0 := by
          apply congrArg DualHom.mk
          refine LinearMap.ext fun y => by
            change (y α).1 * (eA K V α * 0) = 0
            rw [mul_zero, mul_zero]
        rw [h0]; exact Submodule.zero_mem S
      | add z₁ z₂ ih₁ ih₂ =>
        have hadd : mkDualP1 K V α (eA K V α * (z₁ + z₂)) (by rw [← mul_assoc, envIdempA_mul_self]) =
            mkDualP1 K V α (eA K V α * z₁) (by rw [← mul_assoc, envIdempA_mul_self]) +
            mkDualP1 K V α (eA K V α * z₂) (by rw [← mul_assoc, envIdempA_mul_self]) := by
          apply congrArg DualHom.mk
          refine LinearMap.ext fun y => by
            change (y α).1 * (eA K V α * (z₁ + z₂)) =
              (y α).1 * (eA K V α * z₁) + (y α).1 * (eA K V α * z₂)
            rw [mul_add, mul_add]
        rw [hadd, Submodule.Quotient.mk_add]
        exact Submodule.add_mem S ih₁ ih₂
      | tmul a b =>
        rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
        have hsum : eA K V α * (a ⊗ₜ[K] op b') =
            ∑ p ∈ a.toFinsupp.support, ∑ q ∈ b'.toFinsupp.support,
              (a.toFinsupp p * b'.toFinsupp q) •
                ((idemp K α.1 * single p.2.2 1) ⊗ₜ[K]
                 op (single q.2.2 1 * idemp K α.2.1)) := by
          unfold eA
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
          conv_lhs => rw [sum_single_eq a, sum_single_eq b']
          simp only [Finset.mul_sum, Finset.sum_mul, TensorProduct.sum_tmul, op_sum,
            TensorProduct.tmul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hp : single p.2.2 (a.toFinsupp p) =
              a.toFinsupp p • single p.2.2 1 := by rw [smul_single, mul_one]
          have hq : single q.2.2 (b'.toFinsupp q) =
              b'.toFinsupp q • single q.2.2 1 := by rw [smul_single, mul_one]
          rw [hp, hq, mul_smul_comm, smul_mul_assoc, MulOpposite.op_smul,
            TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul, mul_comm]
        have hlin : (Submodule.Quotient.mk (mkDualP1 K V α (eA K V α * (a ⊗ₜ[K] op b'))
            (by rw [← mul_assoc, envIdempA_mul_self])) :
            Transpose (EA K V) (stdD K V)) =
            ∑ p ∈ a.toFinsupp.support, ∑ q ∈ b'.toFinsupp.support,
              (a.toFinsupp p * b'.toFinsupp q) •
                if hp : p.1 = α.1 then
                  if hq : q.2.1 = α.2.1 then
                    mkTr K V α (single p.2.2 1) (single q.2.2 1)
                      (by rw [idemp_mul_single, if_pos hp.symm])
                      (by rw [single_mul_idemp, if_pos hq])
                  else 0
                else 0 := by
          have hmk : mkDualP1 K V α (eA K V α * (a ⊗ₜ[K] op b'))
              (by rw [← mul_assoc, envIdempA_mul_self]) =
              ∑ p ∈ a.toFinsupp.support, ∑ q ∈ b'.toFinsupp.support,
                (a.toFinsupp p * b'.toFinsupp q) •
                  if hp : p.1 = α.1 then
                    if hq : q.2.1 = α.2.1 then
                      mkDualP1 K V α
                        (single p.2.2 1 ⊗ₜ[K] op (single q.2.2 1))
                        (by unfold eA
                            rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul,
                              idemp_mul_single, if_pos hp.symm, single_mul_idemp, if_pos hq])
                    else 0
                  else 0 := by
            apply congrArg DualHom.mk
            refine LinearMap.ext fun y => ?_
            let evY : DualHom (EA K V) (StdP1 K V) →+ EA K V :=
              { toFun := fun η => η.toLinearMap y, map_zero' := rfl, map_add' := fun _ _ => rfl }
            change (y α).1 * (eA K V α * (a ⊗ₜ[K] op b')) =
              evY (∑ p ∈ a.toFinsupp.support, ∑ q ∈ b'.toFinsupp.support, _)
            rw [hsum, Finset.mul_sum]
            simp only [map_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hsm : ∀ (c : K) (η : DualHom (EA K V) (StdP1 K V)),
                evY (c • η) = c • evY η := fun c η => by
              change η.toLinearMap y * algebraMap K (EA K V) c = _
              rw [← Algebra.commutes, ← Algebra.smul_def]; rfl
            rw [hsm, mul_smul_comm]
            congr 1
            conv_lhs => rw [idemp_mul_single, single_mul_idemp]
            by_cases hp : p.1 = α.1
            · rw [dif_pos hp]; conv_lhs => rw [if_pos hp.symm]
              by_cases hq : q.2.1 = α.2.1
              · rw [dif_pos hq]; conv_lhs => rw [if_pos hq]
                rfl
              · rw [dif_neg hq]; conv_lhs => rw [if_neg hq, MulOpposite.op_zero, TensorProduct.tmul_zero, mul_zero]
                rfl
            · rw [dif_neg hp]; conv_lhs => rw [if_neg (Ne.symm hp), TensorProduct.zero_tmul, mul_zero]
              rfl
          rw [hmk]
          let qK : DualHom (EA K V) (StdP1 K V) →ₗ[K]
              Transpose (EA K V) (stdD K V) :=
            (Submodule.mkQ (LinearMap.range (dualMap (EA K V) (stdD K V)))).restrictScalars K
          change qK (∑ p ∈ a.toFinsupp.support, ∑ q ∈ b'.toFinsupp.support, _) = _
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          congr 1
          split_ifs <;> rfl
        rw [hlin]
        refine Submodule.sum_mem S fun p _ => Submodule.sum_mem S fun q _ =>
          Submodule.smul_mem S _ ?_
        by_cases hp : p.1 = α.1
        · rw [dif_pos hp]
          by_cases hq : q.2.1 = α.2.1
          · rw [dif_pos hq]; exact hmem_single α p.2.2 q.2.2 hp hq
          · rw [dif_neg hq]; exact Submodule.zero_mem S
        · rw [dif_neg hp]; exact Submodule.zero_mem S
    have hz := hgen (dualP1Val K V φ α)
    change (Submodule.Quotient.mk (mkDualP1 K V α (dualP1Val K V φ α)
      (envIdempA_mul_dualP1Val K V φ α)) : Transpose (EA K V) (stdD K V)) ∈ S
    simpa only [envIdempA_mul_dualP1Val K V φ α] using hz
end ExplicitEquivAndConverse
section ConverseMain
private theorem linearMap_eq_of_span_range {K M ι : Type} [Field K] [AddCommGroup M] [Module K M]
    (v : ι → M) (hspan : Submodule.span K (Set.range v) = ⊤)
    (f g : M →ₗ[K] K) (hfg : ∀ i, f (v i) = g (v i)) : f = g := by
  refine LinearMap.ext fun y => ?_
  have hy : y ∈ Submodule.span K (Set.range v) := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ (by rw [map_zero, map_zero])
    (fun _ _ _ _ ih₁ ih₂ => by rw [map_add, map_add, ih₁, ih₂])
    (fun _ _ _ ih => by rw [map_smul, map_smul, ih]) hy
  rintro _ ⟨i, rfl⟩
  exact hfg i
variable (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ u v : V, Fintype (u ⟶ v)]
theorem converse_phi_psi (hacyc : IsAcyclic V) (D : CompData V) :
    ∃ (ΦFun : PA K V → ARTranslate K (EA K V) (stdD K V))
      (ΨFun : ARTranslate K (EA K V) (stdD K V) → PA K V),
      (∀ x, ΨFun (ΦFun x) = x) ∧
      (∀ α, ΦFun (ΨFun α) = α) ∧
      (∀ x₁ x₂, ΦFun (x₁ + x₂) = ΦFun x₁ + ΦFun x₂) ∧
      (∀ a x, ΦFun (a * x) =
        ((a ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ΦFun x)) ∧
      (∀ b x, ΦFun (x * D.autσ K b) =
        (((1 : PA K V) ⊗ₜ[K] op b : EA K V) • ΦFun x)) := by
  classical
  let _ : Fintype (PathKey V) := @Fintype.ofFinite _ (finite_pathKey hacyc)
  let ΦFun : PA K V → ARTranslate K (EA K V) (stdD K V) :=
    fun x => ((x ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ωElem K V D)
  let ΨFun : ARTranslate K (EA K V) (stdD K V) → PA K V :=
    fun α => ∑ k : PathKey V, single k.2.2 ((testSpec K V D k).2 * α.toLinearMap (testSpec K V D k).1)
  have hΦ_add : ∀ x₁ x₂, ΦFun (x₁ + x₂) = ΦFun x₁ + ΦFun x₂ := fun x₁ x₂ => by
    dsimp [ΦFun]; rw [TensorProduct.add_tmul, add_smul]
  have hΦ_smul_left : ∀ a x : PA K V,
      ΦFun (a * x) = ((a ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ΦFun x) := fun a x => by
    dsimp [ΦFun]
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hΦ_smul_right : ∀ (b x : PA K V),
      ΦFun (x * D.autσ K b) =
        (((1 : PA K V) ⊗ₜ[K] op b : EA K V) • ΦFun x) := fun b x => by
    dsimp [ΦFun]
    calc ((x * D.autσ K b) ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ωElem K V D
        = ((x ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) *
           (D.autσ K b ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) : EA K V) • ωElem K V D := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = (x ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) •
          ((D.autσ K b ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ωElem K V D) := by
          rw [mul_smul]
      _ = (x ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) •
          (((1 : PA K V) ⊗ₜ[K] op b : EA K V) • ωElem K V D) := by
          rw [ωElem_trace_eq]
      _ = (((1 : PA K V) ⊗ₜ[K] op b) *
           (x ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ)) : EA K V) • ωElem K V D := by
          rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, one_mul, mul_one]
      _ = (((1 : PA K V) ⊗ₜ[K] op b : EA K V) •
          ((x ⊗ₜ[K] (1 : (PA K V)ᵐᵒᵖ) : EA K V) • ωElem K V D)) := by
          rw [mul_smul]
  have hΦ_K : ∀ (c : K) (x : PA K V), ΦFun (c • x) =
      ⟨c • (ΦFun x).toLinearMap⟩ := fun c x => by
    apply congrArg ARTranslate.mk
    refine LinearMap.ext fun y => ?_
    change (ωElem K V D).toLinearMap (op ((c • x) ⊗ₜ[K] 1) • y) =
      c * (ωElem K V D).toLinearMap (op (x ⊗ₜ[K] 1) • y)
    rw [← TensorProduct.smul_tmul', MulOpposite.op_smul, smul_assoc, map_smul, smul_eq_mul]
  have hΦ_eval : ∀ (x : PA K V) (q : PathKey V),
      (ΦFun x).toLinearMap (testSpec K V D q).1 = x.toFinsupp q * (testSpec K V D q).2 := by
    intro x q
    conv_lhs => rw [sum_single_eq x]
    have hsum : ΦFun (∑ p ∈ x.toFinsupp.support, single p.2.2 (x.toFinsupp p)) =
        ∑ p ∈ x.toFinsupp.support, ΦFun (single p.2.2 (x.toFinsupp p)) := by
      let fAdd : PA K V →+ ARTranslate K (EA K V) (stdD K V) :=
        { toFun := ΦFun
          map_zero' := by
            dsimp [ΦFun]; rw [TensorProduct.zero_tmul]
            exact zero_smul (EA K V) (ωElem K V D)
          map_add' := hΦ_add }
      exact map_sum fAdd _ _
    rw [hsum]
    let evQ : ARTranslate K (EA K V) (stdD K V) →+ K :=
      { toFun := fun α => α.toLinearMap (testSpec K V D q).1,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    change evQ (∑ p ∈ x.toFinsupp.support, _) = _
    rw [map_sum]
    have hterm : ∀ p ∈ x.toFinsupp.support,
        evQ (ΦFun (single p.2.2 (x.toFinsupp p))) =
        if p = q then x.toFinsupp p * (testSpec K V D q).2 else 0 := by
      intro p _
      have hp : single p.2.2 (x.toFinsupp p) =
          x.toFinsupp p • single p.2.2 1 := by rw [smul_single, mul_one]
      rw [hp, hΦ_K]
      change x.toFinsupp p * (ΦFun (single p.2.2 1)).toLinearMap (testSpec K V D q).1 = _
      rw [eval_ωElem_testSpec K V D p q]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hq : q ∈ x.toFinsupp.support
    · rw [if_pos hq]
    · rw [if_neg hq, Finsupp.notMem_support_iff.mp hq, zero_mul]
  have hΨΦ : ∀ x : PA K V, ΨFun (ΦFun x) = x := by
    intro x
    apply pathAlgebra_ext
    ext q
    change ((paEquiv K V) (∑ k : PathKey V, _)) q = x.toFinsupp q
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single q]
    · change (single q.2.2 _).toFinsupp q = x.toFinsupp q
      rw [toFinsupp_single, Finsupp.single_eq_same, hΦ_eval, ← mul_assoc,
        mul_comm (testSpec K V D q).2, mul_assoc, testSpec_sign_sq, mul_one]
    · intro k _ hkq
      change (single k.2.2 _).toFinsupp q = 0
      rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hkq)]
    · intro h; exact (h (Finset.mem_univ q)).elim
  have hΦΨ : ∀ α : ARTranslate K (EA K V) (stdD K V), ΦFun (ΨFun α) = α := by
    intro α
    apply congrArg ARTranslate.mk
    refine linearMap_eq_of_span_range (fun k : PathKey V => (testSpec K V D k).1)
      (span_testSpec_eq_top K V D) (ΦFun (ΨFun α)).toLinearMap α.toLinearMap fun q => ?_
    rw [hΦ_eval]
    have hcoeff : (ΨFun α).toFinsupp q = (testSpec K V D q).2 * α.toLinearMap (testSpec K V D q).1 := by
      change ((paEquiv K V) (∑ k : PathKey V, _)) q = _
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single q]
      · change (single q.2.2 _).toFinsupp q = _
        rw [toFinsupp_single, Finsupp.single_eq_same]
      · intro k _ hkq
        change (single k.2.2 _).toFinsupp q = 0
        rw [toFinsupp_single, Finsupp.single_eq_of_ne (Ne.symm hkq)]
      · intro h; exact (h (Finset.mem_univ q)).elim
    rw [hcoeff, mul_comm ((testSpec K V D q).2), mul_assoc, testSpec_sign_sq, mul_one]
  exact ⟨ΦFun, ΨFun, hΨΦ, hΦΨ, hΦ_add, hΦ_smul_left, hΦ_smul_right⟩
theorem converse_main (hacyc : IsAcyclic V)
    (hcomp : ∀ v₀ : V, QuiverIso {v : V // SameComponent v₀ v} A3Sink ∨
                        QuiverIso {v : V // SameComponent v₀ v} A3Source) :
    HasTauIsoA K V := by
  let D : CompData V := buildCompData hcomp
  rcases converse_phi_psi K V hacyc D with
    ⟨ΦFun, ΨFun, hΨΦ, hΦΨ, hΦ_add, hΦ_smul_left, hΦ_smul_right⟩
  let _ : Module (PA K V) (ARTranslate K (EA K V) (stdD K V)) :=
    Module.compHom _
      (Algebra.TensorProduct.includeLeft : PA K V →ₐ[K] EA K V).toRingHom
  let _ : Module (PA K V)ᵐᵒᵖ (ARTranslate K (EA K V) (stdD K V)) :=
    Module.compHom _
      (Algebra.TensorProduct.includeRight :
        (PA K V)ᵐᵒᵖ →ₐ[K] EA K V).toRingHom
  let eLeft : ARTranslate K (EA K V) (stdD K V) ≃ₗ[PA K V]
      PA K V :=
    ({ toFun := ΦFun
       invFun := ΨFun
       left_inv := hΨΦ
       right_inv := hΦΨ
       map_add' := hΦ_add
       map_smul' := hΦ_smul_left } :
      PA K V ≃ₗ[PA K V]
        ARTranslate K (EA K V) (stdD K V)).symm
  let eRight : ARTranslate K (EA K V) (stdD K V) ≃ₗ[(PA K V)ᵐᵒᵖ]
      PA K V :=
    ({ toFun := fun x => ΦFun (D.autσ K x)
       invFun := fun α => D.autσ K (ΨFun α)
       left_inv := fun x => by dsimp only; rw [hΨΦ, D.autσ_invol]
       right_inv := fun α => by dsimp only; rw [D.autσ_invol, hΦΨ]
       map_add' := fun x₁ x₂ => by rw [map_add, hΦ_add]
       map_smul' := fun b x => by
         rcases MulOpposite.op_surjective b with ⟨b', rfl⟩
         change ΦFun (D.autσ K (x * b')) =
           (((1 : PA K V) ⊗ₜ[K] op b' : EA K V) •
             ΦFun (D.autσ K x))
         rw [map_mul, hΦ_smul_right] } :
      PA K V ≃ₗ[(PA K V)ᵐᵒᵖ]
        ARTranslate K (EA K V) (stdD K V)).symm
  exact ⟨StdP1 K V, StdP0 K V, inferInstance, inferInstance, inferInstance, inferInstance,
    stdD K V, stdMu K V, std_isMinimalProjPres K V hacyc, ⟨eLeft⟩, ⟨eRight⟩⟩
end ConverseMain
end MO364303

theorem OMA.solution : type_of% @OMA.S_mo_364303.main := by
  intro K _ V _ _ _ _ hacyc
  exact ⟨MO364303.forward_main K V hacyc, MO364303.converse_main K V hacyc⟩
