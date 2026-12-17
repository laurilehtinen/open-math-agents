import OMAStatements.S_mo_196467

namespace MO196467

open Set

/-- Convex cone in an arbitrary real vector space. -/
def Cone {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) : Prop :=
  0 ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C

/-- Polyhedral set in an arbitrary real vector space. -/
def PolySet {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∃ (m : ℕ) (f : Fin m → V →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
    S = ⋂ i, {x | f i x ≤ b i}

/-- Polyhedral cone in an arbitrary real vector space. -/
def PolyCone {V : Type*} [AddCommGroup V] [Module ℝ V] (C : Set V) : Prop :=
  ∃ (m : ℕ) (f : Fin m → V →ₗ[ℝ] ℝ),
    C = ⋂ i, {x | f i x ≤ 0}

lemma cone_convex {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V} (hC : Cone C) :
    Convex ℝ C := by
  intro x hx y hy a b ha hb _
  exact hC.2.1 _ (hC.2.2 a ha x hx) _ (hC.2.2 b hb y hy)

lemma polyCone_univ {V : Type*} [AddCommGroup V] [Module ℝ V] :
    PolyCone (Set.univ : Set V) :=
  ⟨0, Fin.elim0, by simp⟩

lemma polyCone_isPolySet {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V}
    (hC : PolyCone C) : PolySet C := by
  rcases hC with ⟨m, f, rfl⟩
  exact ⟨m, f, fun _ => 0, rfl⟩

lemma polySet_inter {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Set V}
    (hA : PolySet A) (hB : PolySet B) : PolySet (A ∩ B) := by
  rcases hA with ⟨m₁, f₁, b₁, rfl⟩
  rcases hB with ⟨m₂, f₂, b₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases f₁ f₂, Fin.addCases b₁ b₂, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · intro ⟨h1, h2⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h1 j
    · simpa using h2 j
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simpa using h (Fin.castAdd m₂ j)
    · simpa using h (Fin.natAdd m₁ j)

lemma polyCone_inter {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Set V}
    (hA : PolyCone A) (hB : PolyCone B) : PolyCone (A ∩ B) := by
  rcases hA with ⟨m₁, f₁, rfl⟩
  rcases hB with ⟨m₂, f₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases f₁ f₂, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · intro ⟨h1, h2⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h1 j
    · simpa using h2 j
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · simpa using h (Fin.castAdd m₂ j)
    · simpa using h (Fin.natAdd m₁ j)

lemma polyCone_comap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {C : Set W}
    (hC : PolyCone C) : PolyCone (L ⁻¹' C) := by
  rcases hC with ⟨m, f, rfl⟩
  refine ⟨m, fun i => (f i).comp L, ?_⟩
  ext x
  simp

lemma polySet_comap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {S : Set W}
    (hS : PolySet S) : PolySet (L ⁻¹' S) := by
  rcases hS with ⟨m, f, b, rfl⟩
  refine ⟨m, fun i => (f i).comp L, b, ?_⟩
  ext x
  simp

lemma polyCone_of_cone_polySet {V : Type*} [AddCommGroup V] [Module ℝ V] {C : Set V}
    (hC : Cone C) (hP : PolySet C) : PolyCone C := by
  rcases hP with ⟨m, f, b, hEq⟩
  refine ⟨m, f, ?_⟩
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro hx i
    by_contra hpos
    push Not at hpos
    have hc : 0 ≤ (max (b i) 0 + 1) / f i x := by
      apply div_nonneg
      · linarith [le_max_right (b i) 0]
      · linarith
    have hmem : (((max (b i) 0 + 1) / f i x) • x) ∈ C := hC.2.2 _ hc x hx
    rw [hEq] at hmem
    simp only [mem_iInter, mem_ofPred_eq] at hmem
    have hle := hmem i
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] at hle
    linarith [le_max_left (b i) 0]
  · intro hx
    rw [hEq]
    simp only [mem_iInter, mem_ofPred_eq]
    have h0 : (0 : V) ∈ ⋂ i, {x | f i x ≤ b i} := hEq ▸ hC.1
    simp only [mem_iInter, mem_ofPred_eq, map_zero] at h0
    intro i
    exact (hx i).trans (h0 i)

lemma polyCone_submodule {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (U : Submodule ℝ V) : PolyCone (U : Set V) := by
  let Q := V ⧸ U
  let B := Module.finBasis ℝ Q
  let d := Module.finrank ℝ Q
  let g : Fin d → V →ₗ[ℝ] ℝ := fun i => (B.coord i).comp U.mkQ
  let f : Fin (d + d) → V →ₗ[ℝ] ℝ := fun i =>
    if h : i.val < d then g ⟨i.val, h⟩ else -g ⟨i.val - d, by omega⟩
  refine ⟨d + d, f, ?_⟩
  ext x
  simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
  constructor
  · intro hx i
    have h0 : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).2 hx
    by_cases h : i.val < d
    · simp [f, h, g, h0]
    · simp [f, h, g, h0]
  · intro h
    rw [← Submodule.Quotient.mk_eq_zero U]
    apply B.repr.injective
    ext j
    have h1 : g j x ≤ 0 := by
      have hj : (⟨j.val, by omega⟩ : Fin (d + d)).val < d := j.isLt
      simpa [f, hj] using h ⟨j.val, by omega⟩
    have h2 : -(g j x) ≤ 0 := by
      have hj : ¬ (⟨j.val + d, by omega⟩ : Fin (d + d)).val < d := by simp
      have hsub : (j.val + d) - d = j.val := by omega
      simpa [f, hj, hsub] using h ⟨j.val + d, by omega⟩
    have hEq : B.repr (U.mkQ x) j = 0 := by
      change g j x = 0
      linarith
    simpa using hEq

lemma polyCone_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    PolyCone ({(0 : V)} : Set V) := by
  simpa using polyCone_submodule (⊥ : Submodule ℝ V)

lemma polySet_empty {V : Type*} [AddCommGroup V] [Module ℝ V] :
    PolySet (∅ : Set V) := by
  refine ⟨1, fun _ => 0, fun _ => -1, ?_⟩
  ext x
  simp

lemma polySet_affineSubspace {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : AffineSubspace ℝ V) : PolySet (P : Set V) := by
  by_cases hne : (P : Set V).Nonempty
  · rcases hne with ⟨p₀, hp₀⟩
    rcases polyCone_submodule P.direction with ⟨m, f, hU⟩
    refine ⟨m, f, fun i => f i p₀, ?_⟩
    ext x
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    have hmem : x ∈ P ↔ x - p₀ ∈ P.direction := by
      constructor
      · intro hx
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hp₀
      · intro hsub
        have := AffineSubspace.vadd_mem_of_mem_direction hsub hp₀
        simpa [vadd_eq_add] using this
    rw [hmem]
    have hmemU : x - p₀ ∈ (P.direction : Set V) ↔ ∀ i, f i (x - p₀) ≤ 0 := by
      rw [hU]
      simp
    simpa [SetLike.mem_coe, map_sub, sub_nonpos] using hmemU
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact polySet_empty

lemma polyCone_imp_sections {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hC : PolyCone C) (P : AffineSubspace ℝ V) :
    PolySet (C ∩ (P : Set V)) :=
  polySet_inter (polyCone_isPolySet hC) (polySet_affineSubspace P)

lemma polySet_isClosed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hS : PolySet S) : IsClosed S := by
  rcases hS with ⟨m, f, b, rfl⟩
  apply isClosed_iInter
  intro i
  have hcont : Continuous (f i) := (f i).continuous_of_finiteDimensional
  exact isClosed_le hcont continuous_const

lemma polyCone_of_dim_le_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V ≤ 1) {C : Set V} (hC : Cone C) : PolyCone C := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp h0
    have hU : C = Set.univ := by
      ext x
      simp only [mem_univ, iff_true]
      rw [@Subsingleton.elim _ hsub x 0]
      exact hC.1
    rw [hU]
    exact polyCone_univ
  · let B := Module.finBasis ℝ V
    let i0 : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
    let e : V := B i0
    let φ : V →ₗ[ℝ] ℝ := B.coord i0
    have hrepr : ∀ x : V, x = φ x • e := by
      intro x
      have hsum := B.sum_repr x
      have huniv : (Finset.univ : Finset (Fin (Module.finrank ℝ V))) = {i0} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext
        have hj := j.isLt
        omega
      rw [huniv, Finset.sum_singleton] at hsum
      exact hsum.symm
    by_cases hp : e ∈ C
    · by_cases hm : -e ∈ C
      · have hU : C = Set.univ := by
          ext x
          simp only [mem_univ, iff_true]
          rw [hrepr x]
          rcases le_total 0 (φ x) with h | h
          · exact hC.2.2 _ h e hp
          · have h' : 0 ≤ -φ x := by linarith
            simpa [neg_smul, smul_neg] using hC.2.2 _ h' (-e) hm
        rw [hU]
        exact polyCone_univ
      · refine ⟨1, fun _ => -φ, ?_⟩
        ext x
        simp only [mem_iInter, mem_ofPred_eq, LinearMap.neg_apply, neg_nonpos]
        constructor
        · intro hx _
          by_contra hlt
          push Not at hlt
          have hinv : 0 ≤ (-φ x)⁻¹ := inv_nonneg.mpr (by linarith)
          have hmem : (-φ x)⁻¹ • (φ x • e) ∈ C := by
            simpa only [← hrepr x] using hC.2.2 _ hinv x hx
          rw [smul_smul] at hmem
          have hmul : (-φ x)⁻¹ * φ x = -1 := by
            field_simp [ne_of_lt hlt]
          rw [hmul, neg_one_smul] at hmem
          exact hm hmem
        · intro hge
          rw [hrepr x]
          exact hC.2.2 _ (hge 0) e hp
    · by_cases hm : -e ∈ C
      · refine ⟨1, fun _ => φ, ?_⟩
        ext x
        simp only [mem_iInter, mem_ofPred_eq]
        constructor
        · intro hx _
          by_contra hgt
          push Not at hgt
          have hinv : 0 ≤ (φ x)⁻¹ := inv_nonneg.mpr (le_of_lt hgt)
          have hmem : (φ x)⁻¹ • (φ x • e) ∈ C := by
            simpa only [← hrepr x] using hC.2.2 _ hinv x hx
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hgt), one_smul] at hmem
          exact hp hmem
        · intro hle
          rw [hrepr x]
          have h' : 0 ≤ -φ x := by linarith [hle 0]
          simpa [neg_smul, smul_neg] using hC.2.2 _ h' (-e) hm
      · have hZ : C = {0} := by
          ext x
          simp only [mem_singleton_iff]
          constructor
          · intro hx
            by_contra hne
            have hφne : φ x ≠ 0 := by
              intro hz
              apply hne
              rw [hrepr x, hz, zero_smul]
            rcases lt_or_gt_of_ne hφne with hlt | hgt
            · have hinv : 0 ≤ (-φ x)⁻¹ := inv_nonneg.mpr (by linarith)
              have hmem : (-φ x)⁻¹ • (φ x • e) ∈ C := by
                simpa only [← hrepr x] using hC.2.2 _ hinv x hx
              rw [smul_smul] at hmem
              have hmul : (-φ x)⁻¹ * φ x = -1 := by field_simp [ne_of_lt hlt]
              rw [hmul, neg_one_smul] at hmem
              exact hm hmem
            · have hinv : 0 ≤ (φ x)⁻¹ := inv_nonneg.mpr (le_of_lt hgt)
              have hmem : (φ x)⁻¹ • (φ x • e) ∈ C := by
                simpa only [← hrepr x] using hC.2.2 _ hinv x hx
              rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hgt), one_smul] at hmem
              exact hp hmem
          · rintro rfl
            exact hC.1
        rw [hZ]
        exact polyCone_zero

/-- Fourier-Motzkin elimination: the projection of a polyhedral cone in `V × ℝ` onto `V`
is a polyhedral cone. -/
lemma polyCone_proj_fst {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set (V × ℝ)} (hP : PolyCone P) : PolyCone (Prod.fst '' P) := by
  classical
  rcases hP with ⟨m, F, rfl⟩
  let g : Fin m → V →ₗ[ℝ] ℝ := fun i => (F i).comp (LinearMap.inl ℝ V ℝ)
  let a : Fin m → ℝ := fun i => F i (0, 1)
  have hF : ∀ i x t, F i (x, t) = g i x + a i * t := by
    intro i x t
    have hdecomp : (x, t) = (x, (0 : ℝ)) + t • ((0 : V), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  let I0 : Finset (Fin m) := Finset.univ.filter (fun i => a i = 0)
  let Ip : Finset (Fin m) := Finset.univ.filter (fun i => 0 < a i)
  let Im : Finset (Fin m) := Finset.univ.filter (fun i => a i < 0)
  let L0 : List (V →ₗ[ℝ] ℝ) := I0.toList.map (fun i => g i)
  let Lpm : List (V →ₗ[ℝ] ℝ) :=
    (Ip ×ˢ Im).toList.map (fun p => a p.1 • g p.2 - a p.2 • g p.1)
  let L : List (V →ₗ[ℝ] ℝ) := L0 ++ Lpm
  refine ⟨L.length, fun k => L.get k, ?_⟩
  ext x
  simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_iInter, mem_ofPred_eq]
  have hL_iff : (∀ k : Fin L.length, L.get k x ≤ 0) ↔
      (∀ i ∈ I0, g i x ≤ 0) ∧ (∀ i ∈ Ip, ∀ j ∈ Im, a i * g j x - a j * g i x ≤ 0) := by
    constructor
    · intro hk
      have hall : ∀ φ ∈ L, φ x ≤ 0 := by
        intro φ hφ
        rcases List.mem_iff_get.mp hφ with ⟨k, rfl⟩
        exact hk k
      refine ⟨?_, ?_⟩
      · intro i hi
        apply hall (g i)
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
      · intro i hi j hj
        have hmem : a i • g j - a j • g i ∈ L := by
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hi, hj⟩), rfl⟩
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hall _ hmem
    · rintro ⟨h0, hpm⟩ k
      have hmem : L.get k ∈ L := List.get_mem L k
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨i, hi, hEq⟩
        rw [← hEq]
        exact h0 i (Finset.mem_toList.mp hi)
      · rcases List.mem_map.mp h2 with ⟨⟨i, j⟩, hij, hEq⟩
        rw [← hEq]
        rcases Finset.mem_product.mp (Finset.mem_toList.mp hij) with ⟨hi, hj⟩
        simpa [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hpm i hi j hj
  rw [hL_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      have ha0 : a i = 0 := (Finset.mem_filter.mp hi).2
      have hle := ht i
      rw [hF, ha0, zero_mul, add_zero] at hle
      exact hle
    · intro i hi j hj
      have hap : 0 < a i := (Finset.mem_filter.mp hi).2
      have ham : a j < 0 := (Finset.mem_filter.mp hj).2
      have h1 : g i x + a i * t ≤ 0 := by simpa [hF] using ht i
      have h2 : g j x + a j * t ≤ 0 := by simpa [hF] using ht j
      nlinarith
  · rintro ⟨h0, hpm⟩
    have ht_spec : ∃ t : ℝ, (∀ i ∈ Ip, t ≤ -g i x / a i) ∧ (∀ j ∈ Im, -g j x / a j ≤ t) := by
      by_cases hIp : Ip.Nonempty
      · refine ⟨(Ip.image (fun i => -g i x / a i)).min' (hIp.image _), ?_, ?_⟩
        · intro i hi
          exact Finset.min'_le (Ip.image fun i => -g i x / a i) (-g i x / a i)
            (Finset.mem_image_of_mem _ hi)
        · intro j hj
          rw [Finset.le_min'_iff]
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
          have hap : 0 < a i := (Finset.mem_filter.mp hi).2
          have ham : a j < 0 := (Finset.mem_filter.mp hj).2
          have hne : a i * g j x - a j * g i x ≤ 0 := hpm i hi j hj
          have hdiff : -g i x / a i - -g j x / a j =
              (a i * g j x - a j * g i x) / (a i * a j) := by
            field_simp [ne_of_gt hap, ne_of_lt ham]
            ring
          have hden : a i * a j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hap) (le_of_lt ham)
          have hnonneg : 0 ≤ -g i x / a i - -g j x / a j := by
            rw [hdiff]
            exact div_nonneg_of_nonpos hne hden
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hIp
        by_cases hIm : Im.Nonempty
        · refine ⟨(Im.image (fun j => -g j x / a j)).max' (hIm.image _), ?_, ?_⟩
          · intro i hi; simp [hIp] at hi
          · intro j hj
            exact Finset.le_max' (Im.image fun j => -g j x / a j) (-g j x / a j)
              (Finset.mem_image_of_mem _ hj)
        · rw [Finset.not_nonempty_iff_eq_empty] at hIm
          exact ⟨0, by simp [hIp], by simp [hIm]⟩
    rcases ht_spec with ⟨t, htp, htm⟩
    refine ⟨t, fun i => ?_⟩
    rw [hF]
    rcases lt_trichotomy (a i) 0 with ham | ha0 | hap
    · have hj : i ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ham⟩
      have hle : -g i x / a i ≤ t := htm i hj
      have hmul := mul_le_mul_of_nonpos_left hle (le_of_lt ham)
      rw [mul_div_cancel₀ _ (ne_of_lt ham)] at hmul
      linarith
    · have hi0 : i ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩
      rw [ha0, zero_mul, add_zero]
      exact h0 i hi0
    · have hi : i ∈ Ip := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hap⟩
      have hle : t ≤ -g i x / a i := htp i hi
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hap)
      rw [mul_div_cancel₀ _ (ne_of_gt hap)] at hmul
      linarith

/-- Finitely generated convex cone of `v : Fin k → V`. -/
def conicHull {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ} (v : Fin k → V) : Set V :=
  {x | ∃ c : Fin k → ℝ, (∀ j, 0 ≤ c j) ∧ x = ∑ j, c j • v j}

/-- Weyl-Minkowski (V-cone to H-cone) via Fourier-Motzkin elimination. -/
lemma polyCone_conicHull {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    ∀ (k : ℕ) (v : Fin k → V), PolyCone (conicHull v)
  | 0, v => by
    have hEq : conicHull v = {(0 : V)} := by
      ext x
      simp only [conicHull, mem_ofPred_eq, Fin.sum_univ_zero, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨Fin.elim0, fun j => Fin.elim0 j, rfl⟩
    rw [hEq]
    exact polyCone_zero
  | k + 1, v => by
    let w : V := v 0
    let v' : Fin k → V := fun j => v j.succ
    have hIH : PolyCone (conicHull v') := polyCone_conicHull k v'
    let L : V × ℝ →ₗ[ℝ] V :=
      (LinearMap.fst ℝ V ℝ) - (LinearMap.snd ℝ V ℝ).smulRight w
    let P1 : Set (V × ℝ) := L ⁻¹' conicHull v'
    let P2 : Set (V × ℝ) := ⋂ _ : Fin 1, {p : V × ℝ | (-(LinearMap.snd ℝ V ℝ)) p ≤ 0}
    have hP1 : PolyCone P1 := polyCone_comap L hIH
    have hP2 : PolyCone P2 := ⟨1, fun _ => -(LinearMap.snd ℝ V ℝ), rfl⟩
    have hProj : PolyCone (Prod.fst '' (P1 ∩ P2)) :=
      polyCone_proj_fst (polyCone_inter hP1 hP2)
    have hEq : Prod.fst '' (P1 ∩ P2) = conicHull v := by
      ext x
      simp only [mem_image, mem_inter_iff, P1, P2, mem_preimage, mem_iInter, mem_ofPred_eq,
        LinearMap.neg_apply, LinearMap.snd_apply, neg_nonpos, Prod.exists, exists_and_right,
        exists_eq_right, conicHull]
      constructor
      · rintro ⟨t, ⟨c', hc', hsub⟩, ht⟩
        refine ⟨Fin.cons t c', ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ ?_ j
          · simpa using ht 0
          · intro i; simpa using hc' i
        · have hLx : L (x, t) = x - t • w := by simp [L]
          rw [hLx] at hsub
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have : x = t • w + ∑ i, c' i • v' i := by
            rw [← hsub]
            abel
          simpa [w, v'] using this
      · rintro ⟨c, hc, hx⟩
        refine ⟨c 0, ⟨fun i => c i.succ, fun i => hc i.succ, ?_⟩, fun _ => hc 0⟩
        have hLx : L (x, c 0) = x - c 0 • w := by simp [L]
        rw [hLx, hx, Fin.sum_univ_succ]
        simp [w, v']
    rw [← hEq]
    exact hProj

end MO196467

namespace MO196467

open Set Filter Topology
open scoped RealInnerProductSpace

/-- Radial cone of `K` at `x₀`: all nonnegative multiples of `z - x₀` for `z ∈ K`. -/
def radialCone {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) (x₀ : V) : Set V :=
  {v | ∃ c : ℝ, 0 ≤ c ∧ ∃ z ∈ K, v = c • (z - x₀)}

lemma radialCone_cone {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {x₀ : V}
    (hK : Convex ℝ K) (hx₀ : x₀ ∈ K) : Cone (radialCone K x₀) := by
  refine ⟨⟨0, le_rfl, x₀, hx₀, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨c₁, hc₁, z₁, hz₁, rfl⟩ _ ⟨c₂, hc₂, z₂, hz₂, rfl⟩
    by_cases hsum : c₁ + c₂ = 0
    · have h1 : c₁ = 0 := by linarith
      have h2 : c₂ = 0 := by linarith
      exact ⟨0, le_rfl, x₀, hx₀, by simp [h1, h2]⟩
    · have hpos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      let a := c₁ / (c₁ + c₂)
      let b := c₂ / (c₁ + c₂)
      have ha : 0 ≤ a := div_nonneg hc₁ (le_of_lt hpos)
      have hb : 0 ≤ b := div_nonneg hc₂ (le_of_lt hpos)
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp [ne_of_gt hpos]
      have hz : a • z₁ + b • z₂ ∈ K := hK hz₁ hz₂ ha hb hab
      refine ⟨c₁ + c₂, le_of_lt hpos, a • z₁ + b • z₂, hz, ?_⟩
      have h1 : (c₁ + c₂) * a = c₁ := mul_div_cancel₀ c₁ (ne_of_gt hpos)
      have h2 : (c₁ + c₂) * b = c₂ := mul_div_cancel₀ c₂ (ne_of_gt hpos)
      calc
        c₁ • (z₁ - x₀) + c₂ • (z₂ - x₀)
            = c₁ • z₁ + c₂ • z₂ - (c₁ + c₂) • x₀ := by
              rw [smul_sub, smul_sub, add_smul]
              abel
        _ = (c₁ + c₂) • (a • z₁ + b • z₂) - (c₁ + c₂) • x₀ := by
              rw [smul_add, smul_smul, smul_smul, h1, h2]
        _ = (c₁ + c₂) • (a • z₁ + b • z₂ - x₀) := by rw [smul_sub]
  · rintro a ha _ ⟨c, hc, z, hz, rfl⟩
    exact ⟨a * c, mul_nonneg ha hc, z, hz, by rw [smul_smul]⟩

lemma radialCone_mem_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {x₀ : V}
    (hx₀ : x₀ ∈ K) (v : V) :
    v ∈ radialCone K x₀ ↔ ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ K := by
  constructor
  · rintro ⟨c, hc, z, hz, rfl⟩
    by_cases hc0 : c = 0
    · exact ⟨1, one_pos, by simp [hc0, hx₀]⟩
    · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      refine ⟨c⁻¹, inv_pos.mpr hpos, ?_⟩
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul, add_sub_cancel]
      exact hz
  · rintro ⟨t, ht, hmem⟩
    refine ⟨t⁻¹, inv_nonneg.mpr (le_of_lt ht), x₀ + t • v, hmem, ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]

lemma radialCone_polySet_isClosed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} {x₀ : V} (hQ : PolySet Q) (hx₀ : x₀ ∈ Q) :
    IsClosed (radialCone Q x₀) := by
  rcases hQ with ⟨m, f, b, hEq⟩
  have hQ0 : ∀ i, f i x₀ ≤ b i := by
    have hx := hx₀
    rw [hEq] at hx
    simpa only [mem_iInter, mem_ofPred_eq] using hx
  have hrc : radialCone Q x₀ = ⋂ i : {i : Fin m // f i x₀ = b i}, {v | f i.1 v ≤ 0} := by
    ext v
    rw [radialCone_mem_iff hx₀]
    simp only [mem_iInter, mem_ofPred_eq, Subtype.forall]
    constructor
    · rintro ⟨t, ht, hmem⟩ i hi
      rw [hEq] at hmem
      simp only [mem_iInter, mem_ofPred_eq] at hmem
      have hle := hmem i
      rw [map_add, map_smul, smul_eq_mul, hi] at hle
      nlinarith
    · intro hact
      let I : Finset (Fin m) := Finset.univ.filter (fun i => f i x₀ < b i ∧ 0 < f i v)
      have ht_ex : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin m, f i x₀ + t * f i v ≤ b i := by
        by_cases hI : I.Nonempty
        · let vals := I.image (fun i => (b i - f i x₀) / f i v)
          let t := vals.min' (hI.image _)
          have htpos : 0 < t := by
            rw [Finset.lt_min'_iff]
            intro r hr
            rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
            have hcond := (Finset.mem_filter.mp hi).2
            exact div_pos (by linarith [hcond.1]) hcond.2
          refine ⟨t, htpos, fun i => ?_⟩
          rcases lt_or_eq_of_le (hQ0 i) with hlt | heq
          · by_cases hfv : 0 < f i v
            · have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, hfv⟩
              have htle : t ≤ (b i - f i x₀) / f i v :=
                Finset.min'_le vals _ (Finset.mem_image_of_mem _ hi)
              have hmul := mul_le_mul_of_nonneg_right htle (le_of_lt hfv)
              rw [div_mul_cancel₀ _ (ne_of_gt hfv)] at hmul
              linarith
            · push Not at hfv
              nlinarith
          · have hfv : f i v ≤ 0 := hact i heq
            nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hI
          refine ⟨1, one_pos, fun i => ?_⟩
          rcases lt_or_eq_of_le (hQ0 i) with hlt | heq
          · have hfv : f i v ≤ 0 := by
              by_contra hpos
              push Not at hpos
              have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, hpos⟩
              simp [hI] at hi
            nlinarith
          · have hfv : f i v ≤ 0 := hact i heq
            nlinarith
      rcases ht_ex with ⟨t, ht, hall⟩
      refine ⟨t, ht, ?_⟩
      rw [hEq]
      simp only [mem_iInter, mem_ofPred_eq]
      intro i
      rw [map_add, map_smul, smul_eq_mul]
      exact hall i
  rw [hrc]
  apply isClosed_iInter
  intro i
  exact isClosed_le (f i.1).continuous_of_finiteDimensional continuous_const

/-- Extend a submodule `U ≤ W` of dimension `≤ k` to a `k`-dimensional submodule `M ≤ W`
whenever `k ≤ finrank W`. -/
lemma exists_submodule_ge_finrank {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {U W : Submodule ℝ V} (hUW : U ≤ W) {k : ℕ}
    (hUk : Module.finrank ℝ U ≤ k) (hkW : k ≤ Module.finrank ℝ W) :
    ∃ M : Submodule ℝ V, U ≤ M ∧ M ≤ W ∧ Module.finrank ℝ M = k := by
  classical
  let U' : Submodule ℝ W := U.comap W.subtype
  have hU'_fin : Module.finrank ℝ U' = Module.finrank ℝ U := by
    let e : U ≃ₗ[ℝ] U' :=
      { toFun := fun x => ⟨⟨x.1, hUW x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.symm.finrank_eq
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U'
  have hsum : Module.finrank ℝ U' + Module.finrank ℝ C = Module.finrank ℝ W :=
    Submodule.finrank_add_eq_of_isCompl hC
  let r := k - Module.finrank ℝ U
  have hr : r ≤ Module.finrank ℝ C := by omega
  let BC := Module.finBasis ℝ C
  let s : Finset C := (Finset.univ.filter (fun i : Fin (Module.finrank ℝ C) => i.val < r)).image BC
  let D : Submodule ℝ C := Submodule.span ℝ (s : Set C)
  let D' : Submodule ℝ W := D.map C.subtype
  have hD_fin : Module.finrank ℝ D = r := by
    let idx : Fin r → Fin (Module.finrank ℝ C) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
    have hinj : Function.Injective idx := fun a b h => Fin.ext (by simpa [idx] using congrArg Fin.val h)
    have hli : LinearIndependent ℝ (BC ∘ idx) := BC.linearIndependent.comp idx hinj
    have hspan : Submodule.span ℝ (Set.range (BC ∘ idx)) = D := by
      congr 1
      ext y
      simp only [s, Set.mem_range, Function.comp_apply, Finset.mem_coe, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨idx i, i.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, hi⟩, rfl⟩
    rw [← hspan, finrank_span_eq_card hli]
    simp
  have hD'_fin : Module.finrank ℝ D' = r := by
    rw [← (Submodule.equivMapOfInjective C.subtype C.injective_subtype D).finrank_eq, hD_fin]
  have hdisj : Disjoint U' D' := by
    apply Disjoint.mono_right _ hC.disjoint
    rintro x ⟨y, _, rfl⟩
    exact y.2
  let M' : Submodule ℝ W := U' ⊔ D'
  have hM'_fin : Module.finrank ℝ M' = k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U' D'
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    change Module.finrank ℝ ↥(U' ⊔ D') = k
    omega
  refine ⟨M'.map W.subtype, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hUW hx⟩, Submodule.mem_sup_left hx, rfl⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · rw [← (Submodule.equivMapOfInjective W.subtype W.injective_subtype M').finrank_eq, hM'_fin]

/-- A convex cone spanning a finite-dimensional space has nonempty interior. -/
lemma cone_interior_nonempty {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : Cone C) (hspan : Submodule.span ℝ C = ⊤) :
    (interior C).Nonempty := by
  classical
  obtain ⟨I, hIC, hspanI, hliI⟩ := exists_linearIndependent ℝ C
  have hspan_top : Submodule.span ℝ I = ⊤ := by rw [hspanI, hspan]
  let B : Module.Basis I ℝ V := Module.Basis.mk hliI (by rw [Subtype.range_coe, hspan_top])
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex B
  let y : V := ∑ i : I, (i : V)
  have hy_repr : ∀ i : I, B.repr y i = 1 := by
    intro i
    have hyB : y = ∑ j : I, (1 : ℝ) • B j := by
      simp only [one_smul, y, B, Module.Basis.coe_mk]
    rw [hyB, map_sum]
    simp
  let U : Set V := ⋂ i : I, {z | 0 < B.repr z i}
  have hU_open : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    have hcont : Continuous (fun z : V => B.repr z i) :=
      (B.coord i).continuous_of_finiteDimensional
    exact isOpen_lt continuous_const hcont
  have hyU : y ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq]
    intro i
    rw [hy_repr i]
    exact zero_lt_one
  have hUC : U ⊆ C := by
    intro z hz
    simp only [U, mem_iInter, mem_ofPred_eq] at hz
    have hsum : z = ∑ i : I, B.repr z i • (i : V) := by
      have h := (B.sum_repr z).symm
      simpa only [B, Module.Basis.coe_mk] using h
    rw [hsum]
    have hmem_sum : ∀ s : Finset I, (∀ i ∈ s, 0 ≤ B.repr z i) →
        ∑ i ∈ s, B.repr z i • (i : V) ∈ C := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simpa using hC.1
      | insert a s ha ih =>
        intro hpos
        rw [Finset.sum_insert ha]
        exact hC.2.1 _ (hC.2.2 _ (hpos a (Finset.mem_insert_self a s)) _ (hIC a.2))
          _ (ih fun i hi => hpos i (Finset.mem_insert_of_mem hi))
    exact hmem_sum Finset.univ (fun i _ => le_of_lt (hz i))
  exact ⟨y, mem_interior.mpr ⟨U, hUC, hU_open, hyU⟩⟩

/-- If `y ∈ interior C` and `x ∈ closure C` for a convex set `C`, then `(1-t) y + t x ∈ C`
for all `t ∈ (0, 1)`. -/
lemma convex_combo_mem_of_interior_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} (hconv : Convex ℝ C) {y x : V} (hy : y ∈ interior C) (hx : x ∈ closure C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : (1 - t) • y + t • x ∈ C := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy) with ⟨r, hr, hball⟩
  have hδ : 0 < (1 - t) / t * r := mul_pos (div_pos (by linarith) ht0) hr
  rcases Metric.mem_closure_iff.mp hx _ hδ with ⟨z, hzC, hxz⟩
  let w : V := y + (t / (1 - t)) • (x - z)
  have hw_ball : w ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - y = (t / (1 - t)) • (x - z) := by simp [w]
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt ht0) (by linarith))]
    rw [dist_eq_norm] at hxz
    have h1t : 0 < 1 - t := by linarith
    calc
      t / (1 - t) * ‖x - z‖ < t / (1 - t) * ((1 - t) / t * r) :=
        mul_lt_mul_of_pos_left hxz (div_pos ht0 h1t)
      _ = r := by field_simp [ne_of_gt ht0, ne_of_gt h1t]
  have hwC : w ∈ C := hball hw_ball
  have hcomb : (1 - t) • w + t • z = (1 - t) • y + t • x := by
    dsimp [w]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ (by linarith : (1 - t) ≠ 0), smul_sub]
    abel
  rw [← hcomb]
  exact hconv hwC hzC (by linarith) (le_of_lt ht0) (by ring)

/-- If every 2-dimensional affine section of a full-dimensional convex cone `C` is polyhedral,
then `C` is closed. -/
lemma isClosed_of_sections_polySet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : Cone C) (hspan : Submodule.span ℝ C = ⊤)
    (hdim : 2 ≤ Module.finrank ℝ V)
    (hsec : ∀ P : AffineSubspace ℝ V, Module.finrank ℝ P.direction = 2 →
      PolySet (C ∩ (P : Set V))) : IsClosed C := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rcases cone_interior_nonempty hC hspan with ⟨y, hy⟩
  let U : Submodule ℝ V := Submodule.span ℝ {x - y}
  have hU_dim : Module.finrank ℝ U ≤ 2 := by
    have h1 : Module.finrank ℝ U ≤ ({x - y} : Set V).toFinset.card := by
      simpa [U] using finrank_span_le_card ({x - y} : Set V)
    have h2 : ({x - y} : Set V).toFinset.card ≤ 1 := by simp
    omega
  obtain ⟨W, hUW, _, hWdim⟩ := exists_submodule_ge_finrank (le_top : U ≤ ⊤) hU_dim
    (by simpa [finrank_top] using hdim)
  let P : AffineSubspace ℝ V := AffineSubspace.mk' y W
  have hPdim : Module.finrank ℝ P.direction = 2 := by
    have hdir : P.direction = W := AffineSubspace.direction_mk' y W
    rw [hdir]
    exact hWdim
  have hCP_closed : IsClosed (C ∩ (P : Set V)) := polySet_isClosed (hsec P hPdim)
  have hyP : y ∈ P := AffineSubspace.self_mem_mk' y W
  have hxP : x ∈ P := by
    have hsub : x - y ∈ W := hUW (Submodule.subset_span (mem_singleton (x - y)))
    have := AffineSubspace.vadd_mem_of_mem_direction (show x - y ∈ P.direction by
      simpa [P, AffineSubspace.direction_mk'] using hsub) hyP
    simpa [vadd_eq_add] using this
  let seq : ℕ → V := fun k => (1 - (1 - (1 : ℝ) / (k + 2))) • y + (1 - (1 : ℝ) / (k + 2)) • x
  have hseq_mem : ∀ k : ℕ, seq k ∈ C ∩ (P : Set V) := by
    intro k
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have ht0 : 0 < 1 - (1 : ℝ) / ((k : ℝ) + 2) := by
      have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one hkpos]
        linarith
      linarith
    have ht1 : 1 - (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 2) := one_div_pos.mpr hkpos
      linarith
    refine ⟨convex_combo_mem_of_interior_closure (cone_convex hC) hy hx ht0 ht1, ?_⟩
    have haff : (1 - (1 - (1 : ℝ) / ((k : ℝ) + 2))) • y + (1 - (1 : ℝ) / ((k : ℝ) + 2)) • x =
        ((1 - (1 : ℝ) / ((k : ℝ) + 2)) • (x - y)) +ᵥ y := by
      simp only [vadd_eq_add, smul_sub, sub_smul, one_smul]
      abel
    rw [show seq k = _ from haff]
    apply AffineSubspace.vadd_mem_of_mem_direction _ hyP
    rw [AffineSubspace.direction_mk']
    exact W.smul_mem _ (hUW (Submodule.subset_span (mem_singleton (x - y))))
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h := h0.comp (tendsto_add_atTop_nat 1)
      refine h.congr fun k => ?_
      dsimp
      push_cast
      ring_nf
    have ht : Tendsto (fun k : ℕ => 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have h1t : Tendsto (fun k : ℕ => 1 - (1 - (1 : ℝ) / ((k : ℝ) + 2))) atTop (𝓝 (1 - (1 - 0))) :=
      tendsto_const_nhds.sub ht
    have hlim := (h1t.smul_const y).add (ht.smul_const x)
    simpa [seq] using hlim
  exact (hCP_closed.mem_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)).1

/-- Caratheodory compactness: the convex hull of a compact set in a finite-dimensional real
normed space is compact. -/
lemma isCompact_convexHull_of_isCompact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨s₀, hs₀⟩
    let d := Module.finrank ℝ V + 1
    have hSimplex : IsCompact (stdSimplex ℝ (Fin d)) := by
      have hBox : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hSub : stdSimplex ℝ (Fin d) ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        have hle : w i ≤ ∑ j : Fin d, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        linarith [hw.2]
      have hCl : IsClosed (stdSimplex ℝ (Fin d)) := by
        have hEqS : stdSimplex ℝ (Fin d) =
            (⋂ i : Fin d, {w : Fin d → ℝ | 0 ≤ w i}) ∩ {w : Fin d → ℝ | ∑ i : Fin d, w i = 1} := by
          ext w
          simp [stdSimplex]
        rw [hEqS]
        refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
        exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact hBox.of_isClosed_subset hCl hSub
    let Dom : Set ((Fin d → ℝ) × (Fin d → V)) :=
      stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ => S)
    have hDom : IsCompact Dom :=
      hSimplex.prod (isCompact_univ_pi fun _ => hS)
    let Φ : (Fin d → ℝ) × (Fin d → V) → V := fun p => ∑ i : Fin d, p.1 i • p.2 i
    have hΦ : Continuous Φ := by
      apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp continuous_fst).smul
        ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ S = Φ '' Dom := by
      ext x
      constructor
      · intro hx
        rw [convexHull_eq_union] at hx
        rcases mem_iUnion.mp hx with ⟨t, ht⟩
        rcases mem_iUnion.mp ht with ⟨htS, ht⟩
        rcases mem_iUnion.mp ht with ⟨haff, hxt⟩
        have hcard : t.card ≤ d := by
          have h := haff.card_le_finrank_succ
          have hle := Submodule.finrank_le (vectorSpan ℝ (Set.range (Subtype.val : t → V)))
          simp only [Fintype.card_coe] at h
          exact h.trans (Nat.add_le_add_right hle 1)
        rw [Finset.convexHull_eq] at hxt
        rcases hxt with ⟨w, hw0, hw1, hwx⟩
        let e : Fin t.card ≃ t := t.equivFin.symm
        let p : Fin d → V := fun i => if h : i.val < t.card then (e ⟨i.val, h⟩).1 else s₀
        let c : Fin d → ℝ := fun i => if h : i.val < t.card then w (e ⟨i.val, h⟩).1 else 0
        refine ⟨(c, p), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i
          by_cases h : i.val < t.card
          · simp only [c, h, ↓reduceDIte]
            exact hw0 _ (e ⟨i.val, h⟩).2
          · simp [c, h]
        · have hsum_c : ∑ i : Fin d, c i = ∑ j : Fin t.card, w (e j).1 := by
            let f : Fin t.card ↪ Fin d :=
              ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩,
                fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hval : (f j).val = j.val := rfl
              simp only [c, hval, j.isLt, ↓reduceDIte]
            · intro i _ hi
              have hge : ¬ i.val < t.card := by
                intro hlt
                apply hi
                exact Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              simp [c, hge]
          rw [hsum_c]
          have hsum_e : ∑ j : Fin t.card, w (e j).1 = ∑ y ∈ t, w y := by
            rw [← Finset.sum_attach t]
            exact Fintype.sum_equiv e (fun j => w (e j).1) (fun y => w y.1) (fun _ => rfl)
          rw [hsum_e, hw1]
        · intro i _
          by_cases h : i.val < t.card
          · simp only [p, h, ↓reduceDIte]
            exact htS (e ⟨i.val, h⟩).2
          · simp [p, h, hs₀]
        · dsimp [Φ]
          have hsum_v : ∑ i : Fin d, c i • p i = ∑ j : Fin t.card, w (e j).1 • (e j).1 := by
            let f : Fin t.card ↪ Fin d :=
              ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩,
                fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hval : (f j).val = j.val := rfl
              simp only [c, p, hval, j.isLt, ↓reduceDIte]
            · intro i _ hi
              have hge : ¬ i.val < t.card := by
                intro hlt
                apply hi
                exact Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              simp [c, hge]
          rw [hsum_v]
          have hsum_e : ∑ j : Fin t.card, w (e j).1 • (e j).1 = ∑ y ∈ t, w y • y := by
            rw [← Finset.sum_attach t]
            exact Fintype.sum_equiv e (fun j => w (e j).1 • (e j).1) (fun y => w y.1 • y.1)
              (fun _ => rfl)
          rw [hsum_e]
          simpa [Finset.centerMass_eq_of_sum_1 _ _ hw1] using hwx
      · rintro ⟨⟨c, p⟩, ⟨⟨hc0, hc1⟩, hpS⟩, rfl⟩
        exact (convex_convexHull ℝ S).sum_mem (fun i _ => hc0 i) hc1
          (fun i _ => subset_convexHull ℝ S (hpS i (mem_univ i)))
    rw [hEq]
    exact hDom.image hΦ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

/-- A closed pointed full-dimensional convex cone admits a compact cross-section `K = C ∩ {φ = 1}`
with a point `y₀ ∈ K` having a relative ball in `K ∩ {φ = 1}`. -/
lemma exists_compact_section {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : Cone C) (hclosed : IsClosed C)
    (hpointed : ∀ x ∈ C, -x ∈ C → x = 0) (hspan : Submodule.span ℝ C = ⊤)
    (hdim : 1 ≤ Module.finrank ℝ V) :
    ∃ (φ : V →L[ℝ] ℝ) (y₀ : V) (r : ℝ),
      let K : Set V := {x ∈ C | φ x = 1}
      IsCompact K ∧ Convex ℝ K ∧
      (∀ x ∈ C, x ≠ 0 → 0 < φ x) ∧
      (C = {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ z ∈ K, x = t • z}) ∧
      y₀ ∈ K ∧ 0 < r ∧ ∀ z : V, ‖z - y₀‖ < r → φ z = 1 → z ∈ K := by
  let S : Set V := C ∩ Metric.sphere (0 : V) 1
  have hS_comp : IsCompact S := (isCompact_sphere (0 : V) 1).inter_left hclosed
  have hH_comp : IsCompact (convexHull ℝ S) := isCompact_convexHull_of_isCompact hS_comp
  have h0_not_mem : (0 : V) ∉ convexHull ℝ S := by
    classical
    intro h0
    rw [convexHull_eq] at h0
    rcases h0 with ⟨ι, t, w, z, hw0, hw1, hzS, hsum⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hsum
    have hex : ∃ i ∈ t, 0 < w i := by
      by_contra hall
      push Not at hall
      have hle : ∑ i ∈ t, w i ≤ 0 := Finset.sum_nonpos hall
      linarith
    rcases hex with ⟨i₀, hi₀, hwpos⟩
    have hrest : ∑ i ∈ t.erase i₀, w i • z i ∈ C := by
      have hrec : ∀ s : Finset ι, (∀ i ∈ s, i ∈ t) → ∑ i ∈ s, w i • z i ∈ C := by
        intro s
        induction s using Finset.induction with
        | empty => intro _; simpa using hC.1
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          have hat := hs a (Finset.mem_insert_self a s)
          exact hC.2.1 _ (hC.2.2 _ (hw0 a hat) _ (hzS a hat).1)
            _ (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
      exact hrec (t.erase i₀) (fun i hi => Finset.mem_of_mem_erase hi)
    have hsplit := Finset.add_sum_erase t (fun i => w i • z i) hi₀
    rw [hsum] at hsplit
    have hneg : -(w i₀ • z i₀) ∈ C := by
      have hEq : -(w i₀ • z i₀) = ∑ i ∈ t.erase i₀, w i • z i :=
        add_eq_zero_iff_neg_eq.mp hsplit
      rw [hEq]
      exact hrest
    have hnegz : -z i₀ ∈ C := by
      have hmem := hC.2.2 (w i₀)⁻¹ (inv_nonneg.mpr (le_of_lt hwpos)) _ hneg
      simpa [smul_neg, smul_smul, inv_mul_cancel₀ (ne_of_gt hwpos)] using hmem
    have hz0 : z i₀ = 0 := hpointed _ (hzS i₀ hi₀).1 hnegz
    have hnorm : ‖z i₀‖ = 1 := by simpa [Metric.mem_sphere] using (hzS i₀ hi₀).2
    rw [hz0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨φ, u, hu0, huS⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hH_comp.isClosed h0_not_mem
  rw [map_zero] at hu0
  have hφ_bound : ∀ x ∈ C, u * ‖x‖ ≤ φ x := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hunit : ‖x‖⁻¹ • x ∈ S := by
        refine ⟨hC.2.2 _ (inv_nonneg.mpr (le_of_lt hnpos)) x hx, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnpos)),
          inv_mul_cancel₀ (ne_of_gt hnpos)]
      have hlt : u < φ (‖x‖⁻¹ • x) := huS _ (subset_convexHull ℝ S hunit)
      rw [map_smul, smul_eq_mul] at hlt
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hnpos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnpos), one_mul] at hmul
      linarith
  have hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < φ x := by
    intro x hx hne
    have h1 := hφ_bound x hx
    have h2 : 0 < u * ‖x‖ := mul_pos hu0 (norm_pos_iff.mpr hne)
    linarith
  let K : Set V := {x ∈ C | φ x = 1}
  have hK_closed : IsClosed K :=
    hclosed.inter (isClosed_eq φ.continuous continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V)]
    refine ⟨1 / u, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hφ_bound x hx.1
    rw [hx.2] at h1
    rw [le_div_iff₀ hu0]
    linarith
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨cone_convex hC hx.1 hy.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]
    linarith
  rcases cone_interior_nonempty hC hspan with ⟨y, hy⟩
  have hyC : y ∈ C := interior_subset hy
  have hyne : y ≠ 0 := by
    intro h0
    rw [h0] at hy
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy) with ⟨r, hr, hball⟩
    obtain ⟨e, he⟩ : ∃ e : V, e ≠ 0 := by
      by_contra hall
      push Not at hall
      have : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
      have h0' : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
      omega
    let w := (r / 2 / ‖e‖) • e
    have hw_norm : ‖w‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
    have hwC : w ∈ C := hball (by rw [Metric.mem_ball, dist_zero_right, hw_norm]; linarith)
    have hnwC : -w ∈ C := hball (by rw [Metric.mem_ball, dist_zero_right, norm_neg, hw_norm]; linarith)
    have hw0 : w = 0 := hpointed w hwC hnwC
    rw [hw0, norm_zero] at hw_norm
    linarith
  have hφy : 0 < φ y := hφ_pos y hyC hyne
  have hC_eq : C = {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ z ∈ K, x = t • z} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · refine ⟨0, le_rfl, (φ y)⁻¹ • y, ⟨hC.2.2 _ (inv_nonneg.mpr (le_of_lt hφy)) y hyC, ?_⟩, by simp [hx0]⟩
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hφy)]
      · have hφx : 0 < φ x := hφ_pos x hx hx0
        refine ⟨φ x, le_of_lt hφx, (φ x)⁻¹ • x, ⟨hC.2.2 _ (inv_nonneg.mpr (le_of_lt hφx)) x hx, ?_⟩, ?_⟩
        · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hφx)]
        · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hφx), one_smul]
    · rintro ⟨t, ht, z, hzK, rfl⟩
      exact hC.2.2 t ht z hzK.1
  let y₀ : V := (φ y)⁻¹ • y
  have hy₀_int : y₀ ∈ interior C := by
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy) with ⟨r₁, hr₁, hball₁⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨(φ y)⁻¹ * r₁, mul_pos (inv_pos.mpr hφy) hr₁, fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hscale : φ y • z ∈ Metric.ball y r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hEq : φ y • z - y = φ y • (z - y₀) := by
        simp only [y₀, smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hφy), one_smul]
      rw [hEq, norm_smul, Real.norm_of_nonneg (le_of_lt hφy)]
      have hmul := mul_lt_mul_of_pos_left hz hφy
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hφy), one_mul] at hmul
      exact hmul
    have hmem := hC.2.2 (φ y)⁻¹ (inv_nonneg.mpr (le_of_lt hφy)) _ (hball₁ hscale)
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hφy)] using hmem
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀_int) with ⟨r, hr, hball⟩
  refine ⟨φ, y₀, r, hK_comp, hK_conv, hφ_pos, hC_eq, ?_, hr, ?_⟩
  · refine ⟨interior_subset hy₀_int, ?_⟩
    simp [y₀, map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hφy)]
  · intro z hz hφz
    exact ⟨hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz), hφz⟩

/-- Claim A (Mirkil/Klee): if every 2-dimensional affine section of `C` is polyhedral and
`dim V ≥ 3`, then the radial cone `radialCone K x₀` is closed at every `x₀ ∈ K`. -/
lemma radialCone_isClosed_of_sections {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hdim : 3 ≤ Module.finrank ℝ V)
    (hsec : ∀ P : AffineSubspace ℝ V, Module.finrank ℝ P.direction = 2 →
      PolySet (C ∩ (P : Set V)))
    (φ : V →L[ℝ] ℝ) (y₀ : V) (r : ℝ)
    (hK_conv : Convex ℝ {x ∈ C | φ x = 1})
    (hy₀ : y₀ ∈ {x ∈ C | φ x = 1}) (hr : 0 < r)
    (hball : ∀ z : V, ‖z - y₀‖ < r → φ z = 1 → z ∈ {x ∈ C | φ x = 1}) :
    ∀ x₀ ∈ {x ∈ C | φ x = 1}, IsClosed (radialCone {x ∈ C | φ x = 1} x₀) := by
  classical
  let K : Set V := {x ∈ C | φ x = 1}
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker (φ : V →ₗ[ℝ] ℝ)) := by
    have hsurj : Function.Surjective (φ : V →ₗ[ℝ] ℝ) := by
      intro s
      refine ⟨s • y₀, ?_⟩
      simp [map_smul, hy₀.2]
    have hrk := LinearMap.finrank_range_add_finrank_ker (φ : V →ₗ[ℝ] ℝ)
    have hrange : Module.finrank ℝ (LinearMap.range (φ : V →ₗ[ℝ] ℝ)) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    omega
  intro x₀ hx₀
  rw [← closure_subset_iff_isClosed]
  intro v hv
  have hv_ker : φ v = 0 := by
    have hsub : radialCone K x₀ ⊆ {w | φ w = 0} := by
      rintro _ ⟨c, _, z, hz, rfl⟩
      simp [map_smul, map_sub, hz.2, hx₀.2]
    have hcl : IsClosed {w : V | φ w = 0} := isClosed_eq φ.continuous continuous_const
    exact closure_minimal hsub hcl hv
  let w : V := y₀ - x₀
  have hw_ker : φ w = 0 := by simp [w, map_sub, hy₀.2, hx₀.2]
  let U : Submodule ℝ V := Submodule.span ℝ {w, v}
  have hU_ker : U ≤ LinearMap.ker (φ : V →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    intro z hz
    rcases hz with rfl | rfl
    · exact hw_ker
    · exact hv_ker
  have hU_dim : Module.finrank ℝ U ≤ 2 := by
    have hle : Module.finrank ℝ U ≤ ({w, v} : Set V).toFinset.card := by
      simpa [U] using finrank_span_le_card ({w, v} : Set V)
    have h2 : ({w, v} : Set V).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le w {v}).trans (by simp)
    omega
  obtain ⟨W, hUW, hWker, hWdim⟩ := exists_submodule_ge_finrank hU_ker hU_dim hker_dim
  let P : AffineSubspace ℝ V := AffineSubspace.mk' x₀ W
  have hPdim : Module.finrank ℝ P.direction = 2 := by
    have hdir : P.direction = W := AffineSubspace.direction_mk' x₀ W
    rw [hdir]
    exact hWdim
  have hP_sub : (P : Set V) ⊆ {z | φ z = 1} := by
    intro z hz
    have hsub : z - x₀ ∈ W := by
      simpa [P, AffineSubspace.direction_mk', vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction hz (AffineSubspace.self_mem_mk' x₀ W)
    have h0 : φ (z - x₀) = 0 := hWker hsub
    rw [map_sub, hx₀.2, sub_eq_zero] at h0
    exact h0
  have hKP_eq : K ∩ (P : Set V) = C ∩ (P : Set V) := by
    ext z
    simp only [K, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hzC, _⟩, hzP⟩; exact ⟨hzC, hzP⟩
    · rintro ⟨hzC, hzP⟩; exact ⟨⟨hzC, hP_sub hzP⟩, hzP⟩
  have hKP_poly : PolySet (K ∩ (P : Set V)) := by
    rw [hKP_eq]
    exact hsec P hPdim
  have hx₀KP : x₀ ∈ K ∩ (P : Set V) := ⟨hx₀, AffineSubspace.self_mem_mk' x₀ W⟩
  have hRC_closed : IsClosed (radialCone (K ∩ (P : Set V)) x₀) :=
    radialCone_polySet_isClosed hKP_poly hx₀KP
  have heps : ∀ k : ℕ, ((1 : ℝ) / ((k : ℝ) + 1)) • w + v ∈ radialCone (K ∩ (P : Set V)) x₀ := by
    intro k
    let ε : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      dsimp [ε]
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      linarith
    have hδ : 0 < ε * r := mul_pos hε0 hr
    rcases Metric.mem_closure_iff.mp hv _ hδ with ⟨v', hv'rc, hvv'⟩
    rcases hv'rc with ⟨t, ht, z, hzK, rfl⟩
    let u : V := y₀ + ε⁻¹ • (v - t • (z - x₀))
    have hu_ball : ‖u - y₀‖ < r := by
      have hsub : u - y₀ = ε⁻¹ • (v - t • (z - x₀)) := by simp [u]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hε0))]
      rw [dist_eq_norm] at hvv'
      have hmul := mul_lt_mul_of_pos_left hvv' (inv_pos.mpr hε0)
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hε0), one_mul] at hmul
      exact hmul
    have hφu : φ u = 1 := by
      simp [u, map_add, map_smul, map_sub, hy₀.2, hv_ker, hzK.2, hx₀.2]
    have huK : u ∈ K := hball u hu_ball hφu
    let u' : V := (1 - ε) • x₀ + ε • u
    have hu'K : u' ∈ K := hK_conv hx₀ huK (by linarith) (le_of_lt hε0) (by ring)
    have hu'_sub : u' - x₀ = ε • w + (v - t • (z - x₀)) := by
      dsimp [u', u, w]
      rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hε0), one_smul, sub_smul, one_smul,
        smul_sub, smul_sub]
      abel
    have hpos : 0 < 1 + t := by linarith
    let p : V := (1 / (1 + t)) • u' + (t / (1 + t)) • z
    have hpK : p ∈ K := by
      apply hK_conv hu'K hzK (div_nonneg zero_le_one (le_of_lt hpos)) (div_nonneg ht (le_of_lt hpos))
      field_simp [ne_of_gt hpos]
    have hp_sub : (1 + t) • (p - x₀) = ε • w + v := by
      have h1 : (1 + t) * (1 / (1 + t)) = 1 := by field_simp [ne_of_gt hpos]
      have h2 : (1 + t) * (t / (1 + t)) = t := mul_div_cancel₀ t (ne_of_gt hpos)
      calc
        (1 + t) • (p - x₀)
            = (1 + t) • p - (1 + t) • x₀ := smul_sub _ _ _
        _ = (1 : ℝ) • u' + t • z - (1 + t) • x₀ := by
              dsimp [p]
              rw [smul_add, smul_smul, smul_smul, h1, h2]
        _ = (u' - x₀) + t • (z - x₀) := by
              rw [one_smul, add_smul, one_smul, smul_sub]
              abel
        _ = ε • w + v := by rw [hu'_sub]; abel
    have hpP : p ∈ P := by
      have hp_eq : p = (1 + t)⁻¹ • (ε • w + v) +ᵥ x₀ := by
        have h' := congrArg (fun a => (1 + t)⁻¹ • a) hp_sub
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul] at h'
        simp only [vadd_eq_add, ← h']
        abel
      rw [hp_eq]
      apply AffineSubspace.vadd_mem_of_mem_direction _ (AffineSubspace.self_mem_mk' x₀ W)
      rw [AffineSubspace.direction_mk']
      apply W.smul_mem
      exact W.add_mem (W.smul_mem _ (hUW (Submodule.subset_span (Or.inl rfl))))
        (hUW (Submodule.subset_span (Or.inr rfl)))
    exact ⟨1 + t, le_of_lt hpos, p, ⟨hpK, hpP⟩, hp_sub.symm⟩
  have hlim : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1)) • w + v) atTop (𝓝 v) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hinv.smul_const w).add tendsto_const_nhds
  have hvKP : v ∈ radialCone (K ∩ (P : Set V)) x₀ :=
    hRC_closed.mem_of_tendsto hlim (Eventually.of_forall heps)
  rcases hvKP with ⟨c, hc, z, hzKP, rfl⟩
  exact ⟨c, hc, z, hzKP.1, rfl⟩

/-- Helper: orthogonal residual after projecting out `u : Fin m → V`. -/
def orthoResid {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (u : Fin m → V) (z : V) : V :=
  z - ∑ i : Fin m, ⟪z, u i⟫ • u i

lemma orthoResid_inner_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    {u : Fin m → V} (hu : Orthonormal ℝ u) (z : V) (j : Fin m) :
    ⟪orthoResid u z, u j⟫ = 0 := by
  dsimp [orthoResid]
  rw [inner_sub_left, sum_inner]
  have hsum : ∑ i : Fin m, ⟪⟪z, u i⟫ • u i, u j⟫ = ⟪z, u j⟫ := by
    rw [Finset.sum_eq_single j]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu.1 j, one_pow, mul_one]
    · intro i _ hij
      rw [inner_smul_left, RCLike.conj_to_real, hu.2 hij, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum, sub_self]

lemma orthoResid_succ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (u : Fin m → V) (w : V) (z : V) :
    orthoResid (Fin.snoc u w) z = orthoResid u z - ⟪z, w⟫ • w := by
  dsimp [orthoResid]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel

/-- An inductive orthonormal flag of `m` directions in a compact convex set `K` containing `0`. -/
structure Flag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Set V) (m : ℕ) where
  u : Fin m → V
  hu : Orthonormal ℝ u
  t : Fin m → ℝ
  ht : ∀ j, 0 < t j
  v : Fin (m + 1) → V
  hv0 : v 0 = 0
  hvK : ∀ i, v i ∈ K
  hv_step : ∀ j : Fin m, v j.succ =
    (((j.val + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), if i.val ≤ j.val then v i else 0) + t j • u j
  a : ℕ → V
  ha_ext : ∀ k, a k ∈ K.extremePoints ℝ
  ha_ne : ∀ k, a k ≠ 0
  ha_lim : Tendsto a atTop (𝓝 0)
  ha_res_ne : ∀ (j : Fin m) (k : ℕ), orthoResid (fun i : Fin j.val => u ⟨i.val, lt_trans i.isLt j.isLt⟩) (a k) ≠ 0
  ha_dir : ∀ j : Fin m,
    Tendsto (fun k =>
      let r := orthoResid (fun i : Fin j.val => u ⟨i.val, lt_trans i.isLt j.isLt⟩) (a k)
      ‖r‖⁻¹ • r) atTop (𝓝 (u j))

lemma flag_v_inner_gt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {m : ℕ} (F : Flag K m) :
    ∀ (i : Fin (m + 1)) (j : Fin m), i.val ≤ j.val → ⟪F.v i, F.u j⟫ = 0 := by
  intro i
  induction hival : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    intro j hij
    cases n with
    | zero =>
      have hi0 : i = 0 := Fin.ext hival
      rw [hi0, F.hv0, inner_zero_left]
    | succ n' =>
      have hlt : n' < m := by omega
      let j' : Fin m := ⟨n', hlt⟩
      have hi : i = j'.succ := Fin.ext (by simp [j', hival])
      rw [hi, F.hv_step j', inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]
      have hne : j' ≠ j := by
        intro hEq
        have := congrArg Fin.val hEq
        dsimp [j'] at this
        omega
      rw [F.hu.2 hne, mul_zero, add_zero, sum_inner]
      have hsum0 : ∑ r : Fin (m + 1), ⟪if r.val ≤ j'.val then F.v r else 0, F.u j⟫ = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        by_cases hr : r.val ≤ j'.val
        · simp only [hr, ↓reduceIte]
          exact ih r.val (by dsimp [j'] at hr; omega) r rfl j (by dsimp [j'] at hr; omega)
        · simp [hr]
      rw [hsum0, mul_zero]

lemma flag_v_inner_diag {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {m : ℕ} (F : Flag K m) (j : Fin m) :
    ⟪F.v j.succ, F.u j⟫ = F.t j := by
  rw [F.hv_step j, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, F.hu.1 j,
    one_pow, mul_one, sum_inner]
  have hsum0 : ∑ r : Fin (m + 1), ⟪if r.val ≤ j.val then F.v r else 0, F.u j⟫ = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r.val ≤ j.val
    · simp only [hr, ↓reduceIte]
      exact flag_v_inner_gt F r j hr
    · simp [hr]
  rw [hsum0, mul_zero, zero_add]

lemma flag_v_mem_span {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {m : ℕ} (F : Flag K m) :
    ∀ i : Fin (m + 1), F.v i ∈ Submodule.span ℝ (Set.range F.u) := by
  intro i
  induction hival : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    cases n with
    | zero =>
      have hi0 : i = 0 := Fin.ext hival
      rw [hi0, F.hv0]
      exact Submodule.zero_mem _
    | succ n' =>
      have hlt : n' < m := by omega
      let j' : Fin m := ⟨n', hlt⟩
      have hi : i = j'.succ := Fin.ext (by simp [j', hival])
      rw [hi, F.hv_step j']
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro r _
        by_cases hr : r.val ≤ j'.val
        · simp only [hr, ↓reduceIte]
          exact ih r.val (by dsimp [j'] at hr; omega) r rfl
        · simp [hr]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)

/-- Every vector in `span (range F.u)` lies in the radial cone of `K` at the barycenter `p`. -/
lemma flag_span_subset_radialCone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {m : ℕ} (hK : Convex ℝ K) (F : Flag K m) :
    let p : V := ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), F.v i
    p ∈ K ∧ (Submodule.span ℝ (Set.range F.u) : Set V) ⊆ radialCone K p := by
  let p : V := ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), F.v i
  have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpK : p ∈ K := by
    have hsum : ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (ne_of_gt hmpos)]
    have hEq : p = ∑ i : Fin (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ • F.v i := by
      simp [p, Finset.smul_sum]
    rw [hEq]
    exact hK.sum_mem (fun _ _ => inv_nonneg.mpr (le_of_lt hmpos)) hsum (fun i _ => F.hvK i)
  refine ⟨hpK, ?_⟩
  -- First show `F.v j.succ` (`j : Fin m`) span `Submodule.span ℝ (Set.range F.u)`!
  have hspan_v : Submodule.span ℝ (Set.range F.u) ≤ Submodule.span ℝ (Set.range fun j : Fin m => F.v j.succ) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    induction hjval : j.val using Nat.strong_induction_on generalizing j with
    | _ n ih =>
      have hstep := F.hv_step j
      have hu_eq : F.u j = (F.t j)⁻¹ • (F.v j.succ -
          (((j.val + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), if i.val ≤ j.val then F.v i else 0)) := by
        rw [hstep, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt (F.ht j)), one_smul]
      rw [hu_eq]
      apply Submodule.smul_mem
      apply Submodule.sub_mem
      · exact Submodule.subset_span ⟨j, rfl⟩
      · apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro r _
        by_cases hr : r.val ≤ j.val
        · simp only [hr, ↓reduceIte]
          cases hr0 : r.val with
          | zero =>
            have : r = 0 := Fin.ext hr0
            rw [this, F.hv0]
            exact Submodule.zero_mem _
          | succ r' =>
            have : r = (⟨r', by omega⟩ : Fin m).succ := Fin.ext (by simp [hr0])
            rw [this]
            exact Submodule.subset_span ⟨⟨r', by omega⟩, rfl⟩
        · simp [hr]
  intro w hw
  rw [radialCone_mem_iff hpK]
  have hw' : w ∈ Submodule.span ℝ (Set.range fun j : Fin m => F.v j.succ) := hspan_v hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw'
  rcases hw' with ⟨α, hα⟩
  let M : ℝ := 1 + ∑ j : Fin m, |α j|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ j : Fin m, |α j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹ / M
  have hεpos : 0 < ε := div_pos (inv_pos.mpr hmpos) hMpos
  refine ⟨ε, hεpos, ?_⟩
  let c : Fin (m + 1) → ℝ := Fin.cases
    (((m + 1 : ℕ) : ℝ)⁻¹ - ε * ∑ j : Fin m, α j)
    (fun j => ((m + 1 : ℕ) : ℝ)⁻¹ + ε * α j)
  have hc0 : ∀ i : Fin (m + 1), 0 ≤ c i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp [c]
      have hle1 : ∑ j : Fin m, α j ≤ ∑ j : Fin m, |α j| :=
        Finset.sum_le_sum fun j _ => le_abs_self _
      have hle2 : ε * ∑ j : Fin m, α j ≤ ε * M :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεpos)
      have hεM : ε * M = ((m + 1 : ℕ) : ℝ)⁻¹ := div_mul_cancel₀ _ (ne_of_gt hMpos)
      linarith
    · dsimp [c]
      have hle1 : |α j| ≤ ∑ k : Fin m, |α k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (α k)) (Finset.mem_univ j)
      have hle2 : -α j ≤ M := by linarith [neg_le_abs (α j)]
      have hle3 : ε * (-α j) ≤ ε * M := mul_le_mul_of_nonneg_left hle2 (le_of_lt hεpos)
      have hεM : ε * M = ((m + 1 : ℕ) : ℝ)⁻¹ := div_mul_cancel₀ _ (ne_of_gt hMpos)
      linarith
  have hc1 : ∑ i : Fin (m + 1), c i = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hmul : (((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ)⁻¹) = 1 := by
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    linarith
  have hEq : p + ε • w = ∑ i : Fin (m + 1), c i • F.v i := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, F.hv0, smul_zero, zero_add]
    have hp_eq : p = ∑ j : Fin m, ((m + 1 : ℕ) : ℝ)⁻¹ • F.v j.succ := by
      dsimp [p]
      rw [Finset.smul_sum, Fin.sum_univ_succ, F.hv0, smul_zero, zero_add]
    rw [hp_eq, ← hα, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_smul, smul_smul]
  rw [hEq]
  exact hK.sum_mem (fun i _ => hc0 i) hc1 (fun i _ => F.hvK i)

/-- Back-substitution for an upper-triangular linear system of size `m`. -/
noncomputable def solveLamAux {m : ℕ} (c t : Fin m → ℝ) (M : Fin m → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0, j => c j / t j
  | d + 1, j =>
    (c j - ∑ r : Fin m, if j.val < r.val then solveLamAux c t M d r * M r j else 0) / t j

lemma solveLamAux_eq_of_ge {m : ℕ} (c t : Fin m → ℝ) (M : Fin m → Fin m → ℝ) :
    ∀ (k : ℕ) (j : Fin m), m - 1 - j.val = k →
      ∀ d₁ d₂ : ℕ, k ≤ d₁ → k ≤ d₂ → solveLamAux c t M d₁ j = solveLamAux c t M d₂ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hjk d₁ d₂ hd₁ hd₂
    cases k with
    | zero =>
      have hno : ∀ r : Fin m, ¬ j.val < r.val := fun r => by have := r.isLt; omega
      have hval : ∀ d : ℕ, solveLamAux c t M d j = c j / t j := by
        intro d
        cases d with
        | zero => rfl
        | succ d' =>
          simp only [solveLamAux, hno, ↓reduceIte, Finset.sum_const_zero, sub_zero]
      rw [hval d₁, hval d₂]
    | succ k' =>
      cases d₁ with
      | zero => omega
      | succ d₁' =>
        cases d₂ with
        | zero => omega
        | succ d₂' =>
          simp only [solveLamAux]
          congr 2
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hjr : j.val < r.val
          · simp only [hjr, ↓reduceIte]
            congr 1
            exact ih (m - 1 - r.val) (by omega) r rfl d₁' d₂' (by omega) (by omega)
          · simp [hjr]

/-- At stage `m`, eventually `orthoResid F.u (F.a k) ≠ 0` (otherwise `F.a k` lies in the
interior of the `m`-simplex `conv(F.v)` inside `K`, contradicting `F.a k ∈ K.extremePoints`). -/
lemma flag_eventually_orthoResid_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : Set V} {m : ℕ} (hK : Convex ℝ K) (F : Flag K m) :
    ∀ᶠ k in atTop, orthoResid F.u (F.a k) ≠ 0 := by
  by_cases hm : m = 0
  · subst hm
    exact Eventually.of_forall fun k => by simpa [orthoResid] using F.ha_ne k
  -- Coordinate `c k j := ⟪F.a k, F.u j⟫` satisfies: eventually `c k j > 0`, `c k j → 0`,
  -- and for `j < r`, `c k r / c k j → 0`.
  let c : ℕ → Fin m → ℝ := fun k j => ⟪F.a k, F.u j⟫
  have hc_pos : ∀ j : Fin m, ∀ᶠ k in atTop, 0 < c k j := by
    intro j
    let u_prev : Fin j.val → V := fun i => F.u ⟨i.val, lt_trans i.isLt j.isLt⟩
    have hdir := F.ha_dir j
    have hinner : Tendsto (fun k => ⟪‖orthoResid u_prev (F.a k)‖⁻¹ • orthoResid u_prev (F.a k), F.u j⟫)
        atTop (𝓝 ⟪F.u j, F.u j⟫) :=
      (hdir.inner tendsto_const_nhds)
    rw [real_inner_self_eq_norm_sq, F.hu.1 j, one_pow] at hinner
    filter_upwards [hinner.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
    have hr_ne : orthoResid u_prev (F.a k) ≠ 0 := F.ha_res_ne j k
    have hr_pos : 0 < ‖orthoResid u_prev (F.a k)‖ := norm_pos_iff.mpr hr_ne
    rw [inner_smul_left, RCLike.conj_to_real] at hk
    have heq : ⟪orthoResid u_prev (F.a k), F.u j⟫ = c k j := by
      dsimp [orthoResid, c]
      rw [inner_sub_left, sum_inner]
      have h0 : ∑ i : Fin j.val, ⟪⟪F.a k, u_prev i⟫ • u_prev i, F.u j⟫ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ j := by
          intro hEq
          have := congrArg Fin.val hEq
          dsimp at this
          omega
        rw [inner_smul_left, RCLike.conj_to_real, F.hu.2 hne, mul_zero]
      rw [h0, sub_zero]
    rw [heq] at hk
    have hmul := mul_pos hr_pos hk
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_pos), one_mul] at hmul
  have hc_lim : ∀ j : Fin m, Tendsto (fun k => c k j) atTop (𝓝 0) := by
    intro j
    simpa [c] using (F.ha_lim.inner (tendsto_const_nhds (x := F.u j)))
  have hc_ratio : ∀ (j r : Fin m), j.val < r.val →
      Tendsto (fun k => c k r / c k j) atTop (𝓝 0) := by
    intro j r hjr
    let u_prev : Fin j.val → V := fun i => F.u ⟨i.val, lt_trans i.isLt j.isLt⟩
    have hdir := F.ha_dir j
    have hnum : Tendsto (fun k =>
        ⟪‖orthoResid u_prev (F.a k)‖⁻¹ • orthoResid u_prev (F.a k), F.u r⟫) atTop (𝓝 ⟪F.u j, F.u r⟫) :=
      hdir.inner tendsto_const_nhds
    have hjrne : j ≠ r := fun h => by rw [h] at hjr; exact lt_irrefl _ hjr
    rw [F.hu.2 hjrne] at hnum
    have hden : Tendsto (fun k =>
        ⟪‖orthoResid u_prev (F.a k)‖⁻¹ • orthoResid u_prev (F.a k), F.u j⟫) atTop (𝓝 ⟪F.u j, F.u j⟫) :=
      hdir.inner tendsto_const_nhds
    rw [real_inner_self_eq_norm_sq, F.hu.1 j, one_pow] at hden
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hc_pos j] with k hck
    have hr_ne : orthoResid u_prev (F.a k) ≠ 0 := F.ha_res_ne j k
    have hinv_ne : ‖orthoResid u_prev (F.a k)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hr_ne)
    have hres_eq : ∀ s : Fin m, j.val ≤ s.val → ⟪orthoResid u_prev (F.a k), F.u s⟫ = c k s := by
      intro s hjs
      dsimp [orthoResid, c]
      rw [inner_sub_left, sum_inner]
      have h0 : ∑ i : Fin j.val, ⟪⟪F.a k, u_prev i⟫ • u_prev i, F.u s⟫ = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ s := by
          intro hEq
          have := congrArg Fin.val hEq
          dsimp at this
          omega
        rw [inner_smul_left, RCLike.conj_to_real, F.hu.2 hne, mul_zero]
      rw [h0, sub_zero]
    simp only [Pi.div_apply]
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      hres_eq r (le_of_lt hjr), hres_eq j le_rfl, mul_div_mul_left _ _ hinv_ne]
  -- Define upper-triangular barycentric coordinates `lam k j` via `solveLamAux`.
  let M : Fin m → Fin m → ℝ := fun r j => ⟪F.v r.succ, F.u j⟫
  let lam : ℕ → Fin m → ℝ := fun k j => solveLamAux (c k) F.t M m j
  have hlam_eq : ∀ (k : ℕ) (j : Fin m),
      lam k j = (c k j - ∑ r : Fin m, if j.val < r.val then
        lam k r * ⟪F.v r.succ, F.u j⟫ else 0) / F.t j := by
    intro k j
    have hm1 : m = (m - 1) + 1 := by omega
    have hstep : solveLamAux (c k) F.t M m j = solveLamAux (c k) F.t M ((m - 1) + 1) j :=
      congrArg (fun d => solveLamAux (c k) F.t M d j) hm1
    dsimp [lam]
    rw [hstep]
    simp only [solveLamAux]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hjr : j.val < r.val
    · simp only [hjr, ↓reduceIte, M]
      congr 1
      exact solveLamAux_eq_of_ge (c k) F.t M (m - 1 - r.val) r rfl (m - 1) m (by omega) (by omega)
    · simp [hjr]
  have hlam_asymp : ∀ (d : ℕ) (j : Fin m), m - 1 - j.val = d →
      Tendsto (fun k => lam k j / c k j) atTop (𝓝 ((F.t j)⁻¹)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hd
      have hterm : ∀ r : Fin m,
          Tendsto (fun k => (if j.val < r.val then lam k r * ⟪F.v r.succ, F.u j⟫ else 0) / c k j)
            atTop (𝓝 0) := by
        intro r
        by_cases hjr : j.val < r.val
        · simp only [hjr, ↓reduceIte]
          have hr_ih := ih (m - 1 - r.val) (by omega) r rfl
          have hrat := hc_ratio j r hjr
          have hprod := (hr_ih.mul hrat).mul tendsto_const_nhds (b := ⟪F.v r.succ, F.u j⟫)
          simp only [mul_zero, zero_mul] at hprod
          refine hprod.congr' ?_
          filter_upwards [hc_pos r] with k hcr
          field_simp [ne_of_gt hcr]
        · simp [hjr]
      have hsum : Tendsto (fun k =>
          (∑ r : Fin m, if j.val < r.val then lam k r * ⟪F.v r.succ, F.u j⟫ else 0) / c k j)
          atTop (𝓝 0) := by
        have h := tendsto_finsetSum Finset.univ (fun r _ => hterm r)
        simpa [Finset.sum_div] using h
      have htop : Tendsto (fun k => (1 -
          (∑ r : Fin m, if j.val < r.val then lam k r * ⟪F.v r.succ, F.u j⟫ else 0) / c k j) / F.t j)
          atTop (𝓝 ((1 - 0) / F.t j)) :=
        (tendsto_const_nhds.sub hsum).div_const (F.t j)
      rw [sub_zero, one_div] at htop
      refine htop.congr' ?_
      filter_upwards [hc_pos j] with k hcj
      rw [hlam_eq k j]
      field_simp [ne_of_gt hcj, ne_of_gt (F.ht j)]
  have hlam_pos : ∀ j : Fin m, ∀ᶠ k in atTop, 0 < lam k j := by
    intro j
    have hlim := hlam_asymp (m - 1 - j.val) j rfl
    have hpos : 0 < (F.t j)⁻¹ := inv_pos.mpr (F.ht j)
    filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), hc_pos j] with k hk hcj
    have hmul := mul_pos hk hcj
    rwa [div_mul_cancel₀ _ (ne_of_gt hcj)] at hmul
  have hlam_lim : ∀ j : Fin m, Tendsto (fun k => lam k j) atTop (𝓝 0) := by
    intro j
    have hprod := (hlam_asymp (m - 1 - j.val) j rfl).mul (hc_lim j)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hc_pos j] with k hcj
    exact div_mul_cancel₀ _ (ne_of_gt hcj)
  have hsum_lim : Tendsto (fun k => ∑ j : Fin m, lam k j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hlam_lim j)
  have hall_pos : ∀ᶠ k in atTop, (∀ j : Fin m, 0 < lam k j) ∧ ∑ j : Fin m, lam k j < 1 := by
    have h1 : ∀ᶠ k in atTop, ∀ j : Fin m, 0 < lam k j := eventually_all.mpr hlam_pos
    have h2 : ∀ᶠ k in atTop, ∑ j : Fin m, lam k j < 1 :=
      hsum_lim.eventually (Iio_mem_nhds one_pos)
    exact h1.and h2
  filter_upwards [hall_pos] with k ⟨hpos_j, hsum_lt⟩
  intro hres0
  -- If `orthoResid F.u (F.a k) = 0`, then `F.a k = ∑ j, lam k j • F.v j.succ`!
  have hproj : F.a k = ∑ j : Fin m, c k j • F.u j := by
    dsimp [orthoResid, c] at hres0 ⊢
    exact sub_eq_zero.mp hres0
  have ha_eq : F.a k = ∑ j : Fin m, lam k j • F.v j.succ := by
    let diff : V := F.a k - ∑ r : Fin m, lam k r • F.v r.succ
    have hdiff_span : diff ∈ Submodule.span ℝ (Set.range F.u) := by
      apply Submodule.sub_mem
      · rw [hproj]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (flag_v_mem_span F r.succ)
    have hdiff_orth : ∀ j : Fin m, ⟪diff, F.u j⟫ = 0 := by
      intro j
      dsimp [diff]
      rw [inner_sub_left, sum_inner]
      have h1 : ∑ r : Fin m, ⟪lam k r • F.v r.succ, F.u j⟫ =
          lam k j * F.t j + ∑ r : Fin m, if j.val < r.val then lam k r * ⟪F.v r.succ, F.u j⟫ else 0 := by
        have hsplit : ∑ r : Fin m, ⟪lam k r • F.v r.succ, F.u j⟫ =
            lam k j * F.t j + ∑ r ∈ Finset.univ.erase j, ⟪lam k r • F.v r.succ, F.u j⟫ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          congr 1
          rw [inner_smul_left, RCLike.conj_to_real, flag_v_inner_diag F j]
        rw [hsplit]
        congr 1
        have h2 : ∑ r : Fin m, (if j.val < r.val then lam k r * ⟪F.v r.succ, F.u j⟫ else 0) =
            ∑ r ∈ Finset.univ.erase j, (if j.val < r.val then lam k r * ⟪F.v r.succ, F.u j⟫ else 0) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          simp
        rw [h2]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ j := Finset.ne_of_mem_erase hr
        by_cases hjr : j.val < r.val
        · simp only [hjr, ↓reduceIte, inner_smul_left, RCLike.conj_to_real]
        · simp only [hjr, ↓reduceIte, inner_smul_left, RCLike.conj_to_real]
          have hle : r.succ.val ≤ j.val := by
            have hne' : r.val ≠ j.val := fun h => hne (Fin.ext h)
            simp only [Fin.val_succ]
            omega
          rw [flag_v_inner_gt F r.succ j hle, mul_zero]
      rw [h1, hlam_eq k j, div_mul_cancel₀ _ (ne_of_gt (F.ht j))]
      change c k j - _ = 0
      ring
    have hdiff0 : diff = 0 := by
      have hself : ⟪diff, diff⟫ = 0 := by
        rw [Submodule.mem_span_range_iff_exists_fun] at hdiff_span
        rcases hdiff_span with ⟨β, hβ⟩
        calc
          ⟪diff, diff⟫ = ⟪diff, ∑ i : Fin m, β i • F.u i⟫ := by rw [hβ]
          _ = ∑ i : Fin m, ⟪diff, β i • F.u i⟫ := inner_sum _ _ _
          _ = 0 := Finset.sum_eq_zero fun j _ => by rw [inner_smul_right, hdiff_orth j, mul_zero]
      exact inner_self_eq_zero.mp hself
    exact sub_eq_zero.mp hdiff0
  -- Express `F.a k` as a strict convex combination of `0 ∈ K` and `z ∈ K`!
  let S_lam : ℝ := ∑ j : Fin m, lam k j
  have hSpos : 0 < S_lam := by
    let j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hle := Finset.single_le_sum (fun j _ => le_of_lt (hpos_j j)) (Finset.mem_univ j0)
    linarith [hpos_j j0]
  let z : V := S_lam⁻¹ • ∑ j : Fin m, lam k j • F.v j.succ
  have hzK : z ∈ K := by
    have hEq : z = ∑ j : Fin m, (S_lam⁻¹ * lam k j) • F.v j.succ := by
      simp [z, Finset.smul_sum, smul_smul]
    rw [hEq]
    refine hK.sum_mem (fun j _ => mul_nonneg (inv_nonneg.mpr (le_of_lt hSpos)) (le_of_lt (hpos_j j))) ?_
      (fun j _ => F.hvK j.succ)
    rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hSpos)]
  have hseg : F.a k ∈ openSegment ℝ (0 : V) z := by
    refine ⟨1 - S_lam, S_lam, by linarith, hSpos, by ring, ?_⟩
    rw [smul_zero, zero_add]
    dsimp [z]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hSpos), one_smul, ha_eq]
  have h0eq : (0 : V) = F.a k :=
    (F.ha_ext k).2 (by rw [← F.hv0]; exact F.hvK 0) hzK hseg
  exact F.ha_ne k h0eq.symm

/-- Advance a `Flag K m` to `Flag K (m + 1)` whenever `radialCone K x` is closed for all `x ∈ K`. -/
lemma flag_step {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : Convex ℝ K) (hrc : ∀ x ∈ K, IsClosed (radialCone K x))
    {m : ℕ} (F : Flag K m) : Nonempty (Flag K (m + 1)) := by
  have hev := flag_eventually_orthoResid_ne_zero hK F
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let a' : ℕ → V := fun k => F.a (k + N)
  have ha'_res : ∀ k, orthoResid F.u (a' k) ≠ 0 := fun k => hN (k + N) (by omega)
  let p : V := ((m + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 1), F.v i
  have ⟨hpK, hspan_rc⟩ := flag_span_subset_radialCone hK F
  have hrc_cone : Cone (radialCone K p) := radialCone_cone hK hpK
  let unitSeq : ℕ → V := fun k => ‖orthoResid F.u (a' k)‖⁻¹ • orthoResid F.u (a' k)
  have hunit_mem : ∀ k, unitSeq k ∈ Metric.sphere (0 : V) 1 := by
    intro k
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ha'_res k))]
  obtain ⟨u_new, hu_sphere, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : V) 1).isSeqCompact hunit_mem
  have hu_norm : ‖u_new‖ = 1 := by simpa [Metric.mem_sphere] using hu_sphere
  have hu_orth : ∀ i : Fin m, ⟪u_new, F.u i⟫ = 0 := by
    intro i
    have h0 : Tendsto (fun k => ⟪unitSeq (φ k), F.u i⟫) atTop (𝓝 ⟪u_new, F.u i⟫) :=
      hφ_lim.inner tendsto_const_nhds
    have hconst : (fun k => ⟪unitSeq (φ k), F.u i⟫) = fun _ => 0 := by
      ext k
      dsimp [unitSeq]
      rw [inner_smul_left, RCLike.conj_to_real, orthoResid_inner_eq_zero F.hu, mul_zero]
    rw [hconst] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hunit_rc : ∀ k, unitSeq k ∈ radialCone K p := by
    intro k
    apply hrc_cone.2.2 _ (inv_nonneg.mpr (norm_nonneg _))
    have hdecomp : orthoResid F.u (a' k) = (a' k - p) + (p - ∑ i : Fin m, ⟪a' k, F.u i⟫ • F.u i) := by
      dsimp [orthoResid]
      abel
    rw [hdecomp]
    apply hrc_cone.2.1
    · exact ⟨1, zero_le_one, a' k, (F.ha_ext (k + N)).1, by simp⟩
    · apply hspan_rc
      apply Submodule.sub_mem
      · apply Submodule.smul_mem
        exact Submodule.sum_mem _ fun i _ => flag_v_mem_span F i
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hu_rc : u_new ∈ radialCone K p :=
    (hrc p hpK).mem_of_tendsto hφ_lim (Eventually.of_forall fun k => hunit_rc (φ k))
  rcases (radialCone_mem_iff hpK u_new).mp hu_rc with ⟨t_new, ht_new, hv_new_K⟩
  let u' : Fin (m + 1) → V := Fin.snoc F.u u_new
  let t' : Fin (m + 1) → ℝ := Fin.snoc F.t t_new
  let v' : Fin (m + 2) → V := Fin.snoc F.v (p + t_new • u_new)
  have hu' : Orthonormal ℝ u' := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [u', hu_norm]
      · simp only [u', Fin.snoc_last, Fin.snoc_castSucc, Ne.symm (Fin.castSucc_ne_last j'), ↓reduceIte]
        exact hu_orth j'
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [u', Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
        rw [real_inner_comm]
        exact hu_orth i'
      · simp only [u', Fin.snoc_castSucc, Fin.castSucc_inj]
        exact (orthonormal_iff_ite.mp F.hu) i' j'
  have ht' : ∀ j, 0 < t' j := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [t', Fin.snoc_last]; exact ht_new
    · simp only [t', Fin.snoc_castSucc]; exact F.ht j'
  have hv0' : v' 0 = 0 := by
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0]
    simp only [v', Fin.snoc_castSucc]
    exact F.hv0
  have hvK' : ∀ i, v' i ∈ K := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [v', Fin.snoc_last]; exact hv_new_K
    · simp only [v', Fin.snoc_castSucc]; exact F.hvK i'
  have hv_step' : ∀ j : Fin (m + 1), v' j.succ =
      (((j.val + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (m + 2), if i.val ≤ j.val then v' i else 0) +
      t' j • u' j := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [v', t', u', Fin.succ_last, Fin.snoc_last, Fin.val_last]
      congr 1
      have hsum : (∑ i : Fin (m + 2), if i.val ≤ m then Fin.snoc F.v (p + t_new • u_new) i else 0) =
          ∑ i : Fin (m + 1), F.v i := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, show ¬ m + 1 ≤ m by omega, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.castSucc.val ≤ m := by simp only [Fin.val_castSucc]; omega
        simp only [hi, ↓reduceIte, Fin.snoc_castSucc]
      rw [hsum]
    · have hsucc : j'.castSucc.succ = j'.succ.castSucc := rfl
      rw [hsucc]
      simp only [v', t', u', Fin.snoc_castSucc, Fin.val_castSucc]
      rw [F.hv_step j']
      have hsum : (∑ i : Fin (m + 2), if i.val ≤ j'.val then Fin.snoc F.v (p + t_new • u_new) i else 0) =
          ∑ i : Fin (m + 1), if i.val ≤ j'.val then F.v i else 0 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ m + 1 ≤ j'.val := by
          have := j'.isLt
          omega
        simp only [Fin.val_last, hlast, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_castSucc, Fin.snoc_castSucc]
      rw [hsum]
  have hprefix_last : (fun i : Fin (Fin.last m).val => u' ⟨i.val, lt_trans i.isLt (Fin.last m).isLt⟩) = F.u := by
    funext i
    have hi : (⟨i.val, lt_trans i.isLt (Fin.last m).isLt⟩ : Fin (m + 1)) = i.castSucc := rfl
    rw [hi]
    simp only [u', Fin.snoc_castSucc]
  have hprefix_cast : ∀ j' : Fin m,
      (fun i : Fin j'.castSucc.val => u' ⟨i.val, lt_trans i.isLt j'.castSucc.isLt⟩) =
      (fun i : Fin j'.val => F.u ⟨i.val, lt_trans i.isLt j'.isLt⟩) := by
    intro j'
    funext i
    have hi : (⟨i.val, lt_trans i.isLt j'.castSucc.isLt⟩ : Fin (m + 1)) =
        (⟨i.val, lt_trans i.isLt j'.isLt⟩ : Fin m).castSucc := rfl
    rw [hi]
    simp only [u', Fin.snoc_castSucc]
  have hshift_top : Tendsto (fun k => φ k + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
  have ha_res' : ∀ (j : Fin (m + 1)) (k : ℕ),
      orthoResid (fun i : Fin j.val => u' ⟨i.val, lt_trans i.isLt j.isLt⟩) (a' (φ k)) ≠ 0 := by
    intro j k
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [hprefix_last]
      exact ha'_res (φ k)
    · rw [hprefix_cast j']
      exact F.ha_res_ne j' (φ k + N)
  have ha_dir' : ∀ j : Fin (m + 1),
      Tendsto (fun k =>
        let r := orthoResid (fun i : Fin j.val => u' ⟨i.val, lt_trans i.isLt j.isLt⟩) (a' (φ k))
        ‖r‖⁻¹ • r) atTop (𝓝 (u' j)) := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [hprefix_last, u', Fin.snoc_last]
      exact hφ_lim
    · simp only [hprefix_cast j', u', Fin.snoc_castSucc]
      exact (F.ha_dir j').comp hshift_top
  exact ⟨⟨u', hu', t', ht', v', hv0', hvK', hv_step', fun k => a' (φ k),
      fun k => F.ha_ext (φ k + N), fun k => F.ha_ne (φ k + N),
      F.ha_lim.comp hshift_top, ha_res', ha_dir'⟩⟩

/-- Claim B (Klee): a compact convex set in a finite-dimensional inner product space whose
radial cone is closed at every point has only finitely many extreme points. -/
lemma extremePoints_finite_of_radialCone_closed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {K : Set V}
    (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hrc : ∀ x ∈ K, IsClosed (radialCone K x)) : (K.extremePoints ℝ).Finite := by
  by_contra hinf
  have hInf : (K.extremePoints ℝ).Infinite := hinf
  let emb : ℕ ↪ (K.extremePoints ℝ) := hInf.natEmbedding
  let seq : ℕ → V := fun k => (emb k).1
  have hseq_mem : ∀ k, seq k ∈ K.extremePoints ℝ := fun k => (emb k).2
  have hseq_inj : Function.Injective seq := Subtype.val_injective.comp emb.injective
  obtain ⟨x₀, hx₀K, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact (fun k => (hseq_mem k).1)
  let b : ℕ → V := fun k => seq (φ k)
  have hb_inj : Function.Injective b := hseq_inj.comp hφ_mono.injective
  have hb_ne_ev : ∀ᶠ k in atTop, b k ≠ x₀ := by
    by_cases hex : ∃ k₀, b k₀ = x₀
    · rcases hex with ⟨k₀, hk₀⟩
      rw [Filter.eventually_atTop]
      refine ⟨k₀ + 1, fun k hk hEq => ?_⟩
      have := hb_inj (hEq.trans hk₀.symm)
      omega
    · push Not at hex
      exact Eventually.of_forall hex
  rw [Filter.eventually_atTop] at hb_ne_ev
  rcases hb_ne_ev with ⟨N, hN⟩
  -- Shift `K` by `-x₀` so `0 ∈ K'` and `a k = b (k + N) - x₀ → 0`!
  let K' : Set V := (fun x => x - x₀) '' K
  have hK'_conv : Convex ℝ K' := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ h12
    rcases hy₁ with ⟨z₁, hz₁, rfl⟩
    rcases hy₂ with ⟨z₂, hz₂, rfl⟩
    refine ⟨c₁ • z₁ + c₂ • z₂, hconv hz₁ hz₂ hc₁ hc₂ h12, ?_⟩
    have h0 : c₁ • x₀ + c₂ • x₀ = x₀ := by rw [← add_smul, h12, one_smul]
    calc
      c₁ • z₁ + c₂ • z₂ - x₀ = c₁ • z₁ + c₂ • z₂ - (c₁ • x₀ + c₂ • x₀) := by rw [h0]
      _ = c₁ • (z₁ - x₀) + c₂ • (z₂ - x₀) := by rw [smul_sub, smul_sub]; abel
  have h0K' : (0 : V) ∈ K' := ⟨x₀, hx₀K, sub_self x₀⟩
  have hK'_rc : ∀ y ∈ K', IsClosed (radialCone K' y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hEq : radialCone K' (x - x₀) = radialCone K x := by
      ext w
      simp only [radialCone, mem_ofPred_eq, K', mem_image]
      constructor
      · rintro ⟨c, hc, _, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨c, hc, z, hz, by abel_nf⟩
      · rintro ⟨c, hc, z, hz, rfl⟩
        exact ⟨c, hc, z - x₀, ⟨z, hz, rfl⟩, by abel_nf⟩
    rw [hEq]
    exact hrc x hx
  have ha_ext : ∀ k, b (k + N) - x₀ ∈ K'.extremePoints ℝ := by
    intro k
    refine ⟨⟨b (k + N), (hseq_mem (φ (k + N))).1, rfl⟩, ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hseg
    rcases hseg with ⟨c₁, c₂, hc₁, hc₂, h12, hEq⟩
    have hseg0 : b (k + N) ∈ openSegment ℝ z₁ z₂ := by
      refine ⟨c₁, c₂, hc₁, hc₂, h12, ?_⟩
      have h0 : c₁ • x₀ + c₂ • x₀ = x₀ := by rw [← add_smul, h12, one_smul]
      have hEq' : c₁ • z₁ + c₂ • z₂ - x₀ = b (k + N) - x₀ := by
        calc
          c₁ • z₁ + c₂ • z₂ - x₀ = c₁ • z₁ + c₂ • z₂ - (c₁ • x₀ + c₂ • x₀) := by rw [h0]
          _ = c₁ • (z₁ - x₀) + c₂ • (z₂ - x₀) := by rw [smul_sub, smul_sub]; abel
          _ = b (k + N) - x₀ := hEq
      exact sub_left_inj.mp hEq'
    have hz1_eq := (hseq_mem (φ (k + N))).2 hz₁ hz₂ hseg0
    rw [hz1_eq]
  have hF0 : Nonempty (Flag K' 0) := by
    refine ⟨⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun i _ _ => Fin.elim0 i⟩,
      Fin.elim0, fun j => Fin.elim0 j,
      fun _ => 0, rfl, fun _ => h0K', fun j => Fin.elim0 j,
      fun k => b (k + N) - x₀, ha_ext,
      fun k => sub_ne_zero.mpr (hN (k + N) (by omega)), ?_,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩⟩
    have hlim := (hφ_lim.comp (tendsto_add_atTop_nat N)).sub_const x₀
    simpa [b] using hlim
  have hFm : ∀ m : ℕ, Nonempty (Flag K' m) := by
    intro m
    induction m with
    | zero => exact hF0
    | succ m ih =>
      rcases ih with ⟨F⟩
      exact flag_step hK'_conv hK'_rc F
  rcases hFm (Module.finrank ℝ V + 1) with ⟨F⟩
  have hli : LinearIndependent ℝ F.u := F.hu.linearIndependent
  have hle : Module.finrank ℝ V + 1 ≤ Module.finrank ℝ V := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

end MO196467

namespace MO196467

open Set
open scoped RealInnerProductSpace

/-- A pointed full-dimensional convex cone in a finite-dimensional real inner product space whose
two-dimensional affine sections are all polyhedral sets is a polyhedral cone. -/
lemma polyCone_of_pointed_full {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : Cone C)
    (hpointed : ∀ x ∈ C, -x ∈ C → x = 0) (hspan : Submodule.span ℝ C = ⊤)
    (hsec : ∀ P : AffineSubspace ℝ V, Module.finrank ℝ P.direction = 2 →
      PolySet (C ∩ (P : Set V))) : PolyCone C := by
  classical
  by_cases hle1 : Module.finrank ℝ V ≤ 1
  · exact polyCone_of_dim_le_one hle1 hC
  · by_cases heq2 : Module.finrank ℝ V = 2
    · have htop_dim : Module.finrank ℝ (⊤ : AffineSubspace ℝ V).direction = 2 := by
        rw [AffineSubspace.direction_top, finrank_top]
        exact heq2
      have hPoly : PolySet (C ∩ ((⊤ : AffineSubspace ℝ V) : Set V)) := hsec ⊤ htop_dim
      rw [AffineSubspace.top_coe, inter_univ] at hPoly
      exact polyCone_of_cone_polySet hC hPoly
    · have hge3 : 3 ≤ Module.finrank ℝ V := by omega
      have hC_closed : IsClosed C :=
        isClosed_of_sections_polySet hC hspan (by omega) hsec
      obtain ⟨φ, y₀, r, hK_comp, hK_conv, _, hC_eq, hy₀, hr, hball⟩ :=
        exists_compact_section hC hC_closed hpointed hspan (by omega)
      let K : Set V := {x ∈ C | φ x = 1}
      have hrc : ∀ x ∈ K, IsClosed (radialCone K x) :=
        radialCone_isClosed_of_sections hge3 hsec φ y₀ r hK_conv hy₀ hr hball
      have hfin : (K.extremePoints ℝ).Finite :=
        extremePoints_finite_of_radialCone_closed hK_comp hK_conv hrc
      have hK_eq_hull : K = convexHull ℝ (K.extremePoints ℝ) := by
        have hcl := closure_convexHull_extremePoints hK_comp hK_conv
        have hcomp_hull : IsCompact (convexHull ℝ (K.extremePoints ℝ)) :=
          isCompact_convexHull_of_isCompact hfin.isCompact
        rw [hcomp_hull.isClosed.closure_eq] at hcl
        exact hcl.symm
      let S : Finset V := hfin.toFinset
      let v : Fin S.card → V := fun i => (S.equivFin.symm i).1
      have hC_conic : C = conicHull v := by
        ext x
        constructor
        · intro hx
          rw [hC_eq] at hx
          rcases hx with ⟨t, ht, z, hzK, rfl⟩
          have hzHull : z ∈ convexHull ℝ (S : Set V) := by
            rw [show (S : Set V) = K.extremePoints ℝ by simp [S]]
            rwa [← hK_eq_hull]
          rw [Finset.convexHull_eq] at hzHull
          rcases hzHull with ⟨w, hw0, hw1, hwx⟩
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwx
          refine ⟨fun i => t * w (v i), fun i => mul_nonneg ht (hw0 _ (S.equivFin.symm i).2), ?_⟩
          have hsum_eq : ∑ i : Fin S.card, w (v i) • v i = ∑ y ∈ S, w y • y := by
            rw [← Finset.sum_attach S]
            exact Fintype.sum_equiv S.equivFin.symm
              (fun i => w (v i) • v i) (fun y => w y.1 • y.1) (fun _ => rfl)
          calc
            t • z = t • ∑ y ∈ S, w y • y := by rw [← hwx]; rfl
            _ = t • ∑ i : Fin S.card, w (v i) • v i := by rw [← hsum_eq]
            _ = ∑ i : Fin S.card, (t * w (v i)) • v i := by
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
        · rintro ⟨c, hc0, rfl⟩
          have hvC : ∀ i : Fin S.card, v i ∈ C := by
            intro i
            have hiS : v i ∈ K.extremePoints ℝ := hfin.mem_toFinset.mp (S.equivFin.symm i).2
            exact hiS.1.1
          have hsum : ∀ s : Finset (Fin S.card), ∑ i ∈ s, c i • v i ∈ C := by
            intro s
            induction s using Finset.induction with
            | empty => simpa using hC.1
            | insert a s ha ih =>
              rw [Finset.sum_insert ha]
              exact hC.2.1 _ (hC.2.2 _ (hc0 a) _ (hvC a)) _ ih
          exact hsum Finset.univ
      rw [hC_conic]
      exact polyCone_conicHull S.card v

/-- Pull back the two-dimensional section polyhedrality hypothesis along an injective linear map. -/
lemma sections_comap_of_injective {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (ι : V →ₗ[ℝ] E) (hι : Function.Injective ι) {C : Set E}
    (hsec : ∀ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 →
      PolySet (C ∩ (P : Set E))) :
    ∀ P : AffineSubspace ℝ V, Module.finrank ℝ P.direction = 2 →
      PolySet ((ι ⁻¹' C) ∩ (P : Set V)) := by
  intro P hPdim
  by_cases hne : (P : Set V).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let W_E : Submodule ℝ E := P.direction.map ι
    let P_E : AffineSubspace ℝ E := AffineSubspace.mk' (ι x₀) W_E
    have hP_E_dir : P_E.direction = W_E := AffineSubspace.direction_mk' (ι x₀) W_E
    have hP_E_dim : Module.finrank ℝ P_E.direction = 2 := by
      have e1 : P_E.direction ≃ₗ[ℝ] W_E := LinearEquiv.ofEq _ _ hP_E_dir
      have e2 : P.direction ≃ₗ[ℝ] W_E := Submodule.equivMapOfInjective ι hι P.direction
      rw [e1.finrank_eq, ← e2.finrank_eq, hPdim]
    have hPolyE : PolySet (C ∩ (P_E : Set E)) := hsec P_E hP_E_dim
    have hEq : (ι ⁻¹' C) ∩ (P : Set V) = ι ⁻¹' (C ∩ (P_E : Set E)) := by
      ext v
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hvC, hvP⟩
        refine ⟨hvC, ?_⟩
        have hsub : v - x₀ ∈ P.direction := by
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hvP hx₀
        have hmemW : ι v - ι x₀ ∈ W_E := by
          rw [← map_sub]
          exact ⟨v - x₀, hsub, rfl⟩
        have hvadd := AffineSubspace.vadd_mem_of_mem_direction
          (show ι v - ι x₀ ∈ P_E.direction by rw [hP_E_dir]; exact hmemW)
          (AffineSubspace.self_mem_mk' (ι x₀) W_E)
        simpa [vadd_eq_add] using hvadd
      · rintro ⟨hvC, hvPE⟩
        refine ⟨hvC, ?_⟩
        have hmemW : ι v - ι x₀ ∈ W_E := by
          have := AffineSubspace.vsub_mem_direction hvPE (AffineSubspace.self_mem_mk' (ι x₀) W_E)
          rw [hP_E_dir] at this
          simpa [vsub_eq_sub] using this
        rcases hmemW with ⟨u, hu, huEq⟩
        rw [← map_sub] at huEq
        have hsub : v - x₀ ∈ P.direction := by
          have := hι huEq
          rwa [← this]
        have hvadd := AffineSubspace.vadd_mem_of_mem_direction hsub hx₀
        simpa [vadd_eq_add] using hvadd
    rw [hEq]
    exact polySet_comap ι hPolyE
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, inter_empty]
    exact polySet_empty

/-- Every convex cone in a finite-dimensional real inner product space whose two-dimensional
affine sections are all polyhedral sets is a polyhedral cone. -/
lemma polyCone_of_sections {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : Cone C)
    (hsec : ∀ P : AffineSubspace ℝ E, Module.finrank ℝ P.direction = 2 →
      PolySet (C ∩ (P : Set E))) : PolyCone C := by
  -- Step 1: Quotient out the lineality space `L = C ∩ (-C)` via orthogonal complement `W = Lᗮ`.
  let L : Submodule ℝ E :=
    { carrier := {x | x ∈ C ∧ -x ∈ C}
      zero_mem' := ⟨hC.1, by simpa using hC.1⟩
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        exact ⟨hC.2.1 x hx1 y hy1, by rw [neg_add]; exact hC.2.1 (-x) hx2 (-y) hy2⟩
      smul_mem' := by
        rintro c x ⟨hx1, hx2⟩
        by_cases hc : 0 ≤ c
        · exact ⟨hC.2.2 c hc x hx1, by rw [← smul_neg]; exact hC.2.2 c hc (-x) hx2⟩
        · have hnc : 0 ≤ -c := by linarith
          have h1 : c • x = (-c) • (-x) := by rw [neg_smul, smul_neg, neg_neg]
          have h2 : -(c • x) = (-c) • x := by rw [neg_smul]
          exact ⟨h1 ▸ hC.2.2 (-c) hnc (-x) hx2, h2 ▸ hC.2.2 (-c) hnc x hx1⟩ }
  let W : Submodule ℝ E := Lᗮ
  let C₀ : Set W := W.subtype ⁻¹' C
  have hC₀ : Cone C₀ :=
    ⟨hC.1, fun x hx y hy => hC.2.1 x.1 hx y.1 hy, fun c hc x hx => hC.2.2 c hc x.1 hx⟩
  have hC₀_pointed : ∀ w ∈ C₀, -w ∈ C₀ → w = 0 := by
    intro w hw hnw
    have hwL : (w : E) ∈ L := ⟨hw, hnw⟩
    have hinner : ⟪(w : E), (w : E)⟫ = 0 := w.2 (w : E) hwL
    exact Subtype.ext (inner_self_eq_zero.mp hinner)
  -- Step 2: Restrict `C₀` to its linear span `V = span ℝ C₀ ≤ W`.
  let V : Submodule ℝ W := Submodule.span ℝ C₀
  let C₁ : Set V := V.subtype ⁻¹' C₀
  have hC₁ : Cone C₁ :=
    ⟨hC₀.1, fun x hx y hy => hC₀.2.1 x.1 hx y.1 hy, fun c hc x hx => hC₀.2.2 c hc x.1 hx⟩
  have hC₁_pointed : ∀ v ∈ C₁, -v ∈ C₁ → v = 0 := fun v hv hnv =>
    Subtype.ext (hC₀_pointed v.1 hv hnv)
  have hC₁_span : Submodule.span ℝ C₁ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hvV : (v : W) ∈ Submodule.span ℝ C₀ := v.2
    have hmap : Submodule.span ℝ C₀ = (Submodule.span ℝ C₁).map V.subtype := by
      rw [Submodule.map_span]
      congr 1
      ext w
      simp only [mem_image, C₁, mem_preimage, Submodule.coe_subtype]
      constructor
      · intro hw; exact ⟨⟨w, Submodule.subset_span hw⟩, hw, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact hu
    rw [hmap] at hvV
    rcases hvV with ⟨u, hu, hEq⟩
    have huv : u = v := Subtype.ext hEq
    rwa [← huv]
  have hC₁_sec : ∀ P : AffineSubspace ℝ V, Module.finrank ℝ P.direction = 2 →
      PolySet (C₁ ∩ (P : Set V)) :=
    sections_comap_of_injective (W.subtype.comp V.subtype)
      (W.injective_subtype.comp V.injective_subtype) hsec
  have hC₁_poly : PolyCone C₁ :=
    polyCone_of_pointed_full hC₁ hC₁_pointed hC₁_span hC₁_sec
  -- Step 3: Lift `PolyCone C₁` from `V` to `W` via orthogonal projection onto `V`.
  have hC₀_poly : PolyCone C₀ := by
    let pV : W →ₗ[ℝ] V := (V.orthogonalProjectionOnto).toLinearMap
    have hEq : C₀ = (V : Set W) ∩ pV ⁻¹' C₁ := by
      ext w
      simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, C₁, Submodule.coe_subtype, pV,
        ContinuousLinearMap.coe_coe]
      constructor
      · intro hw
        have hwV : w ∈ V := Submodule.subset_span hw
        refine ⟨hwV, ?_⟩
        have hproj : ((V.orthogonalProjectionOnto w : V) : W) = w := by
          simpa using congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hwV⟩)
        simpa [hproj] using hw
      · rintro ⟨hwV, hmem⟩
        have hproj : ((V.orthogonalProjectionOnto w : V) : W) = w := by
          simpa using congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hwV⟩)
        simpa [hproj] using hmem
    rw [hEq]
    exact polyCone_inter (polyCone_submodule V) (polyCone_comap pV hC₁_poly)
  -- Step 4: Lift `PolyCone C₀` from `W = Lᗮ` to `E` via orthogonal projection onto `W`.
  let pW : E →ₗ[ℝ] W := (W.orthogonalProjectionOnto).toLinearMap
  have hC_eq : C = pW ⁻¹' C₀ := by
    ext x
    simp only [mem_preimage, C₀, Submodule.coe_subtype, pW, ContinuousLinearMap.coe_coe,
      Submodule.coe_orthogonalProjectionOnto_apply]
    have hdiffL : x - W.starProjection x ∈ L := by
      have horth : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hWW : Wᗮ = L := by simp [W]
      rwa [hWW] at horth
    constructor
    · intro hx
      have hEq : W.starProjection x = x + (-(x - W.starProjection x)) := by abel
      rw [hEq]
      exact hC.2.1 x hx _ hdiffL.2
    · intro hpx
      have hEq : x = W.starProjection x + (x - W.starProjection x) := by abel
      rw [hEq]
      exact hC.2.1 _ hpx _ hdiffL.1
  rw [hC_eq]
  exact polyCone_comap pW hC₀_poly

/-- Main theorem matching `the target statement`. -/
theorem main_proof :
    ∀ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))),
      OMA.S_mo_196467.IsConvexCone C →
      (OMA.S_mo_196467.IsPolyhedralCone C ↔
        ∀ (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))),
          Module.finrank ℝ P.direction = 2 →
          OMA.S_mo_196467.IsPolyhedralSet (C ∩ (P : Set (EuclideanSpace ℝ (Fin n))))) := by
  intro n C hC
  constructor
  · intro hPoly P _
    exact polyCone_imp_sections (V := EuclideanSpace ℝ (Fin n)) hPoly P
  · intro hsec
    exact polyCone_of_sections (E := EuclideanSpace ℝ (Fin n)) hC hsec

end MO196467

theorem OMA.solution : type_of% @OMA.S_mo_196467.main := MO196467.main_proof
