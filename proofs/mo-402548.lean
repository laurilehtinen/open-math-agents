import OMAStatements.S_mo_402548
import Mathlib

namespace MO402548

section SemiLocal

variable {L : Type} [Field L]
variable (R₁ R₂ : Subring L)

/-- Helper: in a subring of a field, a nonzero element with inverse in the subring is a unit. -/
lemma subring_isUnit_of_inv_mem {S : Subring L} {x : S} (hx0 : (x : L) ≠ 0) (hinv : (x : L)⁻¹ ∈ S) :
    IsUnit x := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨(x : L)⁻¹, hinv⟩, ?_⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ hx0

/-- Helper: in a subring of a field, a unit is nonzero and has its field inverse in the subring. -/
lemma subring_inv_mem_of_isUnit {S : Subring L} {x : S} (hu : IsUnit x) :
    (x : L) ≠ 0 ∧ (x : L)⁻¹ ∈ S := by
  rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
  have hxy : (x : L) * (y : L) = 1 := congrArg Subtype.val hy
  have hx0 : (x : L) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hinv : (x : L)⁻¹ = (y : L) := by
    rw [← mul_one (x : L)⁻¹, ← hxy, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  exact ⟨hx0, hinv ▸ y.2⟩

/-- Common denominator lemma on the left: every element of `R₁` can be cleared into `R₁ ⊓ R₂`
by multiplying by an element of `R₁ ⊓ R₂` outside `P`. -/
lemma exists_denom_left
    [IsLocalRing R₁]
    (hFrac₂ : ∀ z : L, ∃ a b : R₂, b ≠ 0 ∧ z = (a : L) / (b : L))
    (hFactor : ∀ z : L, z ≠ 0 →
      ∃ u v : L, u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u * v = z)
    (r : R₁) :
    ∃ d c : ↥(R₁ ⊓ R₂),
      Subring.inclusion inf_le_left d ∉ IsLocalRing.maximalIdeal R₁ ∧
      Subring.inclusion inf_le_left d * r = Subring.inclusion inf_le_left c := by
  rcases hFrac₂ (r : L) with ⟨a, b, hb0, hr⟩
  have hbL : (b : L) ≠ 0 := by
    intro h
    exact hb0 (Subtype.ext h)
  rcases hFactor (b : L) hbL with ⟨u, v, hu₁, hu₁_inv, hv₂, hv₂_inv, huv⟩
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at huv
    exact hbL huv.symm
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, mul_zero] at huv
    exact hbL huv.symm
  have hu₂ : u ∈ R₂ := by
    have heq : u = (b : L) * v⁻¹ := by
      rw [← huv, mul_assoc, mul_inv_cancel₀ hv0, mul_one]
    rw [heq]
    exact R₂.mul_mem b.2 hv₂_inv
  have hur₁ : u * (r : L) ∈ R₁ := R₁.mul_mem hu₁ r.2
  have hur₂ : u * (r : L) ∈ R₂ := by
    have heq : u * (r : L) = (a : L) * v⁻¹ := by
      rw [hr, ← huv]
      field_simp [hu0, hv0]
    rw [heq]
    exact R₂.mul_mem a.2 hv₂_inv
  refine ⟨⟨u, hu₁, hu₂⟩, ⟨u * (r : L), hur₁, hur₂⟩, ?_, ?_⟩
  · intro hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem (subring_isUnit_of_inv_mem (S := R₁) (x := ⟨u, hu₁⟩) hu0 hu₁_inv)
  · apply Subtype.ext
    rfl

/-- Symmetric common denominator lemma on the right. -/
lemma exists_denom_right
    [IsLocalRing R₂]
    (hFrac₁ : ∀ z : L, ∃ a b : R₁, b ≠ 0 ∧ z = (a : L) / (b : L))
    (hFactor : ∀ z : L, z ≠ 0 →
      ∃ u v : L, u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u * v = z)
    (r : R₂) :
    ∃ d c : ↥(R₁ ⊓ R₂),
      Subring.inclusion inf_le_right d ∉ IsLocalRing.maximalIdeal R₂ ∧
      Subring.inclusion inf_le_right d * r = Subring.inclusion inf_le_right c := by
  have hFactor' : ∀ z : L, z ≠ 0 →
      ∃ v u : L, v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v * u = z := by
    intro z hz
    rcases hFactor z hz with ⟨u, v, hu₁, hu₁_inv, hv₂, hv₂_inv, huv⟩
    exact ⟨v, u, hv₂, hv₂_inv, hu₁, hu₁_inv, by rw [mul_comm, huv]⟩
  rcases exists_denom_left R₂ R₁ hFrac₁ hFactor' r with ⟨d, c, hd, hdc⟩
  refine ⟨⟨d.1, d.2.2, d.2.1⟩, ⟨c.1, c.2.2, c.2.1⟩, hd, hdc⟩

/-- An element of `R₁ ⊓ R₂` outside both contracted maximal ideals is a unit in `R₁ ⊓ R₂`. -/
lemma isUnit_of_not_mem_comap
    [IsLocalRing R₁] [IsLocalRing R₂]
    {x : ↥(R₁ ⊓ R₂)}
    (hx₁ : Subring.inclusion inf_le_left x ∉ IsLocalRing.maximalIdeal R₁)
    (hx₂ : Subring.inclusion inf_le_right x ∉ IsLocalRing.maximalIdeal R₂) :
    IsUnit x := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx₁ hx₂
  have h₁ := subring_inv_mem_of_isUnit (S := R₁) hx₁
  have h₂ := subring_inv_mem_of_isUnit (S := R₂) hx₂
  exact subring_isUnit_of_inv_mem (S := R₁ ⊓ R₂) h₁.1 ⟨h₁.2, h₂.2⟩

/-- Two-ideal avoidance in `R₁ ⊓ R₂`: any ideal not contained in `P` and not contained in `Q`
must equal `⊤`. -/
lemma ideal_eq_top_of_not_le_comap
    [IsLocalRing R₁] [IsLocalRing R₂]
    {C : Ideal ↥(R₁ ⊓ R₂)}
    (h₁ : ¬ C ≤ Ideal.comap (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁))
      (IsLocalRing.maximalIdeal R₁))
    (h₂ : ¬ C ≤ Ideal.comap (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂))
      (IsLocalRing.maximalIdeal R₂)) :
    C = ⊤ := by
  let P : Ideal ↥(R₁ ⊓ R₂) :=
    Ideal.comap (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)) (IsLocalRing.maximalIdeal R₁)
  let Q : Ideal ↥(R₁ ⊓ R₂) :=
    Ideal.comap (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)) (IsLocalRing.maximalIdeal R₂)
  rw [SetLike.not_le_iff_exists] at h₁ h₂
  rcases h₁ with ⟨c₁, hc₁C, hc₁P⟩
  rcases h₂ with ⟨c₂, hc₂C, hc₂Q⟩
  by_cases hc₁Q : c₁ ∈ Q
  · by_cases hc₂P : c₂ ∈ P
    · have hc12P : c₁ + c₂ ∉ P := by
        intro hmem
        have : c₁ = (c₁ + c₂) - c₂ := by ring
        rw [this] at hc₁P
        exact hc₁P (P.sub_mem hmem hc₂P)
      have hc12Q : c₁ + c₂ ∉ Q := by
        intro hmem
        have : c₂ = (c₁ + c₂) - c₁ := by ring
        rw [this] at hc₂Q
        exact hc₂Q (Q.sub_mem hmem hc₁Q)
      exact Ideal.eq_top_of_isUnit_mem C (C.add_mem hc₁C hc₂C)
        (isUnit_of_not_mem_comap R₁ R₂ hc12P hc12Q)
    · exact Ideal.eq_top_of_isUnit_mem C hc₂C (isUnit_of_not_mem_comap R₁ R₂ hc₂P hc₂Q)
  · exact Ideal.eq_top_of_isUnit_mem C hc₁C (isUnit_of_not_mem_comap R₁ R₂ hc₁P hc₁Q)

/-- `R₁` is the localization of `R₁ ⊓ R₂` at `P = m₁ ∩ (R₁ ⊓ R₂)`. -/
lemma isLocalization_left
    [IsLocalRing R₁]
    (hFrac₂ : ∀ z : L, ∃ a b : R₂, b ≠ 0 ∧ z = (a : L) / (b : L))
    (hFactor : ∀ z : L, z ≠ 0 →
      ∃ u v : L, u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u * v = z) :
    let _ : Algebra ↥(R₁ ⊓ R₂) R₁ := (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)).toAlgebra
    IsLocalization.AtPrime R₁
      (Ideal.comap (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁))
        (IsLocalRing.maximalIdeal R₁)) := by
  let _ : Algebra ↥(R₁ ⊓ R₂) R₁ := (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁) y.1 ∉ IsLocalRing.maximalIdeal R₁ :=
      y.2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hy
    exact hy
  · intro r
    rcases exists_denom_left R₁ R₂ hFrac₂ hFactor r with ⟨d, c, hd, hdc⟩
    refine ⟨⟨c, ⟨d, hd⟩⟩, ?_⟩
    change r * Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁) d =
      Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁) c
    rw [mul_comm]
    exact hdc
  · intro x y hxy
    have hxy' : Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁) x =
        Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁) y := hxy
    have heq : x = y := Subring.inclusion_injective (inf_le_left : R₁ ⊓ R₂ ≤ R₁) hxy'
    refine ⟨1, ?_⟩
    rw [heq]

/-- `R₂` is the localization of `R₁ ⊓ R₂` at `Q = m₂ ∩ (R₁ ⊓ R₂)`. -/
lemma isLocalization_right
    [IsLocalRing R₂]
    (hFrac₁ : ∀ z : L, ∃ a b : R₁, b ≠ 0 ∧ z = (a : L) / (b : L))
    (hFactor : ∀ z : L, z ≠ 0 →
      ∃ u v : L, u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u * v = z) :
    let _ : Algebra ↥(R₁ ⊓ R₂) R₂ := (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)).toAlgebra
    IsLocalization.AtPrime R₂
      (Ideal.comap (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂))
        (IsLocalRing.maximalIdeal R₂)) := by
  let _ : Algebra ↥(R₁ ⊓ R₂) R₂ := (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂) y.1 ∉ IsLocalRing.maximalIdeal R₂ :=
      y.2
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hy
    exact hy
  · intro r
    rcases exists_denom_right R₁ R₂ hFrac₁ hFactor r with ⟨d, c, hd, hdc⟩
    refine ⟨⟨c, ⟨d, hd⟩⟩, ?_⟩
    change r * Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂) d =
      Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂) c
    rw [mul_comm]
    exact hdc
  · intro x y hxy
    have hxy' : Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂) x =
        Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂) y := hxy
    have heq : x = y := Subring.inclusion_injective (inf_le_right : R₁ ⊓ R₂ ≤ R₂) hxy'
    refine ⟨1, ?_⟩
    rw [heq]

/-- Helper: given an ideal `I` of `R` whose extension to a localization `S` at `M` is finitely
generated, there is a finite subset `T ⊆ I` whose span `J` satisfies `I.map = J.map`. -/
lemma exists_finset_subset_map_eq
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S]
    (I : Ideal R) (hfg : (Ideal.map (algebraMap R S) I).FG) :
    ∃ T : Finset R, (T : Set R) ⊆ I ∧
      Ideal.map (algebraMap R S) I ≤ Ideal.map (algebraMap R S) (Ideal.span (T : Set R)) := by
  rcases hfg with ⟨s, hs⟩
  have hmem : ∀ y : s, ∃ a : R, a ∈ I ∧ ∃ m : M, y.1 * algebraMap R S m.1 = algebraMap R S a := by
    intro y
    have hy : y.1 ∈ Ideal.map (algebraMap R S) I := by
      rw [← hs]
      exact Ideal.subset_span y.2
    rcases (IsLocalization.mem_map_algebraMap_iff M S).mp hy with ⟨⟨⟨a, haI⟩, m⟩, hEq⟩
    exact ⟨a, haI, m, hEq⟩
  choose f hfI hm hEq using hmem
  classical
  let T : Finset R := Finset.univ.image f
  refine ⟨T, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨y, _, rfl⟩
    exact hfI y
  · rw [← hs, Ideal.span_le]
    intro y hy
    let y' : s := ⟨y, hy⟩
    have hfa : f y' ∈ Ideal.span (T : Set R) :=
      Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ y')))
    have hunit : IsUnit (algebraMap R S (hm y').1) := IsLocalization.map_units S (hm y')
    rcases isUnit_iff_exists_inv.mp hunit with ⟨u, hu⟩
    have hy_eq : y = u * algebraMap R S (f y') := by
      calc
        y = y * (algebraMap R S (hm y').1 * u) := by rw [hu, mul_one]
        _ = (y * algebraMap R S (hm y').1) * u := by rw [mul_assoc]
        _ = algebraMap R S (f y') * u := by rw [hEq y']
        _ = u * algebraMap R S (f y') := mul_comm _ _
    rw [hy_eq]
    exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem (algebraMap R S) hfa)

/-- Master Semi-Local Intersection Theorem: under unit-product factorization `Lˣ = R₁ˣ · R₂ˣ`,
the intersection `R = R₁ ⊓ R₂` is a Noetherian domain, `P = m₁ ∩ R` and `Q = m₂ ∩ R` are primes
of heights `m₁.height` and `m₂.height`, and `P ⊓ Q` contains no nonzero prime ideal. -/
theorem semiLocal_intersection_counterexample
    [IsLocalRing R₁] [IsLocalRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂]
    (hFrac₁ : ∀ z : L, ∃ a b : R₁, b ≠ 0 ∧ z = (a : L) / (b : L))
    (hFrac₂ : ∀ z : L, ∃ a b : R₂, b ≠ 0 ∧ z = (a : L) / (b : L))
    (hFactor : ∀ z : L, z ≠ 0 →
      ∃ u v : L, u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u * v = z) :
    let R := ↥(R₁ ⊓ R₂)
    let P : Ideal R :=
      Ideal.comap (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)) (IsLocalRing.maximalIdeal R₁)
    let Q : Ideal R :=
      Ideal.comap (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)) (IsLocalRing.maximalIdeal R₂)
    IsNoetherianRing R ∧
    P.IsPrime ∧ Q.IsPrime ∧
    P.height = (IsLocalRing.maximalIdeal R₁).height ∧
    Q.height = (IsLocalRing.maximalIdeal R₂).height ∧
    ¬ ∃ 𝔮 : Ideal R, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮 ≤ P ⊓ Q := by
  intro R P Q
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap _
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
  have hLoc₁ := isLocalization_left R₁ R₂ hFrac₂ hFactor
  have hLoc₂ := isLocalization_right R₁ R₂ hFrac₁ hFactor
  have hNoeth : IsNoetherianRing R := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    have h₁ : ∃ T₁ : Finset R, (T₁ : Set R) ⊆ I ∧
        Ideal.map (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)) I ≤
          Ideal.map (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)) (Ideal.span (T₁ : Set R)) := by
      let _ : Algebra R R₁ := (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)).toAlgebra
      have _ : IsLocalization.AtPrime R₁ P := hLoc₁
      exact exists_finset_subset_map_eq P.primeCompl I (IsNoetherian.noetherian _)
    have h₂ : ∃ T₂ : Finset R, (T₂ : Set R) ⊆ I ∧
        Ideal.map (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)) I ≤
          Ideal.map (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂))
            (Ideal.span (T₂ : Set R)) := by
      let _ : Algebra R R₂ := (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)).toAlgebra
      have _ : IsLocalization.AtPrime R₂ Q := hLoc₂
      exact exists_finset_subset_map_eq Q.primeCompl I (IsNoetherian.noetherian _)
    rcases h₁ with ⟨T₁, hT₁I, hT₁map⟩
    rcases h₂ with ⟨T₂, hT₂I, hT₂map⟩
    classical
    let T : Finset R := T₁ ∪ T₂
    refine ⟨T, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro a ha
      rw [Finset.mem_coe, Finset.mem_union] at ha
      rcases ha with ha₁ | ha₂
      · exact hT₁I ha₁
      · exact hT₂I ha₂
    · intro x hxI
      let J : Ideal R := Ideal.span (T : Set R)
      let C : Ideal R := J.colon ({x} : Set R)
      have hC_not_P : ¬ C ≤ P := by
        let _ : Algebra R R₁ := (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)).toAlgebra
        have _ : IsLocalization.AtPrime R₁ P := hLoc₁
        have hx₁ : algebraMap R R₁ x ∈ Ideal.map (algebraMap R R₁) J := by
          have hsub : Ideal.span (T₁ : Set R) ≤ J :=
            Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left)
          exact Ideal.map_mono hsub (hT₁map (Ideal.mem_map_of_mem (algebraMap R R₁) hxI))
        rcases (IsLocalization.mem_map_algebraMap_iff P.primeCompl R₁).mp hx₁ with
          ⟨⟨⟨a, haJ⟩, s⟩, hEq⟩
        have hxs : s.1 * x = a := by
          apply Subring.inclusion_injective (inf_le_left : R₁ ⊓ R₂ ≤ R₁)
          rw [map_mul, mul_comm]
          exact hEq
        intro hle
        have hsC : s.1 ∈ C := by
          dsimp only [C]
          rw [Submodule.mem_colon_singleton]
          change s.1 * x ∈ J
          rw [hxs]
          exact haJ
        exact s.2 (hle hsC)
      have hC_not_Q : ¬ C ≤ Q := by
        let _ : Algebra R R₂ := (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)).toAlgebra
        have _ : IsLocalization.AtPrime R₂ Q := hLoc₂
        have hx₂ : algebraMap R R₂ x ∈ Ideal.map (algebraMap R R₂) J := by
          have hsub : Ideal.span (T₂ : Set R) ≤ J :=
            Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
          exact Ideal.map_mono hsub (hT₂map (Ideal.mem_map_of_mem (algebraMap R R₂) hxI))
        rcases (IsLocalization.mem_map_algebraMap_iff Q.primeCompl R₂).mp hx₂ with
          ⟨⟨⟨a, haJ⟩, s⟩, hEq⟩
        have hxs : s.1 * x = a := by
          apply Subring.inclusion_injective (inf_le_right : R₁ ⊓ R₂ ≤ R₂)
          rw [map_mul, mul_comm]
          exact hEq
        intro hle
        have hsC : s.1 ∈ C := by
          dsimp only [C]
          rw [Submodule.mem_colon_singleton]
          change s.1 * x ∈ J
          rw [hxs]
          exact haJ
        exact s.2 (hle hsC)
      have hC_top : C = ⊤ := ideal_eq_top_of_not_le_comap R₁ R₂ hC_not_P hC_not_Q
      have h1C : (1 : R) ∈ C := by
        rw [hC_top]
        trivial
      dsimp only [C] at h1C
      rw [Submodule.mem_colon_singleton] at h1C
      change (1 : R) * x ∈ J at h1C
      simpa using h1C
  have hP_height : P.height = (IsLocalRing.maximalIdeal R₁).height := by
    let _ : Algebra R R₁ := (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)).toAlgebra
    have _ : IsLocalization.AtPrime R₁ P := hLoc₁
    exact IsLocalization.height_under P.primeCompl (IsLocalRing.maximalIdeal R₁)
  have hQ_height : Q.height = (IsLocalRing.maximalIdeal R₂).height := by
    let _ : Algebra R R₂ := (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)).toAlgebra
    have _ : IsLocalization.AtPrime R₂ Q := hLoc₂
    exact IsLocalization.height_under Q.primeCompl (IsLocalRing.maximalIdeal R₂)
  have hNoPrime : ¬ ∃ 𝔮 : Ideal R, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮 ≤ P ⊓ Q := by
    rintro ⟨𝔮, h𝔮_prime, h𝔮_ne, h𝔮_le⟩
    have hex : ∃ a ∈ 𝔮, a ≠ 0 := by
      by_contra h
      push Not at h
      apply h𝔮_ne
      rw [eq_bot_iff]
      intro a ha
      rw [Ideal.mem_bot]
      exact h a ha
    rcases hex with ⟨a, ha𝔮, ha0⟩
    have haL : (a : L) ≠ 0 := by
      intro h
      exact ha0 (Subtype.ext h)
    rcases hFactor (a : L) haL with ⟨u, v, hu₁, hu₁_inv, hv₂, hv₂_inv, huv⟩
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_mul] at huv
      exact haL huv.symm
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, mul_zero] at huv
      exact haL huv.symm
    have hu₂ : u ∈ R₂ := by
      have heq : u = (a : L) * v⁻¹ := by
        rw [← huv, mul_assoc, mul_inv_cancel₀ hv0, mul_one]
      rw [heq]
      exact R₂.mul_mem a.2.2 hv₂_inv
    have hv₁ : v ∈ R₁ := by
      have heq : v = u⁻¹ * (a : L) := by
        rw [← huv, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      rw [heq]
      exact R₁.mul_mem hu₁_inv a.2.1
    let uR : R := ⟨u, hu₁, hu₂⟩
    let vR : R := ⟨v, hv₁, hv₂⟩
    have huR_not_P : uR ∉ P := by
      intro hmem
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
      exact hmem (subring_isUnit_of_inv_mem (S := R₁) (x := ⟨u, hu₁⟩) hu0 hu₁_inv)
    have hvR_not_Q : vR ∉ Q := by
      intro hmem
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
      exact hmem (subring_isUnit_of_inv_mem (S := R₂) (x := ⟨v, hv₂⟩) hv0 hv₂_inv)
    have hmul : uR * vR = a := Subtype.ext huv
    have hmem : uR * vR ∈ 𝔮 := hmul ▸ ha𝔮
    rcases h𝔮_prime.mem_or_mem hmem with hu𝔮 | hv𝔮
    · exact huR_not_P (h𝔮_le hu𝔮).1
    · exact hvR_not_Q (h𝔮_le hv𝔮).2
  exact ⟨hNoeth, hP_prime, hQ_prime, hP_height, hQ_height, hNoPrime⟩

end SemiLocal

abbrev A : Type := MvPolynomial ℕ ℚ
abbrev L : Type := FractionRing A
abbrev B : Type := MvPolynomial (Fin 2) L

/-- The `k`-th indeterminate in the ambient fraction field `L = Frac(ℚ[X₀, X₁, ...])`. -/
noncomputable def t (k : ℕ) : L :=
  algebraMap A L (MvPolynomial.X k)

/-- Splitting `ℕ` into the first two variables `Fin 2` and the remaining variables `ℕ`. -/
def natSplit : ℕ ≃ Fin 2 ⊕ ℕ where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | n + 2 => Sum.inr n
  invFun
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => 1
    | Sum.inr n => n + 2
  left_inv n := by
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | n
    · interval_cases i <;> rfl
    · rfl

/-- Algebra equivalence `ℚ[X₀, X₁, ...] ≃ₐ[ℚ] (ℚ[X₀, X₁, ...])[Y₀, Y₁]` separating `X₀, X₁`
from the remaining variables `X_{n+2}`. -/
noncomputable def splitEquiv : A ≃ₐ[ℚ] MvPolynomial (Fin 2) A :=
  (MvPolynomial.renameEquiv ℚ natSplit).trans (MvPolynomial.sumAlgEquiv ℚ (Fin 2) ℕ)

lemma splitEquiv_X_zero : splitEquiv (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 2) := by
  simp [splitEquiv, natSplit]

lemma splitEquiv_X_one : splitEquiv (MvPolynomial.X 1) = MvPolynomial.X (1 : Fin 2) := by
  simp [splitEquiv, natSplit]

lemma splitEquiv_X_add_two (n : ℕ) :
    splitEquiv (MvPolynomial.X (n + 2)) = MvPolynomial.C (MvPolynomial.X n) := by
  simp [splitEquiv, natSplit]

/-- Canonical ring embedding `A ↪ B = L[Y₀, Y₁]` sending `X₀, X₁ ↦ Y₀, Y₁` and
`X_{n+2} ↦ C (t n)`. -/
noncomputable def jHom : A →+* B :=
  (MvPolynomial.map (algebraMap A L)).comp splitEquiv.toAlgHom.toRingHom

lemma jHom_injective : Function.Injective jHom := by
  exact (MvPolynomial.map_injective (algebraMap A L) (IsFractionRing.injective A L)).comp
    splitEquiv.injective

lemma jHom_X_zero : jHom (MvPolynomial.X 0) = MvPolynomial.X (0 : Fin 2) := by
  simp [jHom, splitEquiv_X_zero]

lemma jHom_X_one : jHom (MvPolynomial.X 1) = MvPolynomial.X (1 : Fin 2) := by
  simp [jHom, splitEquiv_X_one]

/-- In `MvPolynomial (Fin 2) K`, the ideal `(X 0, X 1)` is exactly the kernel of `constantCoeff`. -/
lemma mem_span_X_fin2_iff {K : Type} [CommRing K] (g : MvPolynomial (Fin 2) K) :
    g ∈ Ideal.span ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
      Set (MvPolynomial (Fin 2) K)) ↔ MvPolynomial.constantCoeff g = 0 := by
  constructor
  · intro hg
    have hle : Ideal.span ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
        Set (MvPolynomial (Fin 2) K)) ≤ RingHom.ker MvPolynomial.constantCoeff := by
      rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl <;> simp
    exact hle hg
  · intro h0
    rw [MvPolynomial.as_sum g]
    refine Submodule.sum_mem _ ?_
    intro d hd
    have hd_ne : d ≠ 0 := by
      intro hdz
      rw [hdz] at hd
      rw [MvPolynomial.mem_support_iff] at hd
      exact hd (by simpa [MvPolynomial.constantCoeff_eq] using h0)
    have hex : ∃ i : Fin 2, d i ≠ 0 := by
      by_contra h
      push Not at h
      apply hd_ne
      ext i
      exact h i
    rcases hex with ⟨i, hi⟩
    have hdecomp : MvPolynomial.monomial d (g.coeff d) =
        MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (g.coeff d) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun e => MvPolynomial.monomial e (g.coeff d)) ?_
      ext k
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hk
      · subst hk
        omega
      · omega
    rw [hdecomp]
    have hXi : MvPolynomial.X i ∈ Ideal.span
        ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
          Set (MvPolynomial (Fin 2) K)) := by
      fin_cases i
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact Ideal.mul_mem_right _ _ hXi

/-- The maximal ideal `(Y₀, Y₁)` of `B = L[Y₀, Y₁]`. -/
noncomputable def q₀ : Ideal B :=
  Ideal.span ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} : Set B)

/-- The prime ideal `(X₀, X₁)` of `A = ℚ[X₀, X₁, ...]`. -/
noncomputable def p₀ : Ideal A :=
  Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set A)

lemma mem_q₀_iff (g : B) : g ∈ q₀ ↔ MvPolynomial.constantCoeff g = 0 :=
  mem_span_X_fin2_iff g

lemma q₀_eq_ker : q₀ = RingHom.ker (MvPolynomial.constantCoeff : B →+* L) := by
  ext g
  exact mem_q₀_iff g

instance q₀_isPrime : q₀.IsPrime := by
  rw [q₀_eq_ker]
  exact RingHom.ker_isPrime _

lemma p₀_eq_comap_q₀ : p₀ = Ideal.comap jHom q₀ := by
  apply le_antisymm
  · dsimp only [p₀]
    rw [Ideal.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, Ideal.mem_comap, jHom_X_zero]
      exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [SetLike.mem_coe, Ideal.mem_comap, jHom_X_one]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro f hf
    rw [Ideal.mem_comap, mem_q₀_iff] at hf
    have hc : MvPolynomial.constantCoeff (splitEquiv f) = 0 := by
      apply IsFractionRing.injective A L
      rw [map_zero]
      simpa [jHom, MvPolynomial.constantCoeff_map] using hf
    have hmem : splitEquiv f ∈ Ideal.span
        ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
          Set (MvPolynomial (Fin 2) A)) :=
      (mem_span_X_fin2_iff (splitEquiv f)).mpr hc
    have hmap : Ideal.map splitEquiv.symm.toAlgHom.toRingHom
        (Ideal.span ({MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)} :
          Set (MvPolynomial (Fin 2) A))) = p₀ := by
      rw [Ideal.map_span]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · left
          change splitEquiv.symm (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0
          rw [← splitEquiv_X_zero, AlgEquiv.symm_apply_apply]
        · right
          change splitEquiv.symm (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1
          rw [← splitEquiv_X_one, AlgEquiv.symm_apply_apply]
      · rintro (rfl | rfl)
        · refine ⟨MvPolynomial.X (0 : Fin 2), Or.inl rfl, ?_⟩
          change splitEquiv.symm (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0
          rw [← splitEquiv_X_zero, AlgEquiv.symm_apply_apply]
        · refine ⟨MvPolynomial.X (1 : Fin 2), Or.inr rfl, ?_⟩
          change splitEquiv.symm (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1
          rw [← splitEquiv_X_one, AlgEquiv.symm_apply_apply]
    rw [← hmap]
    have := Ideal.mem_map_of_mem splitEquiv.symm.toAlgHom.toRingHom hmem
    simpa using this

lemma mem_p₀_iff (f : A) : f ∈ p₀ ↔ jHom f ∈ q₀ := by
  rw [p₀_eq_comap_q₀, Ideal.mem_comap]

instance p₀_isPrime : p₀.IsPrime := by
  rw [p₀_eq_comap_q₀]
  exact Ideal.IsPrime.comap jHom

lemma X_not_mem_p₀ {k : ℕ} (hk : 2 ≤ k) : MvPolynomial.X k ∉ p₀ := by
  rw [p₀_eq_comap_q₀, Ideal.mem_comap, mem_q₀_iff]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hval : MvPolynomial.constantCoeff (jHom (MvPolynomial.X (n + 2))) =
      algebraMap A L (MvPolynomial.X n) := by
    simp [jHom, splitEquiv_X_add_two]
  rw [hval]
  intro h0
  have hx0 : (MvPolynomial.X n : A) = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero]
    exact h0
  exact MvPolynomial.X_ne_zero n hx0

/-- Embedding of `Localization.AtPrime p₀` into the fraction field `L`. -/
noncomputable def phi1 : Localization.AtPrime p₀ →+* L :=
  IsLocalization.lift (M := p₀.primeCompl) (g := algebraMap A L) fun y => by
    refine IsUnit.mk0 _ ?_
    intro h0
    have hy0 : y.1 = 0 := by
      apply IsFractionRing.injective A L
      rw [map_zero]
      exact h0
    exact y.2 (hy0 ▸ p₀.zero_mem)

lemma phi1_injective : Function.Injective phi1 := by
  rw [phi1, IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap A (Localization.AtPrime p₀)) :=
    IsLocalization.injective (Localization.AtPrime p₀) p₀.primeCompl_le_nonZeroDivisors
  have h2 : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  exact ⟨fun h => by rw [h1 h], fun h => by rw [h2 h]⟩

/-- Our 2-dimensional regular local base subring `R₁ = A_{p₀} ⊆ L`. -/
noncomputable def R₁ : Subring L :=
  phi1.range

/-- Equivalence `Localization.AtPrime p₀ ≃+* R₁`. -/
noncomputable def e1 : Localization.AtPrime p₀ ≃+* R₁ :=
  RingEquiv.ofBijective phi1.rangeRestrict
    ⟨fun _ _ h => phi1_injective (congrArg Subtype.val h), phi1.rangeRestrict_surjective⟩

/-- Denominator clearing: every polynomial in `B = L[Y₀, Y₁]` multiplies by some nonzero
constant `C (algebraMap A L d)` into the image of `jHom`. -/
lemma clear_denom (g : B) :
    ∃ d : A, d ≠ 0 ∧ ∃ f : A, MvPolynomial.C (algebraMap A L d) * g = jHom f := by
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rcases IsLocalization.surj (nonZeroDivisors A) c with ⟨⟨a, d⟩, hcd⟩
    have hd0 : d.1 ≠ 0 := nonZeroDivisors.ne_zero d.2
    refine ⟨d.1, hd0, splitEquiv.symm (MvPolynomial.monomial m a), ?_⟩
    have hmul : algebraMap A L d.1 * c = algebraMap A L a := by
      rw [mul_comm]
      exact hcd
    rw [MvPolynomial.C_mul_monomial, hmul]
    simp [jHom]
  | add g₁ g₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, f₁, hf₁⟩
    rcases ih₂ with ⟨d₂, hd₂, f₂, hf₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
      splitEquiv.symm (MvPolynomial.C d₂) * f₁ + splitEquiv.symm (MvPolynomial.C d₁) * f₂, ?_⟩
    have hjC : ∀ x : A, jHom (splitEquiv.symm (MvPolynomial.C x)) =
        MvPolynomial.C (algebraMap A L x) := by
      intro x
      simp [jHom]
    calc
      MvPolynomial.C (algebraMap A L (d₁ * d₂)) * (g₁ + g₂)
          = MvPolynomial.C (algebraMap A L d₂) * (MvPolynomial.C (algebraMap A L d₁) * g₁) +
            MvPolynomial.C (algebraMap A L d₁) * (MvPolynomial.C (algebraMap A L d₂) * g₂) := by
              simp only [map_mul]
              ring
      _ = MvPolynomial.C (algebraMap A L d₂) * jHom f₁ +
            MvPolynomial.C (algebraMap A L d₁) * jHom f₂ := by rw [hf₁, hf₂]
      _ = jHom (splitEquiv.symm (MvPolynomial.C d₂) * f₁ +
            splitEquiv.symm (MvPolynomial.C d₁) * f₂) := by
              rw [map_add, map_mul, map_mul, hjC, hjC]

/-- Ring homomorphism `Localization.AtPrime p₀ →+* Localization.AtPrime q₀` induced by `jHom`. -/
noncomputable def psiHom : Localization.AtPrime p₀ →+* Localization.AtPrime q₀ :=
  IsLocalization.lift (M := p₀.primeCompl)
    (g := (algebraMap B (Localization.AtPrime q₀)).comp jHom) fun y => by
      have hjy : jHom y.1 ∈ q₀.primeCompl := by
        intro hmem
        exact y.2 ((mem_p₀_iff y.1).mpr hmem)
      exact IsLocalization.map_units (Localization.AtPrime q₀) ⟨jHom y.1, hjy⟩

lemma psiHom_bijective : Function.Bijective psiHom := by
  constructor
  · rw [psiHom, IsLocalization.lift_injective_iff]
    intro x y
    have h1 : Function.Injective (algebraMap A (Localization.AtPrime p₀)) :=
      IsLocalization.injective (Localization.AtPrime p₀) p₀.primeCompl_le_nonZeroDivisors
    have h2 : Function.Injective ((algebraMap B (Localization.AtPrime q₀)).comp jHom) :=
      (IsLocalization.injective (Localization.AtPrime q₀) q₀.primeCompl_le_nonZeroDivisors).comp
        jHom_injective
    exact ⟨fun h => by rw [h1 h], fun h => by rw [h2 h]⟩
  · intro z
    rcases IsLocalization.mk'_surjective q₀.primeCompl z with ⟨⟨g, s⟩, rfl⟩
    rcases clear_denom g with ⟨d₁, hd₁, f₁, hf₁⟩
    rcases clear_denom s.1 with ⟨d₂, hd₂, f₂, hf₂⟩
    let c₁ : A := splitEquiv.symm (MvPolynomial.C d₁)
    let c₂ : A := splitEquiv.symm (MvPolynomial.C d₂)
    have hjC : ∀ x : A, jHom (splitEquiv.symm (MvPolynomial.C x)) =
        MvPolynomial.C (algebraMap A L x) := fun x => by simp [jHom]
    have hc₁_not_p₀ : c₁ ∉ p₀ := by
      rw [p₀_eq_comap_q₀, Ideal.mem_comap, mem_q₀_iff, hjC, MvPolynomial.constantCoeff_C]
      intro h0
      exact hd₁ (by apply IsFractionRing.injective A L; rw [map_zero]; exact h0)
    have hf₂_not_p₀ : f₂ ∉ p₀ := by
      rw [p₀_eq_comap_q₀, Ideal.mem_comap, mem_q₀_iff, ← hf₂, map_mul,
        MvPolynomial.constantCoeff_C]
      have hs0 : MvPolynomial.constantCoeff s.1 ≠ 0 := by
        intro h0
        exact s.2 ((mem_q₀_iff s.1).mpr h0)
      have hd₂L : algebraMap A L d₂ ≠ 0 := by
        intro h0
        exact hd₂ (by apply IsFractionRing.injective A L; rw [map_zero]; exact h0)
      exact mul_ne_zero hd₂L hs0
    have hden_not_p₀ : f₂ * c₁ ∈ p₀.primeCompl :=
      p₀.primeCompl.mul_mem hf₂_not_p₀ hc₁_not_p₀
    refine ⟨IsLocalization.mk' (Localization.AtPrime p₀) (f₁ * c₂) ⟨f₂ * c₁, hden_not_p₀⟩, ?_⟩
    have hunit : IsUnit (algebraMap B (Localization.AtPrime q₀) (jHom (f₂ * c₁))) := by
      have hmem : jHom (f₂ * c₁) ∈ q₀.primeCompl := by
        intro h
        have hden : f₂ * c₁ ∉ p₀ := hden_not_p₀
        rw [p₀_eq_comap_q₀] at hden
        exact hden h
      exact IsLocalization.map_units (Localization.AtPrime q₀) ⟨jHom (f₂ * c₁), hmem⟩
    have hunit_s : IsUnit (algebraMap B (Localization.AtPrime q₀) s.1) :=
      IsLocalization.map_units (Localization.AtPrime q₀) s
    apply hunit.mul_right_cancel
    apply hunit_s.mul_right_cancel
    have hleft : psiHom (IsLocalization.mk' (Localization.AtPrime p₀) (f₁ * c₂)
          ⟨f₂ * c₁, hden_not_p₀⟩) *
        algebraMap B (Localization.AtPrime q₀) (jHom (f₂ * c₁)) =
        algebraMap B (Localization.AtPrime q₀) (jHom (f₁ * c₂)) := by
      have hspec : IsLocalization.mk' (Localization.AtPrime p₀) (f₁ * c₂)
            ⟨f₂ * c₁, hden_not_p₀⟩ *
          algebraMap A (Localization.AtPrime p₀) (f₂ * c₁) =
          algebraMap A (Localization.AtPrime p₀) (f₁ * c₂) :=
        IsLocalization.mk'_spec (Localization.AtPrime p₀) (f₁ * c₂) ⟨f₂ * c₁, hden_not_p₀⟩
      have hmap := congrArg psiHom hspec
      rw [map_mul] at hmap
      simpa [psiHom, IsLocalization.lift_eq] using hmap
    have hright : IsLocalization.mk' (Localization.AtPrime q₀) g s *
        algebraMap B (Localization.AtPrime q₀) s.1 =
        algebraMap B (Localization.AtPrime q₀) g :=
      IsLocalization.mk'_spec (Localization.AtPrime q₀) g s
    dsimp only
    calc
      psiHom (IsLocalization.mk' (Localization.AtPrime p₀) (f₁ * c₂) ⟨f₂ * c₁, hden_not_p₀⟩) *
          algebraMap B (Localization.AtPrime q₀) (jHom (f₂ * c₁)) *
          algebraMap B (Localization.AtPrime q₀) s.1
          = algebraMap B (Localization.AtPrime q₀) (jHom (f₁ * c₂)) *
              algebraMap B (Localization.AtPrime q₀) s.1 := by rw [hleft]
      _ = algebraMap B (Localization.AtPrime q₀) (jHom (f₁ * c₂) * s.1) := by rw [← map_mul]
      _ = algebraMap B (Localization.AtPrime q₀) (g * jHom (f₂ * c₁)) := by
            congr 1
            rw [map_mul, map_mul, hjC, hjC, ← hf₁, ← hf₂]
            ring
      _ = algebraMap B (Localization.AtPrime q₀) g *
            algebraMap B (Localization.AtPrime q₀) (jHom (f₂ * c₁)) := by rw [map_mul]
      _ = (IsLocalization.mk' (Localization.AtPrime q₀) g s *
            algebraMap B (Localization.AtPrime q₀) s.1) *
            algebraMap B (Localization.AtPrime q₀) (jHom (f₂ * c₁)) := by rw [hright]
      _ = IsLocalization.mk' (Localization.AtPrime q₀) g s *
            algebraMap B (Localization.AtPrime q₀) (jHom (f₂ * c₁)) *
            algebraMap B (Localization.AtPrime q₀) s.1 := by ring

/-- Ring isomorphism `R₁ ≃+* Localization.AtPrime q₀` identifying `R₁` with the localization
of `L[Y₀, Y₁]` at `(Y₀, Y₁)`. -/
noncomputable def isoLoc : R₁ ≃+* Localization.AtPrime q₀ :=
  e1.symm.trans (RingEquiv.ofBijective psiHom psiHom_bijective)

instance R₁_isLocalRing : IsLocalRing R₁ :=
  IsLocalRing.of_surjective' (R := Localization.AtPrime q₀)
    isoLoc.symm.toRingHom isoLoc.symm.surjective

instance R₁_isNoetherianRing : IsNoetherianRing R₁ := by
  have _ : IsNoetherianRing (Localization.AtPrime q₀) :=
    IsLocalization.isNoetherianRing q₀.primeCompl (Localization.AtPrime q₀)
      (MvPolynomial.isNoetherianRing (R := L) (σ := Fin 2))
  exact isNoetherianRing_of_ringEquiv (Localization.AtPrime q₀) isoLoc.symm

/-- The ideal `(Y₀)` in `B = L[Y₀, Y₁]` is prime and strictly between `⊥` and `q₀`. -/
lemma q₀_height_eq_two : q₀.height = 2 := by
  apply le_antisymm
  · have hle : (q₀.height : WithBot ℕ∞) ≤ ringKrullDim B :=
      Ideal.height_le_ringKrullDim_of_isPrime
    have hdim : ringKrullDim B = 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField L)]
      simp
    rw [hdim] at hle
    exact WithBot.coe_le_coe.mp hle
  · let π0 : B →+* Polynomial L :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
    let p1 : Ideal B := RingHom.ker π0
    have hp1_prime : p1.IsPrime := RingHom.ker_isPrime π0
    have hbot_lt : (⊥ : Ideal B) < p1 := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      have hX0 : MvPolynomial.X (0 : Fin 2) ∈ p1 := by
        simp [p1, π0]
      rw [hbot, Ideal.mem_bot] at hX0
      exact MvPolynomial.X_ne_zero (0 : Fin 2) hX0
    have hp1_lt : p1 < q₀ := by
      have hc : ∀ g : B, (π0 g).coeff 0 = MvPolynomial.constantCoeff g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c => simp [π0]
        | add g₁ g₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X g i ih =>
          fin_cases i
          · simp [π0]
          · simp [π0]
      refine lt_of_le_of_ne ?_ ?_
      · intro g hg
        rw [mem_q₀_iff]
        have h0 : π0 g = 0 := hg
        rw [← hc g, h0, Polynomial.coeff_zero]
      · intro heq
        have hX1 : MvPolynomial.X (1 : Fin 2) ∈ p1 := by
          rw [heq]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        simp [p1, π0] at hX1
    have h1 : (⊥ : Ideal B).height + 1 ≤ p1.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hbot_lt
    have h2 : p1.height + 1 ≤ q₀.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hp1_lt
    rw [Ideal.height_bot] at h1
    calc
      (2 : ℕ∞) = 0 + 1 + 1 := by rfl
      _ ≤ p1.height + 1 := by gcongr
      _ ≤ q₀.height := h2

lemma R₁_maximalIdeal_height : (IsLocalRing.maximalIdeal R₁).height = 2 := by
  have h1 : ((IsLocalRing.maximalIdeal R₁).height : WithBot ℕ∞) = ringKrullDim R₁ :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
  have h2 : ringKrullDim R₁ = ringKrullDim (Localization.AtPrime q₀) :=
    RingEquiv.ringKrullDim isoLoc
  have h3 : ringKrullDim (Localization.AtPrime q₀) = (q₀.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height q₀ (Localization.AtPrime q₀)
  have hEq : ((IsLocalRing.maximalIdeal R₁).height : WithBot ℕ∞) = (q₀.height : WithBot ℕ∞) :=
    h1.trans (h2.trans h3)
  rw [WithBot.coe_injective hEq, q₀_height_eq_two]

lemma R₁_frac (z : L) : ∃ a b : R₁, b ≠ 0 ∧ z = (a : L) / (b : L) := by
  rcases IsLocalization.surj (nonZeroDivisors A) z with ⟨⟨a, b⟩, hzb⟩
  have ha : algebraMap A L a ∈ R₁ :=
    RingHom.mem_range.mpr
      ⟨algebraMap A (Localization.AtPrime p₀) a, by simp [phi1, IsLocalization.lift_eq]⟩
  have hb : algebraMap A L b.1 ∈ R₁ :=
    RingHom.mem_range.mpr
      ⟨algebraMap A (Localization.AtPrime p₀) b.1, by simp [phi1, IsLocalization.lift_eq]⟩
  have hbL : algebraMap A L b.1 ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero b.2 (by apply IsFractionRing.injective A L; rw [map_zero]; exact h0)
  refine ⟨⟨algebraMap A L a, ha⟩, ⟨algebraMap A L b.1, hb⟩, ?_, ?_⟩
  · intro h0
    exact hbL (congrArg Subtype.val h0)
  · exact eq_div_of_mul_eq hbL hzb

lemma t_mem_R₁_unit {k : ℕ} (hk : 2 ≤ k) : t k ∈ R₁ ∧ (t k)⁻¹ ∈ R₁ := by
  have hnot : MvPolynomial.X k ∈ p₀.primeCompl := X_not_mem_p₀ hk
  constructor
  · exact RingHom.mem_range.mpr
      ⟨algebraMap A (Localization.AtPrime p₀) (MvPolynomial.X k),
        by simp [t, phi1, IsLocalization.lift_eq]⟩
  · refine RingHom.mem_range.mpr
      ⟨IsLocalization.mk' (Localization.AtPrime p₀) 1 ⟨MvPolynomial.X k, hnot⟩, ?_⟩
    have hspec : IsLocalization.mk' (Localization.AtPrime p₀) 1 ⟨MvPolynomial.X k, hnot⟩ *
        algebraMap A (Localization.AtPrime p₀) (MvPolynomial.X k) = 1 := by
      have := IsLocalization.mk'_spec (Localization.AtPrime p₀) 1 ⟨MvPolynomial.X k, hnot⟩
      rw [map_one] at this
      exact this
    have hmap := congrArg phi1 hspec
    rw [map_mul, map_one] at hmap
    have htk_eq : phi1 (algebraMap A (Localization.AtPrime p₀) (MvPolynomial.X k)) = t k := by
      simp [t, phi1, IsLocalization.lift_eq]
    rw [htk_eq] at hmap
    exact eq_inv_of_mul_eq_one_left hmap

section FiniteVarFields

abbrev P (N : ℕ) : Type := MvPolynomial (Fin N) ℚ
abbrev F (N : ℕ) : Type := FractionRing (P N)

/-- Inclusion `ℚ[X_0, ..., X_{N-1}] →+* ℚ[X_0, ..., X_{M-1}]` for `N ≤ M`. -/
noncomputable def incPoly {N M : ℕ} (h : N ≤ M) : P N →+* P M :=
  (MvPolynomial.rename (Fin.castLE h)).toRingHom

lemma incPoly_injective {N M : ℕ} (h : N ≤ M) : Function.Injective (incPoly h) :=
  MvPolynomial.rename_injective (Fin.castLE h) (Fin.castLE_injective h)

/-- Inclusion `F N →+* F M` of finite-variable rational function fields for `N ≤ M`. -/
noncomputable def inc {N M : ℕ} (h : N ≤ M) : F N →+* F M :=
  IsLocalization.lift (M := nonZeroDivisors (P N))
    (g := (algebraMap (P M) (F M)).comp (incPoly h)) fun y => by
      refine IsUnit.mk0 _ ?_
      intro h0
      have hy0 : y.1 = 0 := by
        apply incPoly_injective h
        rw [map_zero]
        apply IsFractionRing.injective (P M) (F M)
        rw [map_zero]
        exact h0
      exact nonZeroDivisors.ne_zero y.2 hy0

lemma inc_algebraMap {N M : ℕ} (h : N ≤ M) (p : P N) :
    inc h (algebraMap (P N) (F N) p) = algebraMap (P M) (F M) (incPoly h p) :=
  IsLocalization.lift_eq _ p

lemma inc_injective {N M : ℕ} (h : N ≤ M) : Function.Injective (inc h) := by
  rw [inc, IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap (P N) (F N)) := IsFractionRing.injective (P N) (F N)
  have h2 : Function.Injective ((algebraMap (P M) (F M)).comp (incPoly h)) :=
    (IsFractionRing.injective (P M) (F M)).comp (incPoly_injective h)
  exact ⟨fun hEq => by rw [h1 hEq], fun hEq => by rw [h2 hEq]⟩

lemma inc_refl (N : ℕ) (x : F N) : inc (le_refl N) x = x := by
  have hEq : inc (le_refl N) = RingHom.id (F N) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (P N))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, RingHom.id_apply, inc_algebraMap, incPoly,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    congr 1
    have hfn : (Fin.castLE (le_refl N) : Fin N → Fin N) = id := by
      funext i
      rfl
    rw [hfn, MvPolynomial.rename_id]
    rfl
  exact RingHom.congr_fun hEq x

lemma inc_comp {N M K : ℕ} (h₁ : N ≤ M) (h₂ : M ≤ K) (x : F N) :
    inc h₂ (inc h₁ x) = inc (h₁.trans h₂) x := by
  have hEq : (inc h₂).comp (inc h₁) = inc (h₁.trans h₂) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (P N))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, inc_algebraMap, incPoly, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    congr 1
    rw [MvPolynomial.rename_rename]
    rfl
  exact RingHom.congr_fun hEq x

/-- Embedding `ℚ[X_0, ..., X_{N-1}] →+* ℚ[X_0, X_1, ...]`. -/
noncomputable def embPoly (N : ℕ) : P N →+* A :=
  (MvPolynomial.rename (Fin.val : Fin N → ℕ)).toRingHom

lemma embPoly_injective (N : ℕ) : Function.Injective (embPoly N) :=
  MvPolynomial.rename_injective (Fin.val : Fin N → ℕ) Fin.val_injective

/-- Embedding `F N →+* L` of the `N`-variable rational function field into `L`. -/
noncomputable def emb (N : ℕ) : F N →+* L :=
  IsLocalization.lift (M := nonZeroDivisors (P N))
    (g := (algebraMap A L).comp (embPoly N)) fun y => by
      refine IsUnit.mk0 _ ?_
      intro h0
      have hy0 : y.1 = 0 := by
        apply embPoly_injective N
        rw [map_zero]
        apply IsFractionRing.injective A L
        rw [map_zero]
        exact h0
      exact nonZeroDivisors.ne_zero y.2 hy0

lemma emb_algebraMap (N : ℕ) (p : P N) :
    emb N (algebraMap (P N) (F N) p) = algebraMap A L (embPoly N p) :=
  IsLocalization.lift_eq _ p

lemma emb_injective (N : ℕ) : Function.Injective (emb N) := by
  rw [emb, IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap (P N) (F N)) := IsFractionRing.injective (P N) (F N)
  have h2 : Function.Injective ((algebraMap A L).comp (embPoly N)) :=
    (IsFractionRing.injective A L).comp (embPoly_injective N)
  exact ⟨fun hEq => by rw [h1 hEq], fun hEq => by rw [h2 hEq]⟩

lemma emb_inc {N M : ℕ} (h : N ≤ M) (x : F N) : emb M (inc h x) = emb N x := by
  have hEq : (emb M).comp (inc h) = emb N := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (P N))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, inc_algebraMap, emb_algebraMap, incPoly, embPoly,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    congr 1
    rw [MvPolynomial.rename_rename]
    rfl
  exact RingHom.congr_fun hEq x

lemma emb_X (N : ℕ) (i : Fin N) :
    emb N (algebraMap (P N) (F N) (MvPolynomial.X i)) = t i.val := by
  rw [emb_algebraMap]
  simp [embPoly, t]

/-- Truncation `A →+* P N` keeping variables `< N` and killing variables `≥ N`. -/
noncomputable def truncPoly (N : ℕ) : A →+* P N :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun k => if hk : k < N then MvPolynomial.X ⟨k, hk⟩ else 0)

lemma embPoly_truncPoly {N : ℕ} {f : A} (hf : ∀ d ∈ f.support, ∀ k ∈ d.support, k < N) :
    embPoly N (truncPoly N f) = f := by
  conv_rhs => rw [MvPolynomial.as_sum f]
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul]
  unfold Finsupp.prod
  rw [map_prod, map_prod]
  congr 1
  · simp [truncPoly, embPoly]
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hkN : k < N := hf d hd k hk
    rw [map_pow, map_pow]
    congr 1
    simp [truncPoly, embPoly, hkN]

/-- Every element of `L` lies in the image of `emb N` for some `N : ℕ`. -/
lemma exists_mem_emb (z : L) : ∃ N : ℕ, ∃ y : F N, emb N y = z := by
  classical
  rcases IsLocalization.surj (nonZeroDivisors A) z with ⟨⟨a, b⟩, hzb⟩
  let maxA : ℕ := a.support.sup fun d => d.support.sup id
  let maxB : ℕ := b.1.support.sup fun d => d.support.sup id
  let N : ℕ := max maxA maxB + 1
  have haN : ∀ d ∈ a.support, ∀ k ∈ d.support, k < N := by
    intro d hd k hk
    have h1 : k ≤ d.support.sup id := Finset.le_sup (f := id) hk
    have h2 : d.support.sup id ≤ maxA :=
      Finset.le_sup (f := fun d : ℕ →₀ ℕ => d.support.sup id) hd
    omega
  have hbN : ∀ d ∈ b.1.support, ∀ k ∈ d.support, k < N := by
    intro d hd k hk
    have h1 : k ≤ d.support.sup id := Finset.le_sup (f := id) hk
    have h2 : d.support.sup id ≤ maxB :=
      Finset.le_sup (f := fun d : ℕ →₀ ℕ => d.support.sup id) hd
    omega
  have ha_eq : embPoly N (truncPoly N a) = a := embPoly_truncPoly haN
  have hb_eq : embPoly N (truncPoly N b.1) = b.1 := embPoly_truncPoly hbN
  have htb_ne : truncPoly N b.1 ≠ 0 := by
    intro h0
    have : b.1 = 0 := by
      rw [← hb_eq, h0, map_zero]
    exact nonZeroDivisors.ne_zero b.2 this
  let bSub : nonZeroDivisors (P N) := ⟨truncPoly N b.1, mem_nonZeroDivisors_of_ne_zero htb_ne⟩
  let y : F N := IsLocalization.mk' (F N) (truncPoly N a) bSub
  refine ⟨N, y, ?_⟩
  have hspec : y * algebraMap (P N) (F N) bSub.1 = algebraMap (P N) (F N) (truncPoly N a) :=
    IsLocalization.mk'_spec (F N) (truncPoly N a) bSub
  have hmap := congrArg (emb N) hspec
  rw [map_mul, emb_algebraMap, emb_algebraMap, hb_eq, ha_eq] at hmap
  have hbL : algebraMap A L b.1 ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero b.2
      (by apply IsFractionRing.injective A L; rw [map_zero]; exact h0)
  exact mul_right_cancel₀ hbL (hmap.trans hzb.symm)

end FiniteVarFields

section StepIso

/-- Equivalence `Fin (N + 1) ≃ Option (Fin N)` placing `Fin.last N` at `none`. -/
def finLastEquiv (N : ℕ) : Fin (N + 1) ≃ Option (Fin N) where
  toFun i := if h : i.val < N then some ⟨i.val, h⟩ else none
  invFun
    | some j => j.castSucc
    | none => Fin.last N
  left_inv i := by
    dsimp only
    split_ifs with h
    · ext
      rfl
    · ext
      simp only [Fin.val_last]
      omega
  right_inv x := by
    cases x with
    | none => simp
    | some j =>
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]

/-- Algebra isomorphism `P (N + 1) ≃ₐ[ℚ] Polynomial (P N)` making `X (Fin.last N)` the
univariate indeterminate `Polynomial.X`. -/
noncomputable def stepEquivPoly (N : ℕ) : P (N + 1) ≃ₐ[ℚ] Polynomial (P N) :=
  (MvPolynomial.renameEquiv ℚ (finLastEquiv N)).trans (MvPolynomial.optionEquivLeft ℚ (Fin N))

lemma stepEquivPoly_X_castSucc (N : ℕ) (i : Fin N) :
    stepEquivPoly N (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [stepEquivPoly, finLastEquiv]

lemma stepEquivPoly_X_last (N : ℕ) :
    stepEquivPoly N (MvPolynomial.X (Fin.last N)) = Polynomial.X := by
  simp [stepEquivPoly, finLastEquiv]

lemma stepEquivPoly_incPoly (N : ℕ) (p : P N) :
    stepEquivPoly N (incPoly (Nat.le_succ N) p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    have h1 : incPoly (Nat.le_succ N) (MvPolynomial.C q) = MvPolynomial.C q := by
      simp [incPoly]
    rw [h1]
    simp [stepEquivPoly]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p i ih =>
    have hXi : incPoly (Nat.le_succ N) (MvPolynomial.X i) = MvPolynomial.X i.castSucc := by
      simp [incPoly]
      rfl
    rw [map_mul, map_mul, hXi, ih, stepEquivPoly_X_castSucc, map_mul]

/-- Embedding `P (N + 1) →+* Polynomial (F N)`. -/
noncomputable def kHom (N : ℕ) : P (N + 1) →+* Polynomial (F N) :=
  (Polynomial.mapRingHom (algebraMap (P N) (F N))).comp (stepEquivPoly N).toAlgHom.toRingHom

lemma kHom_injective (N : ℕ) : Function.Injective (kHom N) :=
  (Polynomial.map_injective (algebraMap (P N) (F N)) (IsFractionRing.injective (P N) (F N))).comp
    (stepEquivPoly N).injective

lemma clear_poly_denom (N : ℕ) (g : Polynomial (F N)) :
    ∃ d : P N, d ≠ 0 ∧ ∃ f : P (N + 1),
      Polynomial.C (algebraMap (P N) (F N) d) * g = kHom N f := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, f₁, hf₁⟩
    rcases ih₂ with ⟨d₂, hd₂, f₂, hf₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
      (stepEquivPoly N).symm (Polynomial.C d₂) * f₁ +
        (stepEquivPoly N).symm (Polynomial.C d₁) * f₂, ?_⟩
    have hkC : ∀ x : P N, kHom N ((stepEquivPoly N).symm (Polynomial.C x)) =
        Polynomial.C (algebraMap (P N) (F N) x) := by
      intro x
      simp [kHom]
    calc
      Polynomial.C (algebraMap (P N) (F N) (d₁ * d₂)) * (g₁ + g₂)
          = Polynomial.C (algebraMap (P N) (F N) d₂) *
              (Polynomial.C (algebraMap (P N) (F N) d₁) * g₁) +
            Polynomial.C (algebraMap (P N) (F N) d₁) *
              (Polynomial.C (algebraMap (P N) (F N) d₂) * g₂) := by
                simp only [map_mul]
                ring
      _ = Polynomial.C (algebraMap (P N) (F N) d₂) * kHom N f₁ +
            Polynomial.C (algebraMap (P N) (F N) d₁) * kHom N f₂ := by rw [hf₁, hf₂]
      _ = kHom N ((stepEquivPoly N).symm (Polynomial.C d₂) * f₁ +
            (stepEquivPoly N).symm (Polynomial.C d₁) * f₂) := by
              rw [map_add, map_mul, map_mul, hkC, hkC]
  | monomial n c =>
    rcases IsLocalization.surj (nonZeroDivisors (P N)) c with ⟨⟨a, d⟩, hcd⟩
    have hd0 : d.1 ≠ 0 := nonZeroDivisors.ne_zero d.2
    refine ⟨d.1, hd0, (stepEquivPoly N).symm (Polynomial.monomial n a), ?_⟩
    have hmul : algebraMap (P N) (F N) d.1 * c = algebraMap (P N) (F N) a := by
      rw [mul_comm]
      exact hcd
    rw [Polynomial.C_mul_monomial, hmul]
    simp [kHom]

/-- Ring homomorphism `F (N + 1) →+* FractionRing (Polynomial (F N))`. -/
noncomputable def stepIsoHom (N : ℕ) : F (N + 1) →+* FractionRing (Polynomial (F N)) :=
  IsLocalization.lift (M := nonZeroDivisors (P (N + 1)))
    (g := (algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))).comp (kHom N))
    fun y => by
      refine IsUnit.mk0 _ ?_
      intro h0
      have hy0 : y.1 = 0 := by
        apply kHom_injective N
        rw [map_zero]
        apply IsFractionRing.injective (Polynomial (F N)) (FractionRing (Polynomial (F N)))
        rw [map_zero]
        exact h0
      exact nonZeroDivisors.ne_zero y.2 hy0

lemma stepIsoHom_bijective (N : ℕ) : Function.Bijective (stepIsoHom N) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (P (N + 1))) x with ⟨⟨p, s⟩, rfl⟩
    have hspec := IsLocalization.mk'_spec (F (N + 1)) p s
    have hmap := congrArg (stepIsoHom N) hspec
    rw [map_mul, hx, zero_mul, stepIsoHom, IsLocalization.lift_eq] at hmap
    have hp0 : p = 0 := by
      apply kHom_injective N
      rw [map_zero]
      apply IsFractionRing.injective (Polynomial (F N)) (FractionRing (Polynomial (F N)))
      rw [map_zero]
      exact hmap.symm
    dsimp only
    rw [hp0, IsLocalization.mk'_zero]
  · intro z
    rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (F N))) z with
      ⟨⟨g, s⟩, rfl⟩
    rcases clear_poly_denom N g with ⟨d₁, hd₁, f₁, hf₁⟩
    rcases clear_poly_denom N s.1 with ⟨d₂, hd₂, f₂, hf₂⟩
    let c₁ : P (N + 1) := (stepEquivPoly N).symm (Polynomial.C d₁)
    let c₂ : P (N + 1) := (stepEquivPoly N).symm (Polynomial.C d₂)
    have hkC : ∀ x : P N, kHom N ((stepEquivPoly N).symm (Polynomial.C x)) =
        Polynomial.C (algebraMap (P N) (F N) x) := fun x => by simp [kHom]
    have hc₁_ne : c₁ ≠ 0 := by
      intro h0
      have h1 : kHom N c₁ = 0 := by rw [h0, map_zero]
      rw [hkC] at h1
      have h2 : algebraMap (P N) (F N) d₁ = 0 := Polynomial.C_eq_zero.mp h1
      exact hd₁ (by apply IsFractionRing.injective (P N) (F N); rw [map_zero]; exact h2)
    have hf₂_ne : f₂ ≠ 0 := by
      intro h0
      have h1 : Polynomial.C (algebraMap (P N) (F N) d₂) * s.1 = 0 := by
        rw [hf₂, h0, map_zero]
      have hd₂_ne : Polynomial.C (algebraMap (P N) (F N) d₂) ≠ 0 := by
        intro hc0
        have h2 : algebraMap (P N) (F N) d₂ = 0 := Polynomial.C_eq_zero.mp hc0
        exact hd₂ (by apply IsFractionRing.injective (P N) (F N); rw [map_zero]; exact h2)
      rcases mul_eq_zero.mp h1 with h | h
      · exact hd₂_ne h
      · exact nonZeroDivisors.ne_zero s.2 h
    let den : nonZeroDivisors (P (N + 1)) :=
      ⟨f₂ * c₁, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hf₂_ne hc₁_ne)⟩
    refine ⟨IsLocalization.mk' (F (N + 1)) (f₁ * c₂) den, ?_⟩
    have hunit : IsUnit (algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))
        (kHom N (f₂ * c₁))) := by
      refine IsUnit.mk0 _ ?_
      intro h0
      have hk0 : kHom N (f₂ * c₁) = 0 := by
        apply IsFractionRing.injective (Polynomial (F N)) (FractionRing (Polynomial (F N)))
        rw [map_zero]
        exact h0
      exact mul_ne_zero hf₂_ne hc₁_ne (by apply kHom_injective N; rw [map_zero]; exact hk0)
    have hunit_s : IsUnit (algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) s.1) :=
      IsLocalization.map_units (FractionRing (Polynomial (F N))) s
    apply hunit.mul_right_cancel
    apply hunit_s.mul_right_cancel
    have hleft : stepIsoHom N (IsLocalization.mk' (F (N + 1)) (f₁ * c₂) den) *
        algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (kHom N (f₂ * c₁)) =
        algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (kHom N (f₁ * c₂)) := by
      have hspec : IsLocalization.mk' (F (N + 1)) (f₁ * c₂) den *
          algebraMap (P (N + 1)) (F (N + 1)) (f₂ * c₁) =
          algebraMap (P (N + 1)) (F (N + 1)) (f₁ * c₂) :=
        IsLocalization.mk'_spec (F (N + 1)) (f₁ * c₂) den
      have hmap := congrArg (stepIsoHom N) hspec
      rw [map_mul, stepIsoHom, IsLocalization.lift_eq, IsLocalization.lift_eq] at hmap
      exact hmap
    have hright : IsLocalization.mk' (FractionRing (Polynomial (F N))) g s *
        algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) s.1 =
        algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) g :=
      IsLocalization.mk'_spec (FractionRing (Polynomial (F N))) g s
    dsimp only
    calc
      stepIsoHom N (IsLocalization.mk' (F (N + 1)) (f₁ * c₂) den) *
          algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (kHom N (f₂ * c₁)) *
          algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) s.1
          = algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (kHom N (f₁ * c₂)) *
              algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) s.1 := by rw [hleft]
      _ = algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))
            (kHom N (f₁ * c₂) * s.1) := by rw [← map_mul]
      _ = algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))
            (g * kHom N (f₂ * c₁)) := by
              congr 1
              rw [map_mul, map_mul, hkC, hkC, ← hf₁, ← hf₂]
              ring
      _ = algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) g *
            algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))
              (kHom N (f₂ * c₁)) := by rw [map_mul]
      _ = (IsLocalization.mk' (FractionRing (Polynomial (F N))) g s *
            algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) s.1) *
            algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))
              (kHom N (f₂ * c₁)) := by rw [hright]
      _ = IsLocalization.mk' (FractionRing (Polynomial (F N))) g s *
            algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (kHom N (f₂ * c₁)) *
            algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) s.1 := by ring

/-- Ring isomorphism `F (N + 1) ≃+* FractionRing (Polynomial (F N))`. -/
noncomputable def stepIso (N : ℕ) : F (N + 1) ≃+* FractionRing (Polynomial (F N)) :=
  RingEquiv.ofBijective (stepIsoHom N) (stepIsoHom_bijective N)

lemma stepIso_algebraMap (N : ℕ) (p : P (N + 1)) :
    stepIso N (algebraMap (P (N + 1)) (F (N + 1)) p) =
      algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (kHom N p) := by
  change stepIsoHom N (algebraMap (P (N + 1)) (F (N + 1)) p) = _
  exact IsLocalization.lift_eq _ p

lemma stepIso_inc (N : ℕ) (x : F N) :
    stepIso N (inc (Nat.le_succ N) x) =
      algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) (Polynomial.C x) := by
  have hEq : (stepIso N).toRingHom.comp (inc (Nat.le_succ N)) =
      (algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N)))).comp Polynomial.C := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (P N))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      inc_algebraMap, stepIso_algebraMap]
    congr 1
    simp [kHom, stepEquivPoly_incPoly]
  exact RingHom.congr_fun hEq x

lemma stepIso_X_last (N : ℕ) :
    stepIso N (algebraMap (P (N + 1)) (F (N + 1)) (MvPolynomial.X (Fin.last N))) =
      algebraMap (Polynomial (F N)) (FractionRing (Polynomial (F N))) Polynomial.X := by
  rw [stepIso_algebraMap]
  congr 1
  simp [kHom, stepEquivPoly_X_last]

end StepIso

section PolyFracAutos

variable {K : Type} [Field K]

/-- Lift `α : K ≃+* K` to an endomorphism of `FractionRing (Polynomial K)` fixing `X`. -/
noncomputable def liftIdHom (α : K ≃+* K) :
    FractionRing (Polynomial K) →+* FractionRing (Polynomial K) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K))
    (g := (algebraMap (Polynomial K) (FractionRing (Polynomial K))).comp
      (Polynomial.mapRingHom α.toRingHom)) fun y => by
        refine IsUnit.mk0 _ ?_
        intro h0
        have hy0 : y.1 = 0 := by
          apply Polynomial.map_injective α.toRingHom α.injective
          rw [Polynomial.map_zero]
          apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
          rw [map_zero]
          exact h0
        exact nonZeroDivisors.ne_zero y.2 hy0

lemma liftIdHom_comp (α β : K ≃+* K) :
    (liftIdHom α).comp (liftIdHom β) = liftIdHom (β.trans α) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext'
  · ext k
    simp [liftIdHom, IsLocalization.lift_eq]
  · simp [liftIdHom, IsLocalization.lift_eq]

lemma liftIdHom_refl : liftIdHom (RingEquiv.refl K) = RingHom.id (FractionRing (Polynomial K)) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext'
  · ext k
    simp [liftIdHom]
  · simp [liftIdHom]

/-- Automorphism of `FractionRing (Polynomial K)` extending `α : K ≃+* K` and fixing `X`. -/
noncomputable def polyFracExtendId (α : K ≃+* K) :
    FractionRing (Polynomial K) ≃+* FractionRing (Polynomial K) where
  toFun := liftIdHom α
  invFun := liftIdHom α.symm
  left_inv x := by
    have h : (liftIdHom α.symm).comp (liftIdHom α) = RingHom.id (FractionRing (Polynomial K)) := by
      rw [liftIdHom_comp, RingEquiv.self_trans_symm, liftIdHom_refl]
    exact RingHom.congr_fun h x
  right_inv x := by
    have h : (liftIdHom α).comp (liftIdHom α.symm) = RingHom.id (FractionRing (Polynomial K)) := by
      rw [liftIdHom_comp, RingEquiv.symm_trans_self, liftIdHom_refl]
    exact RingHom.congr_fun h x
  map_mul' := (liftIdHom α).map_mul
  map_add' := (liftIdHom α).map_add

lemma polyFracExtendId_C (α : K ≃+* K) (k : K) :
    polyFracExtendId α (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C k)) =
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (α k)) := by
  change liftIdHom α _ = _
  simp [liftIdHom, IsLocalization.lift_eq]

/-- Ring hom `Polynomial K →+* FractionRing (Polynomial K)` sending `C k ↦ C (α k)` and
`X ↦ X⁻¹ * C c`. -/
noncomputable def evalInvertHom (α : K ≃+* K) (c : K) :
    Polynomial K →+* FractionRing (Polynomial K) :=
  Polynomial.eval₂RingHom
    ((algebraMap (Polynomial K) (FractionRing (Polynomial K))).comp
      (Polynomial.C.comp α.toRingHom))
    ((algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)⁻¹ *
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c))

lemma evalInvertHom_injective (α : K ≃+* K) {c : K} (hc : c ≠ 0) :
    Function.Injective (evalInvertHom α c) := by
  rw [injective_iff_map_eq_zero]
  intro p hp0
  by_contra hp
  let d : ℕ := p.natDegree
  let XF : FractionRing (Polynomial K) :=
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X
  have hXF0 : XF ≠ 0 := by
    intro h0
    exact Polynomial.X_ne_zero
      (by apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
          rw [map_zero]; exact h0)
  let q : Polynomial K :=
    ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (α (p.coeff i) * c ^ i) * Polynomial.X ^ (d - i)
  have hq_alg : algebraMap (Polynomial K) (FractionRing (Polynomial K)) q =
      XF ^ d * evalInvertHom α c p := by
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm : evalInvertHom α c (Polynomial.C (p.coeff i) * Polynomial.X ^ i) =
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (α (p.coeff i))) *
          (XF⁻¹ * algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c)) ^ i := by
      simp [evalInvertHom, XF]
    rw [hterm, mul_pow, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hpow : XF ^ d * (XF⁻¹) ^ i = XF ^ (d - i) := by
      have hsplit : XF ^ d = XF ^ (d - i) * XF ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hXF0, one_pow, mul_one]
    calc
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (α (p.coeff i))) *
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) ^ i *
          XF ^ (d - i)
          = algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (α (p.coeff i))) *
              algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) ^ i *
              (XF ^ d * (XF⁻¹) ^ i) := by rw [hpow]
      _ = XF ^ d *
            (algebraMap (Polynomial K) (FractionRing (Polynomial K))
                (Polynomial.C (α (p.coeff i))) *
              ((XF⁻¹) ^ i *
                algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) ^ i)) := by
            ring
  have hq0 : q = 0 := by
    apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
    rw [map_zero, hq_alg, hp0, mul_zero]
  have hcoeff0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
  have hqcoeff : q.coeff 0 = α (p.coeff d) * c ^ d := by
    dsimp only [q]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero]
    · intro i hi hid
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : d - i ≠ 0 := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hsub.symm, mul_zero]
    · intro hd_not
      exact False.elim (hd_not (Finset.mem_range.mpr (Nat.lt_succ_self d)))
  rw [hqcoeff] at hcoeff0
  rcases mul_eq_zero.mp hcoeff0 with hlead | hcpow
  · have hpd0 : p.coeff d = 0 := by
      apply α.injective
      rw [map_zero]
      exact hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hp hpd0
  · exact pow_ne_zero d hc hcpow

/-- Lift `evalInvertHom α c` to `FractionRing (Polynomial K)`. -/
noncomputable def liftInvertHom (α : K ≃+* K) {c : K} (hc : c ≠ 0) :
    FractionRing (Polynomial K) →+* FractionRing (Polynomial K) :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K))
    (g := evalInvertHom α c) fun y => by
      refine IsUnit.mk0 _ ?_
      intro h0
      have hy0 : y.1 = 0 := by
        apply evalInvertHom_injective α hc
        rw [map_zero]
        exact h0
      exact nonZeroDivisors.ne_zero y.2 hy0

lemma liftInvertHom_comp_inv (α : K ≃+* K) {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hcc' : α.symm c = c') :
    (liftInvertHom α.symm hc').comp (liftInvertHom α hc) =
      RingHom.id (FractionRing (Polynomial K)) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext'
  · ext k
    simp [liftInvertHom, evalInvertHom, IsLocalization.lift_eq]
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    have hstep1 : liftInvertHom α hc
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X) =
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)⁻¹ *
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) := by
      simp [liftInvertHom, evalInvertHom, IsLocalization.lift_eq]
    have hX : liftInvertHom α.symm hc'
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X) =
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)⁻¹ *
          algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c') := by
      simp [liftInvertHom, evalInvertHom, IsLocalization.lift_eq]
    have hC : liftInvertHom α.symm hc'
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c)) =
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c') := by
      simp [liftInvertHom, evalInvertHom, IsLocalization.lift_eq, hcc']
    rw [hstep1, map_mul, map_inv₀, hX, hC]
    have hCc0 : algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c') ≠ 0 := by
      intro h0
      have h1 : Polynomial.C c' = 0 := by
        apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
        rw [map_zero]
        exact h0
      exact hc' (Polynomial.C_eq_zero.mp h1)
    rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hCc0, mul_one]

/-- Automorphism of `FractionRing (Polynomial K)` extending `α : K ≃+* K` and sending
`X ↦ X⁻¹ * C c`. -/
noncomputable def polyFracExtendInvert (α : K ≃+* K) (c : K) (hc : c ≠ 0) :
    FractionRing (Polynomial K) ≃+* FractionRing (Polynomial K) :=
  let hc' : α.symm c ≠ 0 := by
    intro h0
    exact hc (by rw [← α.apply_symm_apply c, h0, map_zero])
  { toFun := liftInvertHom α hc
    invFun := liftInvertHom α.symm hc'
    left_inv := fun x => RingHom.congr_fun (liftInvertHom_comp_inv α hc hc' rfl) x
    right_inv := fun x => by
      have hcomp : (liftInvertHom α hc).comp (liftInvertHom α.symm hc') =
          RingHom.id (FractionRing (Polynomial K)) := by
        simpa only [RingEquiv.symm_symm] using
          liftInvertHom_comp_inv α.symm hc' hc (α.apply_symm_apply c)
      exact RingHom.congr_fun hcomp x
    map_mul' := (liftInvertHom α hc).map_mul
    map_add' := (liftInvertHom α hc).map_add }

lemma polyFracExtendInvert_C (α : K ≃+* K) (c : K) (hc : c ≠ 0) (k : K) :
    polyFracExtendInvert α c hc
      (algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C k)) =
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (α k)) := by
  change liftInvertHom α hc _ = _
  simp [liftInvertHom, evalInvertHom, IsLocalization.lift_eq]

lemma polyFracExtendInvert_X (α : K ≃+* K) (c : K) (hc : c ≠ 0) :
    polyFracExtendInvert α c hc
      (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X) =
      (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)⁻¹ *
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) := by
  change liftInvertHom α hc _ = _
  simp [liftInvertHom, evalInvertHom, IsLocalization.lift_eq]

end PolyFracAutos

section StepExtensions

/-- Extend `α : F N ≃+* F N` to `F (N + 1) ≃+* F (N + 1)` fixing `X_N`. -/
noncomputable def extendId (N : ℕ) (α : F N ≃+* F N) : F (N + 1) ≃+* F (N + 1) :=
  (stepIso N).trans ((polyFracExtendId α).trans (stepIso N).symm)

lemma extendId_inc (N : ℕ) (α : F N ≃+* F N) (x : F N) :
    extendId N α (inc (Nat.le_succ N) x) = inc (Nat.le_succ N) (α x) := by
  apply (stepIso N).injective
  simp only [extendId, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, stepIso_inc,
    polyFracExtendId_C]

/-- Extend `α : F N ≃+* F N` to `F (N + 1) ≃+* F (N + 1)` sending `X_N ↦ X_N⁻¹ * c`. -/
noncomputable def extendInvert (N : ℕ) (α : F N ≃+* F N) (c : F N) (hc : c ≠ 0) :
    F (N + 1) ≃+* F (N + 1) :=
  (stepIso N).trans ((polyFracExtendInvert α c hc).trans (stepIso N).symm)

lemma extendInvert_inc (N : ℕ) (α : F N ≃+* F N) (c : F N) (hc : c ≠ 0) (x : F N) :
    extendInvert N α c hc (inc (Nat.le_succ N) x) = inc (Nat.le_succ N) (α x) := by
  apply (stepIso N).injective
  simp only [extendInvert, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, stepIso_inc,
    polyFracExtendInvert_C]

lemma extendInvert_X_last (N : ℕ) (α : F N ≃+* F N) (c : F N) (hc : c ≠ 0) :
    extendInvert N α c hc (algebraMap (P (N + 1)) (F (N + 1)) (MvPolynomial.X (Fin.last N))) =
      (algebraMap (P (N + 1)) (F (N + 1)) (MvPolynomial.X (Fin.last N)))⁻¹ *
        inc (Nat.le_succ N) c := by
  apply (stepIso N).injective
  simp only [extendInvert, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, stepIso_X_last,
    polyFracExtendInvert_X, map_mul, map_inv₀, stepIso_inc]

/-- Iterated identity extension from `F N` to `F (N + k)`. -/
noncomputable def extendIdMany (N : ℕ) : (k : ℕ) → (F N ≃+* F N) → (F (N + k) ≃+* F (N + k))
  | 0, α => α
  | k + 1, α => extendId (N + k) (extendIdMany N k α)

lemma extendIdMany_inc (N : ℕ) (k : ℕ) (α : F N ≃+* F N) (x : F N) :
    extendIdMany N k α (inc (Nat.le_add_right N k) x) = inc (Nat.le_add_right N k) (α x) := by
  induction k with
  | zero =>
    simp only [extendIdMany, Nat.add_zero, inc_refl]
  | succ k ih =>
    simp only [extendIdMany]
    rw [← inc_comp (Nat.le_add_right N k) (Nat.le_succ (N + k)),
      extendId_inc, ih, inc_comp]

end StepExtensions

section ColimitAuto

lemma countable_L : Countable L := by
  have _ : Countable A := by
    refine Function.Injective.countable
      (f := fun p : A => Finsupp.onFinset p.support p.coeff
        (fun d hd => MvPolynomial.mem_support_iff.mpr hd)) ?_
    intro p₁ p₂ h
    ext d
    have := congrArg (fun g : (ℕ →₀ ℕ) →₀ ℚ => g d) h
    simpa using this
  have _ : Countable (A × nonZeroDivisors A) := inferInstance
  have hsurj : Function.Surjective (fun p : A × nonZeroDivisors A =>
      IsLocalization.mk' L p.1 p.2) := by
    intro z
    exact IsLocalization.mk'_surjective (nonZeroDivisors A) z
  exact Function.Surjective.countable hsurj

/-- Surjective enumeration of all nonzero elements of `L`. -/
noncomputable def enumZ : ℕ → {z : L // z ≠ 0} :=
  letI : Countable L := countable_L
  letI : Countable {z : L // z ≠ 0} := inferInstance
  letI : Nonempty {z : L // z ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  Classical.choose (exists_surjective_nat {z : L // z ≠ 0})

lemma enumZ_surjective : Function.Surjective enumZ := by
  have _ : Countable L := countable_L
  have _ : Countable {z : L // z ≠ 0} := inferInstance
  have _ : Nonempty {z : L // z ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  exact Classical.choose_spec (exists_surjective_nat {z : L // z ≠ 0})

/-- Chosen finite-variable index `N₀` and preimage `y₀ : F N₀` for `enumZ n`. -/
noncomputable def enumIdx (n : ℕ) : ℕ :=
  Classical.choose (exists_mem_emb (enumZ n).1)

noncomputable def enumPre (n : ℕ) : F (enumIdx n) :=
  Classical.choose (Classical.choose_spec (exists_mem_emb (enumZ n).1))

lemma emb_enumPre (n : ℕ) : emb (enumIdx n) (enumPre n) = (enumZ n).1 :=
  Classical.choose_spec (Classical.choose_spec (exists_mem_emb (enumZ n).1))

/-- Sequence of variable counts `stageM n` for the inductive automorphism construction. -/
noncomputable def stageM : ℕ → ℕ
  | 0 => 2
  | n + 1 => stageM n + enumIdx n + 1

lemma stageM_succ_ge (n : ℕ) : stageM n + 1 ≤ stageM (n + 1) := by
  change stageM n + 1 ≤ stageM n + enumIdx n + 1
  omega

lemma stageM_mono : Monotone stageM := by
  intro n m hnm
  induction hnm with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep := stageM_succ_ge m
    rw [Nat.succ_eq_add_one]
    omega

lemma stageM_ge_add_two (n : ℕ) : n + 2 ≤ stageM n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hstep := stageM_succ_ge n
    omega

/-- Nonzero witness element in `F (stageM n + enumIdx n)` representing `enumZ n`. -/
noncomputable def stageC (n : ℕ) : F (stageM n + enumIdx n) :=
  inc (Nat.le_add_left (enumIdx n) (stageM n)) (enumPre n)

lemma stageC_ne_zero (n : ℕ) : stageC n ≠ 0 := by
  intro h0
  have h1 : emb (stageM n + enumIdx n) (stageC n) = 0 := by rw [h0, map_zero]
  rw [stageC, emb_inc, emb_enumPre] at h1
  exact (enumZ n).2 h1

/-- Recursive construction of automorphisms `stageAuto n : F (stageM n) ≃+* F (stageM n)`. -/
noncomputable def stageAuto : (n : ℕ) → F (stageM n) ≃+* F (stageM n)
  | 0 => RingEquiv.refl (F 2)
  | n + 1 =>
    extendInvert (stageM n + enumIdx n)
      (extendIdMany (stageM n) (enumIdx n) (stageAuto n))
      (stageC n) (stageC_ne_zero n)

lemma stage_compat_succ (n : ℕ) (x : F (stageM n)) :
    stageAuto (n + 1) (inc (stageM_mono (Nat.le_succ n)) x) =
      inc (stageM_mono (Nat.le_succ n)) (stageAuto n x) := by
  have hle1 : stageM n ≤ stageM n + enumIdx n := Nat.le_add_right (stageM n) (enumIdx n)
  have hle2 : stageM n + enumIdx n ≤ stageM n + enumIdx n + 1 :=
    Nat.le_succ (stageM n + enumIdx n)
  change extendInvert (stageM n + enumIdx n)
      (extendIdMany (stageM n) (enumIdx n) (stageAuto n)) (stageC n) (stageC_ne_zero n)
      (inc (hle1.trans hle2) x) = inc (hle1.trans hle2) (stageAuto n x)
  rw [← inc_comp hle1 hle2, extendInvert_inc, extendIdMany_inc, inc_comp]

lemma stage_compat {n m : ℕ} (h : n ≤ m) (x : F (stageM n)) :
    stageAuto m (inc (stageM_mono h) x) = inc (stageM_mono h) (stageAuto n x) := by
  induction h with
  | refl =>
    simp only [inc_refl]
  | @step m hnm ih =>
    rw [← inc_comp (stageM_mono hnm) (stageM_mono (Nat.le_succ m)),
      stage_compat_succ, ih, inc_comp]

lemma stage_compat_symm {n m : ℕ} (h : n ≤ m) (y : F (stageM n)) :
    (stageAuto m).symm (inc (stageM_mono h) y) = inc (stageM_mono h) ((stageAuto n).symm y) := by
  apply (stageAuto m).injective
  rw [RingEquiv.apply_symm_apply, stage_compat h, RingEquiv.apply_symm_apply]

/-- Every element of `L` lies in the image of `emb (stageM n)` for some `n : ℕ`. -/
lemma exists_stage_emb (z : L) : ∃ n : ℕ, ∃ y : F (stageM n), emb (stageM n) y = z := by
  rcases exists_mem_emb z with ⟨N, y, hy⟩
  have hle : N ≤ stageM N := by
    have := stageM_ge_add_two N
    omega
  refine ⟨N, inc hle y, ?_⟩
  rw [emb_inc, hy]

/-- Chosen stage index and preimage for any `z : L`. -/
noncomputable def stageIdx (z : L) : ℕ :=
  Classical.choose (exists_stage_emb z)

noncomputable def stagePre (z : L) : F (stageM (stageIdx z)) :=
  Classical.choose (Classical.choose_spec (exists_stage_emb z))

lemma emb_stagePre (z : L) : emb (stageM (stageIdx z)) (stagePre z) = z :=
  Classical.choose_spec (Classical.choose_spec (exists_stage_emb z))

/-- Forward map of the colimit automorphism `Φ : L ≃+* L`. -/
noncomputable def phiFun (z : L) : L :=
  emb (stageM (stageIdx z)) (stageAuto (stageIdx z) (stagePre z))

/-- Inverse map of the colimit automorphism `Φ : L ≃+* L`. -/
noncomputable def phiInv (z : L) : L :=
  emb (stageM (stageIdx z)) ((stageAuto (stageIdx z)).symm (stagePre z))

lemma phiFun_emb (n : ℕ) (y : F (stageM n)) :
    phiFun (emb (stageM n) y) = emb (stageM n) (stageAuto n y) := by
  let z := emb (stageM n) y
  let n' := stageIdx z
  let y' := stagePre z
  have hy' : emb (stageM n') y' = emb (stageM n) y := emb_stagePre z
  let k := max n n'
  have hnk : n ≤ k := le_max_left n n'
  have hn'k : n' ≤ k := le_max_right n n'
  have hEq_k : inc (stageM_mono hn'k) y' = inc (stageM_mono hnk) y := by
    apply emb_injective (stageM k)
    rw [emb_inc, emb_inc, hy']
  change emb (stageM n') (stageAuto n' y') = emb (stageM n) (stageAuto n y)
  calc
    emb (stageM n') (stageAuto n' y')
        = emb (stageM k) (inc (stageM_mono hn'k) (stageAuto n' y')) := (emb_inc _ _).symm
    _ = emb (stageM k) (stageAuto k (inc (stageM_mono hn'k) y')) := by rw [stage_compat hn'k]
    _ = emb (stageM k) (stageAuto k (inc (stageM_mono hnk) y)) := by rw [hEq_k]
    _ = emb (stageM k) (inc (stageM_mono hnk) (stageAuto n y)) := by rw [stage_compat hnk]
    _ = emb (stageM n) (stageAuto n y) := emb_inc _ _

lemma phiInv_emb (n : ℕ) (y : F (stageM n)) :
    phiInv (emb (stageM n) y) = emb (stageM n) ((stageAuto n).symm y) := by
  let z := emb (stageM n) y
  let n' := stageIdx z
  let y' := stagePre z
  have hy' : emb (stageM n') y' = emb (stageM n) y := emb_stagePre z
  let k := max n n'
  have hnk : n ≤ k := le_max_left n n'
  have hn'k : n' ≤ k := le_max_right n n'
  have hEq_k : inc (stageM_mono hn'k) y' = inc (stageM_mono hnk) y := by
    apply emb_injective (stageM k)
    rw [emb_inc, emb_inc, hy']
  change emb (stageM n') ((stageAuto n').symm y') = emb (stageM n) ((stageAuto n).symm y)
  calc
    emb (stageM n') ((stageAuto n').symm y')
        = emb (stageM k) (inc (stageM_mono hn'k) ((stageAuto n').symm y')) := (emb_inc _ _).symm
    _ = emb (stageM k) ((stageAuto k).symm (inc (stageM_mono hn'k) y')) := by
          rw [stage_compat_symm hn'k]
    _ = emb (stageM k) ((stageAuto k).symm (inc (stageM_mono hnk) y)) := by rw [hEq_k]
    _ = emb (stageM k) (inc (stageM_mono hnk) ((stageAuto n).symm y)) := by
          rw [stage_compat_symm hnk]
    _ = emb (stageM n) ((stageAuto n).symm y) := emb_inc _ _

/-- The colimit field automorphism `Φ : L ≃+* L`. -/
noncomputable def Phi : L ≃+* L where
  toFun := phiFun
  invFun := phiInv
  left_inv z := by
    rcases exists_stage_emb z with ⟨n, y, rfl⟩
    rw [phiFun_emb, phiInv_emb, RingEquiv.symm_apply_apply]
  right_inv z := by
    rcases exists_stage_emb z with ⟨n, y, rfl⟩
    rw [phiInv_emb, phiFun_emb, RingEquiv.apply_symm_apply]
  map_mul' z₁ z₂ := by
    rcases exists_stage_emb z₁ with ⟨n₁, y₁, rfl⟩
    rcases exists_stage_emb z₂ with ⟨n₂, y₂, rfl⟩
    let k := max n₁ n₂
    have h₁ : emb (stageM n₁) y₁ = emb (stageM k) (inc (stageM_mono (le_max_left n₁ n₂)) y₁) :=
      (emb_inc _ _).symm
    have h₂ : emb (stageM n₂) y₂ = emb (stageM k) (inc (stageM_mono (le_max_right n₁ n₂)) y₂) :=
      (emb_inc _ _).symm
    rw [h₁, h₂, ← map_mul, phiFun_emb, phiFun_emb, phiFun_emb, map_mul, map_mul]
  map_add' z₁ z₂ := by
    rcases exists_stage_emb z₁ with ⟨n₁, y₁, rfl⟩
    rcases exists_stage_emb z₂ with ⟨n₂, y₂, rfl⟩
    let k := max n₁ n₂
    have h₁ : emb (stageM n₁) y₁ = emb (stageM k) (inc (stageM_mono (le_max_left n₁ n₂)) y₁) :=
      (emb_inc _ _).symm
    have h₂ : emb (stageM n₂) y₂ = emb (stageM k) (inc (stageM_mono (le_max_right n₁ n₂)) y₂) :=
      (emb_inc _ _).symm
    rw [h₁, h₂, ← map_add, phiFun_emb, phiFun_emb, phiFun_emb, map_add, map_add]

/-- Action of `Φ` on the witness indeterminate at stage `n`:
`Φ (t M') = (t M')⁻¹ * (enumZ n).1`. -/
lemma Phi_witness (n : ℕ) :
    let M' := stageM n + enumIdx n
    2 ≤ M' ∧ Phi (t M') = (t M')⁻¹ * (enumZ n).1 := by
  intro M'
  refine ⟨by have := stageM_ge_add_two n; omega, ?_⟩
  let xLast : F (M' + 1) :=
    algebraMap (P (M' + 1)) (F (M' + 1)) (MvPolynomial.X (Fin.last M'))
  have hemb_x : emb (M' + 1) xLast = t M' := by
    simpa [xLast] using emb_X (M' + 1) (Fin.last M')
  have hauto : stageAuto (n + 1) xLast = xLast⁻¹ * inc (Nat.le_succ M') (stageC n) :=
    extendInvert_X_last M' (extendIdMany (stageM n) (enumIdx n) (stageAuto n))
      (stageC n) (stageC_ne_zero n)
  calc
    Phi (t M') = phiFun (emb (stageM (n + 1)) xLast) := by
      change phiFun (t M') = phiFun (emb (M' + 1) xLast)
      rw [hemb_x]
    _ = emb (stageM (n + 1)) (stageAuto (n + 1) xLast) := phiFun_emb (n + 1) xLast
    _ = emb (M' + 1) (xLast⁻¹ * inc (Nat.le_succ M') (stageC n)) := by
          rw [hauto]
          rfl
    _ = (emb (M' + 1) xLast)⁻¹ * emb (M' + 1) (inc (Nat.le_succ M') (stageC n)) := by
          rw [map_mul, map_inv₀]
    _ = (t M')⁻¹ * (enumZ n).1 := by
          rw [hemb_x, emb_inc, stageC, emb_inc, emb_enumPre]

/-- The second local subring `R₂ = Φ(R₁) ⊆ L`. -/
noncomputable def R₂ : Subring L :=
  R₁.map Phi.toRingHom

/-- Ring isomorphism `R₁ ≃+* R₂` induced by `Φ`. -/
noncomputable def isoR₁R₂ : R₁ ≃+* R₂ :=
  RingEquiv.subringMap Phi

instance R₂_isLocalRing : IsLocalRing R₂ :=
  IsLocalRing.of_surjective' (R := R₁) isoR₁R₂.toRingHom isoR₁R₂.surjective

instance R₂_isNoetherianRing : IsNoetherianRing R₂ :=
  isNoetherianRing_of_ringEquiv R₁ isoR₁R₂

lemma R₂_maximalIdeal_height : (IsLocalRing.maximalIdeal R₂).height = 2 := by
  have h1 : ((IsLocalRing.maximalIdeal R₂).height : WithBot ℕ∞) = ringKrullDim R₂ :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim
  have h2 : ringKrullDim R₂ = ringKrullDim R₁ := RingEquiv.ringKrullDim isoR₁R₂.symm
  have h3 : ringKrullDim R₁ = ((IsLocalRing.maximalIdeal R₁).height : WithBot ℕ∞) :=
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
  have hEq : ((IsLocalRing.maximalIdeal R₂).height : WithBot ℕ∞) =
      ((IsLocalRing.maximalIdeal R₁).height : WithBot ℕ∞) := h1.trans (h2.trans h3)
  rw [WithBot.coe_injective hEq, R₁_maximalIdeal_height]

lemma R₂_frac (z : L) : ∃ a b : R₂, b ≠ 0 ∧ z = (a : L) / (b : L) := by
  rcases R₁_frac (Phi.symm z) with ⟨a, b, hb0, hab⟩
  have ha2 : Phi a ∈ R₂ := ⟨a, a.2, rfl⟩
  have hb2 : Phi b ∈ R₂ := ⟨b, b.2, rfl⟩
  refine ⟨⟨Phi a, ha2⟩, ⟨Phi b, hb2⟩, ?_, ?_⟩
  · intro h0
    have hEq : Phi (b : L) = 0 := congrArg Subtype.val h0
    have hbL : (b : L) = 0 := by
      apply Phi.injective
      rw [map_zero]
      exact hEq
    exact hb0 (Subtype.ext hbL)
  · calc
      z = Phi (Phi.symm z) := (Phi.apply_symm_apply z).symm
      _ = Phi ((a : L) / (b : L)) := by rw [hab]
      _ = Phi (a : L) / Phi (b : L) := map_div₀ Phi (a : L) (b : L)

/-- Unit-product factorization `Lˣ = R₁ˣ · R₂ˣ`. -/
theorem unit_factorization (z : L) (hz : z ≠ 0) :
    ∃ u v : L, u ∈ R₁ ∧ u⁻¹ ∈ R₁ ∧ v ∈ R₂ ∧ v⁻¹ ∈ R₂ ∧ u * v = z := by
  rcases enumZ_surjective ⟨z, hz⟩ with ⟨n, hn⟩
  have hzn : (enumZ n).1 = z := congrArg Subtype.val hn
  rcases Phi_witness n with ⟨hM2, hPhi⟩
  rw [hzn] at hPhi
  set M' := stageM n + enumIdx n
  rcases t_mem_R₁_unit hM2 with ⟨ht₁, ht₁_inv⟩
  have hv₂ : Phi (t M') ∈ R₂ := ⟨t M', ht₁, rfl⟩
  have hv₂_inv : (Phi (t M'))⁻¹ ∈ R₂ := by
    rw [← map_inv₀]
    exact ⟨(t M')⁻¹, ht₁_inv, rfl⟩
  have ht0 : t M' ≠ 0 := by
    intro h0
    exact MvPolynomial.X_ne_zero M'
      (by apply IsFractionRing.injective A L; rw [map_zero]; exact h0)
  refine ⟨t M', Phi (t M'), ht₁, ht₁_inv, hv₂, hv₂_inv, ?_⟩
  rw [hPhi, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]

end ColimitAuto

/-- Complete counterexample to Kaplansky's question on height-two primes in Noetherian domains. -/
theorem main_disproof :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (P Q : Ideal R),
        P.IsPrime → Q.IsPrime → P.height = 2 → Q.height = 2 →
          ∃ 𝔮 : Ideal R, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 𝔮 ≤ P ⊓ Q := by
  intro hAll
  have hMain := semiLocal_intersection_counterexample R₁ R₂ R₁_frac R₂_frac unit_factorization
  rcases hMain with ⟨hNoeth, hP_prime, hQ_prime, hP_ht, hQ_ht, hNoPrime⟩
  rw [R₁_maximalIdeal_height] at hP_ht
  rw [R₂_maximalIdeal_height] at hQ_ht
  let R : Type := ↥(R₁ ⊓ R₂)
  let P : Ideal R :=
    Ideal.comap (Subring.inclusion (inf_le_left : R₁ ⊓ R₂ ≤ R₁)) (IsLocalRing.maximalIdeal R₁)
  let Q : Ideal R :=
    Ideal.comap (Subring.inclusion (inf_le_right : R₁ ⊓ R₂ ≤ R₂)) (IsLocalRing.maximalIdeal R₂)
  exact hNoPrime (hAll R P Q hP_prime hQ_prime hP_ht hQ_ht)

end MO402548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402548.main) := MO402548.main_disproof
