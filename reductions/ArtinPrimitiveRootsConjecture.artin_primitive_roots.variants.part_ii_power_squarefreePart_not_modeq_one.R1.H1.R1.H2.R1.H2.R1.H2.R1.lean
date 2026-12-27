import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree proves the open Extended Riemann Hypothesis leaf (`H1`)
of the landed Artin primitive root reduction by partitioning the 1,005-module (~7.06 MB)
pure-Mathlib ERH proof into 14 reductions and 15 leaf proofs (29 files, each <= 490 KB).
All `scl`, `pulse_bound`, and `generic_point` calls were replaced with direct pure Mathlib
proofs, and all disallowed `set_option`, `attribute`, `notation`, and `@[...]` directives
were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Frob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable (p : ℕ) [Fact p.Prime]
theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))
public abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))
public def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x
theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl
scoped instance : T2Space (ResidueGal p) := krullTopology_t2
scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩
variable {p}
theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl
variable (F : IntermediateField ℚ_[p] (Qpbar p))
public def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange
theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl
public def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _
theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩
theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm
theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq
variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos
variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩
theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]
theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x
variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)
theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)
theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩
variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)
open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x
variable {K ι}
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h
theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩
theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)
theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩
theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')
theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩
theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩
variable {ι' : qbar →+* Qpbar p}
theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g
theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm
theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)
section BaseChange
variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}
theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)
theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)
theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩
theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)
theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]
theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩
theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩
theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩
theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)
theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _
end BaseChange
theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz
theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]
section
variable (K) [NumberField K] (ι)
theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]
theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]
theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]
theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]
variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]
theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]
theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩
end
open NumberField
variable (p K) [NumberField K]
theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]
theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)
theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)
theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)
omit [NumberField K] in
theorem eventually_resK_mem {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.FrobMatch ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Local Place
variable {K : IntermediateField ℚ ℂ} [NumberField K]
public def FrobMatch (χ : GalChar K) (ψ : Hecke K) {p : ℕ} [Fact p.Prime]
    (ι : qbar →+* Qpbar p) : Prop :=
  ∀ g : GK K, IsGeoFrobK K ι g⁻¹ →
    ∀ x, (finPlace K ι).ord x = 1 → χ g = ψ.component (fin (finPlace K ι)) x
variable {χ : GalChar K} {ψ : Hecke K} {p : ℕ} [Fact p.Prime]
  {ι : qbar →+* Qpbar p}
lemma match_iff_frobMatch : Match χ ψ ↔
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, FrobMatch χ ψ ι := Iff.rfl
lemma exists_inverse_frob (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) :
    ∃ g : GK K, IsGeoFrobK K ι g⁻¹ := by
  obtain ⟨g,h⟩ := exists_geoFrobK K ι
  exact ⟨g⁻¹, by rwa [inv_inv]⟩
namespace FrobMatch
variable (h : FrobMatch χ ψ ι)
include h
lemma unramified : ψ.Unramified (finPlace K ι) := by
  rw [Hecke.unramified_iff]
  intro x hx
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have ha := h g hg _ (finPlace K ι).ord_uniformizer
  have hb := h g hg ((finPlace K ι).uniformizer * x) (by rw [FinPlace.ord_mul]; simp [hx])
  rw [map_mul, ← ha] at hb
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hb.symm
lemma at_frob {g : localGal K ι} (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ := by
  rw [← inv_inj, inv_inv, ← map_inv, h.unramified.euler_eq]
  apply h _ _ _ (finPlace K ι).ord_uniformizer
  rw [inv_inv, isGeoFrobK_iff]
  exact ⟨_,hg,rfl⟩
lemma inertia_trivial {g : localGal K ι} (hg : (g : GQp p) ∈ inertia p) :
    χ (resK K ι g) = 1 := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have hh := h.at_frob (g := s * g) (hf'.mul_inertia hg)
  rw [map_mul, map_mul, ← h.at_frob (g := s) hf'] at hh
  exact (mul_eq_left₀ (χ.ne_zero _)).mp hh
lemma at_frob_pow {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n)) :
    χ (resK K ι g) = (ψ.euler (finPlace K ι))⁻¹ ^ n := by
  obtain ⟨f,hf,hf'⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨f,hf⟩
  have he := h.inertia_trivial (g := (s ^ n)⁻¹ * g)
    ((hf'.pow n).inv_mul_mem_inertia hg)
  calc
    _ = χ (resK K ι (s ^ n * ((s ^ n)⁻¹ * g))) := by simp
    _ = _ := by rw [map_mul, map_mul, he, mul_one, map_pow, map_pow, h.at_frob (g := s) hf']
lemma at_frob_pow' {n : ℕ} {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι ^ n))
    {x} (hx : (finPlace K ι).ord x = n) :
    χ (resK K ι g)⁻¹ = ψ.component (fin (finPlace K ι)) x := by
  rw [h.unramified.component_eq, hx, map_inv, h.at_frob_pow hg, inv_pow, inv_inv, zpow_natCast]
end FrobMatch
lemma eventually_finPlace {P : FinPlace K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, P (finPlace K ι) := by
  constructor
  · intro h
    apply ((eventually_cofinite.mp h).image FinPlace.resPrime).subset
    intro p hp
    obtain ⟨ι, hi⟩ := not_forall.mp hp
    exact ⟨_, hi, Subtype.ext (resPrime_finPlace K ι)⟩
  · intro h
    have : Tendsto (fun v : FinPlace K => v.resPrime) cofinite cofinite :=
      fun _ hs => Set.Finite.preimage' hs fun p _ =>
        (FinPlace.finite_resPrime K p.val).subset fun _ he => congrArg Subtype.val he
    filter_upwards [this.eventually h] with v hv
    obtain ⟨ι, hi⟩ := exists_finPlace K v
    exact hi ▸ hv ι
lemma Match.eq_right (h : Match χ ψ) {ψ' : Hecke K} (h' : Match χ ψ') : ψ = ψ' := by
  apply Hecke.ext_uniformizer
  rw [eventually_finPlace]
  filter_upwards [h, h'] with p h h' ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  refine ⟨_, (finPlace K ι).ord_uniformizer, ?_⟩
  exact (h ι g hg _ (finPlace K ι).ord_uniformizer).symm.trans
    (h' ι g hg _ (finPlace K ι).ord_uniformizer)
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.GlobalPlace ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem exists_emb_abv {w : AbsoluteValue qbar ℝ} (hw : IsNonarchimedean w)
    (hp : w p = (p : ℝ)⁻¹) :
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖ := by
  let ι : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
  let s (x : qbar) : Set GQ := {σ | w x = ‖ι (σ x)‖}
  suffices (Set.univ ∩ ⋂ x, s x).Nonempty by
    obtain ⟨σ,-,hσ⟩ := this
    exact ⟨ι.comp σ.toRingHom, Set.mem_iInter.mp hσ⟩
  apply isCompact_univ.inter_iInter_nonempty
  · intro x
    apply isClosed_eq continuous_const
    exact continuous_iff_continuousAt.mpr fun σ =>
      continuousAt_const (y := ‖ι (σ x)‖) |>.congr <| by
        filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ]
          with τ hτ using (congrArg (fun z => ‖ι z‖) hτ.symm)
  intro t
  let B := adjoin ℚ (t : Set qbar)
  have : FiniteDimensional ℚ B :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField B := NumberField.of_module_finite ℚ B
  let f := B.val.toRingHom
  let wB := w.comp f.injective
  have hwB : IsNonarchimedean wB := by
    intro x y
    change w (f (x+y)) ≤ max (w (f x)) (w (f y))
    rw [map_add]; apply hw
  have hpB : wB p = (p : ℝ)⁻¹ := by
    change w (f p) = (p : ℝ)⁻¹
    rw [map_natCast]; exact hp
  obtain ⟨v,hv⟩ := PPlace.exists_abv_eq hwB Fact.out hpB
  let := v.embedding.toAlgebra
  haveI : Module.IsTorsionFree B (Qpbar p) := DivisionSemiring.to_moduleIsTorsionFree
  let g : qbar →ₐ[B] Qpbar p := IsAlgClosed.lift
  obtain ⟨σ,hσ⟩ := exists_gq_comp ι g.toRingHom
  refine ⟨σ, Set.mem_univ _, Set.mem_iInter₂.mpr ?_⟩
  intro x hx
  let y : B := ⟨x, subset_adjoin _ _ hx⟩
  change wB y = ‖(ι.comp σ.toRingHom) x‖
  rw [← hv, hσ, ← v.norm_embedding]
  exact congrArg norm (g.commutes y).symm
variable (ι : qbar →+* Qpbar p)
theorem exists_abv_of_emb :
    ∃ w : AbsoluteValue qbar ℝ, IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹ ∧ ∀ x, w x = ‖ι x‖ := by
  refine ⟨(NormedField.toAbsoluteValue _).comp ι.injective, ?_, ?_, fun _ => rfl⟩
  · intro x y; change ‖ι (x+y)‖ ≤ _; rw [map_add]; exact IsUltrametricDist.norm_add_le_max ..
  · change ‖ι p‖ = _; rw [map_natCast]; exact norm_p p _
theorem mem_inertia_iff_global (g : GQp p) :
    g ∈ inertia p ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι (resQ ι g x - x)‖ < 1 := by
  simp only [mem_inertia_iff_norm, map_sub, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        ((isometry_algHom g.toAlgHom).continuous.sub continuous_id)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Pointed ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local
variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)
public def decompAt : Subgroup (GK K) := (resK K ι).range
public def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)
theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩
public def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)
theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩
theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩
theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed
public instance : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact
theorem isClosed_inertiaAt : IsClosed (inertiaAt K ι : Set (GK K)) :=
  (((isClosed_inertia p).preimage continuous_subtype_val).isCompact.image
    (continuous_resK K ι)).isClosed
public instance : CompactSpace (inertiaAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaAt K ι).isCompact
variable {K} [NumberField K] (v : FinPlace K)
public def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose
@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec
public abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)
public abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)
public abbrev arithFrob : GK K := arithFrobAt K (pointAt v)
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith.CFT.Char
open Classical
open scoped Local
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K) (v : FinPlace K)
public def IsUnramified : Prop :=
  inertiaGroup v ≤ χ.ker
public def Split : Prop :=
  decompGroup v ≤ χ.ker
public def atPrime : qbar :=
  if χ.IsUnramified v then χ (arithFrob v) else 0
@[simp] theorem atPrime_ne_zero_iff : χ.atPrime v ≠ 0 ↔ χ.IsUnramified v := by
  simp [atPrime]
variable {χ v}
theorem Split.isUnramified (h : χ.Split v) : χ.IsUnramified v :=
  (inertiaAt_le_decompAt K _).trans h
theorem Split.atPrime_eq_one (h : χ.Split v) : χ.atPrime v = 1 := by
  rw [atPrime, if_pos h.isUnramified]
  exact h (arithFrobAt_mem_decompAt K _)
end Arith.CFT.Char
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local
variable {K : IntermediateField ℚ ℂ}
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar p} {κ : qbar →+* Qpbar q}
theorem arithFrobAt_spec (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹ := by
  obtain ⟨g,hg,h⟩ := exists_geoFrobAt K ι
  rw [arithFrobAt, map_inv, inv_inv, isGeoFrobK_iff]
  refine ⟨_, ?_, rfl⟩
  exact Classical.epsilon_spec (p := fun g : localGal K ι => IsGeoFrob (g : GQp p) (resCard K ι))
    ⟨⟨g,hg⟩, h⟩
namespace Local.IsGeoFrobK
variable {g : GK K} (h : IsGeoFrobK K ι g)
include h
lemma mem_decompAt : g ∈ decompAt K ι := by
  obtain ⟨t,-,rfl⟩ := (isGeoFrobK_iff ..).mp h
  exact ⟨_,rfl⟩
lemma iff_inv_mul_mem (t : GK K) :
    IsGeoFrobK K ι t ↔ g⁻¹ * t ∈ inertiaAt K ι := by
  rw [h.iff, inertiaAt, Subgroup.mem_map]
  simp_rw [← eq_inv_mul_iff_mul_eq]
  rfl
lemma inertiaAt_iff (t : GK K) : t ∈ inertiaAt K ι ↔ IsGeoFrobK K ι (g * t) := by
  rw [h.iff_inv_mul_mem, inv_mul_cancel_left]
lemma decompAt_le [NumberField K] {H : Subgroup (GK K)} (hH : IsClosed (H : Set (GK K)))
    (hi : inertiaAt K ι ≤ H) (hg : g ∈ H) : decompAt K ι ≤ H :=
  h.range_le H hH (fun _ ht => hi ⟨_,ht,rfl⟩) hg
end Local.IsGeoFrobK
public def ConjFrob (ι : qbar →+* Qpbar p) (κ : qbar →+* Qpbar q) (σ : GK K) : Prop :=
  ∀ g, IsGeoFrobK K ι g ↔ IsGeoFrobK K κ (MulAut.conj σ g)
variable [NumberField K]
theorem exists_conjFrob (h : finPlace K ι = finPlace K κ) :
    ∃ σ : GK K, ConjFrob ι κ σ := by
  have : p = q := (resPrime_finPlace K ι).symm.trans (h ▸ resPrime_finPlace K κ)
  subst q
  exact ((finPlace_eq_iff ..).mp h.symm).isGeoFrobK
variable (K ι) in
theorem conjFrob_pointAt :
    ∃ σ : GK K, ConjFrob ι (pointAt (finPlace K ι)) σ :=
  exists_conjFrob (finPlace_pointAt _).symm
namespace ConjFrob
variable {σ : GK K} (h : ConjFrob ι κ σ)
include h
omit [NumberField K] in
lemma symm : ConjFrob κ ι σ⁻¹ := by
  intro g
  rw [h _, map_inv, MulAut.apply_inv_self]
omit [NumberField K] in
lemma arith (g : GK K) :
    IsGeoFrobK K ι g⁻¹ ↔ IsGeoFrobK K κ (MulAut.conj σ g)⁻¹ := by
  rw [h _, map_inv]
lemma inertia (t : GK K) :
    t ∈ inertiaAt K ι ↔ MulAut.conj σ t ∈ inertiaAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  rw [hg.inertiaAt_iff, h _, map_mul, ← ((h g).mp hg).inertiaAt_iff]
private lemma decomp_one_way {t : GK K} (ht : t ∈ decompAt K ι) :
    MulAut.conj σ t ∈ decompAt K κ := by
  obtain ⟨g,hg⟩ := exists_geoFrobK K ι
  refine hg.decompAt_le (H := (decompAt K κ).comap (MulAut.conj σ)) ?_ ?_ ?_ ht
  · exact (isClosed_decompAt ..).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  · exact fun t ht => inertiaAt_le_decompAt K κ ((h.inertia t).mp ht)
  · exact ((h g).mp hg).mem_decompAt
lemma decomp (t : GK K) :
    t ∈ decompAt K ι ↔ MulAut.conj σ t ∈ decompAt K κ :=
  ⟨h.decomp_one_way, fun ht => by
    simpa only [map_inv, MulAut.inv_apply_self] using h.symm.decomp_one_way ht⟩
end ConjFrob
omit [NumberField K] in
private lemma normal_test (N : Subgroup (GK K)) [N.Normal]
    {A B : Subgroup (GK K)} {σ : GK K}
    (h : ∀ g, g ∈ A ↔ MulAut.conj σ g ∈ B) : A ≤ N ↔ B ≤ N := by
  have hn : ∀ g, g ∈ N ↔ MulAut.conj σ g ∈ N := by
    exact Subgroup.mem_normalizer_iff.mp (by simp [Subgroup.normalizer_eq_top])
  constructor
  · intro le g hg
    obtain ⟨t,rfl⟩ := (MulAut.conj σ).surjective g
    exact (hn _).mp (le ((h _).mpr hg))
  exact fun le g hg => (hn _).mpr (le ((h _).mp hg))
variable (ι)
lemma decompGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    decompGroup (finPlace K ι) ≤ N ↔ decompAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.decomp).symm
lemma inertiaGroup_le_normal (N : Subgroup (GK K)) [N.Normal] :
    inertiaGroup (finPlace K ι) ≤ N ↔ inertiaAt K ι ≤ N := by
  obtain ⟨σ,h⟩ := conjFrob_pointAt K ι
  exact (normal_test N h.inertia).symm
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Unramified ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField IsLocalRing Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime]
namespace IsGeoFrob
variable {g : GQp p} {q : ℕ}
theorem inv_apply (hg : IsGeoFrob g q) (x : Qpbar p) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg (g⁻¹ x) (by simpa)
theorem root (hg : IsGeoFrob g q) {x : Qpbar p} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← map_pow, hx, map_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.inv_apply x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
theorem cp (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(g • x) ^ q - x‖ < 1 := by
  let ι := algebraMap (Qpbar p) ℂ_[p]
  have hd : DenseRange (algebraMap (integers (Qpbar p)) (integers ℂ_[p])) :=
    denseRange_algebraMap_int UniformSpace.Completion.denseRange_coe
  refine hd.induction_on (p := fun y => ‖(g • (y : ℂ_[p])) ^ q - y‖ < 1)
    ⟨x, hx⟩ ?_ ?_
  · simp only [← dist_zero_right]
    change IsClosed ((fun y : integers ℂ_[p] => (g • (y : ℂ_[p])) ^ q - y) ⁻¹' Metric.ball 0 1)
    exact (IsUltrametricDist.isClosed_ball ..).preimage (((continuous_subtype_val.const_smul g).pow q).sub continuous_subtype_val)
  · intro y
    change ‖(g • ι y) ^ q - ι y‖ < _
    rw [← algebraMap_gqp_apply, ← map_pow, ← map_sub, norm_algebraMap']
    exact hg _ y.prop
theorem cp_inv (hg : IsGeoFrob g q) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖g⁻¹ • x - x ^ q‖ < 1 := by
  rw [norm_sub_rev]
  simpa using hg.cp (g⁻¹ • x) (by simpa [norm_smul_cp])
theorem root_cp (hg : IsGeoFrob g q) {x : ℂ_[p]} {n : ℕ}
    (hn : ¬ p ∣ n) (hx : x ^ n = 1) : g⁻¹ • x = x ^ q :=
  eq_of_pow_eq_one hn (by rw [← smul_pow', hx, smul_one])
    (by rw [pow_right_comm, hx, one_pow])
    (hg.cp_inv x (norm_one_of_pow_one hx (fun h => hn (h.symm ▸ dvd_zero p))).le)
end IsGeoFrob
theorem root_mem_unram {x : Qpbar p} {n : ℕ} (hn : ¬ p ∣ n) (hx : x ^ n = 1) :
    x ∈ unram p :=
  (mem_unram p).mpr fun g hg => by
    simpa using (isGeoFrob_one.mpr ((inertia p).inv_mem hg)).root hn hx
section Norm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
theorem UnramNorm.dvd_of_lt_one (h : UnramNorm p K) {x : integers K} (hx : ‖x‖ < 1) :
    (p : integers K) ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← h.maximalIdeal_eq, mem_maximalIdeal_iff_norm]
variable [FiniteDimensional ℚ_[p] K]
theorem UnramNorm.exists_generator (h : UnramNorm p K) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ Algebra.adjoin ℤ_[p] {z} = ⊤ := by
  have := FiniteDimensional.proper ℚ_[p] K
  have : Finite (res K) := Module.finite_of_finite (res ℚ_[p])
  obtain ⟨a, ha⟩ := IsCyclic.exists_monoid_generator (α := (res K)ˣ)
  obtain ⟨n, z, hn, hz, he⟩ := exists_teich_res p a.ne_zero
  let S := Algebra.adjoin ℤ_[p] {z}
  refine ⟨n, z, hn, hz, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) ?_
  intro x _
  obtain ⟨y, hy, he⟩ : ∃ y ∈ S, residue _ y = residue _ x := by
    by_cases hx : residue _ x = 0
    · exact ⟨0, S.zero_mem, by rw [hx, map_zero]⟩
    obtain ⟨k, hk⟩ := ha (Units.mk0 _ hx)
    refine ⟨z ^ k, S.pow_mem (Algebra.self_mem_adjoin_singleton ℤ_[p] _) _, ?_⟩
    rw [map_pow, he]
    exact congrArg Units.val hk
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, add_sub_cancel ..⟩
  obtain ⟨b, hb⟩ := h.dvd_of_lt_one (residue_eq_iff_norm.mp he.symm)
  rw [hb, ← map_natCast (algebraMap ℤ_[p] (integers K)), ← Algebra.smul_def]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _
end Norm
section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K]
variable (p) in
theorem exists_finite_int_cover
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ F : IntermediateField ℚ_[p] K, FiniteDimensional ℚ_[p] F ∧
      S ⊆ Set.range (algebraMap (integers F) (integers K)) := by
  let T := Subtype.val '' S
  let F := adjoin ℚ_[p] T
  have : Finite T := hS.image _
  refine ⟨F, finiteDimensional_adjoin (fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral), ?_⟩
  intro x hx
  exact ⟨⟨⟨x, subset_adjoin ℚ_[p] T ⟨x, hx, rfl⟩⟩, x.prop⟩, rfl⟩
theorem UnramNorm.exists_adjoin_cover (h : UnramNorm p K)
    (S : Set (integers K)) (hS : S.Finite) :
    ∃ (n : ℕ) (z : integers K),
      ¬p ∣ n ∧ z ^ n = 1 ∧ S ⊆ Algebra.adjoin ℤ_[p] {z} := by
  obtain ⟨F, hF, hs⟩ := exists_finite_int_cover p S hS
  obtain ⟨n, z, hn, hz, he⟩ := (h.of_extension (K := F)).exists_generator
  let f := IsScalarTower.toAlgHom ℤ_[p] (integers F) (integers K)
  refine ⟨n, f z, hn, by rw [← map_pow, hz, map_one], ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs hx
  have hl : ⊤ ≤ (Algebra.adjoin ℤ_[p] {f z}).comap f := by
    rw [← he]
    exact Algebra.adjoin_le <| Set.singleton_subset_iff.mpr
      (Algebra.self_mem_adjoin_singleton ℤ_[p] (f z))
  exact hl (show y ∈ (⊤ : Subalgebra ℤ_[p] (integers F)) by trivial)
end
variable {F : IntermediateField ℚ_[p] (Qpbar p)}
theorem UnramNorm.le_unram (h : UnramNorm p F) : F ≤ unram p := by
  let i := IsScalarTower.toAlgHom ℤ_[p] (integers F) (Qpbar p)
  let U := ((unram p).toSubalgebra.restrictScalars ℤ_[p]).comap i
  have hu (x : integers F) : i x ∈ unram p := by
    obtain ⟨n, z, hn, hz, hs⟩ := h.exists_adjoin_cover {x} (Set.finite_singleton x)
    have le : Algebra.adjoin ℤ_[p] {z} ≤ U := by
      refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
      change i z ∈ unram p
      exact root_mem_unram hn (by rw [← map_pow, hz, map_one])
    exact le (hs rfl)
  intro x hx
  obtain ⟨a, b, _, he⟩ := IsFractionRing.div_surjective (integers F) (⟨x, hx⟩ : F)
  have he' : i a / i b = x := congrArg Subtype.val he
  rw [← he']
  exact (unram p).div_mem (hu a) (hu b)
theorem le_unram_iff :
    F ≤ unram p ↔ inertia p ≤ F.fixingSubgroup :=
  IntermediateField.le_iff_le ..
theorem le_unram_iff_finrank_res [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F := by
  rw [le_unram_iff, ← Subgroup.relIndex_eq_one, ← relIndex_inertia_mul_finrank,
    eq_comm (b := _ * _), mul_eq_right₀ Module.finrank_pos.ne']
variable (p) in
theorem unramNorm_unram : UnramNorm p (unram p) := by
  intro x hx
  let F := ℚ_[p]⟮(x : Qpbar p)⟯
  have le : F ≤ unram p := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.prop)
  have : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have h := unramNorm_of_finrank_res (le_unram_iff_finrank_res.mp le)
  let y : F := ⟨x, mem_adjoin_simple_self ℚ_[p] (x : Qpbar p)⟩
  change ∃ n : ℤ, ‖y‖ = _
  exact h y (fun he => hx (Subtype.ext (congrArg (fun z : F => z.val) he)))
theorem unramNorm_iff : UnramNorm p F ↔ F ≤ unram p := by
  refine ⟨UnramNorm.le_unram, fun h => ?_⟩
  let := inclusionAlgebra h
  exact (unramNorm_unram p).of_extension
theorem localField_le_unram (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p) :
    localField K ι ≤ unram p ↔ inertia p ≤ localGal K ι := by
  rw [le_unram_iff, fixingSubgroup_localField]
theorem eventually_localField_le_unram (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localField K ι ≤ unram p :=
  (eventually_inertia_le K).mono fun _ h ι => (localField_le_unram ..).mpr (h ι)
theorem eventually_mem_unram (x : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, ι x ∈ unram p := by
  let K := ℚ⟮(x : ℂ)⟯
  have : FiniteDimensional ℚ K :=
    adjoin.finiteDimensional (mem_algebraicClosure_iff.mp x.prop).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ _
  exact (eventually_localField_le_unram K).mono fun _ h ι =>
    h ι (emb_mem_localField K ι x (mem_adjoin_simple_self ℚ (x : ℂ)))
omit [Fact p.Prime] in
theorem UnramNorm.le_zpow {K : Type*} [NormedField K] (h : UnramNorm p K)
    (hp : 1 < p) {x : K} (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n := by
  obtain rfl | h0 := eq_or_ne x 0
  · rw [norm_zero]
    positivity
  obtain ⟨m, hm⟩ := h x h0
  have hp : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [hm, zpow_lt_zpow_iff_right₀ hp] at hx
  rw [hm, zpow_le_zpow_iff_right₀ hp]
  omega
theorem norm_le_zpow_of_mem_unram {x : Qpbar p} (h : x ∈ unram p)
    (n : ℤ) (hx : ‖x‖ < (p : ℝ) ^ (n + 1)) :
    ‖x‖ ≤ (p : ℝ) ^ n :=
  (unramNorm_unram p).le_zpow (Fact.out : p.Prime).one_lt (x := ⟨x, h⟩) n hx
theorem residueAction_comm (g h : GQp p) :
    residueAction p g * residueAction p h = residueAction p h * residueAction p g := by
  obtain ⟨f, hf⟩ := exists_geoFrob p
  let ρ := residueAction p
  have hcomm : Commute (ρ f) (ρ h) := by
    have hh := hf.inv_mul_mem_inertia (hf.conj h)
    rw [← ker_residueAction, MonoidHom.mem_ker] at hh
    change ρ _ = 1 at hh
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv,
      inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at hh
  refine closure_minimal ?_ (isClosed_eq
    ((continuous_residueAction p).mul continuous_const)
    (continuous_const.mul (continuous_residueAction p))) (unram_factor_dense hf g)
  rintro _ ⟨n, i, hi, rfl⟩
  rw [← ker_residueAction, MonoidHom.mem_ker] at hi
  change residueAction p (_ * _) * _ = _ * residueAction p (_ * _)
  rw [map_mul, map_pow, hi, mul_one]
  exact hcomm.pow_left n
theorem isGalois_of_le_unram (h : F ≤ unram p) : IsGalois ℚ_[p] F := by
  refine (InfiniteGalois.normal_iff_isGalois _).mp ⟨fun g hg σ => ?_⟩
  have hm : g⁻¹ * (σ * g * σ⁻¹) ∈ inertia p := by
    rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv,
      map_inv, residueAction_comm σ g, mul_inv_cancel_right, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (σ * _ * _)]
  exact mul_mem hg (le_unram_iff.mp h hm)
variable (p)
theorem surjective_res_unram :
    Function.Surjective (algebraMap (res (unram p)) (res (Qpbar p))) := by
  intro x
  apply (mem_residueImage _).mp
  rw [residueImage_eq_fixedField, fixingSubgroup_unram, mem_fixedField_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact mem_inertia.mp hg x
public instance : IsAlgClosed (res (unram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective _ ⟨(algebraMap _ _).injective, surjective_res_unram p⟩).symm
public instance : IsAlgClosed (res (completedUnram p)) :=
  IsAlgClosed.of_ringEquiv _ _
    (RingEquiv.ofBijective (algebraMap (res (unram p)) (res (completedUnram p)))
      ⟨(algebraMap (res (unram p)) (res (completedUnram p))).injective,
      surjective_algebraMap_res (denseRange_completed (unram p))⟩)
theorem surjective_res_unram_cp :
    Function.Surjective (algebraMap (res (unram p)) (res ℂ_[p])) := by
  rw [IsScalarTower.algebraMap_eq _ (res (Qpbar p)), RingHom.coe_comp]
  exact Function.Surjective.comp
    (surjective_algebraMap_res (K := Qpbar p) (L := ℂ_[p])
      UniformSpace.Completion.denseRange_coe)
    (surjective_res_unram p)
theorem surjective_res_completedUnram :
    Function.Surjective (algebraMap (res (completedUnram p)) (res ℂ_[p])) := by
  intro x
  obtain ⟨y, rfl⟩ := surjective_res_unram_cp p x
  exact ⟨_, (IsScalarTower.algebraMap_apply _ (res (completedUnram p)) _ y).symm⟩
public instance : IsDiscreteValuationRing (integers (unram p)) :=
  (unramNorm_unram p).dvr
theorem unramNorm_completedUnram : UnramNorm p (completedUnram p) :=
  (unramNorm_unram p).of_dense (denseRange_completed _)
public instance : IsDiscreteValuationRing (integers (completedUnram p)) :=
  (unramNorm_completedUnram p).dvr
variable {p} {q : ℕ} {g : GQp p}
theorem IsGeoFrob.dvd_unram (hg : IsGeoFrob g q) (x : integers (unram p)) :
    (p : integers (unram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_unram p).dvd_of_lt_one (hg.inv_apply x x.prop)
theorem IsGeoFrob.dvd_completedUnram (hg : IsGeoFrob g q) (x : integers (completedUnram p)) :
    (p : integers (completedUnram p)) ∣ g⁻¹ • x - x ^ q :=
  (unramNorm_completedUnram p).dvd_of_lt_one (hg.cp_inv x x.prop)
theorem smul_unram_of_mem_inertia (hg : g ∈ inertia p) (x : unram p) :
    g • x = x := Subtype.ext ((mem_unram p).mp x.prop g hg)
theorem smul_completedUnram_of_mem_inertia (hg : g ∈ inertia p)
    (x : completedUnram p) : g • x = x := by
  refine (denseRange_completed (unram p)).induction_on x
    (isClosed_eq (continuous_const_smul g) continuous_id) fun y => ?_
  rw [← algebraMap_completed_smul, smul_unram_of_mem_inertia hg]
theorem smul_unram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (unram p)) : g • x = x :=
  Subtype.ext (smul_unram_of_mem_inertia hg x)
theorem smul_completedUnram_int_of_mem_inertia (hg : g ∈ inertia p)
    (x : integers (completedUnram p)) : g • x = x :=
  Subtype.ext (smul_completedUnram_of_mem_inertia hg x)
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.QBot ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
namespace FinPlace
variable {K : Type*} [Field K] [NumberField K]
lemma resPrime_surjective : Function.Surjective (resPrime (K := K)) := by
  intro p
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  exact ⟨v, Subtype.ext (mem_pPlaces.mp hv)⟩
lemma resPrime_injective (h : Module.finrank ℚ K = 1) :
    Function.Injective (resPrime (K := K)) := by
  intro v w e
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have h' : (pPlaces K v.resPrime.val).card ≤ 1 :=
    (card_pPlaces_le _ _).trans h.le
  exact Finset.card_le_one.mp h' v (mem_pPlaces.mpr rfl) w (mem_pPlaces.mpr (by rw [e]))
lemma deg_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) : v.deg = 1 :=
  Nat.le_antisymm (v.place.deg_le_finrank.trans h.le) v.deg_pos
lemma absNorm_of_rank_one (v : FinPlace K) (h : Module.finrank ℚ K = 1) :
    v.asIdeal.absNorm = v.resPrime.val := by
  rw [v.absNorm_eq, (mul_eq_one.mp (v.deg_one h)).2, pow_one]
end FinPlace
lemma finrank_QBot : Module.finrank ℚ ((⊥ : IntermediateField ℚ ℂ)) = 1 := by simp
namespace FinPlace
public def botEquiv : FinPlace ((⊥ : IntermediateField ℚ ℂ)) ≃ Nat.Primes :=
  Equiv.ofBijective resPrime ⟨resPrime_injective finrank_QBot, resPrime_surjective⟩
lemma botEquiv_apply (v : FinPlace ((⊥ : IntermediateField ℚ ℂ))) : botEquiv v = v.resPrime := rfl
lemma absNorm_bot (v : FinPlace ((⊥ : IntermediateField ℚ ℂ))) :
    v.asIdeal.absNorm = v.resPrime.val :=
  v.absNorm_of_rank_one finrank_QBot
end FinPlace
public instance (p : ℕ) : Subsingleton (PPlace ((⊥ : IntermediateField ℚ ℂ)) p) :=
  ⟨fun v w => Subtype.ext (FinPlace.botEquiv.injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
lemma pPlaces_bot (p : ℕ) [h : Fact p.Prime] :
    pPlaces ((⊥ : IntermediateField ℚ ℂ)) p = {FinPlace.botEquiv.symm ⟨p, h.out⟩} := by
  ext v
  rw [mem_pPlaces, Finset.mem_singleton]
  constructor
  · intro hv
    have he : FinPlace.botEquiv v = (⟨p, h.out⟩ : Nat.Primes) := Subtype.ext hv
    exact FinPlace.botEquiv.injective (he.trans
      (FinPlace.botEquiv.apply_symm_apply (⟨p, h.out⟩ : Nat.Primes)).symm)
  · intro hv
    have he := (congrArg FinPlace.botEquiv hv).trans (FinPlace.botEquiv.apply_symm_apply _)
    exact congrArg Subtype.val he
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.CyclicTests ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter Topology Local
public def CyclicChebotarev : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : GQ →* G)
    (_ : IsLocallyConstant q)
    (Q : GQ → Prop)
    (_ : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
    (_ : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
    (P : Nat.Primes → Prop),
    (∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GQp p),
      IsGeoFrob g p.val → (P p ↔ Q (resQ ι g))) →
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / ((Set.range q).ncard : ℝ)))
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Relative ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open IntermediateField Topology
variable {K L M : IntermediateField ℚ ℂ}
public abbrev inc (h : K ≤ L) : K →+* L := (inclusion h).toRingHom
public abbrev incAlg (h : K ≤ L) : Algebra K L := (inc h).toAlgebra
lemma inc_comp_inc (h : K ≤ L) (h' : L ≤ M) :
    (inc h').comp (inc h) = inc (h.trans h') := rfl
lemma tower_inc (h : K ≤ L) (h' : L ≤ M) :
    letI := incAlg h; letI := incAlg h'; letI := incAlg (h.trans h')
    IsScalarTower K L M := by
  let := incAlg h; let := incAlg h'; let := incAlg (h.trans h')
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl
public abbrev GKrel (K L : IntermediateField ℚ ℂ) : Subgroup (GK K) :=
  (GK L).subgroupOf (GK K)
lemma mem_GKrel {g : GK K} : g ∈ GKrel K L ↔ (g : GQ) ∈ GK L := Iff.rfl
lemma isClosed_GKrel : IsClosed (GKrel K L : Set (GK K)) :=
  (isClosed_GK L).preimage continuous_subtype_val
lemma isOpen_GKrel [NumberField L] : IsOpen (GKrel K L : Set (GK K)) :=
  (isOpen_GK L).preimage continuous_subtype_val
lemma map_subtype_GKrel (h : K ≤ L) : (GKrel K L).map (GK K).subtype = GK L :=
  (Subgroup.subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr (GK_antitone h))
lemma GKrel_sup [NumberField L] [NumberField M] :
    GKrel K (L ⊔ M) = GKrel K L ⊓ GKrel K M := by rw [GKrel, GK_sup]; rfl
@[simp] lemma GKrel_self : GKrel K K = ⊤ := by ext; simp
lemma exists_GKrel_eq [NumberField K] (U : Subgroup (GK K)) (hU : IsOpen (U : Set (GK K))) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = U := by
  obtain ⟨L, hL, h⟩ := exists_GK_eq (U.map (GK K).subtype)
    ((isOpen_GK K).isOpenMap_subtype_val _ hU)
  refine ⟨L, hL, (GK_le_iff _ _).mp ?_, ?_⟩
  · rw [h]; rintro _ ⟨g, -, rfl⟩; exact g.prop
  · rw [GKrel, h]
    exact Subgroup.comap_map_eq_self_of_injective (GK K).subtype_injective _
section Algebraic
variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]
lemma alg_le_qbar : K ≤ qbar :=
  le_algebraicClosure' ℚ ℂ fun x => by
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    refine ⟨p, hp0, ?_⟩
    rw [Polynomial.aeval_def] at hp ⊢
    convert hp using 2
    exact Subsingleton.elim _ _
public abbrev inclAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : K →+* qbar :=
  inc alg_le_qbar
@[simp] lemma coe_inclAlg (x : K) : (inclAlg K x : ℂ) = x := rfl
lemma mem_GK_iff_alg {g : GQ} : g ∈ GK K ↔ ∀ x, g (inclAlg K x) = inclAlg K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x,hx⟩⟩
@[simp] lemma GK_apply_inclAlg (g : GK K) (x : K) :
    (g : GQ) (inclAlg K x) = inclAlg K x := mem_GK_iff_alg.mp g.prop x
omit [Algebra.IsAlgebraic ℚ K] in
lemma GK_le_iff_alg : GK K ≤ GK L ↔ L ≤ K :=
  ⟨fun h x hx =>
    (forall_GK_apply_eq_iff K (x := inclAlg L ⟨x,hx⟩)).mp
      fun _ hg => mem_GK_iff_alg.mp (h hg) _, fun h => GK_antitone h⟩
public abbrev qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar :=
  incAlg alg_le_qbar
local instance _inst_qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar := qbAlg K
local instance qbAlg_alg : Algebra.IsAlgebraic K qbar :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) _
local instance qbAlg_galois : IsGalois K qbar :=
  IsGalois.tower_top_of_isGalois ℚ _ _
lemma tower_qb (h : K ≤ L) :
    letI := incAlg h
    IsScalarTower K L qbar := tower_inc h alg_le_qbar
public def GKEquiv (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    GK K ≃* Gal(qbar/K) where
  toFun g :=
    { (g : GQ) with
      commutes' := GK_apply_inclAlg g }
  invFun g := ⟨g.restrictScalars ℚ, mem_GK_iff_alg.mpr g.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
@[simp] lemma GKEquiv_apply (g : GK K) (x : qbar) :
    GKEquiv K g x = (g : GQ) x := rfl
lemma normal_GKrel_iff (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).Normal ↔ IsGalois K L := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let f := IsScalarTower.toAlgHom K L qbar
  let e : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  have heq : GKrel K L = f.fieldRange.fixingSubgroup.comap (GKEquiv K).toMonoidHom := by
    ext g
    rw [Subgroup.mem_comap, mem_GKrel, mem_GK_iff_alg, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ ⟨x,rfl⟩⟩
  rw [heq, Subgroup.normal_comap_iff_of_surjective (GKEquiv K).surjective,
    InfiniteGalois.normal_iff_isGalois]
  exact e.transfer_galois.symm
variable (h : K ≤ L) [(GKrel K L).Normal]
lemma galoisRel : letI := incAlg h; IsGalois K L :=
  (normal_GKrel_iff h).mp inferInstance
public def restrictRel :
    letI := incAlg h
    GK K →* Gal(L/K) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  (AlgEquiv.restrictNormalHom L).comp (GKEquiv K).toMonoidHom
lemma restrictRel_surjective : Function.Surjective (restrictRel h) := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let : IsGalois K L := galoisRel h
  exact (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) qbar).comp (GKEquiv K).surjective
@[simp] lemma inclAlg_restrictRel (g : GK K) (x : L) :
    inclAlg L (restrictRel h g x) = (g : GQ) (inclAlg L x) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  AlgEquiv.restrictNormal_commutes (GKEquiv K g) L x
@[simp] lemma coe_restrictRel (g : GK K) (x : L) :
    (restrictRel h g x : ℂ) = ((g : GQ) (inclAlg L x) : ℂ) :=
  congrArg Subtype.val (inclAlg_restrictRel h g x)
@[simp] lemma ker_restrictRel : (restrictRel h).ker = GKrel K L := by
  let := incAlg h
  ext g
  rw [mem_GKrel, mem_GK_iff_alg, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp_rw [← inclAlg_restrictRel h, (inclAlg L).injective.eq_iff]
  rfl
lemma continuous_restrictRel : Continuous (restrictRel h) := by
  let := incAlg h
  rw [continuous_krull_iff]
  intro x hx g
  have hx' : IsAlgebraic ℚ (inclAlg L x) := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
      (eventually_krull_apply_eq hx' (g : GQ))] with i hi
  apply (inclAlg L).injective
  rwa [inclAlg_restrictRel, inclAlg_restrictRel]
set_option synthInstance.maxHeartbeats 200000 in
public def galRelEquiv :
    letI := incAlg h
    GK K ⧸ GKrel K L ≃ₜ* Gal(L/K) := by
  letI := incAlg h
  have : IsGalois K L := galoisRel h
  let f := QuotientGroup.lift (GKrel K L) (restrictRel h) (ker_restrictRel h).ge
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro x hx
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← ker_restrictRel h]
      exact hx
    · intro g
      obtain ⟨x,rfl⟩ := restrictRel_surjective h g
      exact ⟨x,rfl⟩
  let e := MulEquiv.ofBijective f hb
  have he : Continuous e.toEquiv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_restrictRel h)
  letI : Algebra.IsIntegral K L := ⟨IsGalois.integral K⟩
  letI : T2Space Gal(L/K) := krullTopology_t2
  exact ⟨e, he, he.homeoOfEquivCompactToT2.symm.continuous⟩
@[simp] lemma galRelEquiv_mk (g : GK K) : galRelEquiv h g = restrictRel h g := rfl
end Algebraic
lemma GKrel_antitone : Antitone (GKrel K) :=
  fun _ _ h => Subgroup.subgroupOf_mono _ (GK_antitone h)
lemma GKrel_le_iff [Algebra.IsAlgebraic ℚ M] (h : K ≤ L) :
    GKrel K L ≤ GKrel K M ↔ M ≤ L :=
  ⟨fun h' => GK_le_iff_alg.mp fun g hg =>
    @h' (⟨g, GK_antitone h hg⟩ : GK K) hg,
    fun h => GKrel_antitone h⟩
lemma index_GKrel [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).index = Module.finrank K L := by
  let := incAlg h
  haveI : Module.Free K L := Module.Free.of_divisionRing _ _
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := GK K))
  rw [GKrel, ← Subgroup.relIndex, Subgroup.relIndex_mul_index (GK_antitone h),
    index_GK, index_GK, mul_comm, Module.finrank_mul_finrank ℚ]
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Field ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
namespace Char
variable {K L : IntermediateField ℚ ℂ} [NumberField K] (χ : Char (GK K))
public def H : IntermediateField ℚ ℂ :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose
public instance : NumberField χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.left
lemma le_H : K ≤ χ.H :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.left
lemma GKrel_H : GKrel K χ.H = χ.ker :=
  (exists_GKrel_eq χ.ker χ.isOpen_ker).choose_spec.right.right
public instance : Algebra K χ.H := incAlg χ.le_H
public instance : (GKrel K χ.H).Normal := by
  rw [χ.GKrel_H]
  infer_instance
public instance : IsGalois K χ.H := galoisRel χ.le_H
lemma finrank_H : Module.finrank K χ.H = orderOf χ := by
  rw [χ.orderOf_eq χ.finiteIndex_ker, ← χ.GKrel_H]
  exact (index_GKrel χ.le_H).symm
lemma H_le_iff (h : K ≤ L) : χ.H ≤ L ↔ GKrel K L ≤ χ.ker := by
  rw [← χ.GKrel_H, GKrel_le_iff h]
lemma H_le_H_iff (ψ : Char (GK K)) : χ.H ≤ ψ.H ↔ ψ.ker ≤ χ.ker := by
  rw [χ.H_le_iff ψ.le_H, ψ.GKrel_H]
section
variable [Algebra.IsAlgebraic ℚ L] [(GKrel K L).Normal] (h : K ≤ L) (h' : χ.H ≤ L)
public def onRel : letI := incAlg h; Gal(L/K) →* qbar :=
  letI := incAlg h
  (QuotientGroup.lift (GKrel K L) χ.toMonoidHom ((χ.H_le_iff h).mp h')).comp
    (galRelEquiv h).symm.toMulEquiv.toMonoidHom
@[simp] lemma onRel_restrictRel (g : GK K) : χ.onRel h h' (restrictRel h g) = χ g := by
  let := incAlg h
  change QuotientGroup.lift _ _ ((χ.H_le_iff h).mp h') ((galRelEquiv h).symm _) = _
  rw [← galRelEquiv_mk h, ContinuousMulEquiv.symm_apply_apply]
  rfl
end
public def onH : Gal(χ.H/K) →* qbar :=
  χ.onRel χ.le_H le_rfl
@[simp] lemma onH_restrictRel (g : GK K) :
    χ.onH (restrictRel χ.le_H g) = χ g :=
  χ.onRel_restrictRel ..
lemma onH_injective : Function.Injective χ.onH := by
  refine (injective_iff_map_eq_one χ.onH).mpr fun s => ?_
  obtain ⟨g, rfl⟩ := restrictRel_surjective χ.le_H s
  rw [onH_restrictRel, ← MonoidHom.mem_ker, ker_restrictRel, GKrel_H]
  exact id
public instance : IsCyclic Gal(χ.H/K) :=
  isCyclic_of_injective_ringHom χ.onH χ.onH_injective
lemma baseChange_H [NumberField L] (h : K ≤ L) :
    (GalChar.baseChange χ h).H = L ⊔ χ.H := by
  have hker : GKrel L (L ⊔ χ.H) = (GalChar.baseChange χ h).ker := by
    rw [GKrel_sup, GKrel_self, top_inf_eq]
    ext g
    change Subgroup.inclusion (GK_antitone h) g ∈ GKrel K χ.H ↔ _
    rw [GKrel_H]
    rfl
  exact le_antisymm (((GalChar.baseChange χ h).H_le_iff le_sup_left).mpr hker.le)
    ((GKrel_le_iff (GalChar.baseChange χ h).le_H).mp (by rw [hker, GKrel_H]))
end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Local
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
lemma Local.relIndex_localGal :
    (localGal L ι).relIndex (localGal K ι) = (finPlace L ι).place.relDeg (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).deg_pos.ne'
  have hind := Subgroup.relIndex_mul_index (localGal_antitone ι h)
  rw [index_localGal, index_localGal, finrank_localField, finrank_localField] at hind
  rw [hind, mul_comm]
  exact Place.deg_eq (FinPlace.over_ (comap_finPlace ι h))
lemma Local.relIndex_localInertia_eq :
    (localInertia L ι).relIndex (localInertia K ι) = (finPlace L ι).relE (inc h) := by
  apply mul_right_cancel₀ (finPlace K ι).e_pos.ne'
  rw [relIndex_localInertia_of_le ι h, mul_comm]
  exact FinPlace.e_eq (comap_finPlace ι h)
lemma relIndex_GKrel_decompAt :
    (GKrel K L).relIndex (decompAt K ι) = (finPlace L ι).place.relDeg (inc h) := by
  rw [decompAt, ← Subgroup.index_comap]
  exact relIndex_localGal h ι
lemma relIndex_GKrel_inertiaAt :
    (GKrel K L).relIndex (inertiaAt K ι) = (finPlace L ι).relE (inc h) := by
  rw [inertiaAt, ← Subgroup.relIndex_comap]
  change Subgroup.relIndex ((localGal L ι).comap (localGal K ι).subtype) _ = _
  rw [Subgroup.relIndex_comap, Subgroup.subgroupOf_map_subtype, ← Subgroup.inf_relIndex_left]
  rw [inf_assoc, inf_eq_right.mpr (localGal_antitone ι h)]
  exact relIndex_localInertia_eq h ι
lemma decompAt_le_GKrel_iff :
    decompAt K ι ≤ GKrel K L ↔ (finPlace L ι).place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompAt h]
lemma inertiaAt_le_GKrel_iff :
    inertiaAt K ι ≤ GKrel K L ↔ (finPlace L ι).relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaAt h]
variable [(GKrel K L).Normal]
lemma card_map_restrictRel_decompAt :
    Nat.card ((decompAt K ι).map (restrictRel h)) = (finPlace L ι).place.relDeg (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_decompAt h]
lemma card_map_restrictRel_inertiaAt :
    Nat.card ((inertiaAt K ι).map (restrictRel h)) = (finPlace L ι).relE (inc h) := by
  rw [← Subgroup.relIndex_ker, ker_restrictRel, relIndex_GKrel_inertiaAt h]
lemma map_restrictRel_decompAt :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) = MulAction.stabilizer Gal(L/K) (finPlace L ι).place := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_iff]
    apply Place.ext
    intro x
    rw [Place.abv_comap]
    change (finPlace L ι).abv (restrictRel h σ x) = (finPlace L ι).abv x
    rw [abv_finPlace, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x))‖ = _
    rw [inclAlg_restrictRel]
    exact (mem_range_resK ..).mp hσ _
  · rw [Place.card_stabilizer, card_map_restrictRel_decompAt]
    exact le_rfl
variable {v : FinPlace K} {w : FinPlace L}
lemma relIndex_GKrel_decompGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (decompGroup v) = w.place.relDeg (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [decompGroup, relIndex_GKrel_decompAt h]
  exact Place.relDeg_eq (FinPlace.over_ (((comap_finPlace _ h).trans
    (finPlace_pointAt v)).trans hw.symm))
lemma relIndex_GKrel_inertiaGroup (hw : w.comap (inc h) = v) :
    (GKrel K L).relIndex (inertiaGroup v) = w.relE (inc h) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  rw [inertiaGroup, relIndex_GKrel_inertiaAt h]
  obtain ⟨σ, hσ⟩ := FinPlace.exists_smul (K := K)
    (((comap_finPlace _ h).trans (finPlace_pointAt v)).trans hw.symm)
  rw [← hσ]
  exact (FinPlace.relE_smul ..).symm
lemma decompGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    decompGroup v ≤ GKrel K L ↔ w.place.relDeg (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_decompGroup h hw]
lemma inertiaGroup_le_GKrel_iff (hw : w.comap (inc h) = v) :
    inertiaGroup v ≤ GKrel K L ↔ w.relE (inc h) = 1 := by
  rw [← Subgroup.relIndex_eq_one, relIndex_GKrel_inertiaGroup h hw]
end OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Transcendence.Arith.CFT.Char
variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
    {v : FinPlace K} {w : FinPlace χ.H}
lemma split_iff_relDeg (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ w.place.relDeg (algebraMap K χ.H) = 1 := by
  rw [Split, ← χ.GKrel_H]
  exact decompGroup_le_GKrel_iff χ.le_H hw
lemma isUnramified_iff_relE (hw : w.comap (algebraMap K χ.H) = v) :
    χ.IsUnramified v ↔ w.relE (algebraMap K χ.H) = 1 := by
  rw [IsUnramified, ← χ.GKrel_H]
  exact inertiaGroup_le_GKrel_iff χ.le_H hw
lemma split_iff_stabilizer (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ := by
  rw [split_iff_relDeg χ hw, ← Place.card_stabilizer]
  exact Subgroup.card_eq_one
lemma split_iff_free (hw : w.comap (algebraMap K χ.H) = v) :
    χ.Split v ↔ ∀ g : Gal(χ.H/K), g • w = w → g = 1 := by
  rw [split_iff_stabilizer χ hw, Subgroup.eq_bot_iff_forall]
  apply forall_congr'
  intro g
  rw [MulAction.mem_stabilizer_iff]
  change Place.fin (g • w) = Place.fin w → _ ↔ _
  rw [Place.fin.injEq]
variable {χ}
lemma IsUnramified.relE (h : χ.IsUnramified v) (hw : w.comap (algebraMap K χ.H) = v) :
    w.relE (algebraMap K χ.H) = 1 :=
  (χ.isUnramified_iff_relE hw).mp h
namespace Split
variable (h : χ.Split v) (hw : w.comap (algebraMap K χ.H) = v)
include h hw
lemma relDeg : w.place.relDeg (algebraMap K χ.H) = 1 :=
  (χ.split_iff_relDeg hw).mp h
lemma relE : w.relE (algebraMap K χ.H) = 1 :=
  h.isUnramified.relE hw
lemma relF : w.relF (algebraMap K χ.H) = 1 := by
  have hd := h.relDeg hw
  rw [FinPlace.relDeg_fin, h.relE hw, one_mul] at hd
  exact hd
lemma stabilizer : MulAction.stabilizer Gal(χ.H/K) w.place = ⊥ :=
  (χ.split_iff_stabilizer hw).mp h
lemma free {g : Gal(χ.H/K)} (hg : g • w = w) : g = 1 :=
  (χ.split_iff_free hw).mp h g hg
lemma mapUnits_normMap (x : w.place.Completionˣ) :
    Place.mapUnits (FinPlace.over_ hw) (Place.normMap (FinPlace.over_ hw) x) = x := by
  rw [Place.mapUnits_normMap, Finset.prod_eq_single 1]
  · exact Place.mapUnits_id ..
  · intro g _ hg
    exact (hg (Subtype.ext ((h.stabilizer hw).le g.property))).elim
  · simp
end Split
end OAI.NumberTheory.Transcendence.Arith.CFT.Char
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper ===
section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
public def UpperNorm : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L], IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K)) →
      (Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range).index ≤ Module.finrank K L
public def WeakExistence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : GalChar K) (ψ : Hecke K),
    (Idele.normMap (algebraMap K χ.H)).range ≤ ψ.ker → ∃ χ' : GalChar K, Match χ' ψ
end OAI.NumberTheory.Transcendence.Arith.CFT
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.GalLift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K L M : IntermediateField ℚ ℂ}
  [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L] [Algebra.IsAlgebraic ℚ M]
public def GalLift (g : GQ) (i : K →+* L) : Prop :=
  ∀ x, inclAlg L (i x) = g (inclAlg K x)
lemma exists_galLift (i : K →+* L) : ∃ g, GalLift g i := by
  let := qbAlg K
  let := qbAlg L
  let j : K →ₐ[ℚ] L := { i with commutes' := fun _ => by simp }
  exact ⟨AlgEquiv.ofBijective (j.liftNormal qbar) (AlgHom.normal_bijective ..),
    fun x => (j.liftNormal_commutes qbar x).symm⟩
namespace GalLift
variable {g g' : GQ} {i : K →+* L}
lemma one (h : K ≤ L) : GalLift 1 (inc h) := fun _ => rfl
lemma incl_iff (h : K ≤ L) : GalLift g (inc h) ↔ g ∈ GK K := by
  rw [mem_GK_iff_alg]
  exact forall_congr' fun _ => eq_comm
lemma restrictRel (h : K ≤ L) [(GKrel K L).Normal] (g : GK K) :
    GalLift (g : GQ) (OAI.NumberTheory.Transcendence.restrictRel h g : L →+* L) :=
  inclAlg_restrictRel h g
lemma mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) :
    GalLift (g' * g) (j.comp i) := by
  intro x
  rw [RingHom.comp_apply, h', h]
  rfl
lemma symm {e : K ≃+* L} (h : GalLift g e.toRingHom) :
    GalLift g⁻¹ e.symm.toRingHom := by
  intro x
  apply g.injective
  rw [← h]
  simp
lemma iff_mem (h : GalLift g i) : GalLift g' i ↔ g⁻¹ * g' ∈ GK K := by
  rw [mem_GK_iff_alg]
  unfold GalLift
  simp_rw [show ∀ x, inclAlg L (i x) = _ from h]
  exact forall_congr' fun _ => eq_comm.trans (g.symm.injective.eq_iff.symm.trans (by simp))
lemma pull_mem (h : GalLift g i) (σ : GK L) :
    g⁻¹ * (σ : GQ) * g ∈ GK K := by
  rw [mul_assoc, ← h.iff_mem]
  exact ((incl_iff (le_refl L)).mpr σ.prop).mul h
public def pull (h : GalLift g i) : GK L →ₜ* GK K where
  toFun σ := ⟨_, h.pull_mem σ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := by fun_prop
@[simp] lemma coe_pull (h : GalLift g i) (σ : GK L) :
    (h.pull σ : GQ) = g⁻¹ * σ * g := rfl
lemma pull_injective (h : GalLift g i) : Function.Injective h.pull := by
  intro _ _ h
  apply Subtype.ext
  simpa using congrArg Subtype.val h
lemma pull_one (h : K ≤ L) (σ : GK L) :
    (one h).pull σ = Subgroup.inclusion (GK_antitone h) σ :=
  Subtype.ext (by simp)
lemma pull_mul {j : L →+* M} (h' : GalLift g' j) (h : GalLift g i) (σ : GK M) :
    (h'.mul h).pull σ = h.pull (h'.pull σ) :=
  Subtype.ext (by simp [mul_assoc])
lemma pull_symm {e : K ≃+* L} (h : GalLift g e.toRingHom) (σ : GK K) :
    h.pull (h.symm.pull σ) = σ :=
  Subtype.ext (by simp [mul_assoc])
lemma exists_conj_pull (h : GalLift g i) (h' : GalLift g' i) :
    ∃ τ, ∀ σ, h'.pull σ = τ⁻¹ * h.pull σ * τ := by
  refine ⟨⟨_, h.iff_mem.mp h'⟩, fun σ => Subtype.ext ?_⟩
  simp [mul_assoc]
end GalLift
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.Coverage ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local
open IntermediateField
public structure PlaceIdentification (K : IntermediateField ℚ ℂ) [NumberField K]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  place : (finPlace K ι).resPrime.val = p
  norm (x : K) : (finPlace K ι).abv x = ‖ι (inclQbar K x)‖
  equality (ι') : finPlace K ι = finPlace K ι' ↔ SamePlace K ι ι'
  orbit (ι') : SamePlace K ι ι' ↔ ∃ g : GQp p, ∃ σ : GK K,
      g.toRingHom.comp (ι.comp (σ : GQ).toRingHom) = ι'
  completion : CompleteSpace (localField K ι) ∧ DenseRange (toLocal K ι) ∧
    ∀ x : K, (toLocal K ι x : Qpbar p) = ι (inclQbar K x)
  residue : resCard K ι = (finPlace K ι).asIdeal.absNorm ∧ resDeg K ι = (finPlace K ι).f
  degree : Module.finrank ℚ_[p] (localField K ι) = (finPlace K ι).e * resDeg K ι
  degreeOne : localField K ι = ⊥ ↔ (finPlace K ι).deg = 1
  unram : localField K ι ≤ Local.unram p ↔ (finPlace K ι).e = 1
  localGalois :
    IsAlgClosure (localField K ι) (Qpbar p) ∧
    ∃ e : localGal K ι ≃ₜ* Gal(Qpbar p/localField K ι), ∀ g x, e g x = (g : GQp p) x
  restriction : Topology.IsClosedEmbedding (resK K ι) ∧
    ∀ g x, ι ((resK K ι g : GQ) x) = (g : GQp p) (ι x)
  decomposition (σ : GK K) :
    σ ∈ decompAt K ι ↔ ∀ x, ‖ι ((σ : GQ) x)‖ = ‖ι x‖
  inertia (σ : GK K) :
    σ ∈ inertiaAt K ι ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x - x)‖ < 1
  frobenius (σ : GK K) :
    IsGeoFrobK K ι σ ↔ σ ∈ decompAt K ι ∧
    ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((σ : GQ) x ^ resCard K ι - x)‖ < 1
  exists_frobenius : IsGeoFrobK K ι (arithFrobAt K ι)⁻¹
  frobenius_coset (σ : GK K) : IsGeoFrobK K ι σ →
    ∀ τ, IsGeoFrobK K ι τ ↔ σ⁻¹ * τ ∈ inertiaAt K ι
public structure PlaceCoverageAt (p : ℕ) [Fact p.Prime] : Prop where
  closure (w : AbsoluteValue qbar ℝ) :
    (IsNonarchimedean w ∧ w p = (p : ℝ)⁻¹) ↔
    ∃ ι : qbar →+* Qpbar p, ∀ x, w x = ‖ι x‖
  cp (f : qbar →+* ℂ_[p]) :
    ∃ ι : qbar →+* Qpbar p, (algebraMap (Qpbar p) ℂ_[p]).comp ι = f
  extend (K : IntermediateField ℚ ℂ) [NumberField K] (i : K →+* Qpbar p) :
    ∃ ι : qbar →+* Qpbar p, ι.comp (inclQbar K).toRingHom = i
  finite (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinPlace K) :
    v.resPrime.val = p → ∃ ι : qbar →+* Qpbar p, finPlace K ι = v
  abv (K : IntermediateField ℚ ℂ) [NumberField K] (w : AbsoluteValue K ℝ) :
    IsNonarchimedean w → w p = (p : ℝ)⁻¹ → ∃ v : PPlace K p, v.val.abv = w
  identify (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    PlaceIdentification K ι
  maxUnram (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F] :
    F ≤ unram p ↔ Module.finrank (res ℚ_[p]) (res F) = Module.finrank ℚ_[p] F
public structure PlaceCoverage : Prop where
  globalGalois (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    letI := qbAlg K
    IsAlgClosure K qbar ∧
    ∃ e : GK K ≃ₜ* Gal(qbar/K), ∀ g x, e g x = (g : GQ) x
  place (p : ℕ) [Fact p.Prime] : PlaceCoverageAt p
variable (K : IntermediateField ℚ ℂ) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
private theorem gal {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A C] [Algebra B C]
    [Algebra.IsAlgebraic A C] [Algebra.IsAlgebraic B C] [IsAlgClosed C]
    {H : Subgroup Gal(C/A)}
    (e : H ≃* Gal(C/B)) (he : ∀ g x, e g x = (g : Gal(C/A)) x) :
    IsAlgClosure B C ∧ ∃ e : H ≃ₜ* Gal(C/B), ∀ g x, e g x = (g : Gal(C/A)) x := by
  refine ⟨⟨inferInstance,inferInstance⟩, ⟨e, ?_, ?_⟩, he⟩
  · change Continuous e
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [he]
      exact continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic x) σ
  · change Continuous e.symm
    apply continuous_induced_rng.mpr
    exact continuous_krull_iff.mpr fun x _ σ => by
      simp only [Function.comp_apply, ← he, e.apply_symm_apply]
      exact eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ
private theorem frob_iff (g : GQp p) (q : ℕ) :
    IsGeoFrob g q ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι ((resQ ι g) x ^ q - x)‖ < 1 := by
  simp only [map_sub, map_pow, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        (((isometry_algHom g.toAlgHom).continuous.pow q).sub continuous_id)
theorem placeIdentification [NumberField K] : PlaceIdentification K ι where
  place := resPrime_finPlace ..
  norm := abv_finPlace K ι
  equality _ := finPlace_eq_iff ..
  orbit _ := samePlace_iff_orbit
  completion := ⟨inferInstance,denseRange_toLocal K ι,coe_toLocal K ι⟩
  residue := ⟨resCard_eq_absNorm ..,resDeg_eq_f ..⟩
  degree := finrank_localField_eq ..
  degreeOne := localField_eq_bot_iff ..
  unram := by rw [localField_le_unram, inertia_le_localGal_iff]
  localGalois := by
    rw [← fixingSubgroup_localField]
    exact gal (fixingSubgroupEquiv _) (fun _ _ => rfl)
  restriction := ⟨isClosedEmbedding_resK .., fun _ _ => resQ_apply ..⟩
  decomposition := mem_range_resK K ι
  inertia σ := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,(mem_inertia_iff_global ι g).mp hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,(mem_inertia_iff_global ι g).mpr h,rfl⟩
  frobenius σ := by
    rw [isGeoFrobK_iff]
    simp_rw [frob_iff ι]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨_,rfl⟩,hg⟩
    · rintro ⟨⟨g,rfl⟩,h⟩
      exact ⟨g,h,rfl⟩
  exists_frobenius := arithFrobAt_spec ..
  frobenius_coset _ h := h.iff_inv_mul_mem
theorem placeCoverage : PlaceCoverage where
  globalGalois K h := by
    let := qbAlg K
    have := qbAlg_alg (K := K)
    exact gal (GKEquiv K) fun _ _ => rfl
  place p hp := {
    closure w := by
      constructor
      · rintro ⟨hn,hw⟩; exact exists_emb_abv hn hw
      · rintro ⟨ι,h⟩
        obtain ⟨w',hna,hw,e⟩ := exists_abv_of_emb ι
        have : w = w' := DFunLike.ext _ _ fun x => (h x).trans (e x).symm
        exact this.symm ▸ And.intro hna hw
    cp := exists_qpbar_comp
    extend K _ := emb_surjective p K
    finite K _ v hv := by
      obtain ⟨ι,h⟩ := pPlace_surjective K p ⟨v,hv⟩
      exact ⟨ι,congrArg Subtype.val h⟩
    abv _ _ _ hw := PPlace.exists_abv_eq hw Fact.out
    identify K _ ι := placeIdentification K ι
    maxUnram _ _ := le_unram_iff_finrank_res
  }
end OAI.NumberTheory.Transcendence.Arith.Local
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevelSpec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local NumberField
open scoped Pointwise
public structure FiniteLevelAt {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Prop where
  decomp :
    letI := incAlg h
    (decompAt K ι).map (restrictRel h) =
      MulAction.stabilizer Gal(L/K) (finPlace L ι).asIdeal
  inertia :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K)
  frobenius :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    ∀ g : Gal(L/K), (∃ σ, IsGeoFrobK K ι σ⁻¹ ∧ restrictRel h σ = g) ↔
      IsArithFrobAt (𝓞 K) g (finPlace L ι).asIdeal
public structure FiniteLevel : Prop where
  relative {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    ((GKrel K L).Normal ↔ IsGalois K L) ∧
    (∀ [(GKrel K L).Normal], Function.Surjective (restrictRel h) ∧
      (∀ σ : GK K, ∀ x : L, inclAlg L (restrictRel h σ x) = (σ : GQ) (inclAlg L x)) ∧
      ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p), FiniteLevelAt h ι)
  rational (E : IntermediateField ℚ ℂ) [NumberField E] [IsGalois ℚ E]
      {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    (decompAt ⊥ ι).map ((restrictK E).comp (GK ⊥).subtype) =
      MulAction.stabilizer Gal(E/ℚ) (finPlace E ι).asIdeal
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.FiniteLevel ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Arith
open Local NumberField
open scoped Pointwise
section
variable (K : Type*) {L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] (w : FinPlace L)
omit [IsGalois K L] [NumberField K] in
private lemma stab_asIdeal :
    MulAction.stabilizer Gal(L/K) w.asIdeal =
      MulAction.stabilizer Gal(L/K) w.place := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← FinPlace.asIdeal_smul,
    FinPlace.place, Place.smul_fin, Place.fin.injEq]
  exact ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => by rw [h]⟩
private lemma card_inertia :
    Nat.card (w.asIdeal.inertia Gal(L/K)) = w.relE (algebraMap K L) := by
  let v := w.comap (algebraMap K L)
  have hv : w.asIdeal.LiesOver v.asIdeal := FinPlace.liesOver_iff.mpr rfl
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]
  exact rfl
end
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    (h : K ≤ L) [(GKrel K L).Normal]
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
private lemma incl_le (x : 𝓞 L) :
    ‖ι (inclAlg L (x:L))‖ ≤ 1 :=
  (PlaceIdentification.norm (placeIdentification L ι) (x:L)) ▸ (finPlace L ι).abv_le_one x
theorem map_restrictRel_inertiaAt :
    letI := incAlg h
    (inertiaAt K ι).map (restrictRel h) = (finPlace L ι).asIdeal.inertia Gal(L/K) := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ,hσ,rfl⟩ x
    change _ ∈ (finPlace L ι).asIdeal
    rw [← FinPlace.abv_lt_one_iff, abv_finPlace]
    change ‖ι (inclAlg L (restrictRel h σ x - x))‖ < 1
    rw [map_sub (inclAlg L), inclAlg_restrictRel]
    exact (((placeIdentification K ι).inertia σ).mp hσ).2 _ (incl_le ι x)
  · rw [card_map_restrictRel_inertiaAt, card_inertia]; exact le_rfl
theorem isArithFrobAt_restrictRel (σ : GK K) (hσ : IsGeoFrobK K ι σ⁻¹) :
    letI := incAlg h
    letI : IsGalois K L := galoisRel h
    IsArithFrobAt (𝓞 K) (restrictRel h σ) (finPlace L ι).asIdeal := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  intro x
  have id := placeIdentification K ι
  have e : resCard K ι = Nat.card (𝓞 K ⧸ (finPlace L ι).asIdeal.under (𝓞 K)) := by
    rw [id.residue.1, ← comap_finPlace ι h]; rfl
  rw [← e, ← FinPlace.abv_lt_one_iff, abv_finPlace]
  change ‖ι (inclAlg L (restrictRel h σ x - (x:L) ^ resCard K ι))‖ < 1
  have hx := ((id.frobenius _).mp hσ).2 _ (incl_le ι (restrictRel h σ • x))
  change ‖ι ((σ : GQ)⁻¹ (inclAlg L (restrictRel h σ x)) ^ _ -
    inclAlg L (restrictRel h σ x))‖ < 1 at hx
  rw [inclAlg_restrictRel, show ∀ x, (σ:GQ)⁻¹ ((σ:GQ) x) = x from (σ:GQ).symm_apply_apply] at hx
  rw [← neg_sub, map_neg, map_neg, norm_neg, map_sub (inclAlg L), map_pow, inclAlg_restrictRel]
  exact hx
theorem finiteLevelAt : FiniteLevelAt h ι := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  constructor
  · exact (map_restrictRel_decompAt h ι).trans (stab_asIdeal _ _).symm
  · exact map_restrictRel_inertiaAt h ι
  · intro g
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      exact isArithFrobAt_restrictRel h ι σ hσ
    · intro hg
      let σ := arithFrobAt K ι
      have id := placeIdentification K ι
      have hσ : IsGeoFrobK K ι σ⁻¹ := id.exists_frobenius
      have he := IsArithFrobAt.mul_inv_mem_inertia hg (isArithFrobAt_restrictRel h ι σ hσ)
      rw [← map_restrictRel_inertiaAt h ι] at he
      obtain ⟨τ,hτ,e⟩ := he
      refine ⟨τ * σ, (id.frobenius_coset _ hσ _).mpr ?_, ?_⟩
      · simpa using (inertiaAt K ι).inv_mem hτ
      · rw [map_mul, e, inv_mul_cancel_right]
theorem finiteLevel : FiniteLevel where
  relative h :=
    ⟨normal_GKrel_iff h, fun [_] =>
      ⟨restrictRel_surjective h, inclAlg_restrictRel h, finiteLevelAt h⟩⟩
  rational E _ _ _ _ ι := by
    have h : ⊥ ≤ E := bot_le
    let := incAlg h
    have : IsScalarTower ℚ (⊥ : IntermediateField ℚ ℂ) E :=
      IsScalarTower.of_algebraMap_eq fun q => by rw [eq_ratCast, eq_ratCast, map_ratCast]
    have : (GKrel ⊥ E).Normal :=
      (normal_GKrel_iff h).mpr (IsGalois.tower_top_of_isGalois ℚ _ _)
    have he (σ : GK ⊥) : restrictK E σ = (restrictRel h σ).restrictScalars ℚ := by
      ext x
      exact (coe_restrictK E σ x).trans (coe_restrictRel h σ x).symm
    ext g
    obtain ⟨σ,rfl⟩ := restrictK_surjective E g
    lift σ to GK ⊥ using (by rw [GK_bot]; trivial)
    rw [he σ]
    have e : restrictRel h σ ∈ (decompAt ⊥ ι).map (restrictRel h) ↔
        (restrictRel h σ).restrictScalars ℚ ∈
          MulAction.stabilizer Gal(E/ℚ) (finPlace E ι).asIdeal := by
      rw [(finiteLevelAt h ι).decomp]
      rfl
    rw [← e]
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype, he,
      (AlgEquiv.restrictScalars_injective ℚ).eq_iff]
end Arith
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Local.GalLift ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.GalLift
open Arith Local
variable {K L : IntermediateField ℚ ℂ} {σ : GQ} {i : K →+* L} {p : ℕ} [Fact p.Prime]
  (ι : qbar →+* Qpbar p)
section Algebraic
variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]
lemma localGal_le (h : GalLift σ i) :
    localGal L ι ≤ localGal K (ι.comp σ.toRingHom) := by
  intro g hg
  rw [mem_localGal, resQ_pre]
  exact h.pull_mem ⟨_,hg⟩
lemma pull_resK (h : GalLift σ i) (g : localGal L ι) :
    h.pull (resK L ι g) =
      resK K (ι.comp σ.toRingHom) (Subgroup.inclusion (h.localGal_le ι) g) := by
  ext : 1
  simp only [coe_pull, coe_resK, resQ_pre, Subgroup.coe_inclusion]
end Algebraic
variable [NumberField K] [NumberField L]
lemma comap_finPlace (h : GalLift σ i) :
    (finPlace L ι).comap i = finPlace K (ι.comp σ.toRingHom) := by
  apply FinPlace.abv_injective
  apply AbsoluteValue.ext
  intro x
  rw [FinPlace.abv_comap, abv_finPlace, abv_finPlace]
  change ‖ι (inclAlg L (i x))‖ = _
  rw [h]
  rfl
end OAI.NumberTheory.Transcendence.GalLift
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Local Place
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {χ : GalChar K}
  {ψ : Hecke K} {i : K →+* L} {σ : GQ}
lemma FrobMatch.pull {p : ℕ} [Fact p.Prime] (hi : GalLift σ i) (ι : qbar →+* Qpbar p)
    (h : FrobMatch χ ψ (ι.comp σ.toRingHom)) :
    FrobMatch (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) ι := by
  intro g hg x hx
  obtain ⟨s,hs,he⟩ := (isGeoFrobK_iff ..).mp hg
  have hv := hi.comap_finPlace ι
  change χ (hi.pull g) = _
  rw [show g = (resK L ι s)⁻¹ by simp [he], map_inv, hi.pull_resK,
    Hecke.component_baseChange ψ ((comap_fin ..).trans (congrArg fin hv))]
  have hc : resCard L ι =
      resCard K (ι.comp σ.toRingHom) ^ (finPlace L ι).relF i := by
    rw [resCard_eq_absNorm, resCard_eq_absNorm]
    exact FinPlace.absNorm_relF hv
  rw [hc] at hs
  exact h.at_frob_pow' (g := Subgroup.inclusion (hi.localGal_le ι) s) (n := (finPlace L ι).relF i)
    (by rw [Subgroup.coe_inclusion]; exact hs)
    (by rw [FinPlace.ord_normMap, hx, mul_one])
lemma Match.pull (h : Match χ ψ) (hi : GalLift σ i) :
    Match (χ.comp hi.pull hi.pull.continuous) (ψ.baseChange i) := by
  rw [match_iff_frobMatch] at h ⊢
  filter_upwards [h] with p hp ι
  exact FrobMatch.pull hi ι (hp _)
lemma Match.baseChange (h : Match χ ψ) (hi : K ≤ L) :
    Match (χ.baseChange hi) (ψ.baseChange (inc hi)) := by
  convert h.pull (GalLift.one hi) using 1
  refine Char.ext fun g => ?_
  change χ (Subgroup.inclusion (GK_antitone hi) g) = χ ((GalLift.one hi).pull g)
  rw [GalLift.pull_one]
lemma GalChar.hecke_baseChange [Reciprocity] (χ : GalChar K) (hi : K ≤ L) :
    (χ.baseChange hi).hecke = χ.hecke.baseChange (inc hi) :=
  (match_iff ..).mp (χ.match_hecke.baseChange hi)
lemma Match.trivial_norm (h : Match χ ψ) (hi : K ≤ L) (hk : GKrel K L ≤ χ.ker) :
    (Idele.normMap (inc hi)).range ≤ ψ.ker := by
  have he : χ.baseChange hi = 1 :=
    Char.ext fun g => hk (show Subgroup.inclusion (GK_antitone hi) g ∈ GKrel K L from g.prop)
  exact (ψ.baseChange_eq_one _).mp ((h.baseChange hi).eq_right (he.symm ▸ Match.one))
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Filter NumberField Place Local
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
lemma inc_over (h : K ≤ L) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    Place.comap (inc h) (fin (finPlace L ι)) = fin (finPlace K ι) :=
  FinPlace.over_ (comap_finPlace ι h)
lemma relF_of_frob (h : K ≤ L) {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) (hm : (g : GQ) ∈ GK L) :
    (finPlace L ι).relF (inc h) = 1 := by
  have he := hg.resDeg_eq h (inv_mem hm)
  have hv : FinPlace.comap (inc h) (finPlace L ι) = finPlace K ι := comap_finPlace ι h
  rw [resDeg_eq_f, resDeg_eq_f, FinPlace.f_eq hv] at he
  exact (mul_eq_left₀ (finPlace K ι).f_pos.ne').mp he
lemma Match.trivial_left (lo : NormBound) {χ : GalChar K} (h : Match χ 1) : χ = 1 := by
  have hb := lo K χ.H
  suffices he : Idele.diag.range ⊔ (Idele.normMap (algebraMap K χ.H)).range = ⊤ by
    have := hb.index.2
    rwa [he, Subgroup.index_top, Nat.dvd_one, χ.finrank_H, orderOf_eq_one_iff] at this
  apply Idele.eq_top_of_uniformizers (Subgroup.isOpen_mono le_sup_right hb.isOpen) le_sup_left
  rw [match_iff_frobMatch] at h
  rw [eventually_finPlace]
  filter_upwards [h] with p hp ι
  specialize hp ι
  obtain ⟨g,hg⟩ := exists_inverse_frob K ι
  have hm : g ∈ GKrel K χ.H := by
    rw [Char.GKrel_H, Char.mem_ker, hp g hg _ (finPlace K ι).ord_uniformizer]
    simp
  refine ⟨normMap (inc_over χ.le_H ι) (finPlace χ.H ι).uniformizer, ?_,
    Subgroup.mem_sup_right ?_⟩
  · rw [FinPlace.ord_normMap, relF_of_frob χ.le_H hg hm]; simp
  · exact ⟨_,Idele.normMap_single (inc_over χ.le_H ι) _⟩
lemma Match.eq_left {χ χ' : GalChar K} {ψ} (h : Match χ ψ) (h' : Match χ' ψ)
    (lo : NormBound) : χ = χ' :=
  div_eq_one.mp ((div_self' ψ ▸ h.div h').trivial_left lo)
lemma Match.order_eq {χ : GalChar K} {ψ} (h : Match χ ψ) (lo : NormBound) :
    _root_.orderOf χ = _root_.orderOf ψ := by
  apply Nat.dvd_antisymm <;> apply orderOf_dvd_of_pow_eq_one
  · exact (pow_orderOf_eq_one ψ ▸ h.pow (_root_.orderOf ψ)).trivial_left lo
  · exact (pow_orderOf_eq_one χ ▸ h.pow (_root_.orderOf χ)).eq_right Match.one
namespace Descent
public def norms (χ : GalChar K) : Subgroup (Idele K) :=
  Idele.diag.range ⊔ (Idele.normMap (inc χ.le_H)).range
public def ann (χ : GalChar K) := Hecke.ann (norms χ)
variable {χ : GalChar K} {ψ η : Hecke K}
lemma mem_ann :
    ψ ∈ ann χ ↔ ψ.baseChange (inc χ.le_H) = 1 := by
  rw [ann, Hecke.mem_ann, norms, sup_le_iff, and_iff_right ψ.le_ker_diag,
    Hecke.baseChange_eq_one]
lemma matched_mem (h : Match χ ψ) : ψ ∈ ann χ :=
  mem_ann.mpr ((ψ.baseChange_eq_one _).mpr (h.trivial_norm _ χ.GKrel_H.le))
lemma ann_baseChange (h : ψ ∈ ann χ) (hL : K ≤ L) :
    ψ.baseChange (inc hL) ∈ ann (χ.baseChange hL) := by
  have hl : χ.H ≤ (χ.baseChange hL).H := by rw [Char.baseChange_H]; exact le_sup_right
  rw [mem_ann, ← Hecke.baseChange_comp,
    show (inc (χ.baseChange hL).le_H).comp (inc hL) = (inc hl).comp (inc χ.le_H) from rfl,
    Hecke.baseChange_comp, mem_ann.mp h]
  exact map_one (Hecke.baseChangeHom _)
public class Counts : Prop where
  lo : NormBound
  hi : UpperNorm
lemma Counts.assemblyStep (lo : NormBound) (hi : UpperNorm) : Counts := ⟨lo,hi⟩
variable [Counts]
lemma ann_card (χ : GalChar K) : Nat.card (ann χ) = orderOf χ := by
  have hb := Counts.lo K χ.H
  have hi : (norms χ).index ≤ _ := Counts.hi K χ.H hb.isOpen
  have : (norms χ).FiniteIndex := ⟨hb.index.1⟩
  have ho : IsOpen ((norms χ) : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hb.isOpen
  rw [ann, Hecke.card_ann ho le_sup_left, ← Char.finrank_H]
  exact hi.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.index.1) hb.index.2)
lemma finite_ann (χ : GalChar K) : Finite (ann χ) :=
  (Nat.card_pos_iff.mp ((ann_card χ).symm ▸ χ.orderOf_pos)).2
lemma exists_match_pow (hψ : ψ ∈ ann χ) (h : Match χ η) :
    ∃ k : ℕ, Match (χ ^ k) ψ := by
  have := finite_ann χ
  let e : ann χ := ⟨η,matched_mem h⟩
  have he : orderOf e = Nat.card (ann χ) := by
    rw [ann_card, ← orderOf_injective (ann χ).subtype (ann χ).subtype_injective]
    exact (h.order_eq Counts.lo).symm
  have hall : Subgroup.zpowers e = ⊤ := Subgroup.eq_top_of_card_eq _ (by rwa [Nat.card_zpowers])
  obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr
    (hall.ge (Subgroup.mem_top ⟨ψ,hψ⟩))
  rw [← show η ^ n = ψ from congrArg Subtype.val hn]
  exact ⟨n,h.pow n⟩
end Descent
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Global ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
open Function
namespace RProd
open scoped RestrictedProduct
lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))
end RProd
namespace Adele
public instance : MeasurableSpace (Adele K) := borel _
public instance : BorelSpace (Adele K) := ⟨rfl⟩
lemma eventually_norm_le (x : Adele K) : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1 := by
  filter_upwards [x.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subring _).mp h hv
public def height (x : Adele K) : ℝ := ∏ᶠ v, max 1 (Place.moduleCharacter v (x v))
lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; exact continuous_const.max v.continuous_moduleCharacter
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))
lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)
lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)
lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height
end Adele
namespace Idele
public instance : MeasurableSpace (Idele K) := borel _
public instance : BorelSpace (Idele K) := ⟨rfl⟩
lemma eventually_norm_eq (t : Idele K) : ∀ᶠ v in cofinite, ‖(t v).val‖ = 1 := by
  filter_upwards [t.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subgroup _).mp h hv
lemma finite_moduleCharacter (t : Idele K) :
    HasFiniteMulSupport (fun v : Place K => v.moduleCharacter (t v)) :=
  show ∀ᶠ v : Place K in cofinite, v.moduleCharacter (t v) = 1 by
    filter_upwards [t.eventually_norm_eq] with v hv
    simp [Place.moduleCharacter_def, hv]
public def moduleCharacter : Idele K →* ℝ where
  toFun t := ∏ᶠ v : Place K, v.moduleCharacter (t v)
  map_one' := by
    change ∏ᶠ v : Place K, v.moduleCharacter 1 = 1
    simp
  map_mul' t u := by
    change ∏ᶠ v : Place K, v.moduleCharacter ((t v).val * (u v).val) = _
    simp_rw [map_mul]
    exact finprod_mul_distrib t.finite_moduleCharacter u.finite_moduleCharacter
lemma moduleCharacter_def (t : Idele K) :
    moduleCharacter t = ∏ᶠ v : Place K, v.moduleCharacter (t v) := rfl
lemma moduleCharacter_pos (t : Idele K) : 0 < moduleCharacter t :=
  lt_of_le_of_ne (finprod_nonneg fun _ => Place.moduleCharacter_nonneg ..)
    ((Group.isUnit t).map moduleCharacter).ne_zero.symm
lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; exact v.continuous_moduleCharacter.comp Units.continuous_val
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]
@[simp] lemma moduleCharacter_diag (x : Kˣ) : moduleCharacter (diag x) = 1 := by
  simp_rw [moduleCharacter_def, diag_apply_val, Place.moduleCharacter_def, Place.norm_algebraMap]
  exact Place.finprod_abv_pow_deg x.ne_zero
@[simp] lemma moduleCharacter_single (v : Place K) (x : v.Completionˣ) :
    moduleCharacter (single v x) = v.moduleCharacter x := by
  rw [moduleCharacter_def, finprod_eq_single _ v, single_same]
  intro w h
  rw [single_ne h, Units.val_one, map_one]
public def CorrectVolume (μ : Measure (Idele K)) : Prop :=
  ∃ B : ∀ v : Place K, Set v.Completionˣ, (∀ v, IsCompact (B v)) ∧
    (∀ v, B v ∈ 𝓝 1) ∧ (∀ᶠ v in cofinite, B v = v.subgroup) ∧
    μ {x | ∀ v, x v ∈ B v} = ∏ᶠ v : Place K, v.dmul (B v)
public def dmul (K : Type*) [Field K] [NumberField K] : Measure (Idele K) :=
  if h : ∃ μ : Measure (Idele K), μ.IsHaarMeasure ∧ CorrectVolume μ
  then h.choose else Measure.haar
public instance : (dmul K).IsHaarMeasure := by
  unfold dmul
  split
  · next h => exact h.choose_spec.1
  · infer_instance
variable (K) in
public def fund : Set (Idele K) :=
  Classical.epsilon fun s => IsFundamentalDomain ((diag (K := K)).range) s (dmul K)
variable (K) in
public def classSlice : Measure (Idele K) :=
  (dmul K).restrict (fund K)
public instance : SigmaFinite (classSlice K) := by
  unfold classSlice
  infer_instance
public def periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Idele K → E) (t : Idele K) : E :=
  ∑' x : Kˣ, f (t * diag x)
end Idele
namespace Thesis
variable (K) in
public abbrev Tests := ∀ v : Place K, v.Completion → ℂ
public def tensor {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completion → M) (x : Adele K) : M :=
  ∏ᶠ v, f v (x v)
public def tensorMul {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completionˣ → M) (t : Idele K) : M :=
  ∏ᶠ v, f v (t v)
public structure Test (f : Tests K) : Prop where
  each : ∀ v : Place K, v.Test (f v)
  basic : ∀ᶠ v in cofinite, f v = v.basic
public def hat (f : Tests K) : Tests K :=
  fun v => v.fourier (f v)
public def dilate (f : Tests K) (t : Idele K) : Tests K :=
  fun v x => f v ((t v).val * x)
lemma tensor_dilate (f : Tests K) (t : Idele K) (x : Adele K) :
    tensor (dilate f t) x = tensor f (t.toAdele * x) := rfl
variable {f : Tests K}
lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')
lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx
lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one
lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]
public def theta (f : Tests K) (t : Idele K) : ℂ :=
  ∑' x : K, tensor f (t.toAdele * algebraMap K (Adele K) x)
end Thesis
namespace Thesis
public def unitOf {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1
@[simp] lemma unitOf_val {F : Type*} [GroupWithZero F] (x : Fˣ) :
    unitOf x.val = x := by
  rw [unitOf, dif_pos x.ne_zero]; exact Units.ext rfl
lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dif_pos hx]; rfl
lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)
end Thesis
open Thesis
namespace CFT
public def Char.unitTest (v : Place K) (χ : Char v.Completionˣ) (x : v.Completion) : ℂ :=
  if ‖x‖ = 1 then (χ (unitOf x) : ℂ) else 0
lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]
lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (if_neg (by simpa using hn))
namespace Hecke
variable (ψ : Hecke K)
public def zetaTwist (s : ℂ) : Idele K →* ℂ where
  toFun t := (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s
  map_one' := by simp
  map_mul' t u := by
    rw [map_mul, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Idele.moduleCharacter_pos _).le (Idele.moduleCharacter_pos _).le]
    exact mul_mul_mul_comm (ψ t : ℂ) (ψ u : ℂ) _ _
lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl
lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))
@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]
public def localTwist (v : Place K) (s : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist s).comp (Idele.single v)
lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl
lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)
public def localZeta (v : Place K) (f : v.Completion → ℂ) (s : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v s x ∂v.dmul
public def thetaZeta (f : Tests K) (s : ℂ) : ℂ :=
  ∫ t : Idele K, theta f t * ψ.zetaTwist s t ∂Idele.classSlice K
end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.L ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
universe u
variable {K : Type u} [Field K] [NumberField K]
namespace CFT.Hecke
variable (ψ : Hecke K) (S : Finset (FinPlace K))
public def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)
public structure IsL (f : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn f univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)
public def L : ℂ → ℂ :=
  if h : ∃ f, ψ.IsL S f then h.choose else 0
public structure LProperties : Prop where
  isL (S : Finset (FinPlace K)) : ψ.IsL S (ψ.L S)
  excise (S : Finset (FinPlace K)) (s : ℂ) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s
  analytic (S : Finset (FinPlace K)) (s : ℂ) : (ψ = 1 → s ≠ 1) → AnalyticAt ℂ (ψ.L S) s
  ne (S : Finset (FinPlace K)) (s : ℂ) : 1 < s.re → ψ.L S s ≠ 0
  order (S : Finset (FinPlace K)) : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0
  ne_special [IsTotallyReal K] (n : ℤ) :
    n ≤ 0 → (∀ v, ψ.parity v = (-1)^(1-n)) → ψ.L ∅ n ≠ 0
  den_ne (v : FinPlace K) (s : ℂ) : s.re ≠ 0 → ψ.eulerDen v s ≠ 0
lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]
lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop
lemma eulerDen_order_zero (v : FinPlace K) :
    meromorphicOrderAt (ψ.eulerDen v) 0 = if ψ.euler v = 1 then 1 else 0 := by
  have ha := ψ.analyticAt_eulerDen v 0
  split
  · next h =>
    have h0 : ψ.eulerDen v 0 = 0 := by simp [eulerDen_zero, h]
    have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast (ne_zero_of_lt hq)
    have hd : HasDerivAt (ψ.eulerDen v) (Complex.log v.asIdeal.absNorm) 0 := by
      unfold eulerDen
      simp_rw [Complex.cpow_def_of_ne_zero hq0, h]
      simpa using ((((hasDerivAt_id' (0:ℂ)).neg).const_mul
        (Complex.log v.asIdeal.absNorm)).cexp.const_sub 1)
    have hd' : deriv (ψ.eulerDen v) 0 ≠ 0 := by
      rw [hd.deriv, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      exact_mod_cast (Real.log_pos (show 1 < (v.asIdeal.absNorm:ℝ) by exact_mod_cast hq)).ne'
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd']
    simp
  · next h =>
    apply ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    rw [eulerDen_zero]
    intro he
    exact h (Subtype.ext (sub_eq_zero.mp he).symm)
end CFT.Hecke
public class Thesis.LTheory : Prop where
  properties : ∀ {K : Type u} [Field K] [NumberField K] (ψ : CFT.Hecke K), ψ.LProperties
namespace CFT.Hecke
variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))
lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _
lemma isL_L : ψ.IsL S (ψ.L S) := ψ.L_properties.isL S
lemma L_meromorphicNFOn : MeromorphicNFOn (ψ.L S) univ :=
  (ψ.isL_L S).nf
lemma L_meromorphicNFAt (s) : MeromorphicNFAt (ψ.L S) s :=
  ψ.L_meromorphicNFOn S (mem_univ _)
lemma L_meromorphicAt (s) : MeromorphicAt (ψ.L S) s :=
  (ψ.L_meromorphicNFAt S s).meromorphicAt
lemma L_meromorphicOn : MeromorphicOn (ψ.L S) univ :=
  fun s _ => ψ.L_meromorphicAt S s
lemma L_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (ψ.L S s) :=
  (ψ.isL_L S).euler s hs
lemma L_empty_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (ψ.eulerDen v s)⁻¹) (ψ.L ∅ s) := by
  simpa using ψ.L_hasProd ∅ hs
lemma L_excision (s) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  ψ.L_properties.excise S s
lemma L_excision_of_subset {S T : Finset (FinPlace K)} (h : S ⊆ T) (s) :
    ψ.L T s = ψ.L S s * ∏ v ∈ T \ S, ψ.eulerDen v s := by
  rw [L_excision ψ T, L_excision ψ S, mul_assoc, ← Finset.prod_sdiff h]
  ac_rfl
lemma L_analyticAt {s} (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s :=
  ψ.L_properties.analytic S s h
lemma L_ne_zero {s : ℂ} (hs : 1 < s.re) : ψ.L S s ≠ 0 :=
  ψ.L_properties.ne S s hs
lemma L_order_one : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 :=
  ψ.L_properties.order S
lemma eulerDen_ne_zero (v) {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen v s ≠ 0 :=
  ψ.L_properties.den_ne v s hs
lemma L_empty_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 :=
  ψ.L_properties.ne_special n hn h
lemma L_neg_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n < 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L S n ≠ 0 := by
  rw [L_excision]
  refine mul_ne_zero (ψ.L_empty_ne_zero hn.le h) ?_
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ψ.eulerDen_ne_zero v ?_
  simpa using hn.ne
lemma L_empty_zero_ne_zero [IsTotallyReal K] (h : ∀ v, ψ.parity v = -1) :
    ψ.L ∅ 0 ≠ 0 := by
  simpa using ψ.L_empty_ne_zero (n := 0) le_rfl (by simpa using h)
lemma L_order_zero [IsTotallyReal K] (h : ∀ v, ψ.parity v = -1) :
    meromorphicOrderAt (ψ.L S) 0 = ∑ v ∈ S, if ψ.euler v = 1 then 1 else 0 := by
  have ho := (ψ.L_meromorphicNFAt ∅ 0).meromorphicOrderAt_eq_zero_iff.mpr
    (ψ.L_empty_zero_ne_zero h)
  have eq : ψ.L S = ψ.L ∅ * ∏ v ∈ S, ψ.eulerDen v := by
    ext s
    rw [ψ.L_excision S, Pi.mul_apply, Finset.prod_apply]
  have hm : ∀ v ∈ S, MeromorphicAt (ψ.eulerDen v) 0 :=
    fun v _ => (ψ.analyticAt_eulerDen v 0).meromorphicAt
  rw [eq, meromorphicOrderAt_mul (ψ.L_meromorphicAt ∅ 0) (.prod hm), ho,
    zero_add, meromorphicOrderAt_prod hm]
  simp_rw [eulerDen_order_zero]
end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial ===
section
section
open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]
open OAI.NumberTheory.Transcendence.Artin in
theorem trivialL_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (1 : Hecke K).L ∅ s = dedekindZeta K s := by
  refine ((1 : Hecke K).L_empty_hasProd hs).unique ?_
  simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs
theorem exists_of_trivialL : ∃ g, IsContinuation K g := by
  let ψ : Hecke K := 1
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hf : MeromorphicOn f Set.univ :=
    fun s _ => (ha s).meromorphicAt.mul (ψ.L_meromorphicAt ∅ s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s :=
    (ha s).mul (ψ.L_analyticAt ∅ (fun _ => hs))
  have hg (s : ℂ) : MeromorphicNFAt g s :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : meromorphicOrderAt g 1 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
      meromorphicOrderAt_id_sub_const, ψ.L_order_one, if_pos (show ψ = 1 from rfl)]
    norm_num
  refine ⟨g, ?_, (hg 1).meromorphicOrderAt_eq_zero_iff.mp ho, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs, ho]
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [← trivialL_eq_dedekindZeta K hs]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]
variable {K}
theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :
    meromorphicZeta g = (1 : Hecke K).L ∅ := by
  let ψ : Hecke K := 1
  funext s
  exact Thesis.mero_eval (hg.meromorphicNFAt s) (ψ.L_meromorphicNFAt ∅ s)
    (hg.meromorphic_unique (ψ.L_meromorphicOn ∅)
      (fun _ hs => trivialL_eq_dedekindZeta K hs) s)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Density ===
section
noncomputable section
open Filter Topology Set NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith.PrimeDensity
open CFT
universe u
variable {K : Type u} [Field K] [NumberField K]
public def weight (s : ℝ) (v : FinPlace K) : ℝ :=
  (v.asIdeal.absNorm : ℝ) ^ (-s)
public structure HasMean (f : FinPlace K → ℂ) (x : ℂ) : Prop where
  summable {s : ℝ} : 1 < s → Summable (fun v => f v * weight s v)
  tendsto : Tendsto (fun s => (∑' v, f v * weight s v) / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 x)
lemma summable_weight {s : ℝ} (hs : 1 < s) :
    Summable (weight (K := K) s) :=
  FinPlace.summable_absNorm K hs
private lemma q_ge (v : FinPlace K) : 2 ≤ (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v : 1 < v.asIdeal.absNorm)
private lemma q_pos (v : FinPlace K) : 0 < (v.asIdeal.absNorm : ℝ) :=
  lt_of_lt_of_le (by norm_num) (q_ge v)
lemma weight_pos (s : ℝ) (v : FinPlace K) : 0 < weight s v :=
  Real.rpow_pos_of_pos (q_pos v) _
lemma weight_anti (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    weight s v ≤ weight t v :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v)) (neg_le_neg h)
private lemma weight_cont (v : FinPlace K) :
    Continuous (weight · v) :=
  continuous_const.rpow continuous_id'.neg (fun _ => Or.inl (q_pos v).ne')
namespace HasMean
variable {f g : FinPlace K → ℂ} {x y : ℂ}
lemma unique (hf : HasMean f x) (hg : HasMean f y) : x = y :=
  tendsto_nhds_unique hf.tendsto hg.tendsto
lemma zero : HasMean (fun _ : FinPlace K => (0 : ℂ)) 0 := by
  constructor
  · simp
  · simp
lemma add (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun v => f v + g v) (x + y) := by
  constructor
  · intro s hs
    simp_rw [add_mul]
    exact (hf.summable hs).add (hg.summable hs)
  · refine (hf.tendsto.add hg.tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp_rw [add_mul, (hf.summable hs).tsum_add (hg.summable hs), add_div]
lemma const_mul (hf : HasMean f x) (c : ℂ) :
    HasMean (fun v => c * f v) (c * x) := by
  constructor
  · intro s hs
    simp_rw [mul_assoc]
    exact (hf.summable hs).mul_left _
  · simpa only [mul_assoc, tsum_mul_left, mul_div_assoc] using hf.tendsto.const_mul c
lemma sum {ι : Type*} (t : Finset ι)
    {F : ι → FinPlace K → ℂ} {L : ι → ℂ}
    (h : ∀ i ∈ t, HasMean (F i) (L i)) :
    HasMean (fun v => ∑ i ∈ t, F i v) (∑ i ∈ t, L i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (zero (K := K))
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end HasMean
private lemma approach_one : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
lemma scale_tendsto : Tendsto (fun s : ℝ => - Real.log (s - 1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using approach_one.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (sub_pos.mpr (show 1 < s from hs) : 0 < s - 1)
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)
private lemma div_scale {F : ℝ → ℂ} {c : ℂ} (h : Tendsto F (𝓝[>] 1) (𝓝 c)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero,
    mul_zero] using h.mul (tendsto_inv_atTop_zero.comp scale_tendsto).ofReal
private lemma weight_bound (z : ℂ) (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖z * weight s v‖ ≤ ‖z * weight t v‖ := by
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ v).le]
  exact mul_le_mul_of_nonneg_left (weight_anti _ h) (norm_nonneg _)
lemma hasMean_zero {f : FinPlace K → ℂ}
    (h : Summable (fun v => f v * weight 1 v)) :
    HasMean f 0 := by
  constructor
  · intro s hs
    exact h.norm.of_norm_bounded fun v => weight_bound _ _ hs.le
  · refine div_scale (c := ∑' v, f v * weight 1 v) ?_
    refine tendsto_tsum_of_dominated_convergence h.norm (fun v => ?_) ?_
    · exact tendsto_const_nhds.mul (((weight_cont v).tendsto 1).comp approach_one).ofReal
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun _ => weight_bound _ _ (le_of_lt hs)
lemma HasMean.of_sub {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : Summable (fun v => (g v - f v) * weight 1 v)) :
    HasMean g x := by
  simpa using (hasMean_zero (f := fun v => g v - f v) h').add h
lemma HasMean.congr {f g : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x)
    (h' : f =ᶠ[cofinite] g) :
    HasMean g x := by
  apply h.of_sub
  apply summable_zero.of_norm_bounded_eventually
  filter_upwards [h'] with _ hv
  simp [hv]
lemma HasMean.frequently {f : FinPlace K → ℂ} {x : ℂ} (h : HasMean f x) (hx : x ≠ 0) :
    ∃ᶠ v in cofinite, f v ≠ 0 := by
  by_contra! hf
  exact hx ((h.congr hf).unique HasMean.zero)
lemma pullback_bound (L : Type*) [Field L] [NumberField L] [Algebra K L]
    {f : FinPlace K → ℝ} (hn : ∀ v, 0 ≤ f v) (hf : Summable f) :
    let g := f ∘ FinPlace.comap (algebraMap K L)
    Summable g ∧ ∑' w, g w ≤ Module.finrank K L * ∑' v, f v := by
  intro g
  let i := algebraMap K L
  let e := Equiv.sigmaFiberEquiv (FinPlace.comap i)
  let F v := ∑' w : FinPlace.Above i v, g w
  have h (v : FinPlace K) : F v ≤ Module.finrank K L * f v := by
    unfold F
    simp_rw [show ∀ w : FinPlace.Above i v, g w = f v from fun w => congrArg f w.prop]
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    rw [Nat.cast_le, Fintype.card_congr (FinPlace.aboveEquiv i v),
      ← Place.sum_relDeg K L (Place.fin v), ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Place.relDeg_pos ..
  have hs : Summable F :=
    (hf.mul_left _).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => hn _) h
  have hg : Summable (fun x => g (e x)) :=
    (summable_sigma_of_nonneg (fun _ => hn _)).mpr ⟨fun _ => (hasSum_fintype _).summable, hs⟩
  refine ⟨e.summable_iff.mp hg, ?_⟩
  rw [← e.tsum_eq g, hg.tsum_sigma, ← tsum_mul_left]
  exact hs.tsum_le_tsum h (hf.mul_left _)
lemma HasMean.degreeOne {f : FinPlace K → ℂ} {x : ℂ}
    (h : HasMean f x) (hb : ∀ w, ‖f w‖ ≤ 1) :
    HasMean (fun w => if w.deg = 1 then f w else 0) x := by
  let i := algebraMap ℚ K
  apply h.of_sub
  refine (pullback_bound K (K := ℚ) (fun v => (weight_pos 2 v).le)
    (summable_weight (by norm_num))).1.of_norm_bounded_eventually ?_
  filter_upwards [FinPlace.eventually_relE i] with w he
  let v := w.comap i
  change _ ≤ weight 2 v
  split_ifs with hd
  · simpa using (weight_pos 2 v).le
  rw [zero_sub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  refine le_trans (mul_le_of_le_one_left (weight_pos _ _).le (hb _)) ?_
  have hdeg : w.deg = w.relF i := by
    change (Place.fin w).deg = _
    rw [Place.deg_eq (FinPlace.over_ (i := i) rfl), Place.rat_deg, one_mul,
      FinPlace.relDeg_fin, he, one_mul]
  have hl : 2 ≤ w.relF i := by
    rw [← hdeg]
    exact lt_of_le_of_ne (show 1 ≤ w.deg from w.deg_pos) (Ne.symm hd)
  rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl), Nat.cast_pow,
    ← Real.rpow_natCast_mul (q_pos v).le, mul_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) (q_ge v))
    (neg_le_neg (by exact_mod_cast hl))
open Complex in
private lemma log_limit {F : ℝ → ℂ} {a : ℝ} (hc : ContinuousOn F (Ioi a)) {z : ℂ}
    (hz : z ≠ 0) (h : Tendsto (fun s => exp (F s)) (𝓝[>] a) (𝓝 z)) :
    ∃ c, Tendsto F (𝓝[>] a) (𝓝 c) := by
  let u s := exp (F s) / z
  have h1 : Tendsto u (𝓝[>] a) (𝓝 1) := by simpa [hz] using h.div_const z
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1 (isOpen_slitPlane.mem_nhds one_mem_slitPlane))
  let g s := F s - log (u s)
  have cg : ContinuousOn g (Ioo a b) :=
    let fc := hc.mono (Ioo_subset_Ioi_self : Ioo a b ⊆ _)
    fc.sub ((fc.cexp.div_const _).clog fun _ hs => hb hs)
  have sub : g '' Ioo a b ⊆ exp ⁻¹' {z} := by
    rintro _ ⟨s, -, rfl⟩
    change exp (F s - log (exp (F s) / z)) = z
    rw [exp_sub, exp_log (div_ne_zero (exp_ne_zero _) hz), div_div_cancel₀ (exp_ne_zero _)]
  have singleton := (countable_singleton z).preimage_cexp.isTotallyDisconnected _
    sub (isPreconnected_Ioo.image _ cg)
  change a < b at hab
  obtain ⟨s₀, hs₀⟩ := nonempty_Ioo.mpr hab
  refine ⟨_, ((h1.clog one_mem_slitPlane).add_const (g s₀)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  rw [singleton (mem_image_of_mem _ hs₀) (mem_image_of_mem _ hs)]
  simp [g]
open Complex in
private lemma log_order_limit {F E : ℝ → ℂ} (hc : ContinuousOn F (Ioi 1))
    {c : ℂ} (he : Tendsto E (𝓝[>] 1) (𝓝 c)) {L : ℂ → ℂ} (hL : MeromorphicAt L 1)
    {m : ℤ} (hm : meromorphicOrderAt L 1 = ↑(-m))
    (h : ∀ s : ℝ, 1 < s → exp (F s) = L s * exp (E s)) :
    Tendsto (fun s => F s / ↑(- Real.log (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  obtain ⟨g, cg, nz, hg⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let G s := F s + m * (Real.log (s - 1) : ℂ)
  have cG : ContinuousOn G (Ioi 1) :=
    hc.add (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn ((continuousOn_id.sub continuousOn_const).log
        fun _ hs => (sub_pos.mpr hs).ne')))
  have hG : Tendsto (fun s => exp (G s)) (𝓝[>] 1) (𝓝 (g 1 * exp c)) := by
    have t : Tendsto (ofReal) (𝓝[>] 1) (𝓝 1) := by simpa using approach_one.ofReal
    have u : Tendsto (ofReal) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs.ne'
    refine ((cg.continuousAt.tendsto.comp t).mul he.cexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin, u.eventually hg] with s (hs : 1 < s) hgs
    dsimp [G]
    rw [exp_add, h s hs, hgs, smul_eq_mul, exp_int_mul,
      ← ofReal_exp, Real.exp_log (sub_pos.mpr hs), ofReal_sub, ofReal_one, zpow_neg]
    have nzs : ((s : ℂ) - 1) ^ m ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (sub_pos.mpr hs).ne')
    field_simp
  obtain ⟨_, lim⟩ := log_limit cG (mul_ne_zero nz (exp_ne_zero _)) hG
  rw [← zero_add (m : ℂ)]
  refine ((div_scale lim).add_const _).congr' ?_
  filter_upwards [scale_tendsto.eventually (eventually_gt_atTop 0)] with s hs
  have nne : ((- Real.log (s - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [div_add' _ _ _ nne, ofReal_neg]
  unfold G
  ring
section
open Complex
variable (ψ : Hecke K)
private def term (s : ℝ) (v : FinPlace K) : ℂ :=
  (ψ.euler v : ℂ) * weight s v
private def error (s : ℝ) (v : FinPlace K) : ℂ :=
  log (1 - term ψ s v) + term ψ s v
private lemma term_bound (v : FinPlace K) {s t : ℝ} (h : t ≤ s) :
    ‖term ψ s v‖ ≤ weight t v := by
  rw [term, norm_mul, norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  exact (mul_le_of_le_one_left (weight_pos _ _).le (ψ.norm_euler_le v)).trans (weight_anti _ h)
private lemma term_bound_half (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖term ψ s v‖ ≤ 1 / 2 := by
  refine (term_bound ψ v hs).trans ?_
  rw [weight, Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (q_ge v)
private lemma term_cont (v : FinPlace K) : Continuous (term ψ · v) :=
  continuous_const.mul (continuous_ofReal.comp (weight_cont v))
private lemma sum_term_cont : ContinuousOn (fun s => ∑' v, term ψ s v) (Ioi 1) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := exists_between (show 1 < s from hs)
  apply tendsto_nhdsWithin_of_tendsto_nhds
  exact tendsto_tsum_of_dominated_convergence (summable_weight ht)
    (fun v => (term_cont ψ v).tendsto s)
    ((eventually_ge_nhds hts).mono fun _ h v => term_bound ψ v h)
private lemma error_bound (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    ‖error ψ s v‖ ≤ weight 2 v := by
  have h := term_bound_half ψ v hs
  have hlog := norm_log_one_add_sub_self_le (z := -(term ψ s v)) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add] at hlog
  calc
    _ ≤ _ := hlog
    _ ≤ weight 1 v ^ 2 * (1 / 2 : ℝ)⁻¹ / 2 := by
      have h1 := term_bound ψ v hs
      have hw := weight_pos 1 v
      have h2 : (1 / 2 : ℝ) ≤ 1 - ‖term ψ s v‖ := by linarith
      gcongr
    _ = _ := by
      rw [weight, weight, ← Real.rpow_mul_natCast (q_pos v).le]
      norm_num
private lemma slit (v : FinPlace K) {s : ℝ} (hs : 1 ≤ s) :
    1 - term ψ s v ∈ slitPlane := by
  left
  simp only [sub_re, one_re, sub_pos]
  exact lt_of_le_of_lt ((re_le_norm _).trans (term_bound_half ψ v hs)) (by norm_num)
private lemma sum_error_tendsto :
    Tendsto (fun s => ∑' v, error ψ s v) (𝓝[>] 1) (𝓝 (∑' v, error ψ 1 v)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_weight (show (1 : ℝ) < 2 by norm_num))
    (fun v => ?_) ?_
  · have h := ((term_cont ψ v).tendsto 1).comp approach_one
    exact ((tendsto_const_nhds.sub h).clog (slit ψ v le_rfl)).add h
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s) v using error_bound ψ v hs.le
variable [Thesis.LTheory.{u}]
lemma hasMean_euler :
    HasMean (fun v => (ψ.euler v : ℂ)) (if ψ = 1 then 1 else 0) := by
  have ht {s : ℝ} (hs : 1 < s) : Summable (term ψ s) :=
    (summable_weight hs).of_norm_bounded fun v => term_bound ψ v le_rfl
  refine ⟨ht, ?_⟩
  let m : ℤ := if ψ = 1 then 1 else 0
  have hm : meromorphicOrderAt (ψ.L ∅) 1 = ↑(-m) := by
    rw [ψ.L_order_one]; unfold m; split <;> simp
  rw [show (if ψ = 1 then (1 : ℂ) else 0) = m by simp [m]]
  refine log_order_limit (sum_term_cont ψ) (sum_error_tendsto ψ)
    (ψ.L_meromorphicAt _ _) hm ?_
  intro s hs
  have he : Summable (error ψ s) :=
    (summable_weight (show (1 : ℝ) < 2 by norm_num)).of_norm_bounded fun v =>
      error_bound ψ v hs.le
  refine (ht hs).hasSum.cexp.unique ?_
  have euler := ψ.L_empty_hasProd (show 1 < (s : ℂ).re from hs)
  convert! euler.mul he.hasSum.cexp using 1
  funext v
  simp only [Function.comp_apply, error]
  have heq : ψ.eulerDen v s = 1 - term ψ s v := by
    rw [Hecke.eulerDen, term, weight, ofReal_cpow (q_pos v).le,
      ofReal_natCast, ofReal_neg]
  have hn := slitPlane_ne_zero (slit ψ v hs.le)
  rw [heq, exp_add, exp_log hn, inv_mul_cancel_left₀ hn]
end
private lemma avg_char {A : Type*} [Group A] [Fintype A] (t u : A →* qbar) :
    (Fintype.card A : qbar)⁻¹ * ∑ a, (t a)⁻¹ * u a =
      if ∀ a, u a = t a then 1 else 0 := by
  have hn (a : A) : t a ≠ 0 := (t.toHomUnits a).ne_zero
  split_ifs with h
  · simp [h, hn]
  obtain ⟨b, hb⟩ := not_forall.mp h
  suffices ∑ a, (t a)⁻¹ * u a = 0 by rw [this, mul_zero]
  by_contra hne
  have eq : (t b)⁻¹ * u b = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [one_mul, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft b) (fun a => (t a)⁻¹ * u a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv_rev]
    ring
  exact hb ((inv_mul_eq_one₀ (hn b)).mp eq).symm
public def varpi (v : FinPlace K) : Idele K :=
  Idele.single (Place.fin v) v.uniformizer
variable [Thesis.LTheory.{u}]
lemma hasMean_one : HasMean (fun _ : FinPlace K => 1) 1 := by
  simpa [Hecke.euler_one] using hasMean_euler (1 : Hecke K)
lemma hasMean_varpi (ψ : Hecke K) :
    HasMean (fun v => (ψ (varpi v) : ℂ)) (if ψ = 1 then 1 else 0) := by
  apply (hasMean_euler ψ).congr
  filter_upwards [ψ.eventually_unramified] with _ hv
  rw [hv.euler_eq]
  rfl
theorem orthogonality {A : Type*} [Group A] [Finite A] (ψ : A →* Hecke K)
    (hinj : Function.Injective ψ) (t : A →* qbar) :
    HasMean (fun v => if ∀ a, ψ a (varpi v) = t a then 1 else 0)
      (Nat.card A : ℂ)⁻¹ := by
  let := Fintype.ofFinite A
  have hone (a : A) : ψ a = 1 ↔ a = 1 := by rw [← map_one ψ, hinj.eq_iff]
  have hm := HasMean.sum Finset.univ (fun a _ =>
    (hasMean_varpi (ψ a)).const_mul (t a : ℂ)⁻¹)
  simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_one, IntermediateField.coe_one, inv_one] at hm
  rw [Nat.card_eq_fintype_card, ← mul_one ((Fintype.card A : ℂ)⁻¹)]
  refine (hm.const_mul _).congr (Eventually.of_forall fun v => ?_)
  have h := congrArg (fun z : qbar => (z : ℂ)) (avg_char t ((Hecke.eval (varpi v)).comp ψ))
  by_cases hh : ∀ a, ψ a (varpi v) = t a <;> simpa [hh] using h
end OAI.NumberTheory.Transcendence.Arith.PrimeDensity
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev ===
section
noncomputable section
open Filter Topology Set NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
open PrimeDensity
namespace CFT
private lemma le_pullback {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {f : FinPlace K → ℂ} {g : FinPlace L → ℂ} {x y : ℂ}
    (hf : HasMean f x) (hg : HasMean g y) (hn : ∀ v, 0 ≤ (f v).re)
    (h : ∀ w, (g w).re ≤ (f (w.comap (algebraMap K L))).re) :
    y.re ≤ Module.finrank K L * x.re := by
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hg.tendsto)
    (((Complex.continuous_re.tendsto _).comp hf.tendsto).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,
    scale_tendsto.eventually (eventually_ge_atTop 0)] with s (hs : 1 < s) hscale
  dsimp
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, ← mul_div_assoc,
    Complex.re_tsum (hg.summable hs), Complex.re_tsum (hf.summable hs)]
  apply div_le_div_of_nonneg_right _ hscale
  obtain ⟨sum, le⟩ := pullback_bound L (f := fun v => (f v * weight s v).re)
    (by
      intro v
      simpa [Complex.mul_re] using mul_nonneg (hn v) (weight_pos s v).le)
    ((hf.summable hs).map Complex.reCLM Complex.reCLM.continuous)
  refine le_trans (Summable.tsum_le_tsum ?_ ?_ sum) le
  · intro w
    let i := algebraMap K L
    let v := w.comap i
    change _ ≤ (_ * weight s v : ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul (h w) ?_ (weight_pos s w).le (hn _)
    rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl)]
    have hz := HeightOneSpectrum.one_lt_absNorm v
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (zero_lt_one.trans hz))
      (by exact_mod_cast Nat.le_self_pow (FinPlace.relF_pos i w).ne' _)
      (neg_nonpos.mpr (zero_lt_one.trans hs).le)
  · exact (hg.summable hs).map Complex.reCLM Complex.reCLM.continuous
theorem UpperNorm.assemblyStep [Thesis.LTheory.{0}] : UpperNorm := by
  intro K L _ _ _ _ _ _ hopen
  let i := algebraMap K L
  let U := Idele.diag.range ⊔ (Idele.normMap i).range
  change U.index ≤ _
  have hd : Idele.diag.range ≤ U := le_sup_left
  have hu : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hopen
  have := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have hpos : 0 < U.index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have : Finite A := (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).2
  have hf := orthogonality A.subtype A.subtype_injective 1
  have hg := (hasMean_one (K := L)).degreeOne (by simp)
  suffices (1 : ℝ) ≤ Module.finrank K L * (U.index : ℝ)⁻¹ by
    rw [← div_eq_mul_inv, one_le_div (by exact_mod_cast hpos)] at this
    exact_mod_cast this
  suffices (1 : ℂ).re ≤ Module.finrank K L * ((Nat.card A : ℂ)⁻¹).re by
    rwa [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.one_re] at this
  refine le_pullback hf hg (by intro; split <;> simp) ?_
  intro w
  by_cases hw : w.deg = 1
  swap
  · rw [if_neg hw]; split <;> simp
  let v := w.comap i
  have hcv : (Place.fin w).comap i = Place.fin v := FinPlace.over_ rfl
  have hr : (Place.fin w).relDeg i = 1 :=
    Nat.eq_one_of_mul_eq_one_left ((Place.deg_eq hcv).symm.trans hw)
  have hm : varpi v ∈ U := by
    apply (show (Idele.normMap i).range ≤ U from le_sup_right)
    refine ⟨Idele.single _ (Place.mapUnits hcv v.uniformizer), ?_⟩
    rw [Idele.normMap_single hcv, Place.normMap_mapUnits, hr, pow_one]
    rfl
  rw [if_pos hw, if_pos]
  intro a
  exact Hecke.mem_ann.mp a.prop hm
end CFT
open CFT
namespace Local
variable [Thesis.LTheory.{0}] [Reciprocity]
private lemma exists_abelian {K : IntermediateField ℚ ℂ} [NumberField K]
    (σ : GK K) (U : Subgroup (GK K)) [U.Normal] [IsMulCommutative (GK K ⧸ U)]
    (hu : IsOpen (U : Set (GK K))) {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) :
    ∃ p, P p ∧ ∃ (ι : qbar →+* Qpbar p), localField K ι = ⊥ ∧ ∃ g,
      IsGeoFrobK K ι g ∧ σ⁻¹ * g ∈ U := by
  let A := Char.ann U
  have := QuotientGroup.discreteTopology_iff.mpr hu
  have : Finite (GK K ⧸ U) := finite_of_compact_of_discrete
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card A ≠ 0 := by
    rw [Char.card_ann hu]
    exact Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)).2
  let ψ : A →* Hecke K := heckeHom.comp A.subtype
  let t := (Char.eval σ⁻¹).comp A.subtype
  have hinj : Function.Injective ψ := GalChar.injective_hecke.comp A.subtype_injective
  have freq := ((orthogonality ψ hinj t).degreeOne
    (by intro; split <;> simp)).frequently (inv_ne_zero (by exact_mod_cast hcard))
  have hall : ∀ a : A, Match a.val (ψ a) := fun a => GalChar.match_hecke a.val
  unfold Match at hall
  by_contra no
  apply freq
  rw [eventually_finPlace]
  filter_upwards [hP, eventually_all.mpr hall] with p hp hm ι
  simp only [not_not]
  split_ifs with hd ht
  any_goals rfl
  obtain ⟨g, hg⟩ := exists_geoFrobK K ι
  exfalso
  apply no
  refine ⟨p, hp, ι, (localField_eq_bot_iff ..).mpr hd, g, hg, ?_⟩
  by_contra hne
  obtain ⟨χ, hχ, hsep⟩ := Char.separates hu hne
  let a : A := ⟨χ, hχ⟩
  have eq : χ g⁻¹ = χ σ⁻¹ := (hm a ι g⁻¹ (by simpa using hg)
    _ (finPlace K ι).ord_uniformizer).trans (ht a)
  exact hsep (by rw [map_mul, ← eq, ← map_mul, inv_mul_cancel, map_one])
theorem FrobeniusDensity.assemblyStep : FrobeniusDensity := by
  constructor
  intro K _ P hP σ
  apply mem_closure_iff_nhds.mpr
  intro W hW
  rw [nhds_subtype] at hW
  obtain ⟨s, hs, hsub⟩ := hW
  have ht : Tendsto (fun x => (σ : GQ) * x) (𝓝 1) (𝓝 (σ : GQ)) := by
    have cont : Continuous (fun x => (σ : GQ) * x) := continuous_const.mul continuous_id'
    simpa using cont.tendsto 1
  obtain ⟨L, _, _, hk, hsmall⟩ := exists_galois_GK_subset K (ht hs)
  let q := QuotientGroup.mk' (GK L)
  let C := Subgroup.zpowers (q σ)
  let H := GK K ⊓ C.comap q
  have σH : (σ : GQ) ∈ H := ⟨σ.prop, Subgroup.mem_zpowers _⟩
  have hopen : IsOpen (H : Set GQ) := by
    refine Subgroup.isOpen_mono (le_inf (GK_antitone hk) ?_) (isOpen_GK L)
    intro g hg
    have : q g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [Subgroup.mem_comap, this]
    exact C.one_mem
  obtain ⟨F, _, hF⟩ := exists_GK_eq H hopen
  have sub : GK F ≤ H := hF.le
  have subK : GK F ≤ GK K := sub.trans inf_le_left
  have kf : K ≤ F := (GK_le_iff ..).mp subK
  let σF : GK F := ⟨σ, hF.ge σH⟩
  let φ := q.comp (GK F).subtype
  have ker (x : GK F) : x ∈ φ.ker ↔ (x : GQ) ∈ GK L :=
    QuotientGroup.eq_one_iff _
  have ho : IsOpen (φ.ker : Set (GK F)) := by
    rw [show (φ.ker : Set (GK F)) = Subtype.val ⁻¹' (GK L : Set GQ) from Set.ext ker]
    exact (isOpen_GK L).preimage continuous_subtype_val
  have r : φ.range ≤ C := by
    rintro _ ⟨x, rfl⟩
    exact (sub x.prop).2
  have : IsCyclic (GK F ⧸ φ.ker) :=
    let e := QuotientGroup.quotientKerEquivRange φ
    isCyclic_of_injective ((Subgroup.inclusion r).comp e.toMonoidHom)
      ((Subgroup.inclusion_injective r).comp e.injective)
  obtain ⟨p, hp, ι, hι, g, hg, hmem⟩ := exists_abelian σF φ.ker ho hP
  have hι' : localField K ι = ⊥ :=
    le_bot_iff.mp ((localField_monotone ι kf).trans hι.le)
  refine ⟨Subgroup.inclusion subK g, ?_, p, hp, ι, hι', ?_⟩
  · apply hsub
    change (g : GQ) ∈ s
    have hs' : (σ : GQ) * ((σ : GQ)⁻¹ * g) ∈ s :=
      hsmall ((ker _).mp hmem)
    rwa [mul_inv_cancel_left] at hs'
  · obtain ⟨t, ⟨tm, tf⟩, te⟩ := hg
    refine ⟨t, ⟨localGal_antitone ι kf tm, ?_⟩, te⟩
    simpa [resCard, hι, hι'] using tf
end Local
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Filter
open scoped Topology Classical
universe u
variable (K : Type u) [Field K] [NumberField K]
public def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)
namespace Analytic
public def L : ℂ → ℂ := (1 : CFT.Hecke K).L ∅
variable {K}
public def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm
theorem norm_eq (v : FinPlace K) :
    normReal v = (v.resPrime.val : ℝ) ^ v.f := by
  rw [normReal, v.absNorm_eq, Nat.cast_pow]
theorem norm_two (v : FinPlace K) : 2 ≤ normReal v := by
  unfold normReal
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem norm_pos (v : FinPlace K) : 0 < normReal v :=
  lt_of_lt_of_le (by norm_num) (norm_two v)
public def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))
public def d (v : FinPlace K) (s : ℂ) := 1 + -x v s
theorem d_eq (v : FinPlace K) (s : ℂ) :
    d v s = (1 : CFT.Hecke K).eulerDen v s := by
  rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]
theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x v s‖ ≤ normReal v ^ (-r) := by
  rw [x, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos v), Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re]
  rw [mul_comm]
  gcongr
  exact Real.log_nonneg (by linarith [norm_two v])
theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound v hs
theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d v s‖ := by
  have hx := (x_small v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d v s) (x v s)
  rw [show d v s + x v s = 1 by simp [d], norm_one] at h
  linarith
theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound v hs))
variable (K) in
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d v) s) (logDeriv (L K)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d (K := K)) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L K z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d (K := K)) (L K)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d v z)⁻¹) (L K z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_prod (f := d (K := K)) (fun v _ => d_ne v hs.le)
    (fun _ _ => by unfold d x; fun_prop)
public def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x v s else 0
public def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d v s
theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d v) s - error v s = main v s := by
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne v hs]; unfold d; ring
  · ring
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne v)
public def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))
theorem R_sum : Summable R :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).subtype _).mul_left 8
theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound v hs
      · exact d_bound v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith
public def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)
theorem fiberSum {f : FinPlace K → ℂ} {z} (h : HasSum f z) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, f v) z := by
  refine ((fiberEquiv K).hasSum_iff.mpr h).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _
variable (K)
theorem card_bound (p : Nat.Primes) :
    ((pPlaces K p.val).card : ℝ) ≤ Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact_mod_cast card_pPlaces_le K p.val
public def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error v s
theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term K p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)
public def E (s : ℂ) := ∑' p, term K p s
theorem E_cts : ContinuousOn (E K) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts _))
    (R_sum.mul_left _) (term_bound K)
public def F (s : ℂ) := logDeriv (L K)⁻¹ s - E K s
public def w (p : Nat.Primes) : ℝ := (ones K p).card
public def summand (p : Nat.Primes) (s : ℂ) :=
  (w K p * Real.log p.val : ℝ) * Complex.exp (-s * Real.log p.val)
variable [Thesis.LTheory.{u}]
theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand K p s) (F K s) := by
  have he : Summable (fun p => term K p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound K p s hs.le)
  refine ((fiberSum (logDerivative K hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, w, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    ones, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
omit [Thesis.LTheory.{u}] in
theorem expansion {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicAt f s)
    {m : ℤ} (hm : meromorphicOrderAt f s = (m : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = m / (z-s) + g z := by
  obtain ⟨a, ha, hn, he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hm
  change f =ᶠ[𝓝[≠] s] (fun z => (z-s) ^ m * a z) at he
  refine ⟨logDeriv a, (ha.deriv.div ha hn).continuousAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he hd hn
  have hz' : z - s ≠ 0 := sub_ne_zero.mpr hz
  have he' : f =ᶠ[𝓝 z] (fun t => (t-s)^m * a t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  rw [logDeriv_apply, he'.deriv_eq, he'.self_of_nhds, ← logDeriv_apply,
    logDeriv_mul (f := fun t => (t-s)^m) z (zpow_ne_zero _ hz') hn _ hd.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  · simp [logDeriv_apply, div_eq_mul_inv]
  · fun_prop (disch := exact Or.inl hz')
theorem order_one : meromorphicOrderAt (L K) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  simpa [L] using (1 : CFT.Hecke K).L_order_one ∅
public def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L K) s).untop₀
theorem res_one : res K 1 = 1 := by simp [res, order_one]
theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L K) s = ((-res K s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L K) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; simp)
theorem res_nonpos {s} (h : s ≠ 1) : res K s ≤ 0 := by
  have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp
theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L K)⁻¹ z = res K s / (z-s) + g z := by
  have hm : MeromorphicAt (L K) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp
theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F K (s+r)).re) (𝓝[>] 0) (𝓝 (res K s)) := by
  obtain ⟨g, hg, he⟩ := pole K s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts K s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res K s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring
theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F K (1+r)).re + 4 * (F K (s+r)).re + (F K ((2*s-1)+r)).re := by
  let h (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum K
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 rfl).mul_left 3).add ((h s hs).mul_left 4) |>.add
    (h (2*s-1) (by simp [hs]; norm_num)))
  intro p
  have hw : 0 ≤ w K p := by unfold w; positivity
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hs' : 0 ≤ w K p * Real.log p.val * Real.exp (-((1+r)*Real.log p.val)) *
      (2 * (1 + Real.cos (s.im * Real.log p.val)) ^ 2) := by positivity
  simp only [summand]
  generalize Real.log (p.val : ℝ) = x at hs' ⊢
  simp [Complex.exp_re, hs]
  rw [mul_assoc 2, Real.cos_two_mul]
  refine hs'.trans_eq ?_
  ring_nf
theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res K s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res K 1 + 4 * res K s + res K (2*s-1) := by
    refine ge_of_tendsto (((limit K le_rfl).const_mul 3).add
      ((limit K hs.ge).const_mul 4) |>.add (limit K ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo K hs hr)).trans_eq ?_
    ring
  rw [res_one] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos K hn
  have := res_nonpos K ht'
  omega
theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L K s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L K) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge K hs.symm hn]
theorem boundary : Boundary (w K) := by
  obtain ⟨g, hg, he⟩ := pole K 1
  let f (s : ℂ) := logDeriv (L K)⁻¹ s - 1/(s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h, res_one]
    have ha : AnalyticAt ℂ (L K) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing K hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E K s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts K), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E K s + 1/(s-1) = F K s by
    simp only [F, G, if_neg hn, f]; ring]
  exact F_sum K hs
end Analytic
theorem hasMean_ones [Thesis.LTheory.{u}] :
    HasMean (fun p => ((ones K p).card : ℝ)) 1 :=
  (Analytic.boundary K).hasMean (fun _ => Nat.cast_nonneg _)
    (fun p => le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Analytic.card_bound K p))
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Finset Filter Module OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open scoped Classical
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K] [Fintype Gal(K/ℚ)]
lemma eventually_sum_ones (i : k →+* K)
    (C : Gal(K/ℚ) → ℂ) (W : FinPlace k → ℂ)
    (h : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g, IsFrob v g →
        C g = if (v.comap i).f = 1 then W (v.comap i) else 0) :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∑ u ∈ ones k p, W u = finrank ℚ k * ∑ g, C g * mass g p := by
  filter_upwards [h, eventually_unramified K, eventually_unramified k] with p hp hK hk
  let F := fun u : FinPlace k => if u.f = 1 then W u else 0
  have hsum : ∑ g, C g * mass g p =
      ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) := by
    simp only [mass, frobPlaces, Complex.ofReal_sum, mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨g, hg⟩ := exists_isFrob (hK v hv)
    rw [sum_eq_single g, if_pos hg, mul_comm, hp v hv g hg]
    · intro g' _ hne
      have : ¬IsFrob v g' := fun hf => hne (hf.unique hg)
      simp [this]
    · simp
  rw [hsum, weight_push, mul_sum, ones, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  unfold F
  split
  · rename_i hf
    rw [← mul_assoc]
    have hd : (finrank ℚ k : ℂ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
    simp [Place.weight, FinPlace.deg, hk u hu, hf, hd]
  · simp
theorem frobZeta (i : k →+* K)
    {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (finrank ℚ K)) :
    HasResidues (fun p => ((ones k p).card : ℂ) * dLog p)
      (fun s => finrank ℚ k * ∑ g, if ∀ x, g (i x) = i x then r g s else 0) := by
  let C (g : Gal(K/ℚ)) : ℂ := if ∀ x, g (i x) = i x then 1 else 0
  have hsum := eventually_sum_ones i C (fun _ => 1)
    (Eventually.of_forall fun _ v _ g hg => by simp only [C, hg.fixes_iff i])
  have h : HasResidues (fun p => finrank ℚ k * ∑ g, C g * primeWeight g p)
      (fun s => finrank ℚ k * ∑ g, C g * r g s) :=
    (HasResidues.sum fun g _ => (hr g).hasResidues.mul (C g)).mul _
  have he (g) (s) : C g * r g s = if ∀ x, g (i x) = i x then r g s else 0 := by
    simp [C]
  simp only [he] at h
  refine h.congr_cofinite ?_
  filter_upwards [hsum] with p hp
  simp only [sum_const, nsmul_eq_mul, mul_one] at hp
  simp only [primeWeight, Complex.ofReal_mul, hp, mul_assoc, sum_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDensity ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open Local Filter
open scoped Topology Classical
namespace HasMean
theorem const_mul {m : Nat.Primes → ℝ} {z} (h : HasMean m z) (r : ℝ) :
    HasMean (fun p => r * m p) (r * z) :=
  (Tendsto.const_mul r h).congr fun n => by rw [← Finset.mul_sum, mul_left_comm]
theorem sum {I : Type} [Fintype I] {m : I → Nat.Primes → ℝ} {z : I → ℝ}
    (h : ∀ i, HasMean (m i) (z i)) :
    HasMean (fun p => ∑ i, m i p) (∑ i, z i) :=
  (tendsto_finsetSum _ (fun i _ => h i)).congr fun n => by
    rw [← Finset.mul_sum, Finset.sum_comm]
theorem congr {m m' : Nat.Primes → ℝ} {z} (h : HasMean m z)
    (he : m =ᶠ[cofinite] m') : HasMean m' z := by
  have hf : {p | m p ≠ m' p}.Finite := he
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h' := Tendsto.add h (hl.mul_const (∑ p ∈ hf.toFinset, (m' p - m p)))
  rw [zero_mul, add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (hf.toFinset.sup Subtype.val)] with n hn
  have hsub : hf.toFinset ⊆ primes n := fun _ hp =>
    mem_primes.mpr ((Finset.le_sup hp).trans hn)
  rw [Finset.sum_subset hsub, Finset.sum_sub_distrib]
  · ring
  · intro p _ hp
    simpa [sub_eq_zero, eq_comm] using hp
end HasMean
namespace Cyclic
theorem expand {S : Type} [PartialOrder S] [Fintype S] (w : S → ℝ) :
    ∃ c : S → ℝ, ∀ s, ∑ t, (if s ≤ t then c t else 0) = w s := by
  let U (s : S) := Finset.univ.filter (s ≤ ·)
  let f : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun c s => ∑ t ∈ U s, c t
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero f]
    intro c h
    ext s
    induction s using WellFoundedGT.induction with
    | ind s ih =>
      have he : ∑ t ∈ U s, c t = 0 := congrFun h s
      rwa [Finset.sum_eq_single_of_mem s (by simp) (fun t ht hts =>
        ih t (lt_of_le_of_ne (Finset.mem_filter.mp ht).2 (Ne.symm hts)))] at he
  obtain ⟨c,hc⟩ := f.surjective_of_injective hi w
  exact ⟨c, fun s => by rw [← Finset.sum_filter]; exact congrFun hc s⟩
variable {G : Type} [Group G]
public def emb (p : Nat.Primes) := Classical.ofNonempty (α := (qbar →+* Qpbar p))
public def g (p : Nat.Primes) := (exists_geoFrob p.val).choose
public def F (p : Nat.Primes) := resQ (emb p) (g p)
public def twist (q : GQ →* G) (p : Nat.Primes) (x : G) := x⁻¹ * q (F p) * x
section
variable (K : IntermediateField ℚ ℂ) [NumberField K]
public def embAt (p : Nat.Primes) (σ : GQ) := (emb p).comp σ.toRingHom
public def v (p : Nat.Primes) (σ : GQ) := finPlace K (embAt p σ)
lemma mem (p : Nat.Primes) (σ : GQ) :
    v K p σ ∈ ones K p ↔ (v K p σ).f = 1 := by
  simp [ones, v]
lemma onto (p : Nat.Primes) (w : FinPlace K) (hw : w ∈ ones K p) :
    ∃ σ, v K p σ = w := by
  obtain ⟨ι,h⟩ := pPlace_surjective K p.val ⟨w,mem_pPlaces.mp (Finset.mem_filter.mp hw).1⟩
  obtain ⟨σ,rfl⟩ := exists_gq_comp (emb p) ι
  exact ⟨σ,congrArg Subtype.val h⟩
variable {K} {q : GQ →* G} {H : Subgroup G} (hK : GK K = H.comap q)
  {p : Nat.Primes} (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal K ι)
include hK hu
lemma criterion (σ : GQ) :
    v K p σ ∈ ones K p ↔ twist q p (q σ) ∈ H := by
  have hg : IsGeoFrob (g p) p.val := (exists_geoFrob p.val).choose_spec
  have he := hg.pow_mem_iff (hu (embAt p σ)) 1
  rw [pow_one, Nat.dvd_one, resDeg_eq_f] at he
  rw [mem, v, ← he, mem_localGal, hK, Subgroup.mem_comap, embAt, resQ_pre,
    map_mul, map_mul, map_inv]
  rfl
lemma fiber (σ τ : GQ) (hs : v K p σ ∈ ones K p) :
    v K p σ = v K p τ ↔ (q σ)⁻¹ * q τ ∈ H := by
  have htop : localGal K (embAt p σ) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg]
    rw [(inertia_le_localGal_iff ..).mp (hu _), one_mul]
    exact (mem ..).mp hs
  rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, ← hK, mem_GK, v, v, finPlace_eq_iff]
  constructor
  · intro h x hx
    obtain ⟨g,hg⟩ := h.exists_post_eq
    have hg' : g ∈ localGal K (embAt p σ) := htop ▸ trivial
    have he := hg x hx
    rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at he
    change σ.symm (τ x) = x
    rw [← show σ x = τ x from (emb p).injective he, σ.symm_apply_apply]
  · intro h x hx
    change ‖emb p (σ x)‖ = ‖emb p (τ x)‖
    rw [← σ.apply_symm_apply (τ x), show σ.symm (τ x) = x from h x hx]
lemma sym_membership [Fintype G] (sur : Function.Surjective q) (a : ℝ) :
    (∑ x, if twist q p x ∈ H then a else 0) =
      (∑ x : G, if x ∈ H then a else 0) * (ones K p).card := by
  choose f hf using sur
  have ht x :
      (if twist q p x ∈ H then a else 0) =
        ∑ w ∈ ones K p, if w = v K p (f x) then a else 0 := by
    have h := criterion hK hu (f x)
    rw [hf] at h
    simp [h]
  simp_rw [ht]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨σ,rfl⟩ := onto K p w hw
  simp_rw [fun x => fiber hK hu σ (f x) hw, hf]
  exact Equiv.sum_comp (Equiv.mulLeft (q σ)⁻¹) (fun x => if x ∈ H then a else 0)
end
variable [Fintype G] (q : GQ →* G)
public def Good (f : G → ℝ) :=
  HasMean (fun p => ∑ x, f (twist q p x)) (∑ x, f x)
lemma good_sum {I : Type} [Fintype I] (f : I → G → ℝ) (h : ∀ i, Good q (f i)) :
    Good q (fun x => ∑ i, f i x) := by
  unfold Good
  rw [Finset.sum_comm]
  exact (HasMean.sum h).congr (Eventually.of_forall fun _ => Finset.sum_comm)
variable [Thesis.LTheory.{0}] (sur : Function.Surjective q) (lc : IsLocallyConstant q)
include sur lc
theorem good_subgroup (H : Subgroup G) (a : ℝ) :
    Good q (fun x => if x ∈ H then a else 0) := by
  obtain ⟨K,_,hK⟩ := exists_GK_eq (H.comap q) (lc H)
  have h := (hasMean_ones K).const_mul (∑ x : G, if x ∈ H then a else 0)
  rw [mul_one] at h
  refine h.congr ?_
  filter_upwards [eventually_inertia_le K] with p hu
  exact (sym_membership hK hu sur a).symm
theorem good_generated (w : Subgroup G → ℝ) :
    Good q (fun x => w (Subgroup.zpowers x)) := by
  let := Fintype.ofFinite (Subgroup G)
  obtain ⟨c,hc⟩ := expand w
  simp_rw [← hc, Subgroup.zpowers_le]
  exact good_sum _ _ (fun H => good_subgroup q sur lc H _)
theorem total :
    HasMean (fun _ => Fintype.card G) (Fintype.card G) := by
  simpa [Good] using good_generated q sur lc (fun _ => 1)
variable (Q : GQ → Prop)
  (hc : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
  (hw : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
include hc hw
theorem passing :
    HasMean (fun p => if Q (F p) then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) := by
  let W (H : Subgroup G) := ∃ σ, Q σ ∧ Subgroup.zpowers (q σ) = H
  let w (H) : ℝ := if W H then 1 else 0
  let f (x : G) := w (Subgroup.zpowers x)
  have resp (σ τ) (he : Subgroup.zpowers (q σ) = Subgroup.zpowers (q τ)) : Q σ ↔ Q τ := by
    obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.le)
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr (Subgroup.zpowers_le.mp he.ge)
    exact hw σ τ m n hm.symm hn.symm
  have mf σ : f (q σ) = if Q σ then 1 else 0 := by
    have : W (Subgroup.zpowers (q σ)) ↔ Q σ :=
      ⟨by rintro ⟨_,h,e⟩; exact (resp _ _ e).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    simp [f, w, this]
  have mx x : f x = if x ∈ q '' {σ | Q σ} then 1 else 0 := by
    obtain ⟨σ,rfl⟩ := sur x
    have : q σ ∈ q '' {σ | Q σ} ↔ Q σ :=
      ⟨by rintro ⟨τ,h,e⟩; exact (resp τ σ (by rw [e])).mp h,
       fun h => ⟨σ,h,rfl⟩⟩
    rw [mf, this]
  have eq : ∑ x, f x = (q '' {σ | Q σ}).ncard := by
    simp_rw [mx]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card]
    congr 2
    ext
    simp
  have mt (p x) : f (twist q p x) = if Q (F p) then 1 else 0 := by
    obtain ⟨τ,rfl⟩ := sur x
    rw [show twist q p (q τ) = q (τ⁻¹ * F p * τ⁻¹⁻¹) by simp [twist],
      mf, hc]
  rw [← eq]
  refine HasMean.congr (good_generated q sur lc w) (Eventually.of_forall fun p => ?_)
  change ∑ x, f (twist q p x) = _
  simp_rw [mt]
  split <;> simp
theorem equidistribution (P : Nat.Primes → Prop)
    (hp : ∀ᶠ p : Nat.Primes in cofinite, P p ↔ Q (F p)) :
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / (Fintype.card G : ℝ))) := by
  have hp' : HasMean (fun p => if P p then Fintype.card G else 0)
      ((q '' {σ | Q σ}).ncard) :=
    (passing q sur lc Q hc hw).congr (hp.mono (by intro p he; simp only [he]))
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  refine (Tendsto.div hp' (total q sur lc) hn).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn'
  have hp : (1 : ℝ) < n := by exact_mod_cast hn'
  have hl : Real.log n / n ≠ 0 :=
    div_ne_zero (Real.log_pos hp).ne' (zero_lt_one.trans hp).ne'
  rw [show {p : Nat.Primes | p.val ≤ n} = primes n by ext; simp [mem_primes],
    show {p : Nat.Primes | p.val ≤ n ∧ P p} = (primes n).filter P by ext; simp [mem_primes],
    Set.ncard_coe_finset, Set.ncard_coe_finset, Pi.div_apply, mul_div_mul_left _ _ hl,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_div_mul_right _ _ hn]
end Cyclic
theorem CyclicChebotarev.of_hypotheses : Thesis.LTheory.{0} → CyclicChebotarev := by
  intro _ G _ _ q lc Q hc hw P hp
  let := Fintype.ofFinite q.range
  have den : (Set.range q).ncard = Fintype.card q.range := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have num : (q '' {σ | Q σ}).ncard = (q.rangeRestrict '' {σ | Q σ}).ncard := by
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun x => x ∈ q.range)),
      Set.image_image]
    rfl
  rw [num, den]
  refine Cyclic.equidistribution q.rangeRestrict q.rangeRestrict_surjective ?_ Q hc ?_ P ?_
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro σ
    obtain ⟨U, ho, hσ, hf⟩ := (IsLocallyConstant.iff_exists_open _).mp lc σ
    exact ⟨U, ho, hσ, fun τ ht => Subtype.ext (hf τ ht)⟩
  · intro σ τ m n hm hn
    exact hw σ τ m n (congrArg Subtype.val hm) (congrArg Subtype.val hn)
  · exact hp.mono fun p h =>
      h (Cyclic.emb p) (Cyclic.g p) (exists_geoFrob p.val).choose_spec
end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.LocalHaar ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Place
variable {K : Type*} [Field K] [NumberField K]
open scoped Pointwise NNReal ENNReal
open Metric Thesis
lemma dx_fin_closedBall_one (v : FinPlace K) :
    (fin v).dx (closedBall 0 1) =
      v.asIdeal.absNorm * (fin v).dx (ball 0 1) := by
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  choose r hr using (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let j (a : 𝓞 K) := algebraMap K (fin v).Completion (a : K)
  have hdist (a b : 𝓞 K) :
      dist (j a) (j b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
    rw [Ideal.Quotient.eq, ← FinPlace.abv_lt_one_iff]
    simp [j, dist_eq_norm, ← map_sub]
  have d : Pairwise (Function.onFun Disjoint (fun i => ball (j (r i)) 1)) := by
    intro i k ne
    refine disjoint_left.mpr fun x h h' => ne ?_
    have e := (hdist (r i) (r k)).mp ((IsUltrametricDist.dist_triangle_max _ x _).trans_lt
      (max_lt (by rw [dist_comm]; exact h) h'))
    rwa [hr,hr] at e
  have cover : closedBall 0 1 = ⋃ i, ball (j (r i)) 1 := by
    ext x
    rw [mem_closedBall, mem_iUnion]
    constructor
    · intro hx
      rw [dist_zero_right] at hx
      obtain ⟨a,ha⟩ := v.approx_integer x hx zero_lt_one
      refine ⟨Ideal.Quotient.mk v.asIdeal a, (IsUltrametricDist.dist_triangle_max x (j a) _).trans_lt
        (max_lt (by rw [dist_comm, dist_eq_norm]; exact ha)
          ((hdist ..).mpr (hr _).symm))⟩
    · rintro ⟨i,hi⟩
      refine (IsUltrametricDist.dist_triangle_max x (j (r i)) _).trans (max_le (le_of_lt hi) ?_)
      simpa [j] using v.abv_le_one (r i)
  rw [cover, measure_iUnion d (fun i => measurableSet_ball)]
  have vol (x) : (fin v).dx (ball x 1) = (fin v).dx (ball 0 1) := by
    rw [← vadd_ball_zero 1 x, measure_vadd]
  simp_rw [show ∀ i, _ from fun i => vol (j (r i))]
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rfl
variable (v : Place K)
lemma distrib_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ≥0∞) =
      v.dx (ball 0 ‖a.val‖) / v.dx (ball 0 1) := by
  rw [distribHaarChar_eq_div (measure_ball_pos v.dx 0 zero_lt_one).ne'
    measure_ball_lt_top.ne, Units.smul_def, smul_unitBall a.ne_zero]
private lemma distrib_real_of {a : v.Completionˣ} (r : ℝ) (hr : 0 ≤ r)
    (h : v.dx (ball 0 ‖a.val‖) = ENNReal.ofReal r * v.dx (ball 0 1)) :
    (distribHaarChar v.Completion a : ℝ) = r := by
  rw [← ENNReal.coe_toReal]
  rw [distrib_eq, h, ENNReal.mul_div_cancel_right (measure_ball_pos _ _ zero_lt_one).ne'
    measure_ball_lt_top.ne, ENNReal.toReal_ofReal hr]
private lemma distrib_step (w : FinPlace K) (a : (fin w).Completionˣ) (ha : ‖a.val‖ = w.step) :
    (distribHaarChar (fin w).Completion a : ℝ) = w.step ^ w.deg := by
  rw [w.step_pow_deg]
  apply distrib_real_of _ _ (by positivity)
  have heq : ball (0 : (fin w).Completion) w.step = closedBall 0 1 := by
    ext x; simpa using w.norm_lt_step_iff x
  rw [ha, heq, dx_fin_closedBall_one, ENNReal.ofReal_natCast]
lemma distribHaarChar_eq (a : v.Completionˣ) :
    (distribHaarChar v.Completion a : ℝ) = v.moduleCharacter a := by
  cases v with
  | inf w =>
    apply distrib_real_of _ _ ((inf w).moduleCharacter_nonneg _)
    rw [Measure.addHaar_ball _ _ (norm_nonneg _), Infinity.finrank]
    rfl
  | fin w =>
    obtain ⟨n,hn⟩ := w.norm_eq_step a.ne_zero
    obtain ⟨b,hb⟩ := w.ord_surjective (-1)
    have hb' : ‖b.val‖ = w.step := by rw [w.norm_eq, hb, neg_neg, zpow_one]
    have e : distribHaarChar (fin w).Completion a = distribHaarChar (fin w).Completion (b^n) := by
      apply ENNReal.coe_injective
      rw [distrib_eq, distrib_eq, Units.val_zpow_eq_zpow_val, norm_zpow, hb', hn]
    rw [e, map_zpow, NNReal.coe_zpow, distrib_step _ _ hb', moduleCharacter_def, hn, deg_fin,
      ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
lemma dx_smul (a : v.Completionˣ) (s : Set v.Completion) :
    v.dx (a • s) = ENNReal.ofReal (v.moduleCharacter a) * v.dx s := by
  rw [← distribHaarChar_mul, ← distribHaarChar_eq, ENNReal.ofReal_coe_nnreal]
lemma map_mul_dx (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change v.dx ((a • ·) ⁻¹' s) = _
  rw [preimage_smul, dx_smul, Units.val_inv_eq_inv_val, map_inv₀]
  rfl
lemma integral_mul_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : v.Completionˣ) (f : v.Completion → E) :
    ∫ x, f (a.val * x) ∂v.dx = (v.moduleCharacter a)⁻¹ • ∫ x, f x ∂v.dx := by
  have he : MeasurableEmbedding (a.val * ·) :=
    (Homeomorph.mulLeft₀ _ a.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_mul_dx, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos _)).le]
lemma fourier_dilate (f : v.Completion → ℂ) (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x) := by
  unfold fourier
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← integral_mul_dx]
  congr 1
  funext y
  rw [mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]
lemma measurableEmbedding_val : MeasurableEmbedding (Units.val : v.Completionˣ → _) :=
  Units.isOpenEmbedding_val.measurableEmbedding
public def unitsDx : Measure v.Completionˣ := v.dx.comap Units.val
lemma map_unitsDx : v.unitsDx.map Units.val = v.dx := by
  rw [unitsDx, v.measurableEmbedding_val.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [show ∀ᵐ x ∂v.dx, x ≠ 0 by simp [ae_iff]] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩
lemma map_mul_unitsDx (a : v.Completionˣ) :
    v.unitsDx.map (a * ·) = ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.unitsDx := by
  have h := v.measurableEmbedding_val
  apply h.map_injective
  rw [Measure.map_smul, map_unitsDx, ← map_mul_dx]
  conv_rhs =>
    rw [← map_unitsDx, Measure.map_map (by fun_prop) h.measurable]
  rw [Measure.map_map h.measurable (by fun_prop)]
  rfl
public instance : v.unitsDx.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ Units.isOpenEmbedding_val
public instance : IsFiniteMeasureOnCompacts v.unitsDx := by
  constructor
  intro s hs
  rw [unitsDx, v.measurableEmbedding_val.comap_apply]
  exact (hs.image Units.continuous_val).measure_lt_top
private def weightDmul (a : v.Completionˣ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.moduleCharacter a)⁻¹)
private lemma densityDmul_def :
    v.densityDmul = v.unitsDx.withDensity v.weightDmul := rfl
private lemma weightDmul_pos (a) : 0 < v.weightDmul a :=
  ENNReal.ofReal_pos.mpr (inv_pos.mpr (v.moduleCharacter_pos _))
private lemma weightDmul_fin (a) : v.weightDmul a < ∞ := ENNReal.ofReal_lt_top
private lemma weightDmul_mul (a b) :
    v.weightDmul (a*b) = v.weightDmul a * v.weightDmul b := by
  rw [weightDmul, Units.val_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_pos.mpr (v.moduleCharacter_pos _)).le]
  rfl
lemma continuous_inv_moduleCharacter :
    Continuous (fun a : v.Completionˣ => (v.moduleCharacter a)⁻¹) :=
  Continuous.inv₀ (v.continuous_moduleCharacter.comp Units.continuous_val) (fun a => (v.moduleCharacter_pos a).ne')
private lemma weightDmul_measurable : Measurable v.weightDmul :=
  (ENNReal.continuous_ofReal.comp v.continuous_inv_moduleCharacter).measurable
public instance : v.densityDmul.IsHaarMeasure := by
  rw [densityDmul_def]
  have : IsLocallyFiniteMeasure (v.unitsDx.withDensity v.weightDmul) :=
    IsLocallyFiniteMeasure.withDensity_ofReal v.continuous_inv_moduleCharacter
  have : (v.unitsDx.withDensity v.weightDmul).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' v.weightDmul_measurable.aemeasurable
      (Eventually.of_forall fun a => (v.weightDmul_pos a).ne')).isOpenPosMeasure
  refine { map_mul_left_eq_self := fun a => ?_ }
  ext s hs
  have hm : Measurable (a * ·) := by fun_prop
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  apply (ENNReal.mul_right_inj (v.weightDmul_pos a).ne' (v.weightDmul_fin a).ne).mp
  have h := setLIntegral_map (μ := v.unitsDx) hs v.weightDmul_measurable hm
  simp_rw [map_mul_unitsDx, Measure.restrict_smul, lintegral_smul_measure, weightDmul_mul] at h
  rw [lintegral_const_mul' _ _ (v.weightDmul_fin _).ne] at h
  exact h.symm
lemma dmul_of_isInf (hv : v.IsInf) : v.dmul = v.densityDmul := by
  rw [dmul, if_pos hv, if_pos (inferInstance : v.densityDmul.IsHaarMeasure)]
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma weightDmul_toReal (a) :
    (v.weightDmul a).toReal = (v.moduleCharacter a.val)⁻¹ :=
  ENNReal.toReal_ofReal (inv_pos.mpr (v.moduleCharacter_pos a)).le
lemma dmul_transfer (hv : v.IsInf)
    (f : v.Completionˣ → E) (g : v.Completion → E)
    (h : ∀ x : v.Completionˣ, (v.moduleCharacter x)⁻¹ • f x = g x) :
    (Integrable f v.dmul ↔ Integrable g v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, g x ∂v.dx := by
  rw [dmul_of_isInf v hv, densityDmul_def, ← map_unitsDx,
    v.measurableEmbedding_val.integral_map, v.measurableEmbedding_val.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin),
    integral_withDensity_eq_integral_toReal_smul v.weightDmul_measurable
      (Eventually.of_forall v.weightDmul_fin)]
  simp [weightDmul_toReal,h,Function.comp_def]
end
lemma dmul_unitOf (hv : v.IsInf) (f : v.Completionˣ → ℂ) :
    (Integrable f v.dmul ↔ Integrable (fun x => f (unitOf x) / v.moduleCharacter x) v.dx) ∧
    ∫ x, f x ∂v.dmul = ∫ x, f (unitOf x) / v.moduleCharacter x ∂v.dx := by
  apply dmul_transfer v hv
  intro x
  rw [Complex.real_smul, Complex.ofReal_inv, unitOf_val, div_eq_inv_mul]
private lemma scaled_volume {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) (h₀ : 0 < μ s) (h₁ : μ s < ∞) :
    (ENNReal.ofReal (positiveOrOne ((μ.real s)⁻¹)) • μ) s = 1 := by
  have hp := ENNReal.toReal_pos h₀.ne' h₁.ne
  rw [Measure.smul_apply, smul_eq_mul, measureReal_def, positiveOrOne, if_pos (inv_pos.mpr hp),
    ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal h₁.ne, ENNReal.inv_mul_cancel h₀.ne' h₁.ne]
lemma dmul_units (w : FinPlace K) :
    (fin w).dmul ((fin w).subgroup : Set _) = 1 := by
  have hv := not_isInf_fin w
  have e : {x : (fin w).Completionˣ | ‖x.val‖ = 1} = ((fin w).subgroup : Set _) := by
    ext; simp
  rw [dmul, if_neg hv, e]
  exact scaled_volume _ _
    ((fin w).isOpen_subgroup.measure_pos _ ⟨1, Subgroup.one_mem _⟩)
    (((fin w).isCompact_subgroup hv).measure_lt_top)
namespace Infinity
variable {w : InfinitePlace K}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NumberField K] in
lemma degReal (hw : w.IsReal) : (inf w).deg = 1 :=
  InfinitePlace.mult_isReal ⟨w,hw⟩
omit [NumberField K] in
lemma degComplex (hw : w.IsComplex) : (inf w).deg = 2 :=
  InfinitePlace.mult_isComplex ⟨w,hw⟩
lemma moduleReal (hw : w.IsReal) (x) :
    (inf w).moduleCharacter x = |equivReal hw x| := by
  rw [moduleCharacter_def, degReal hw, pow_one, ← Real.norm_eq_abs, norm_equivReal]
lemma moduleComplex (hw : w.IsComplex) (x) :
    (inf w).moduleCharacter x = ‖equivComplex hw x‖^2 := by
  rw [moduleCharacter_def, degComplex hw, norm_equivComplex]
lemma integral_dx_real (hw : w.IsReal) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = ∫ x, f ((equivReal hw).symm x) := by
  rw [dx_real hw]
  let e := (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  exact e.measurableEmbedding.integral_map f
lemma integral_dx_complex (hw : w.IsComplex) (f : (inf w).Completion → E) :
    ∫ x, f x ∂(inf w).dx = (2 : ℝ) • ∫ x, f ((equivComplex hw).symm x) := by
  rw [dx_complex hw]
  have he : MeasurableEmbedding (equivComplex hw).symm :=
    (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [he.integral_map, integral_smul_measure]
  simp
lemma dmul_real (hw : w.IsReal)
    (f : (inf w).Completionˣ → ℂ) (g : ℝ → ℂ)
    (h : ∀ x : (inf w).Completionˣ, f x / (|equivReal hw x| : ℝ) = g (equivReal hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivReal hw x)) (by
    intro x
    rw [←h, moduleReal hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivReal hw).symm :=
      (equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_real hw, emb.integrable_map_iff]
    simp [Function.comp_def]
  · rw [integral_dx_real hw]; simp
lemma dmul_complex (hw : w.IsComplex)
    (f : (inf w).Completionˣ → ℂ) (g : ℂ → ℂ)
    (h : ∀ x : (inf w).Completionˣ,
      f x / (‖equivComplex hw x‖^2 : ℝ) = g (equivComplex hw x)) :
    (Integrable f (inf w).dmul ↔ Integrable g) ∧
    ∫ x, f x ∂(inf w).dmul = 2 * ∫ x, g x := by
  obtain ⟨hi,he⟩ := dmul_transfer (inf w) rfl f (fun x => g (equivComplex hw x)) (by
    intro x
    rw [←h, moduleComplex hw, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])
  refine ⟨hi.trans ?_, he.trans ?_⟩
  · have emb : MeasurableEmbedding (equivComplex hw).symm :=
      (equivComplex hw).symm.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [dx_complex hw, emb.integrable_map_iff,
      integrable_smul_measure (by norm_num) (by simp)]
    simp [Function.comp_def]
  · rw [integral_dx_complex hw, Complex.real_smul]; simp
end Infinity
private lemma eLp_le_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) {C : ℝ} (hc : 0 ≤ C) :
    eLpNorm f 1 μ ≤ ENNReal.ofReal C ↔ Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  by_cases hi : Integrable f μ
  · rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ENNReal.ofReal_le_ofReal_iff hc]
    simp [hi, abs_of_nonneg (hp _)]
  simp only [hi, false_and, iff_false]
  intro h
  have hf : MemLp f 1 μ := ⟨hm.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  exact hi (memLp_one_iff_integrable.mp hf)
private lemma contraction_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (ht : MeasurableEmbedding T) {c d : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hd : 0 ≤ d) (hcd : c*d < 1) (hmap : μ.map T = ENNReal.ofReal d • μ)
    {s : Set α} (hs : MeasurableSet s) (hs' : μ s < ∞)
    {f : α → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1)
    (h : ∀ x ∉ s, f x ≤ c * f (T x)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ μ.real s / (1 - c*d) := by
  have hd' := sub_pos.mpr hcd
  have hc0 := div_nonneg (measureReal_nonneg (μ := μ) (s := s)) hd'.le
  let F (n : ℕ) (x) := max 0 (f x - c^n)
  have hfm (n) : Measurable (F n) := measurable_const.max (hm.sub_const _)
  have hfp (n x) : 0 ≤ F n x := le_max_left ..
  rw [← eLp_le_iff hm hp hc0]
  have htend (x) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [sub_zero,max_eq_right (hp x)] using
      (tendsto_const_nhds (x := (0:ℝ))).max
        ((tendsto_const_nhds (x := f x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc'))
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_)
    (fun n => (hfm n).aestronglyMeasurable) (Eventually.of_forall htend)
  rw [eLp_le_iff (hfm n) (hfp n) hc0]
  induction n with
  | zero =>
    have he : F 0 = 0 := by funext x; simp [F,hb]
    simp [he,hc0]
  | succ n ih =>
    have step (x) : F (n+1) x ≤ s.indicator 1 x + c * F n (T x) := by
      have hmul := mul_nonneg hc (hfp n (T x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (max_le zero_le_one ((sub_le_self _ (pow_nonneg hc _)).trans (hb _))).trans
          (le_add_of_nonneg_right hmul)
      rw [indicator_of_notMem hx, zero_add]
      refine max_le hmul (le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) hc))
      rw [pow_succ', mul_sub]
      gcongr
      exact h x hx
    have hi : Integrable (s.indicator (1 : α → ℝ)) μ :=
      (integrable_indicator_iff hs).mpr (integrableOn_const hs'.ne)
    have hi' : Integrable (fun x => c * F n (T x)) μ := by
      apply Integrable.const_mul
      apply (ht.integrable_map_iff (g := F n)).mp
      rw [hmap]
      exact ih.1.smul_measure ENNReal.ofReal_ne_top
    have hi'' := (hi.add hi').mono_nonneg (hfm _).aestronglyMeasurable
      (Eventually.of_forall (hfp _)) (Eventually.of_forall step)
    refine ⟨hi'', (integral_mono hi'' (hi.add hi') step).trans ?_⟩
    rw [integral_add' hi hi', integral_indicator_one hs, integral_const_mul,
      ← ht.integral_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul,
      ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc hd)
    linarith [div_mul_cancel₀ (μ.real s) hd'.ne']
lemma exists_large_unit : ∃ a : v.Completionˣ, 1 < ‖a.val‖ := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm v.Completion
  exact ⟨Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)), ha⟩
lemma one_lt_mc {x : v.Completion} (hx : 1 < ‖x‖) : 1 < v.moduleCharacter x :=
  one_lt_pow₀ hx v.deg_pos.ne'
lemma one_le_mc {x : v.Completion} (hx : 1 ≤ ‖x‖) : 1 ≤ v.moduleCharacter x :=
  one_le_pow₀ hx
lemma mc_le_one {x : v.Completion} (hx : ‖x‖ ≤ 1) : v.moduleCharacter x ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) hx
public def invCube (x : v.Completion) : ℝ :=
  (max 1 (v.moduleCharacter x) ^ 3)⁻¹
lemma invCube_small (x : v.Completion) (hx : ‖x‖ ≤ 1) : v.invCube x = 1 := by
  simp [invCube, mc_le_one v hx]
lemma invCube_nonneg (x) : 0 ≤ v.invCube x := by
  unfold invCube; positivity
lemma invCube_le (x) : v.invCube x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left ..))
lemma continuous_invCube : Continuous v.invCube := by
  unfold invCube
  exact Continuous.inv₀ ((continuous_const.max v.continuous_moduleCharacter).pow 3) (fun x => by positivity)
lemma invCube_bound (a : v.Completionˣ) (ha : 1 < ‖a.val‖) :
    Integrable v.invCube v.dx ∧
    (∫ x, v.invCube x ∂v.dx) ≤ v.dx.real (ball 0 ‖a.val‖) / (1 - (v.moduleCharacter a ^ 2)⁻¹) := by
  have ha' := v.one_lt_mc ha
  have hp := zero_lt_one.trans ha'
  have he : (v.moduleCharacter a ^ 2)⁻¹ = (v.moduleCharacter a ^ 3)⁻¹ * v.moduleCharacter a := by
    field_simp
  rw [he]
  refine contraction_bound
    (T := fun x => (a⁻¹).val * x)
    (Homeomorph.mulLeft₀ _ (a⁻¹).ne_zero).measurableEmbedding (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide))) hp.le
    (by rw [←he]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha' (by decide)))
    ?_ measurableSet_ball measure_ball_lt_top v.continuous_invCube.measurable v.invCube_nonneg
    v.invCube_le ?_
  · rw [map_mul_dx, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  intro x hx
  have hx' : ‖a.val‖ ≤ ‖x‖ := by simpa using hx
  rw [Units.val_inv_eq_inv_val]
  have h : 1 ≤ ‖a.val⁻¹ * x‖ := by
    rw [norm_mul,norm_inv,le_inv_mul_iff₀ (zero_lt_one.trans ha),mul_one]
    exact hx'
  rw [invCube, invCube, max_eq_right (v.one_le_mc (ha.le.trans hx')),
    max_eq_right (v.one_le_mc h), map_mul, map_inv₀,
    ← mul_inv, ← mul_pow, mul_inv_cancel_left₀ hp.ne']
lemma integrable_invCube : Integrable v.invCube v.dx := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  exact (v.invCube_bound a ha).1
lemma invCube_bound_fin (w : FinPlace K)
    (hv : (fin w).dx ((fin w).subring : Set _) = 1) :
    (∫ x, (fin w).invCube x ∂(fin w).dx) ≤
      (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2:ℝ)))⁻¹ := by
  obtain ⟨a,ha⟩ := w.ord_surjective (-1)
  have ha' : ‖a.val‖ = w.step := by rw [w.norm_eq,ha,neg_neg,zpow_one]
  have he : ball (0 : (fin w).Completion) w.step = ((fin w).subring : Set _) := by
    ext x; simpa using w.norm_lt_step_iff x
  refine ((fin w).invCube_bound a (ha'.symm ▸ w.one_lt_step)).2.trans_eq ?_
  rw [moduleCharacter_def, ha', deg_fin, w.step_pow_deg, he, measureReal_def, hv,
    ENNReal.toReal_one, one_div, Real.rpow_neg (by positivity)]
  norm_num
public def smallPower (s : ℝ) (x : v.Completionˣ) : ℝ :=
  if ‖x.val‖ ≤ 1 then (v.moduleCharacter x)^s else 0
lemma smallPower_nonneg (s) (x) : 0 ≤ v.smallPower s x := by
  unfold smallPower
  split
  · exact Real.rpow_nonneg (v.moduleCharacter_pos x).le _
  exact le_rfl
lemma isCompact_units_preimage {s : Set v.Completion}
    (hs : IsCompact s) (h0 : 0 ∉ s) : IsCompact (Units.val ⁻¹' s) := by
  have sub : s ⊆ range Units.val := fun x hx =>
    ⟨Units.mk0 x (by rintro rfl; contradiction), rfl⟩
  rwa [Units.isEmbedding_val₀.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]
lemma isCompact_units_shell {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : v.Completionˣ | ‖x.val‖ ∈ Icc r R} := by
  apply v.isCompact_units_preimage (s := {x | ‖x‖ ∈ Icc r R})
  · apply (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    simpa using hx.2
  simp [hr.not_ge]
lemma integrable_smallPower {s : ℝ} (hs : 0 < s) :
    Integrable (v.smallPower s) v.dmul := by
  obtain ⟨a,ha⟩ := v.exists_large_unit
  have hp := Real.one_lt_rpow (v.one_lt_mc ha) hs
  have hc := inv_lt_one_of_one_lt₀ hp
  have hc0 := inv_pos.mpr (zero_lt_one.trans hp)
  have ha' := zero_lt_one.trans ha
  have hcp := v.isCompact_units_shell (inv_pos.mpr ha') 1
  refine (contraction_bound (T := fun x => a*x) (Homeomorph.mulLeft a).measurableEmbedding hc0.le hc
    zero_le_one (by rwa [mul_one]) (by simpa using map_mul_left_eq_self v.dmul a)
    hcp.measurableSet hcp.measure_lt_top ?_ (v.smallPower_nonneg s) ?_ ?_).1
  · exact Measurable.ite (measurableSet_le (continuous_norm.comp Units.continuous_val).measurable measurable_const)
      ((v.continuous_moduleCharacter.comp Units.continuous_val).measurable.pow_const s) measurable_const
  · intro x
    unfold smallPower
    split
    · next hx => exact Real.rpow_le_one (v.moduleCharacter_pos x).le (v.mc_le_one hx) hs.le
    · exact zero_le_one
  · intro x hx
    rw [smallPower]
    split
    · next hx' =>
      have h : ‖x.val‖ ≤ ‖a.val‖⁻¹ := le_of_not_ge fun h => hx ⟨h,hx'⟩
      have h' : ‖(a*x).val‖ ≤ 1 := by rwa [Units.val_mul,norm_mul,← le_inv_mul_iff₀ ha',mul_one]
      rw [smallPower, if_pos h', Units.val_mul, map_mul,
        Real.mul_rpow (v.moduleCharacter_pos a).le (v.moduleCharacter_pos x).le,
        inv_mul_cancel_left₀ (zero_lt_one.trans hp).ne']
    · exact mul_nonneg hc0.le (v.smallPower_nonneg _ _)
lemma Test.integrable_mul_power {v : Place K} {f : v.Completion → ℂ}
    (hf : v.Test f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : v.Completionˣ => ‖f x‖ * (v.moduleCharacter x)^s) v.dmul := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  obtain ⟨C,hc,hb⟩ := hf.decay n
  have hi := ((v.integrable_smallPower hs).add
    (v.integrable_smallPower (sub_pos.mpr hn)).comp_inv).const_mul C
  have hfc := hf.continuous
  apply hi.mono_nonneg
  · exact (((hfc.comp Units.continuous_val).norm).measurable.mul
      ((v.continuous_moduleCharacter.comp Units.continuous_val).measurable.pow_const s)).aestronglyMeasurable
  · exact Eventually.of_forall fun x =>
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v.moduleCharacter_pos x).le _)
  refine Eventually.of_forall fun x => ?_
  rw [Pi.add_apply,mul_add]
  specialize hb x
  have hp := v.moduleCharacter_pos x
  rcases le_total ‖x.val‖ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc.le (v.smallPower_nonneg _ _))
    rw [max_eq_left (v.mc_le_one h), one_pow, one_mul] at hb
    rw [smallPower, if_pos h]
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le _)
  · refine le_add_of_nonneg_of_le (mul_nonneg hc.le (v.smallPower_nonneg _ _)) ?_
    rw [max_eq_right (v.one_le_mc h)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (v.smallPower_nonneg _ _))
    have h' : ‖(x⁻¹).val‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h
    rw [smallPower, if_pos h', Units.val_inv_eq_inv_val, map_inv₀, Real.inv_rpow hp.le,
      ← Real.rpow_neg hp.le, mul_comm (_^n), mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add hp, neg_sub, add_sub_cancel]
end OAI.NumberTheory.Transcendence.Arith.Place
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Mellin ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
lemma analyticAt_power_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : X → ℝ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (f : X → ℂ) (hi : ∀ s : ℂ, Integrable (fun x => f x * (m x : ℂ)^s) μ)
    (s : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ x, f x * (m x : ℂ)^s ∂μ) s := by
  let F (t : ℂ) x := f x * (m x : ℂ)^t
  let G (t : ℂ) x := F t x * Complex.log (m x)
  have hd (x) (t) : HasDerivAt (F · x) (G t x) t := by
    have hn : (m x : ℂ) ≠ 0 := by exact_mod_cast (hp x).ne'
    unfold G F
    simp_rw [Complex.cpow_def_of_ne_zero hn, mul_assoc]
    exact (by simpa using (((hasDerivAt_id' t).const_mul (Complex.log (m x))).cexp.const_mul (f x)))
  suffices h : Differentiable ℂ (fun t => ∫ x, F t x ∂μ) from h.analyticAt _
  intro t
  have hb (x u) (hu : u.re ∈ Ioo (t.re-1) (t.re+1)) :
      ‖G u x‖ ≤ ‖F (t-2) x‖ + ‖F (t+2) x‖ := by
    simp only [G,F,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x),
      ← Complex.ofReal_log (hp x).le, Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    rw [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total 1 (m x) with h|h
    · refine le_add_of_nonneg_of_le (Real.rpow_nonneg (hp x).le _) ?_
      rw [abs_of_nonneg (Real.log_nonneg h)]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (hp x).le)
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← Real.rpow_add_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hu.2])
    · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg (hp x).le _)
      rw [abs_of_nonpos (Real.log_nonpos (hp x).le h), ← Real.log_inv]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr (hp x).le))
          (Real.rpow_nonneg (hp x).le _)
        _ ≤ _ := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub_one (hp x).ne']
          exact Real.rpow_le_rpow_of_exponent_ge (hp x) h (by linarith [hu.1])
  have hs : Complex.re ⁻¹' Ioo (t.re-1) (t.re+1) ∈ 𝓝 t :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hm' : AEStronglyMeasurable (G t) μ :=
    (hi t).1.mul (Measurable.aestronglyMeasurable (by fun_prop))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) hs (Eventually.of_forall fun u => (hi u).1) (hi t)
    hm' (Eventually.of_forall hb)
    ((hi (t-2)).norm.add (hi (t+2)).norm)
    (Eventually.of_forall fun x u _ => hd x u)).2.differentiableAt
end Thesis
namespace CFT.Hecke
open Thesis Place
variable (ψ : Hecke K)
lemma norm_zetaTwist (s : ℂ) (t : Idele K) :
    ‖ψ.zetaTwist s t‖ = Idele.moduleCharacter t ^ s.re := by
  rw [zetaTwist_apply,norm_mul,norm_coe_apply,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (Idele.moduleCharacter_pos t)]
lemma norm_localTwist (v : Place K) (s : ℂ) (x) :
    ‖ψ.localTwist v s x‖ = v.moduleCharacter x ^ s.re := by
  rw [localTwist_apply,norm_mul,norm_coe_component,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (v.moduleCharacter_pos x)]
lemma localZeta_integrable {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul := by
  have hc := hf.continuous
  exact (hf.integrable_mul_power hs).mono'
    ((hc.comp Units.continuous_val).mul (ψ.continuous_localTwist v s)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
    rw [norm_mul,norm_localTwist])
lemma localTwist_of_unit (w : FinPlace K) (h : ψ.Unramified w)
    (x : (fin w).Completionˣ) (hx : x ∈ (fin w).subgroup) (s) :
    ψ.localTwist (fin w) s x = 1 := by
  simp [localTwist_apply,h x hx,moduleCharacter_def,(mem_subgroup_fin ..).mp hx]
lemma eventually_localTwist :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, ∀ s, ψ.localTwist v s x = 1 :=
  eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => ψ.localTwist_of_unit w h)
lemma finite_localTwist (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) :=
  show ∀ᶠ v in cofinite, ψ.localTwist v s (t v) = 1 by
    filter_upwards [ψ.eventually_localTwist,t.eventually_mem] with v hv hx
    exact hv _ hx _
lemma prod_localTwist (s) (t : Idele K) :
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v) := by
  have h : HasProd (fun v => ψ.localTwist v s (t v)) (ψ.zetaTwist s t) :=
    (Idele.hasProd_single t).map (ψ.zetaTwist s) (ψ.continuous_zetaTwist s)
  exact h.tprod_eq.symm.trans (tprod_eq_finprod (ψ.finite_localTwist ..))
lemma localZeta_dilate (v : Place K) (f : v.Completion → ℂ) (a : v.Completionˣ) (s) :
    ψ.localZeta v (fun x => f (a.val * x)) s =
      ψ.localTwist v s (a⁻¹) * ψ.localZeta v f s := by
  unfold localZeta
  rw [← integral_mul_left_eq_self _ a⁻¹, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero,
    map_mul,mul_left_comm]
lemma localZeta_mul (v : Place K) (f : v.Completion → ℂ) (c : ℂ) (s) :
    ψ.localZeta v (fun x => c * f x) s = c * ψ.localZeta v f s := by
  simp only [localZeta,mul_assoc,integral_const_mul]
lemma localZeta_sub {v : Place K} {f g : v.Completion → ℂ}
    (hf : v.Test f) (hg : v.Test g) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (fun x => f x - g x) s = ψ.localZeta v f s - ψ.localZeta v g s := by
  simp only [localZeta,sub_mul]
  exact integral_sub (ψ.localZeta_integrable hf hs) (ψ.localZeta_integrable hg hs)
variable (w : FinPlace K)
lemma localTwist_uniformizer (h : ψ.Unramified w) (s) :
    ψ.localTwist (fin w) s w.uniformizer = (ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s) := by
  rw [localTwist_apply, h.euler_eq, moduleCharacter_def, deg_fin, w.norm_eq,
    w.ord_uniformizer, zpow_neg, zpow_one, inv_pow, w.step_pow_deg]
  rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    Complex.arg_ofReal_of_nonneg (by positivity), if_neg Real.pi_ne_zero.symm,
    Complex.ofReal_natCast, Complex.cpow_neg]
private lemma basic_diff (x : (fin w).Completion) :
    (fin w).basic x - (fin w).basic ((w.uniformizer⁻¹).val * x) =
      if ‖x‖ = 1 then 1 else 0 := by
  have e : ‖(w.uniformizer⁻¹).val * x‖ ≤ 1 ↔ ‖x‖ < 1 := by
    rw [← w.norm_lt_step_iff, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      w.norm_eq, w.ord_uniformizer, zpow_neg_one, inv_inv,
      mul_lt_iff_lt_one_right w.step_pos]
  simp only [basic,indicator,mem_ofPred,e]
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']
lemma localZeta_unitTest (s) :
    ψ.localZeta (fin w)
      (CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹)) s = 1 := by
  have e (x : (fin w).Completionˣ) :
      CFT.Char.unitTest _ ((ψ.component (fin w))⁻¹) x * ψ.localTwist (fin w) s x =
        ((fin w).subgroup : Set _).indicator (fun _ => (1 : ℂ)) x := by
    rw [Char.unitTest_val,localTwist_apply,moduleCharacter_def]
    have h : ((ψ.component (fin w) x) : ℂ) ≠ 0 := by
      apply norm_ne_zero_iff.mp; simp
    by_cases hx : ‖x.val‖ = 1 <;> simp [indicator,hx,h]
  simp_rw [localZeta,e]
  rw [integral_indicator (fin w).isOpen_subgroup.measurableSet, setIntegral_const,
    measureReal_def, dmul_units]
  simp
lemma localZeta_basic (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (fin w).basic s = (ψ.eulerDen w s)⁻¹ := by
  have hv := test_basic w
  have e := ψ.localZeta_sub hv (hv.dilate w.uniformizer⁻¹) hs
  rw [localZeta_dilate, inv_inv, localTwist_uniformizer _ _ h] at e
  apply eq_inv_of_mul_eq_one_left
  rw [eulerDen, mul_comm, sub_mul, one_mul, ← e, ← ψ.localZeta_unitTest w s]
  unfold localZeta
  congr 1
  funext x
  dsimp only
  rw [basic_diff,Char.unitTest_val]
  split
  · next hx => simp [h x ((mem_subgroup_fin ..).mpr hx)]
  rfl
lemma localZeta_basic_ram (h : ¬ ψ.Unramified w) (s : ℂ) :
    ψ.localZeta (fin w) (fin w).basic s = 0 := by
  unfold Unramified at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  have e := ψ.localZeta_dilate (fin w) (fin w).basic a⁻¹ s
  have hx := (mem_subgroup_fin ..).mp ha
  rw [funext (basic_dilate (a⁻¹).val (by simp [hx])),
    inv_inv,localTwist_apply,moduleCharacter_def,hx,one_pow,
    Complex.ofReal_one,Complex.one_cpow,mul_one] at e
  by_contra h
  exact hn (Subtype.ext ((mul_eq_right₀ h).mp e.symm))
private lemma one_lt_q : 1 < (w.asIdeal.absNorm : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
lemma integral_norm_basic {s : ℂ} (hs : 0 < s.re) :
    (∫ x : (fin w).Completionˣ, ‖(fin w).basic x * ψ.localTwist (fin w) s x‖ ∂(fin w).dmul)
      = (1 - (w.asIdeal.absNorm : ℝ)^(-s.re))⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_natCast,Complex.ofReal_neg,
    ← integral_complex_ofReal]
  have e := localZeta_basic (1 : Hecke K) w unramified_one (s := s.re) (by simpa)
  rw [eulerDen,euler_one] at e
  change _ = (1 - 1 * _)⁻¹ at e
  rw [one_mul] at e
  rw [←e,localZeta]
  congr 1
  funext x
  rw [norm_mul,norm_localTwist,Complex.ofReal_mul,
    Complex.ofReal_cpow ((fin w).moduleCharacter_pos x).le, localTwist_apply]
  by_cases h : ‖x.val‖ ≤ 1 <;> simp [basic,h]
lemma norm_euler_term (h : ψ.Unramified w) (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ =
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  rw [norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (one_lt_q w)),
    Complex.neg_re,h.euler_eq,norm_coe_component,one_mul]
lemma norm_euler_term_le (s : ℂ) :
    ‖(ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (w.asIdeal.absNorm : ℝ) ^ (-s.re) := by
  by_cases h : ψ.Unramified w
  · exact (ψ.norm_euler_term w h s).le
  simp [euler,h, Real.rpow_nonneg]
lemma den_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen w s ≠ 0 := by
  by_cases h : ψ.Unramified w
  · intro he
    have eq := ψ.norm_euler_term w h s
    rw [←sub_eq_zero.mp he,norm_one] at eq
    have e : -s.re = 0 := (Real.strictMono_rpow_of_base_gt_one (one_lt_q w)).injective
      (eq.symm.trans (Real.rpow_zero _).symm)
    exact hs (by simpa using e)
  simp [eulerDen,euler,h]
variable {w} {f : (fin w).Completion → ℂ}
lemma localZeta_entire_of_vanish (hf : (fin w).Test f) (h0 : f 0 = 0) (s) :
    AnalyticAt ℂ (ψ.localZeta (fin w) f) s := by
  have hc : HasCompactSupport (fun x : (fin w).Completionˣ => f x) := by
    have h : 0 ∉ tsupport f := notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hf.1.eventually_eq 0] with x hx
      exact hx.trans h0)
    exact .of_support_subset_isCompact ((fin w).isCompact_units_preimage hf.2 h)
      (fun _ hx => subset_tsupport _ hx)
  unfold localZeta
  simp_rw [localTwist_apply, ← mul_assoc]
  apply analyticAt_power_integral (fun x : (fin w).Completionˣ => (fin w).moduleCharacter x)
    ((fin w).continuous_moduleCharacter.comp Units.continuous_val).measurable ((fin w).moduleCharacter_pos) (fun x => f x * (ψ.component (fin w) x : ℂ))
  intro t
  simp_rw [mul_assoc, ← localTwist_apply]
  have hfc := hf.continuous
  exact Continuous.integrable_of_hasCompactSupport ((hfc.comp Units.continuous_val).mul (ψ.continuous_localTwist (fin w) t)) hc.mul_right
lemma exists_localZeta_num (hf : (fin w).Test f) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re → ψ.localZeta (fin w) f s = F s * (ψ.eulerDen w s)⁻¹ := by
  let g (x) := f x - f 0 * (fin w).basic x
  have hg : (fin w).Test g := by
    unfold g
    simp_rw [sub_eq_add_neg, ← neg_mul]
    exact hf.add ((test_basic w).const_mul _)
  have h0 : g 0 = 0 := by simp [g,basic]
  refine ⟨fun s => ψ.localZeta (fin w) g s * ψ.eulerDen w s +
      (if ψ.Unramified w then f 0 else 0), fun s => ?_, fun s hs => ?_⟩
  · exact ((ψ.localZeta_entire_of_vanish hg h0 s).mul
      (ψ.analyticAt_eulerDen w s)).add analyticAt_const
  have e := ψ.localZeta_sub hf ((test_basic w).const_mul (f 0)) hs
  rw [localZeta_mul] at e
  rw [add_mul,mul_assoc,mul_inv_cancel₀ (ψ.den_ne w hs.ne'),mul_one,e]
  split
  · next h => rw [localZeta_basic _ _ h hs, sub_add_cancel]
  · next h => simp [localZeta_basic_ram _ _ h]
end CFT.Hecke
namespace CFT.Hecke
open Place Place.Infinity
variable (ψ : Hecke K) {w : InfinitePlace K}
lemma component_real_pow (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (x : (inf w).Completionˣ) :
    (ψ.component (inf w) x : ℂ) = (Real.sign (equivReal hw x) : ℂ)^k := by
  have hx : equivReal hw x ≠ 0 := (map_ne_zero_iff _ (equivReal hw).injective).mpr x.ne_zero
  simp only [component_inf, sign_real hw]
  split
  · next h => rw [Real.sign_of_pos h]; simp
  · next h =>
    rw [Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp h) hx),hk]
    simp
lemma localZeta_real (hw : w.IsReal) (k : ℕ) (hk : ψ.parity w = (-1)^k)
    (f : ℝ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivReal hw x)) s =
      ∫ x : ℝ, f x * (Real.sign x : ℂ)^k * (↑|x| : ℂ)^(s-1) := by
  apply (dmul_real hw _ _ _).2
  intro x
  rw [localTwist_apply, component_real_pow _ hw k hk, moduleReal hw]
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleReal hw] at hp
  rw [Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one,
    ← mul_assoc, mul_div_assoc]
lemma localZeta_complex (hw : w.IsComplex) (f : ℂ → ℂ) (s : ℂ) :
    ψ.localZeta (inf w) (fun x => f (equivComplex hw x)) s =
      2 * ∫ x : ℂ, f x * (‖x‖ : ℂ)^(2*(s-1)) := by
  apply (dmul_complex hw _ _ _).2
  intro x
  have hp := (inf w).moduleCharacter_pos x
  rw [moduleComplex hw] at hp
  have e (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ)^(2*(s-1)) = ((r^2 : ℝ) : ℂ)^(s-1) := by
    simpa using Complex.cpow_mul_ofReal_nonneg hr 2 (s-1)
  rw [localTwist_apply, component_inf, if_pos (sign_complex hw _), moduleComplex hw,
    e _ (norm_nonneg _), Complex.cpow_sub _ _ (by exact_mod_cast hp.ne'), Complex.cpow_one]
  have h1 : ((1:qbar) : ℂ) = 1 := rfl
  rw [h1,one_mul,mul_div_assoc]
end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Psi ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
open Function
namespace Thesis
public abbrev ArchPart (K : Type*) [Field K] [NumberField K] :=
  ∀ w : InfinitePlace K, (Place.inf w).Completion
namespace ArchPart
open Place.Infinity
public def tr (x : ArchPart K) : ℝ :=
  ∑ w, localTrace w (x w)
lemma continuous_tr : Continuous (tr (K := K)) := by
  unfold tr
  exact continuous_finsetSum _ fun w _ => (Place.Infinity.continuous_localTrace w).comp (continuous_apply w)
lemma tr_diag (x : K) :
    tr (algebraMap K (ArchPart K) x) = Algebra.trace ℚ K x := by
  have emb : (Algebra.trace ℚ K x : ℝ) = ∑ σ : K →+* ℂ, (σ x).re := by
    have h := trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ
    rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => σ x)] at h
    simpa using congrArg Complex.re h
  rw [emb, tr, ← Finset.sum_fiberwise _ InfinitePlace.mk (fun σ => (σ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ * (embedding w (algebraMap K _ x)).re = _
  rw [embedding_algebraMap, ← InfinitePlace.card_filter_mk_eq w, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ h => ?_
  rw [← (Finset.mem_filter.mp h).2]
  rcases InfinitePlace.embedding_mk_eq σ with h|h
  · rw [h]
  · rw [h]; rfl
lemma expand {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K) (x : ArchPart K) :
    ∑ i, tr (x * algebraMap K _ (b i)) • algebraMap K _ (b.traceDual i) = x := by
  refine (Place.denseRange_algebraMap_pi Place.inf_injective).induction_on x
    (isClosed_eq (continuous_finsetSum _ fun i _ =>
      (continuous_tr.comp (continuous_id.mul continuous_const)).smul continuous_const) continuous_id) ?_
  intro y
  have e := congrArg (algebraMap K (ArchPart K)) (b.traceDual.sum_repr y)
  simpa only [← map_mul, tr_diag, map_sum, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, map_rat_smul, Rat.cast_smul_eq_qsmul] using e
public def denomBound (v : FinPlace K) : ℝ :=
  max 1 (⨆ i, v.abv ((integralBasis K).traceDual i))
lemma one_le_denomBound (v : FinPlace K) : 1 ≤ denomBound v := le_max_left ..
lemma eventually_denomBound : ∀ᶠ v : FinPlace K in cofinite, denomBound v = 1 := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i, v.abv ((integralBasis K).traceDual i) ≤ 1 :=
    eventually_all.mpr fun i =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one ((integralBasis K).traceDual i))
  filter_upwards [h] with v hv
  exact max_eq_left (ciSup_le hv)
lemma of_integral_trace (x : ArchPart K)
    (h : ∀ a : 𝓞 K, phase (tr (x * algebraMap K _ (a : K))) = 1) :
    ∃ y : K, algebraMap K _ y = x ∧
      ∀ v : FinPlace K, ‖algebraMap K v.place.Completion y‖ ≤ denomBound v := by
  choose z hz using fun i => (phase_eq_one _).mp (h ((RingOfIntegers.basis K) i))
  refine ⟨∑ i, z i • (integralBasis K).traceDual i, ?_, fun v => ?_⟩
  · rw [map_sum]
    refine Eq.trans ?_ (expand (integralBasis K) x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, integralBasis_apply, hz, Int.cast_smul_eq_zsmul]
  · rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zero_le_one.trans (one_le_denomBound v)) fun i _ => ?_
    rw [map_zsmul]
    refine (IsUltrametricDist.norm_zsmul_le ..).trans ?_
    rw [Place.norm_algebraMap]
    exact le_max_of_le_right (le_ciSup (finite_range (fun i => v.abv ((integralBasis K).traceDual i))).bddAbove i)
variable (K) in
lemma compact_reps :
    ∃ s : Set (ArchPart K), IsCompact s ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K _ (a : K) ∈ s := by
  let g (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ArchPart K :=
    ∑ i, r i • algebraMap K _ ((integralBasis K) i)
  refine ⟨g '' Icc 0 1, isCompact_Icc.image ?_, fun x => ?_⟩
  · unfold g; fun_prop
  let c := fun i => tr (x * algebraMap K _ ((integralBasis K).traceDual i))
  refine ⟨∑ i, ⌊c i⌋ • (RingOfIntegers.basis K) i, fun i => Int.fract (c i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  have hc : g c = x := by
    simpa only [Module.Basis.traceDual_traceDual] using expand (integralBasis K).traceDual x
  unfold g
  simp_rw [Int.fract, sub_smul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) hc ?_
  simp only [integralBasis_apply, map_zsmul, map_sum,
    Int.cast_smul_eq_zsmul]
end ArchPart
lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase.map_add_eq_mul, ih]
lemma outside_finset {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset ι, ∀ i ∉ s, P i := by
  have hf : {i | ¬P i}.Finite := h
  exact ⟨hf.toFinset, by simp⟩
lemma prod_psiFin {x : ∀ v : FinPlace K, (Place.fin v).Completion} {y : K}
    (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) (hy : Congruent y x) :
    ∏ᶠ v, psiFin v (x v) = phase (-(Algebra.trace ℚ K y : ℝ)) := by
  obtain ⟨s,hs⟩ := outside_finset hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  swap
  · intro v hv
    by_contra hn
    exact hv (psiFin_eq_one _ _ (hs v hn))
  choose z hz using fun v => exists_representative v (x v)
  have hsum : Congruent (∑ v ∈ s, z v) x := by
    intro w
    have h : ‖algebraMap K _ (∑ v ∈ s, z v) - (if w ∈ s then x w else 0)‖ ≤ 1 := by
      rw [map_sum, ← Finset.sum_pi_single, ← Finset.sum_sub_distrib]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun v _ => hz v w)
    by_cases hw : w ∈ s
    · rwa [if_pos hw] at h
    rw [if_neg hw, sub_zero] at h
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (by rw [norm_neg]; exact hs w hw))
  rw [hy.phase_eq hsum, map_sum, Rat.cast_sum, ← Finset.sum_neg_distrib, phase_sum]
  exact Finset.prod_congr rfl fun v _ => psiFin_eq _ _ (hz v)
end Thesis
open Thesis
namespace Adele
lemma eventually_norm_le_fin (x : Adele K) :
    ∀ᶠ v : FinPlace K in cofinite, ‖x (.fin v)‖ ≤ 1 :=
  Place.eventually_iff_fin.mp x.eventually_norm_le
lemma eventually_psi :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, v.psi x = 1 :=
  Place.eventually_iff_fin.mpr (Eventually.of_forall fun w x hx =>
    Place.psi_fin_eq_one w x ((Place.mem_subring_fin ..).mp hx))
lemma finite_psi (x : Adele K) :
    HasFiniteMulSupport (fun v => Place.psi v (x v)) :=
  show ∀ᶠ v : Place K in cofinite, v.psi (x v) = 1 by
    filter_upwards [eventually_psi, x.eventually_mem] with v hv hx
    exact hv _ hx
public def psi : AddChar (Adele K) ℂ where
  toFun x := ∏ᶠ v, Place.psi v (x v)
  map_zero_eq_one' := by
    change ∏ᶠ v : Place K, v.psi 0 = 1
    simp
  map_add_eq_mul' x y := by
    change ∏ᶠ v, Place.psi v (x v + y v) = _
    simp_rw [AddChar.map_add_eq_mul]
    exact finprod_mul_distrib x.finite_psi y.finite_psi
lemma psi_def (x : Adele K) :
    psi x = ∏ᶠ v, Place.psi v (x v) := rfl
lemma continuous_psi : Continuous (psi (K := K)) :=
  RProd.continuous_tensor Place.isOpen_subring _ Place.continuous_psi eventually_psi
@[simp] lemma norm_psi (x : Adele K) : ‖psi x‖ = 1 := by
  change (normHom : ℂ →*₀ ℝ) (psi x) = _
  rw [psi_def, map_finprod _ x.finite_psi]
  simp
@[simp] lemma psi_single (v : Place K) (x) : psi (single v x) = v.psi x := by
  rw [psi_def, finprod_eq_single _ v, single_same]
  intro w hw
  rw [single_ne hw, AddChar.map_zero_eq_one]
public def archPart : Adele K →ₐ[K] ArchPart K where
  toFun x w := x (.inf w)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
lemma psi_of_congruent (x : Adele K) (y : K)
    (h : Congruent y (fun v => x (.fin v))) :
    psi x = phase (ArchPart.tr (archPart x) - Algebra.trace ℚ K y) := by
  rw [psi_def, Place.finprod_split x.finite_psi, sub_eq_add_neg,
    AddChar.map_add_eq_mul, ArchPart.tr, phase_sum, ← prod_psiFin x.eventually_norm_le_fin h]
  rfl
@[simp] lemma psi_diag (x : K) : psi (algebraMap K (Adele K) x) = 1 := by
  rw [psi_of_congruent _ x, AlgHom.commutes, ArchPart.tr_diag, sub_self, AddChar.map_zero_eq_one]
  intro v
  simp
public def FinIntegral (x : Adele K) : Prop :=
  ∀ v : FinPlace K, ‖x (.fin v)‖ ≤ 1
variable {x y : Adele K}
lemma exists_finIntegral (x : Adele K) :
    ∃ a : K, FinIntegral (x - algebraMap K _ a) := by
  obtain ⟨a,h⟩ := exists_congruent _ x.eventually_norm_le_fin
  exact ⟨a, fun v => (norm_sub_rev ..).trans_le (h v)⟩
lemma finIntegral_diag (a : 𝓞 K) :
    FinIntegral (algebraMap K (Adele K) (a : K)) := by
  intro v
  simpa using v.abv_le_one a
lemma FinIntegral.sub (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x-y) := by
  intro v
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ (- y (.fin v))).trans
    (max_le (hx v) ((norm_neg _).trans_le (hy v)))
lemma FinIntegral.mul (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x*y) := fun v =>
  (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hx v)).trans (hy v))
lemma FinIntegral.psi_eq (hx : FinIntegral x) : psi x = phase (ArchPart.tr (archPart x)) := by
  rw [psi_of_congruent _ 0]
  · simp
  intro v
  simpa using hx v
variable (K) in
lemma compact_reps :
    ∃ s : Set (Adele K), IsCompact s ∧ ∀ x, ∃ a, x - algebraMap K _ a ∈ s := by
  obtain ⟨s,hc,hs⟩ := ArchPart.compact_reps K
  let U : ∀ v : Place K, Set v.Completion
    | .fin w => (Place.fin w).subring
    | .inf w => (fun x : ArchPart K => x w) '' s
  refine ⟨pi U, isCompact_pi ?_ ?_, fun x => ?_⟩
  · rintro (w|w)
    · exact hc.image (continuous_apply w)
    · exact (Place.fin w).isCompact_subring (by simp)
  · exact Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => Subset.rfl)
  obtain ⟨a,ha⟩ := exists_finIntegral x
  obtain ⟨b,hb⟩ := hs (archPart (x - algebraMap K _ a))
  refine ⟨a + (b : K), ?_⟩
  rw [map_add, ← sub_sub]
  rintro (w|w)
  · exact ⟨_,hb,rfl⟩
  · exact (Place.mem_subring_fin ..).mpr (ha.sub (finIntegral_diag b) w)
lemma near_principal (x : Adele K)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1) :
    ∃ z : K, archPart x = algebraMap K _ z ∧
      ∀ v : FinPlace K, ‖x (.fin v) - algebraMap K _ z‖ ≤ ArchPart.denomBound v := by
  obtain ⟨a,ha⟩ := exists_finIntegral x
  have tr (b : 𝓞 K) : phase (ArchPart.tr
      (archPart (x - algebraMap K _ a) * algebraMap K _ (b : K))) = 1 := by
    rw [← archPart.commutes (b : K), ← map_mul,
      ← (ha.mul (finIntegral_diag b)).psi_eq,
      sub_mul, AddChar.map_sub_eq_div, h b, ← map_mul, psi_diag, div_one]
  obtain ⟨y,hy,hv⟩ := ArchPart.of_integral_trace _ tr
  refine ⟨a+y, ?_, fun v => ?_⟩
  · rw [map_add,hy,map_sub,AlgHom.commutes,add_sub_cancel]
  rw [map_add, ←sub_sub, sub_eq_add_neg (_ - _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (ha v).trans (ArchPart.one_le_denomBound v)
  · exact (norm_neg _).trans_le (hv v)
lemma norm_le_of_orthogonal (x : Adele K) (hx : archPart x = 0)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1)
    (v : FinPlace K) :
    ‖x (.fin v)‖ ≤ ArchPart.denomBound v := by
  obtain ⟨z,hz,hv⟩ := near_principal x h
  have hz0 := (algebraMap K (ArchPart K)).injective (hz.symm.trans (hx.trans (map_zero _).symm))
  simpa [hz0] using hv v
lemma psi_separates (x : Adele K)
    (h : ∀ a : K, psi (x * algebraMap K _ a) = 1) :
    ∃ z : K, algebraMap K _ z = x := by
  obtain ⟨z,hz,-⟩ := near_principal x (fun a => h a)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  let y := x - algebraMap K _ z
  have hy : archPart y = 0 := by rw [map_sub, hz, AlgHom.commutes, sub_self]
  change y = 0
  apply ext
  rintro (w|w)
  · exact congrFun hy w
  change y (.fin w) = 0
  have hb (a : K) : ‖y (.fin w)‖ * w.abv a ≤ ArchPart.denomBound w := by
    have hx : archPart (y * algebraMap K _ a) = 0 := by rw [map_mul,hy,zero_mul]
    have h' := norm_le_of_orthogonal _ hx (by
      intro b
      unfold y
      rw [mul_assoc, ← map_mul, sub_mul, AddChar.map_sub_eq_div, h, ← map_mul, psi_diag, div_one]) w
    simpa using h'
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt
    (ArchPart.denomBound w / ‖y (.fin w)‖) w.one_lt_step
  obtain ⟨a,ha⟩ := w.exists_abv_eq_step_zpow n
  rw [zpow_natCast] at ha
  rw [← ha, div_lt_iff₀' (norm_pos_iff.mpr hn)] at hn'
  exact hn'.not_ge (hb a)
end Adele
namespace Place
open Metric
variable (w : FinPlace K)
lemma norm_le_of_mem_dualBall (x : (fin w).Completion) (h : x ∈ (fin w).dualBall) :
    ‖x‖ ≤ ArchPart.denomBound w := by
  rw [← Adele.single_same (fin w) x]
  apply Adele.norm_le_of_orthogonal
  · funext v
    exact Adele.single_ne (by simp) x
  · intro a
    rw [mul_comm, Adele.mul_single, Adele.psi_single, mul_comm]
    exact h _ (Adele.finIntegral_diag a w)
lemma closedBall_subset_dualBall :
    closedBall 0 1 ⊆ (fin w).dualBall := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  exact psi_fin_eq_one w _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy))
lemma eventually_dualBall :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dualBall = closedBall 0 1 := by
  filter_upwards [ArchPart.eventually_denomBound] with w hw
  refine Subset.antisymm ?_ (closedBall_subset_dualBall w)
  intro x hx
  simpa [hw] using norm_le_of_mem_dualBall w x hx
lemma isCompact_dualBall : IsCompact (fin w).dualBall := by
  apply (isCompact_closedBall 0 (ArchPart.denomBound w)).of_isClosed_subset
  · unfold dualBall
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq ((Place.continuous_psi (fin w)).comp (continuous_id.mul continuous_const)) continuous_const
  · intro x hx
    simpa using norm_le_of_mem_dualBall w x hx
lemma exists_dual_radius :
    ∃ a : (fin w).Completionˣ, (fin w).dualBall = closedBall 0 ‖a.val‖ := by
  have h1 : 1 ∈ (fin w).dualBall := closedBall_subset_dualBall w (by simp)
  obtain ⟨x,hx,h⟩ := (isCompact_dualBall w).exists_isMaxOn ⟨1,h1⟩ continuous_norm.continuousOn
  have hx' : 1 ≤ ‖x‖ := by simpa using h h1
  have hx0 := zero_lt_one.trans_le hx'
  have hxne := norm_pos_iff.mp hx0
  refine ⟨Units.mk0 x hxne, Subset.antisymm ?_ ?_⟩
  · intro y hy; simpa using h hy
  · intro y hy z hz
    have hb : ‖y / x‖ ≤ 1 := by
      rw [norm_div, div_le_one hx0]; simpa using hy
    rw [show y*z = x*(y/x*z) by field_simp]
    exact hx _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hz))
private lemma normalize_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c := ENNReal.ofReal (positiveOrOne (Real.sqrt (a*b))⁻¹)
    c.toReal * a * (c.toReal * b) = 1 := by
  have hp : 0 < Real.sqrt (a*b) := by positivity
  dsimp
  rw [positiveOrOne, if_pos (inv_pos.mpr hp), ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
    mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (mul_pos ha hb).le,
    inv_mul_cancel₀ (mul_pos ha hb).ne']
lemma dx_dualBall :
    (fin w).dx.real (closedBall 0 1) * (fin w).dx.real (fin w).dualBall = 1 := by
  let μ : Measure (fin w).Completion := Measure.addHaar
  have hp := measure_closedBall_pos μ 0 zero_lt_one
  have hd := hp.trans_le (measure_mono (closedBall_subset_dualBall w))
  rw [dx, finDx]
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  apply normalize_eq
  · exact ENNReal.toReal_pos hp.ne' measure_closedBall_lt_top.ne
  · exact ENNReal.toReal_pos hd.ne' (isCompact_dualBall w).measure_lt_top.ne
lemma eventually_dx :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dx (closedBall 0 1) = 1 := by
  filter_upwards [eventually_dualBall] with w hw
  have h := dx_dualBall w
  rw [hw] at h
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def]
  nlinarith [show 0 ≤ (fin w).dx.real (closedBall 0 1) from measureReal_nonneg]
lemma eventually_dx_subring :
    ∀ᶠ v : Place K in cofinite, v.dx (v.subring : Set _) = 1 := by
  apply eventually_iff_fin.mpr
  filter_upwards [eventually_dx] with w hw
  have e : ((fin w).subring : Set (fin w).Completion) = closedBall 0 1 := by ext; simp
  rwa [e]
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Fourier ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Place
variable {K : Type*} [Field K] [NumberField K]
open Metric Function
section Finite
variable (w : FinPlace K)
lemma finite_induction {p : ((Completion (fin w)) → ℂ) → Prop} {f} (hf : (fin w).Test f)
    (zero : p 0)
    (add : ∀ g h, p g → p h → p (g + h))
    (ballCase : ∀ (x : (Completion (fin w))) (a : (Completion (fin w))ˣ) (z : ℂ),
      p ((closedBall x ‖a.val‖).indicator (fun _ => z))) :
    p f := by
  have hc : IsCompact (tsupport f) := hf.2
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hc hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt (Completion (fin w)) hδ
  let I := {s : Set (Completion (fin w)) // ∃ x z, s = closedBall x ‖a‖ ∧ ∀ y ∈ s, f y = z}
  let U : I → Set (Completion (fin w)) := Subtype.val
  have op (i : I) : IsOpen (U i) := by
    obtain ⟨_,x,z,rfl,-⟩ := i
    exact (IsUltrametricDist.isClopen_closedBall x ha.ne').isOpen
  have cover : tsupport f ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_, x, z, rfl, fun y hy => hz (closedBall_subset_ball ha' hy)⟩,
      mem_closedBall_self ha.le⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    exact (IsUltrametricDist.closedBall_eq_or_disjoint x y ‖a‖).resolve_left
      (fun he => ne (Subtype.ext he))
  have he : ∑ i ∈ t, (U i).indicator f = f := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : f y = 0
    · simp [indicator,hy]
    obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hy))
    rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hiy]
    intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (disj hji) hj hiy) _
  rw [← he]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x ‖a‖).indicator f)
  rw [indicator_congr hz]
  exact ballCase x (Units.mk0 a (norm_pos_iff.mp ha)) z
end Finite
section
variable {v : Place K} {f g : v.Completion → ℂ}
lemma Test.integrable_psi (hf : v.Test f) (x) :
    Integrable (fun y => f y * v.psi (-(x*y))) v.dx := by
  have hc := hf.continuous
  exact hf.integrable.mono
    (hc.mul (v.continuous_psi.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    (by simp)
lemma fourier_add (hf : v.Test f) (hg : v.Test g) :
    v.fourier (f+g) = v.fourier f + v.fourier g := by
  funext x
  simp only [fourier,Pi.add_apply,add_mul]
  exact integral_add (hf.integrable_psi x) (hg.integrable_psi x)
variable (v f)
lemma fourier_zero : v.fourier 0 = 0 := by ext; simp [fourier]
lemma fourier_apply_zero : v.fourier f 0 = ∫ y, f y ∂v.dx := by simp [fourier]
lemma fourier_mul (z : ℂ) :
    v.fourier (fun y => z * f y) = fun x => z * v.fourier f x := by
  funext x; simp only [fourier,mul_assoc,integral_const_mul]
lemma fourier_translate (b : v.Completion) :
    v.fourier (fun y => f (y-b)) = fun x => v.fourier f x * v.psi (-(x*b)) := by
  funext x
  unfold fourier
  rw [← integral_mul_const, ← integral_add_right_eq_self _ b]
  simp only [add_sub_cancel_right, mul_add, neg_add, AddChar.map_add_eq_mul, mul_assoc]
lemma fourier_modulate (b x : v.Completion) :
    v.fourier (fun y => f y * v.psi (-(y*b))) x = v.fourier f (b+x) := by
  simp only [fourier, add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc, mul_comm b]
lemma fourier_indicator (s t : Set v.Completion) (hs : MeasurableSet s)
    (h : ∀ b ∈ s, ∀ y, y-b ∈ s ↔ y ∈ s)
    (ht : ∀ x, x ∈ t ↔ ∀ y ∈ s, v.psi (x*y) = 1) (z : ℂ) :
    v.fourier (s.indicator (fun _ => z)) = t.indicator (fun _ => v.dx.real s * z) := by
  funext x
  by_cases hx : x ∈ t
  · rw [indicator_of_mem hx, fourier]
    have eq (y) :
        s.indicator (fun _ => z) y * v.psi (-(x*y)) = s.indicator (fun _ => z) y := by
      by_cases hy : y ∈ s
      · rw [AddChar.map_neg_eq_inv, (ht x).mp hx y hy, inv_one, mul_one]
      simp [hy]
    simp_rw [eq, integral_indicator hs, setIntegral_const, Complex.real_smul]
  rw [indicator_of_notMem hx]
  rw [ht] at hx
  push Not at hx
  obtain ⟨b,hb,hxb⟩ := hx
  have htr := congrFun (v.fourier_translate (s.indicator (fun _ => z)) b) x
  have eq : (fun y => s.indicator (fun _ => z) (y-b)) = s.indicator (fun _ => z) := by
    funext y
    simp only [indicator,h b hb]
  rw [eq, AddChar.map_neg_eq_inv] at htr
  by_contra hn
  exact hxb (by simpa using (mul_eq_left₀ hn).mp htr.symm)
end
section
variable (w : FinPlace K)
lemma dual_dual (x : (Completion (fin w))) :
    x ∈ closedBall (0:(Completion (fin w))) 1 ↔ ∀ y ∈ (fin w).dualBall, (fin w).psi (x*y) = 1 := by
  simp only [mem_closedBall,dist_zero_right]
  constructor
  · intro hx y hy
    rw [mul_comm]
    exact hy _ hx
  intro h
  obtain ⟨a,ha⟩ := exists_dual_radius w
  have hx : x * a.val ∈ (fin w).dualBall := by
    intro y hy
    rw [mul_assoc]
    apply h
    rw [ha,mem_closedBall,dist_zero_right,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ha,mem_closedBall,dist_zero_right,norm_mul] at hx
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a.ne_zero)
private lemma stable (r : ℝ) (b : (Completion (fin w))) (hb : b ∈ closedBall (0:(Completion (fin w))) r) (y : (Completion (fin w))) :
    y-b ∈ closedBall (0:(Completion (fin w))) r ↔ y ∈ closedBall (0:(Completion (fin w))) r := by
  rw [mem_closedBall,dist_zero_right, IsUltrametricDist.closedBall_eq_of_mem hb,
    mem_closedBall,dist_eq_norm]
lemma basic_eq_closedBall :
    (fin w).basic = (closedBall (0:(Completion (fin w))) 1).indicator (fun _ => 1) := by
  funext x; simp [basic,indicator]
lemma fourier_basic_fin :
    (fin w).fourier (fin w).basic = (fin w).dualBall.indicator
      (fun _ => ((fin w).dx.real (closedBall 0 1) : ℂ)) := by
  rw [basic_eq_closedBall, fourier_indicator _ _ (fin w).dualBall measurableSet_closedBall
    (stable w 1), mul_one]
  intro x
  simp [dualBall]
lemma fourier_fourier_basic_fin :
    (fin w).fourier ((fin w).fourier (fin w).basic) = (fin w).basic := by
  rw [fourier_basic_fin, fourier_indicator _ _ _ (isCompact_dualBall w).measurableSet _
    (dual_dual w), basic_eq_closedBall, ← Complex.ofReal_mul,
    mul_comm, dx_dualBall, Complex.ofReal_one]
  obtain ⟨a,ha⟩ := exists_dual_radius w
  rw [ha]
  exact stable w _
lemma fourier_basic :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic := by
  rw [eventually_iff_fin]
  filter_upwards [eventually_dualBall,eventually_dx] with w hw hv
  rw [fourier_basic_fin, basic_eq_closedBall, hw, measureReal_def, hv]
  simp
lemma basic_scaled (a : (Completion (fin w))ˣ) (x : (Completion (fin w))) :
    (fin w).basic (a.val⁻¹ * x) = if ‖x‖ ≤ ‖a.val‖ then 1 else 0 := by
  rw [basic,indicator]
  simp only [mem_ofPred, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
lemma exists_fourier_basic_scaled :
    ∃ (a : (Completion (fin w))ˣ) (z : ℂ), (fin w).fourier (fin w).basic =
      fun x => z * (fin w).basic (a.val * x) := by
  obtain ⟨a,ha⟩ := exists_dual_radius w
  refine ⟨a⁻¹, ((fin w).dx.real (closedBall 0 1) : ℂ), ?_⟩
  funext x
  rw [fourier_basic_fin, ha, Units.val_inv_eq_inv_val, basic_scaled]
  simp [indicator]
private structure Inverts (f : (Completion (fin w)) → ℂ) : Prop where
  test : (fin w).Test f
  test_hat : (fin w).Test ((fin w).fourier f)
  inversion : ∀ x, (fin w).fourier ((fin w).fourier f) x = f (-x)
private lemma basic_inverts : Inverts w (fin w).basic where
  test := test_basic _
  test_hat := by
    obtain ⟨a,z,he⟩ := exists_fourier_basic_scaled w
    rw [he]
    exact ((test_basic w).dilate a).const_mul z
  inversion x := by rw [fourier_fourier_basic_fin]; simp [basic,indicator]
private lemma zero_inverts : Inverts w 0 where
  test := test_zero _
  test_hat := by rw [fourier_zero]; exact test_zero _
  inversion _ := by rw [fourier_zero,fourier_zero]; rfl
variable {w} {f g : (fin w).Completion → ℂ}
private lemma Inverts.add (hf : Inverts w f) (hg : Inverts w g) : Inverts w (f+g) where
  test := hf.test.add hg.test
  test_hat := by rw [fourier_add hf.test hg.test]; exact hf.test_hat.add hg.test_hat
  inversion x := by
    rw [fourier_add hf.test hg.test, fourier_add hf.test_hat hg.test_hat, Pi.add_apply,
      hf.inversion,hg.inversion]
    rfl
private lemma Inverts.const_mul (hf : Inverts w f) (z : ℂ) :
    Inverts w (fun y => z * f y) where
  test := hf.test.const_mul z
  test_hat := by rw [fourier_mul]; exact hf.test_hat.const_mul z
  inversion x := by simp only [fourier_mul, hf.inversion]
private lemma Inverts.translate (hf : Inverts w f) (b : (Completion (fin w))) :
    Inverts w (fun y => f (y-b)) where
  test := by
    let e := Homeomorph.subRight b
    have h := hf.test.1.comp_continuous e.continuous
    exact ⟨h,hf.test.2.comp_homeomorph e⟩
  test_hat := by
    rw [fourier_translate]
    let g (x : (Completion (fin w))) := (fin w).psi (-(x*b))
    have hc : Continuous (fun x : (Completion (fin w)) => -(x*b)) := (continuous_id.mul continuous_const).neg
    have hg := (locallyConstant_psi_fin w).comp_continuous hc
    change IsLocallyConstant g at hg
    exact ⟨hf.test_hat.1.mul hg, hf.test_hat.2.mul_right (f' := g)⟩
  inversion x := by
    rw [fourier_translate, fourier_modulate, hf.inversion, neg_add_rev, ← sub_eq_add_neg]
private lemma Inverts.dilate (hf : Inverts w f) (a : (Completion (fin w))ˣ) :
    Inverts w (fun y => f (a.val * y)) := by
  have e := funext (fourier_dilate (fin w) f a)
  rw [← Units.val_inv_eq_inv_val] at e
  refine ⟨hf.test.dilate a, ?_, fun x => ?_⟩
  · rw [e]
    exact (hf.test_hat.dilate a⁻¹).const_mul _
  rw [e, fourier_mul]
  dsimp only
  rw [fourier_dilate, hf.inversion, Units.val_inv_eq_inv_val,
    inv_inv, map_inv₀, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀, mul_neg]
  exact_mod_cast ((fin w).moduleCharacter_pos a).ne'
private lemma inverts_of_finite (hf : (fin w).Test f) : Inverts w f := by
  refine finite_induction w (p := Inverts w) hf (zero_inverts _) (fun _ _ => Inverts.add)
    (fun x a z => ?_)
  have he : (closedBall x ‖a.val‖).indicator (fun _ => z) =
      fun y => z * (fin w).basic ((a⁻¹).val * (y-x)) := by
    funext y
    rw [Units.val_inv_eq_inv_val,basic_scaled]
    simp [indicator,dist_eq_norm]
  rw [he]
  exact (((basic_inverts w).dilate a⁻¹).translate x).const_mul z
end
open scoped FourierTransform SchwartzMap ComplexConjugate
namespace Infinity
private lemma mathlib_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : 𝓢(E, ℂ)) (x : E) :
    𝓕 (𝓕 (f : E → ℂ)) x = f (-x) := by
  have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x)) (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
    Real.fourierInv_eq_fourier_neg, neg_neg] using h
variable {w : InfinitePlace K}
lemma test_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (inf w).Completion ≃L[ℝ] E) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(E, ℂ), f = (fun x => g (e x)) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g, ?_⟩
    funext x
    change g x = g (e.symm (e x))
    rw [e.symm_apply_apply]
  · rintro ⟨g,rfl⟩
    exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g, rfl⟩
lemma test_iff_real (hw : w.IsReal) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℝ, ℂ), f = (fun x => g (equivReal hw x)) :=
  test_iff_comp (equivReal hw).toLinearEquiv.toContinuousLinearEquiv _
lemma test_iff_complex (hw : w.IsComplex) (f : (inf w).Completion → ℂ) :
    (inf w).Test f ↔ ∃ g : 𝓢(ℂ, ℂ), f = (fun x => g (equivComplex hw x)) :=
  test_iff_comp (equivComplex hw).toLinearEquiv.toContinuousLinearEquiv _
lemma fourier_real (hw : w.IsReal) (f : ℝ → ℂ) :
    (inf w).fourier (fun x => f (equivReal hw x)) = fun x => 𝓕 f (equivReal hw x) := by
  funext x
  rw [fourier, integral_dx_real hw, Real.fourier_real_eq]
  congr 1
  funext y
  rw [AlgEquiv.apply_symm_apply, psi_inf_real hw, map_neg, map_mul,
    AlgEquiv.apply_symm_apply, mul_comm _ y, mul_comm (f y)]
  rfl
private lemma inversion_real (hw : w.IsReal) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_real hw _).mp hf
  rw [fourier_real, fourier_real, test_iff_real hw]
  exact ⟨⟨𝓕 g,rfl⟩, fun x => by simpa using mathlib_inversion g (equivReal hw x)⟩
lemma psi_inf_complex (hw : w.IsComplex) (x) :
    (inf w).psi x = Thesis.phase (2 * (equivComplex hw x).re) := by
  rw [psi_inf]
  change Thesis.phase (((inf w).deg : ℝ) * (embedding w x).re) = _
  rw [degComplex hw, equivComplex_apply, Nat.cast_ofNat]
lemma fourier_complex (hw : w.IsComplex) (f : ℂ → ℂ) :
    (inf w).fourier (fun x => f (equivComplex hw x)) =
      fun x => 2 * 𝓕 f (conj (equivComplex hw (2 * x))) := by
  funext x
  rw [fourier, integral_dx_complex hw, Complex.real_smul, Complex.ofReal_ofNat, Real.fourier_eq]
  congr 2
  funext y
  have h : inner ℝ y (conj (equivComplex hw (2*x))) = 2 * (equivComplex hw x * y).re := by
    rw [Complex.inner, ← map_mul, Complex.conj_re, map_mul, map_ofNat, mul_assoc]
    simp only [two_mul,Complex.add_re]
  rw [h, psi_inf_complex hw, AlgEquiv.apply_symm_apply, map_neg, map_mul (equivComplex hw),
    AlgEquiv.apply_symm_apply, Complex.neg_re, mul_neg, mul_comm (f y)]
  rfl
private lemma complex_dual (hw : w.IsComplex) (f : 𝓢(ℂ, ℂ)) :
    let g (x : (inf w).Completion) := 2 * f (conj (equivComplex hw (2*x)))
    (inf w).Test g ∧ ∀ x, (inf w).fourier g x = 𝓕 f (equivComplex hw x) := by
  let a : (inf w).Completionˣ := Units.mk0 2 two_ne_zero
  let h : ℂ → ℂ := f ∘ Complex.conjLIE
  let k (y) := h (equivComplex hw y)
  have hk : (inf w).Test k := (test_iff_complex hw _).mpr
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      Complex.conjLIE.toContinuousLinearEquiv f, rfl⟩
  refine ⟨(hk.dilate a).const_mul 2, fun x => ?_⟩
  change (inf w).fourier (fun y => 2 * k (a.val*y)) x = _
  have hd : (inf w).moduleCharacter a = 4 := by
    rw [moduleComplex hw]
    change ‖equivComplex hw 2‖ ^ 2 = 4
    rw [map_ofNat]; norm_num
  have he : 2 * (a.val⁻¹ * x) = x := mul_inv_cancel_left₀ a.ne_zero _
  rw [fourier_mul]
  dsimp only
  rw [fourier_dilate, hd, fourier_complex hw h]
  dsimp only [h]
  rw [he, Real.fourier_comp_linearIsometry, Complex.conjLIE_apply, starRingEnd_self_apply,
    ← SchwartzMap.fourier_coe]
  push_cast
  ring
private lemma inversion_complex (hw : w.IsComplex) (f) (hf : (inf w).Test f) :
    (inf w).Test ((inf w).fourier f) ∧
    ∀ x, (inf w).fourier ((inf w).fourier f) x = f (-x) := by
  obtain ⟨g,rfl⟩ := (test_iff_complex hw _).mp hf
  obtain ⟨h,e⟩ := complex_dual hw (𝓕 g)
  rw [fourier_complex, ← SchwartzMap.fourier_coe]
  refine ⟨h, fun x => ?_⟩
  rw [e x, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    mathlib_inversion]
  simp only [map_neg]
end Infinity
variable {v : Place K} {f : v.Completion → ℂ}
lemma Test.inversion (hf : v.Test f) :
    v.Test (v.fourier f) ∧ ∀ x, v.fourier (v.fourier f) x = f (-x) := by
  cases v with
  | fin w =>
    exact ⟨(inverts_of_finite hf).test_hat,(inverts_of_finite hf).inversion⟩
  | inf w =>
    rcases w.isReal_or_isComplex with h|h
    · exact Infinity.inversion_real h _ hf
    · exact Infinity.inversion_complex h _ hf
lemma Test.fourier (hf : v.Test f) : v.Test (v.fourier f) := hf.inversion.1
lemma Test.fourier_fourier (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x) := hf.inversion.2 x
end OAI.NumberTheory.Transcendence.Arith.Place
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K] {f : Tests K}
lemma Test.hat (hf : Test f) : Test (hat f) where
  each v := (hf.each v).fourier
  basic := by
    filter_upwards [hf.basic, Place.fourier_basic] with v hv hb
    rw [Thesis.hat,hv,hb]
lemma tensor_hat_hat (hf : Test f) (x) :
    tensor (hat (hat f)) x = tensor f (-x) := by
  exact finprod_congr (fun v => (hf.each v).fourier_fourier (x v))
lemma tensor_hat_dilate (hf : Test f) (t : Idele K) (x) :
    tensor (hat (dilate f t)) x = (Idele.moduleCharacter t : ℂ)⁻¹ *
      tensor (hat f) (Idele.toAdele (t⁻¹) * x) := by
  unfold tensor
  rw [Idele.moduleCharacter_def]
  have ht := t.finite_moduleCharacter
  rw [show ((∏ᶠ v : Place K, v.moduleCharacter (t v) : ℝ) : ℂ) = _
        from map_finprod Complex.ofRealHom ht,
    ← finprod_inv_distrib, ← finprod_mul_distrib _ (hf.hat.finite _)]
  · refine finprod_congr fun v => ?_
    change _ = _ * v.fourier (f v) (((t v)⁻¹).val * x v)
    rw [Units.val_inv_eq_inv_val]
    exact v.fourier_dilate (f v) (t v) (x v)
  · exact (ht.fun_comp (map_one Complex.ofRealHom)).inv
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Spec ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
open CFT
universe u
public class Theory : Prop where
  dmul_inf {K : Type u} [Field K] [NumberField K] (w : InfinitePlace K) :
    (Place.inf w).dmul = (Place.inf w).densityDmul
  integrable_dmul {K : Type u} [Field K] [NumberField K] (v : Place K) (hv : v.IsInf) (f : v.Completionˣ → ℂ)
      (hm : Measurable f) :
    Integrable f v.dmul ↔
      Integrable (fun x => f (unitOf x) / v.moduleCharacter x) v.dx
  integral_dmul {K : Type u} [Field K] [NumberField K] (v : Place K) (hv : v.IsInf) (f : v.Completionˣ → ℂ)
      (hm : Measurable f) :
    ∫ t, f t ∂v.dmul =
      ∫ x, f (unitOf x) / v.moduleCharacter x ∂v.dx
  dmul_units {K : Type u} [Field K] [NumberField K] (v : FinPlace K) :
    (Place.fin v).dmul ((Place.fin v).subgroup : Set _) = 1
  map_mul_dx {K : Type u} [Field K] [NumberField K] (v : Place K) (a : v.Completionˣ) :
    Measure.map (fun x => a.val * x) v.dx =
      ENNReal.ofReal ((v.moduleCharacter a)⁻¹) • v.dx
  fourier_test {K : Type u} [Field K] [NumberField K] {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f) :
    v.Test (v.fourier f)
  fourier_fourier {K : Type u} [Field K] [NumberField K] {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f) (x) :
    v.fourier (v.fourier f) x = f (-x)
  fourier_dilate {K : Type u} [Field K] [NumberField K] (v : Place K) (f : v.Completion → ℂ)
      (a : v.Completionˣ) (x) :
    v.fourier (fun y => f (a.val * y)) x =
      ((v.moduleCharacter a : ℝ) : ℂ)⁻¹ * v.fourier f (a.val⁻¹ * x)
  fourier_basic {K : Type u} [Field K] [NumberField K] :
    ∀ᶠ v : Place K in cofinite, v.fourier v.basic = v.basic
  localZeta_integrable {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
      {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : v.Completionˣ => f x * ψ.localTwist v s x) v.dmul
  localZeta_basic {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (w : FinPlace K)
      (h : ψ.Unramified w) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (Place.fin w) (Place.fin w).basic s =
      (ψ.eulerDen w s)⁻¹
  localZeta_unitTest {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (w : FinPlace K) (s) :
    ψ.localZeta (Place.fin w)
      (CFT.Char.unitTest _ ((ψ.component (Place.fin w))⁻¹)) s = 1
  integrable_periodize {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    Integrable (Idele.periodize f) (Idele.classSlice K)
  integral_periodize {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    ∫ t, Idele.periodize f t ∂Idele.classSlice K = ∫ t, f t ∂Idele.dmul K
  periodize_bound {K : Type u} [Field K] [NumberField K] {f : Idele K → ℂ} (hf : Integrable f (Idele.dmul K)) :
    ∫ t, ‖Idele.periodize f t‖ ∂Idele.classSlice K ≤ ∫ t, ‖f t‖ ∂Idele.dmul K
  tensorMul_integrals {K : Type u} [Field K] [NumberField K] (f : ∀ v : Place K, v.Completionˣ → ℂ)
      (hm : ∀ v, Measurable (f v)) (hi : ∀ v, Integrable (f v) v.dmul)
      (he : ∀ᶠ v in cofinite,
        f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul
  summable_height {K : Type u} [Field K] [NumberField K] :
    Summable (fun x : K => ((Adele.height (algebraMap K (Adele K) x))^3)⁻¹)
  summable_test {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x))
  hat_test {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    Test (hat f)
  poisson {K : Type u} [Field K] [NumberField K] {f : Tests K} (hf : Test f) :
    ∑' x : K, tensor f (algebraMap K (Adele K) x) =
      ∑' x : K, tensor (hat f) (algebraMap K (Adele K) x)
  prod_psi {K : Type u} [Field K] [NumberField K] (x : K) :
    ∏ᶠ v : Place K, v.psi (algebraMap K v.Completion x) = 1
  prod_zetaTwist {K : Type u} [Field K] [NumberField K] (ψ : Hecke K) (s) (t : Idele K) :
    Function.HasFiniteMulSupport (fun v => ψ.localTwist v s (t v)) ∧
    ψ.zetaTwist s t = ∏ᶠ v, ψ.localTwist v s (t v)
  thetaZeta_integrable {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K)
  thetaZeta_analytic {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    AnalyticAt ℂ (ψ.thetaZeta f) s
  thetaZeta_hasProd {K : Type u} [Field K] [NumberField K] (ψ : Hecke K)
      {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
      {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s)
variable {K : Type u} [Field K] [NumberField K]
lemma hasProd_places {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) {p : M} (h : HasProd (fun v => f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * p) := by
  let e : InfinitePlace K ⊕ FinPlace K ≃ Place K :=
    { toFun := Sum.elim Place.inf Place.fin
      invFun := fun v =>
        match v with
        | .inf w => .inl w
        | .fin w => .inr w
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  apply e.hasProd_iff.mp
  exact HasProd.sum (hasProd_fintype _) h
lemma hasProd_places_except {M : Type*} [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    (f : Place K → M) (S : Finset (FinPlace K)) {p : M}
    (h : HasProd (fun v => if v ∈ S then 1 else f (.fin v)) p) :
    HasProd f ((∏ v, f (.inf v)) * ((∏ v ∈ S, f (.fin v)) * p)) := by
  apply hasProd_places
  have hS : HasProd (fun v => if v ∈ S then f (.fin v) else 1) (∏ v ∈ S, f (.fin v)) := by
    have eq : (∏ v ∈ S, if v ∈ S then f (.fin v) else 1) = ∏ v ∈ S, f (.fin v) :=
      Finset.prod_congr rfl fun _ hv => if_pos hv
    rw [←eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => if_neg hv)
  convert! hS.mul h using 1
  funext v; by_cases hv : v ∈ S <;> simp [hv]
lemma Theory.thetaZeta_eq [Theory.{u}] [LTheory.{u}] (ψ : Hecke K)
    {f : Tests K} (hf : Test f) (h₀ : tensor f 0 = 0)
    (S : Finset (FinPlace K))
    (hu : ∀ v ∉ S, ψ.Unramified v)
    (hb : ∀ v ∉ S, f (.fin v) = (Place.fin v).basic)
    {s : ℂ} (hs : 1 < s.re) :
    ψ.thetaZeta f s =
      (∏ v, ψ.localZeta (.inf v) (f (.inf v)) s) *
      ((∏ v ∈ S, ψ.localZeta (.fin v) (f (.fin v)) s) * ψ.L S s) := by
  refine (Theory.thetaZeta_hasProd ψ hf h₀ hs).unique (hasProd_places_except _ S ?_)
  convert! ψ.L_hasProd S hs using 1
  funext v
  by_cases hv : v ∈ S
  · simp [hv]
  simpa only [if_neg hv, hb v hv] using
    Theory.localZeta_basic ψ v (hu v hv) (zero_lt_one.trans hs)
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem _simp_0273_mat_inv_1.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su0 + 1} m], Eq.{max (_su0 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su0 _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self)) 1 := @_root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat_inv.{_su0, _su1, _su2}
@[simp] theorem _simp_0273_inv_mat_2.{_su0, _su1, _su2} : ∀ {m : Type _su0} {n : Type _su1} {K : Type _su2} [inst : Fintype.{_su0} m] [inst_1 : Fintype.{_su1} n] [inst_2 : Semiring.{_su2} K] (self : OAI.NumberTheory.Transcendence.MatrixApprox.Coord.{_su0, _su1, _su2} m n K) [inst_3 : DecidableEq.{_su1 + 1} n], Eq.{max (_su1 + 1) (_su2 + 1)} (HMul.hMul.{max (max _su0 _su1) _su2, max (max _su0 _su1) _su2, max _su1 _su2} (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv.{_su0, _su1, _su2} self) (OAI.NumberTheory.Transcendence.MatrixApprox.Coord.mat.{_su0, _su1, _su2} self)) 1 := @_root_.OAI.NumberTheory.Transcendence.MatrixApprox.Coord.inv_mat.{_su0, _su1, _su2}
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson ===
section
noncomputable section
open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane
namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin
open scoped ModularForm
open MeasureTheory
public structure SiegelDomain (Γ : Subgroup SL(2, ℤ)) where
  carrier : Set ℍ
  measurableSet : MeasurableSet carrier
  unique : ∀ z : ℍ, ∃! g : Γ, (g : SL(2, ℤ)) • z ∈ carrier
  covered : ∃ S : Finset SL(2, ℤ),
    carrier ⊆ ⋃ g ∈ S, (fun z : ℍ => g • z) '' ModularGroup.fd
  finite : volume carrier < ⊤
  pos : 0 < volume.real carrier
public class DomainSpec : Prop where
  nonempty (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {M : ℕ} (hM : 5 ≤ M)
    (h : Γ ≤ Gamma1 M) : Nonempty (SiegelDomain Γ)
public structure BoundedAutomorphic (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ * z.im ≤ C
  invariant : ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ ∀ g ∈ Γ, f ∣[(2:ℤ)] g = f
public class BoundedSpec : Prop where
  zero : BoundedAutomorphic 0
  add {f g} : BoundedAutomorphic f → BoundedAutomorphic g → BoundedAutomorphic (f + g)
  smul {f} (c : ℂ) : BoundedAutomorphic f → BoundedAutomorphic (c • f)
  slash {f} (g : GL (Fin 2) ℚ) :
    BoundedAutomorphic f → BoundedAutomorphic (f ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) g))
  cusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2) :
    BoundedAutomorphic f
public def ExtendsMean (L : (ℍ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (h : ℍ → ℂ), Continuous h → (∃ C, ∀ z, ‖h z‖ ≤ C) →
    (∀ g ∈ Γ, ∀ z, h (g • z) = h z) →
    L h = (∫ z in F.carrier, h z) / volume.real F.carrier
public def complexMean : (ℍ → ℂ) →ₗ[ℂ] ℂ := Classical.epsilon ExtendsMean
public def symmetricMean : (ℍ → ℂ) →ₗ[ℂ] ℂ where
  toFun h := (complexMean h + conj (complexMean (star h))) / 2
  map_add' f g := by simp; ring
  map_smul' c f := by simp; ring
lemma symmetricMean_star (h : ℍ → ℂ) : symmetricMean (star h) = conj (symmetricMean h) := by
  simp [symmetricMean, add_comm, map_ofNat]
public def petr : (ℍ → ℂ) →ₗ⋆[ℂ] (ℍ → ℂ) →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂'ₛₗ _ _ (fun f g => symmetricMean (petersson 2 f g)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg
    ext z : 1
    simp [petersson]
    ring
lemma petr_apply (f g : ℍ → ℂ) : petr f g = symmetricMean (petersson 2 f g) := rfl
lemma conj_petr (f g : ℍ → ℂ) : conj (petr f g) = petr g f := by
  rw [petr_apply, ← symmetricMean_star, petr_apply]
  apply congrArg
  exact funext fun _ => (petersson_symm ..).symm
open scoped ComplexOrder in
public class PetrSpec : Prop where
  extendsMean : ExtendsMean symmetricMean
  pos {f} : BoundedAutomorphic f → f ≠ 0 → 0 < petr f f
  nonneg {f} : BoundedAutomorphic f → 0 ≤ petr f f
  slash {f g} : BoundedAutomorphic f → BoundedAutomorphic g →
    ∀ A : GL (Fin 2) ℚ, petr (f ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A)) (g ∣[(2:ℤ)] ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A)) =
      σ ((Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) A) (petr f g)
  cusp_eq {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
      (h : H ≤ Γ) (F : SiegelDomain H) (f g : CuspForm Γ 2) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier
end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain ===
section
noncomputable section
open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane
namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin
open MeasureTheory Set
open scoped NNReal Pointwise
section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℍ}
private abbrev wt (z : ℍ) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le) ^ 2
private lemma wt_measurable : Measurable wt :=
  have h : Measurable (fun z : ℍ => NNReal.mk z.im z.im_pos.le) :=
    (continuous_im.subtype_mk _).measurable
  (measurable_const.div h).pow_const 2
private lemma wt_cancel (z : ℍ) (a : E) : wt z • z.im ^ 2 • a = a := by
  rw [NNReal.smul_def, smul_smul]
  simp [wt, z.im_ne_zero]
lemma coe_preserving (s : Set ℍ) : MeasurePreserving UpperHalfPlane.coe
    ((volume.comap UpperHalfPlane.coe).restrict s)
    (volume.restrict (UpperHalfPlane.coe '' s)) := by
  have h : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨measurable_coe, measurableEmbedding_coe.map_comap _⟩
  simpa only [Measure.restrict_restrict' measurableEmbedding_coe.measurableSet_range,
      inter_eq_self_of_subset_left (image_subset_range ..)] using
    h.restrict_image_emb measurableEmbedding_coe s
lemma coe_integrableOn_iff (hs : MeasurableSet s) (f : ℂ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f z) s ↔ IntegrableOn f (UpperHalfPlane.coe '' s) := by
  rw [IntegrableOn, volume_def, restrict_withDensity hs,
    integrable_withDensity_iff_integrable_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integrable_comp_emb measurableEmbedding_coe
lemma coe_setIntegral (hs : MeasurableSet s) (f : ℂ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f z = ∫ z in UpperHalfPlane.coe '' s, f z := by
  rw [volume_def, restrict_withDensity hs,
    integral_withDensity_eq_integral_smul wt_measurable]
  simp_rw [wt_cancel]
  exact (coe_preserving s).integral_comp measurableEmbedding_coe f
public def xy (z : ℍ) : ℝ × ℝ := (z.re, z.im)
lemma xy_integrableOn_iff (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    IntegrableOn (fun z : ℍ => z.im ^ 2 • f (xy z)) s ↔ IntegrableOn f (xy '' s) := by
  refine (coe_integrableOn_iff hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integrable_comp_emb h
lemma xy_setIntegral (hs : MeasurableSet s) (f : ℝ × ℝ → E) :
    ∫ z : ℍ in s, z.im ^ 2 • f (xy z) = ∫ p in xy '' s, f p := by
  refine (coe_setIntegral hs (f ∘ Complex.measurableEquivRealProd)).trans ?_
  have h := Complex.measurableEquivRealProd.measurableEmbedding
  have mp := Complex.volume_preserving_equiv_real_prod.restrict_image_emb h (UpperHalfPlane.coe '' s)
  rw [image_image] at mp
  exact mp.integral_comp h f
end Coordinates
open ModularGroup
lemma volume_fd_lt_top : volume fd < ⊤ := by
  have sy : xy '' fd ⊆ Icc (-1/2) (1/2) ×ˢ Ioi (1/2) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,?_⟩
    · rw [neg_div]
      exact abs_le.mp hz.2
    · change 1/2 < z.im
      nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]
  have hy : IntegrableOn (fun y : ℝ => (y^2)⁻¹) (Ioi (1/2)) := by
    simpa only [Real.rpow_intCast, zpow_neg, zpow_ofNat] using
      integrableOn_Ioi_rpow_of_lt (a := ↑(-2:ℤ)) (c := 1/2) (by norm_num) (by norm_num)
  have h : IntegrableOn (fun p : ℝ × ℝ => (p.2^2)⁻¹) (Icc (-1/2) (1/2) ×ˢ Ioi (1/2)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hy.comp_snd _
  have := (xy_integrableOn_iff isClosed_fd.measurableSet _).mpr (h.mono_set sy)
  simpa [xy, mul_inv_cancel₀, im_ne_zero, integrableOn_const] using this
scoped instance : (volume : Measure ℍ).IsOpenPosMeasure := by
  have : (volume.comap UpperHalfPlane.coe).IsOpenPosMeasure := by
    refine ⟨fun U hU hn => ?_⟩
    rw [measurableEmbedding_coe.comap_apply]
    exact ((isOpenEmbedding_coe.isOpenMap _ hU).measure_pos volume (hn.image _)).ne'
  have h : volume.comap UpperHalfPlane.coe ≪ volume := by
    refine withDensity_absolutelyContinuous' wt_measurable.coe_nnreal_ennreal.aemeasurable
      (.of_forall fun z => ?_)
    have t : NNReal.mk z.im z.im_pos.le ≠ 0 := NNReal.ne_iff.mp z.im_ne_zero
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero t))
  exact h.isOpenPosMeasure
scoped instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume :=
  ⟨fun g _ hs =>
    SMulInvariantMeasure.measure_preimage_smul (g : GL (Fin 2) ℝ) hs⟩
scoped instance : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (g : GL (Fin 2) ℝ)⟩
scoped instance : Countable SL(2, ℤ) := by
  unfold Matrix.SpecialLinearGroup Matrix
  infer_instance
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m),
    iUnion_subset fun _ _ h => h.1.1, ?_, ?_⟩
  · exact .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g))
  intro x
  have h : ∃ n, ∃ g : G, g • x ∈ v n := by
    obtain ⟨g,hg⟩ := meet x
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cover (mem_univ (g • x)))
    exact ⟨n,g,hg,hn⟩
  obtain ⟨g,hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    intro m hm k hk
    exact Nat.find_min h hm ⟨k*g, mul_smul k g x ▸ hk⟩
  · intro g' hg'
    obtain ⟨m,hm,hno⟩ := mem_iUnion.mp hg'
    have hle : Nat.find h ≤ m := Nat.find_min' h ⟨_, hm⟩
    rcases hle.eq_or_lt with rfl|hlt
    · have he := free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
        ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩)
      exact mul_inv_eq_one.mp he
    · refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
      simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg
lemma sl_mul_denom (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) * denom g z = g 0 0 * z + g 0 1 := by
  rw [← eq_div_iff (denom_ne_zero g z), denom_apply, coe_specialLinearGroup_apply]
  simp
lemma gamma1_free {M : ℕ} (hM : 5 ≤ M) {g : SL(2, ℤ)} (hg : g ∈ Gamma1 M)
    {z : ℍ} (hz : g • z = z) : g = 1 := by
  let j := denom g z
  have ji : j.im = g 1 0 * z.im := by simp [j, denom_apply]
  have jr : j.re = g 1 0 * z.re + g 1 1 := by simp [j, denom_apply]
  have jn : Complex.normSq j = 1 := by
    have := ModularGroup.im_smul_eq_div_normSq g z
    rw [hz, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero g z)).ne'] at this
    exact mul_left_cancel₀ z.im_ne_zero (this.trans (mul_one _).symm)
  let t := g 0 0 + g 1 1
  have hf := sl_mul_denom g z
  rw [hz] at hf
  have ht : (t : ℝ) = 2*j.re := by
    have hi : z.re * j.im + z.im * j.re = g 0 0 * z.im := by
      simpa using congrArg Complex.im hf
    rw [ji,jr] at hi
    rw [jr, show t = g 0 0 + g 1 1 from rfl, Int.cast_add]
    apply mul_left_cancel₀ z.im_ne_zero
    linear_combination -hi
  rw [Complex.normSq_apply] at jn
  have ht2 : t = 2 := by
    have h1 : -2 ≤ t := by exact_mod_cast show (-2 : ℝ) ≤ t from by nlinarith only [jn,ht]
    have h2 : t ≤ 2 := by exact_mod_cast show (t : ℝ) ≤ 2 from by nlinarith only [jn,ht]
    have hd : (M : ℤ) ∣ 2 - t := by
      obtain ⟨ha,hb,-⟩ := (Gamma1_mem M g).mp hg
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simp [t, ha, hb]; ring
    by_contra hne
    have := Int.le_of_dvd (show 0 < 2-t by omega) hd
    omega
  rw [ht2, Int.cast_ofNat] at ht
  have hc' : j.im = 0 := by rw [show j.re = 1 by linarith] at jn; nlinarith
  have c : g 1 0 = 0 := by simpa [ji,z.im_ne_zero] using hc'
  rw [jr,c] at ht
  have d : g 1 1 = 1 := by
    exact_mod_cast show (g 1 1 : ℝ) = 1 from by push_cast at ht; linarith
  have a : g 0 0 = 1 := by unfold t at ht2; omega
  have b : g 0 1 = 0 := by simpa [denom_apply, c,d,a] using hf.symm
  ext i k
  fin_cases i <;> fin_cases k <;> assumption
open Matrix
scoped instance : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  have h : ProperlyDiscontinuousSMul 𝒮ℒ ℍ := inferInstance
  rw [Subgroup.properlyDiscontinuousSMul_iff] at h
  constructor
  intro K L hK hL
  have hi := SpecialLinearGroup.mapGL_injective (n := Fin 2) (R := ℤ) (S := ℝ)
  exact ((h hK hL).preimage hi.injOn).subset fun g hg => ⟨⟨_,rfl⟩, hg⟩
scoped instance (Γ : Subgroup SL(2, ℤ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℤ))⟩
lemma SiegelDomain.fundamental {Γ : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ) :
    IsFundamentalDomain Γ F.carrier volume :=
  .mk' F.measurableSet.nullMeasurableSet F.unique
theorem exists_domain (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (free : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z → g = 1) : Nonempty (SiegelDomain Γ) := by
  classical
  let S := Set.range (fun q : SL(2, ℤ) ⧸ Γ => q.out⁻¹)
  have hs : S.Finite := finite_range _
  let U := ⋃ g ∈ hs.toFinset, g • fd
  have meet (z : ℍ) : ∃ g : Γ, g • z ∈ U := by
    obtain ⟨g,hg⟩ := exists_smul_mem_fd z
    let q : SL(2, ℤ) ⧸ Γ := g
    refine ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq q)⟩, ?_⟩
    exact mem_iUnion₂.mpr ⟨_, hs.mem_toFinset.mpr ⟨q,rfl⟩, _, hg, (mul_smul ..).symm⟩
  have mU : MeasurableSet U :=
    .iUnion fun g => .iUnion fun _ => isClosed_fd.measurableSet.const_smul g
  obtain ⟨t,ht,mt,ut⟩ := exact_tile Γ ℍ
    (fun g z e => Subtype.ext (free g g.property z e)) U mU meet
  have fin : volume t < ⊤ := by
    apply (measure_mono ht).trans_lt
    exact measure_biUnion_lt_top hs.toFinset.finite_toSet
      fun g _ => (measure_smul volume g fd).trans_lt volume_fd_lt_top
  have fund : IsFundamentalDomain Γ t volume := .mk' mt.nullMeasurableSet ut
  exact ⟨t, mt, ut, ⟨_, ht⟩, fin,
    ENNReal.toReal_pos (fund.measure_ne_zero (NeZero.ne _)) fin.ne⟩
theorem domainSpec : DomainSpec where
  nonempty Γ _ _ hM h := exists_domain Γ fun _ hg _ hz => gamma1_free hM (h hg) hz
section Unfolding
theorem unfold_tile
    (H : Subgroup SL(2, ℤ)) {s t : Set ℍ} (hs : MeasurableSet s)
    (ht : IsFundamentalDomain H t volume)
    {ι : Type*} [Countable ι] (g : ι → SL(2, ℤ))
    (tile : ∀ z : ℍ, ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ s)
    (f : ℍ → ℂ) (inv : ∀ h : H, ∀ z, f (h • z) = f z)
    (hi : ∀ i, IntegrableOn (fun z => f (g i • z)) s)
    (hsum : Summable (fun i => ∫ z in s, ‖f (g i • z)‖)) :
    IntegrableOn f t ∧ HasSum (fun i => ∫ z in s, f (g i • z)) (∫ z in t, f z) := by
  let S i := g i • s
  have em (i z) : z ∈ S i ↔ (g i)⁻¹ • z ∈ s := by
    unfold S
    rw [← mem_inv_smul_set_iff, inv_inv]
  have ms (i) : MeasurableSet (S i) := hs.const_smul _
  have dj : Pairwise (Function.onFun Disjoint S) := by
    refine fun i j hij => disjoint_left.mpr fun z hi hj => hij ?_
    have e : (i, (1:H)) = (j,1) := (tile z).unique
      (by simpa only [one_smul, ← em])
      (by simpa only [one_smul, ← em])
    exact congr_arg Prod.fst e
  have hf : IsFundamentalDomain H (⋃ i, S i) volume := by
    refine .mk' (MeasurableSet.iUnion ms).nullMeasurableSet (fun z => ?_)
    obtain ⟨⟨i,h⟩,he,hu⟩ := tile z
    refine ⟨h, mem_iUnion.mpr ⟨_, (em ..).mpr he⟩, fun h' hh => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact congr_arg Prod.snd (hu (j,h') ((em ..).mp hj))
  have mp (i) := (measurePreserving_smul (g i) volume).restrict_image_emb
    (measurableEmbedding_const_smul _) s
  have hfint : IntegrableOn f (⋃ i, S i) := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · exact fun i => ((mp i).integrable_comp_emb (measurableEmbedding_const_smul _)).mp (hi i)
    · exact hsum.congr fun i =>
        (mp i).integral_comp (measurableEmbedding_const_smul _) (fun z => ‖f z‖)
  refine ⟨(hf.integrableOn_iff ht inv).mp hfint, ?_⟩
  rw [ht.setIntegral_eq hf inv]
  exact (hasSum_integral_iUnion ms dj hfint).congr_fun fun i =>
    (mp i).integral_comp (measurableEmbedding_const_smul _) f
theorem tile_criterion {Γ H : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ)
    {ι : Type*} (g : ι → SL(2, ℤ)) (a : SL(2, ℤ))
    (close : ∀ i, ∀ h ∈ H, (g i)⁻¹ * h * a ∈ Γ)
    (cosets : ∀ b ∈ Γ, ∃! i, g i * b * a⁻¹ ∈ H)
    (z : ℍ) : ∃! p : ι × H, (g p.1)⁻¹ • (p.2 • z) ∈ F.carrier := by
  obtain ⟨⟨b,hb⟩,hbz,hub⟩ := F.unique (a⁻¹ • z)
  obtain ⟨i,hi,hui⟩ := cosets b hb
  refine ⟨(i, ⟨_, hi⟩), ?_, ?_⟩
  · change (g i)⁻¹ • ((g i * b * a⁻¹) • z) ∈ _
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact hbz
  · rintro ⟨j, h, hh⟩ hj
    have be : (g j)⁻¹ * h * a = b := by
      refine congr_arg Subtype.val (hub ⟨_, close j h hh⟩ ?_)
      change ((g j)⁻¹ * h * a) • _ ∈ _
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact hj
    have he : g j * b * a⁻¹ = h := by rw [← be]; group
    have ji := hui j (show g j * b * a⁻¹ ∈ H from he.symm ▸ hh)
    subst j
    exact Prod.ext rfl (Subtype.ext he.symm)
end Unfolding
namespace SiegelDomain
variable {Γ H : Subgroup SL(2, ℤ)}
theorem integral_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    IntegrableOn f T.carrier ∧
    (∫ z in T.carrier, f z) = H.relIndex Γ * (∫ z in F.carrier, f z) := by
  let g (q : Γ ⧸ H.subgroupOf Γ) : SL(2, ℤ) := (q.out : Γ)⁻¹
  have hg (q) : g q ∈ Γ := q.out.property |> Γ.inv_mem
  have u := unfold_tile H F.measurableSet T.fundamental g
    (tile_criterion F g 1 (by
      intro q x hx; rw [mul_one]; exact Γ.mul_mem (Γ.inv_mem (hg q)) (h hx)) (by
      intro b hb; simp only [inv_one, mul_one]
      let q : Γ ⧸ H.subgroupOf Γ := (⟨b,hb⟩ : Γ)
      refine ⟨q, ?_, fun r hr => ?_⟩
      · exact show q.out⁻¹ * ⟨b,hb⟩ ∈ H.subgroupOf Γ from QuotientGroup.eq.mp (Quotient.out_eq q)
      exact (Quotient.out_eq r).symm.trans (QuotientGroup.eq.mpr hr)))
    f (fun x => inv x (h x.property))
  simp_rw [fun q => inv (g q) (hg q)] at u
  let := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  obtain ⟨ht,sum⟩ := u (fun _ => hint) (hasSum_fintype _).summable
  exact ⟨ht, by simpa [tsum_const, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index]
    using sum.tsum_eq.symm⟩
public instance (F : SiegelDomain Γ) : IsFiniteMeasure (volume.restrict F.carrier) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact F.finite⟩
theorem average_subgroup [H.FiniteIndex] (h : H ≤ Γ) (F : SiegelDomain Γ) (T : SiegelDomain H)
    (f : ℍ → ℂ) (inv : ∀ g ∈ Γ, ∀ z, f (g • z) = f z) (hint : IntegrableOn f F.carrier) :
    (∫ z in T.carrier, f z) / volume.real T.carrier =
      (∫ z in F.carrier, f z) / volume.real F.carrier := by
  have e := (F.integral_subgroup h T (fun _ => 1) (fun _ _ _ => rfl)
    (integrable_const _)).2
  simp only [setIntegral_const, Complex.real_smul, mul_one] at e
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr T.pos.ne')
      (Complex.ofReal_ne_zero.mpr F.pos.ne'),
    e, (F.integral_subgroup h T f inv hint).2]
  ring
end SiegelDomain
section Mean
theorem exists_refinement (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ H ≤ Γ, H.FiniteIndex ∧ Nonempty (SiegelDomain H) := by
  let := domainSpec
  exact ⟨Γ ⊓ Gamma1 5, inf_le_left, inferInstance, DomainSpec.nonempty _ le_rfl inf_le_right⟩
private def MeanGraph (f : ℍ → ℂ) (a : ℂ) : Prop :=
  ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧
    ∀ H : Subgroup SL(2, ℤ), ∀ [H.FiniteIndex], H ≤ Γ → ∀ T : SiegelDomain H,
      IntegrableOn f T.carrier ∧ (∫ z in T.carrier, f z) / volume.real T.carrier = a
private lemma MeanGraph.add {f g a b} (h : MeanGraph f a) (k : MeanGraph g b) :
    MeanGraph (f+g) (a+b) := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  refine ⟨Γ ⊓ Γ', inferInstance, fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H (l.trans inf_le_left) T
  obtain ⟨hg,rfl⟩ := k H (l.trans inf_le_right) T
  exact ⟨hf.add hg, by rw [integral_add' hf hg, add_div]⟩
private lemma MeanGraph.smul {f a} (c : ℂ) (h : MeanGraph f a) : MeanGraph (c • f) (c • a) := by
  obtain ⟨Γ,i,h⟩ := h
  refine ⟨Γ,i,fun H _ l T => ?_⟩
  obtain ⟨hf,rfl⟩ := h H l T
  exact ⟨hf.smul c, by simp [integral_const_mul, mul_div_assoc]⟩
private lemma MeanGraph.unique {f a b} (h : MeanGraph f a) (k : MeanGraph f b) : a = b := by
  obtain ⟨Γ,i,h⟩ := h
  obtain ⟨Γ',i',k⟩ := k
  obtain ⟨H,l,j,⟨T⟩⟩ := exists_refinement (Γ ⊓ Γ')
  exact (h H (l.trans inf_le_left) T).2.symm.trans (k H (l.trans inf_le_right) T).2
lemma complexMean_spec : ExtendsMean complexMean := by
  apply Classical.epsilon_spec
  let P : Submodule ℂ (ℍ → ℂ) := {
    carrier := {f | ∃ a, MeanGraph f a}
    zero_mem' := ⟨0, ⊤, inferInstance, fun _ _ _ _ => by simp [IntegrableOn]⟩
    add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_, MeanGraph.add h k⟩
    smul_mem' := by rintro c _ ⟨_,h⟩; exact ⟨_, MeanGraph.smul c h⟩ }
  choose L h using (fun f : P => show ∃ a, MeanGraph f a from f.property)
  let l : P →ₗ[ℂ] ℂ := ⟨⟨L, fun f g => (h _).unique ((h f).add (h g))⟩,
    fun c f => (h _).unique ((h f).smul c)⟩
  obtain ⟨A,e⟩ := l.exists_extend
  refine ⟨A, ?_⟩
  rintro Γ _ F f hf ⟨C,hC⟩ hi
  have hint : IntegrableOn f F.carrier :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hv : MeanGraph f ((∫ z in F.carrier, f z) / volume.real F.carrier) :=
    ⟨Γ, inferInstance, fun _ _ le T =>
      ⟨(F.integral_subgroup le T f hi hint).1, F.average_subgroup le T f hi hint⟩⟩
  exact (LinearMap.congr_fun e ⟨f,_,hv⟩).trans ((h _).unique hv)
lemma symmetricMean_spec : ExtendsMean symmetricMean := by
  intro Γ _ F f hf hb hi
  have hc := complexMean_spec Γ F f hf hb hi
  have hc' := complexMean_spec Γ F (star f) hf.star (by simpa) (fun g hg z => congrArg star (hi g hg z))
  simp only [symmetricMean, LinearMap.coe_mk, AddHom.coe_mk, hc,hc', map_div₀,
    ← integral_conj, Pi.star_apply, Complex.conj_ofReal, Complex.star_def,
    starRingEnd_self_apply]
  ring
end Mean
section Conjugate
lemma index_conjGL (A : GL (Fin 2) ℚ) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (conjGL Γ ((GeneralLinearGroup.map (Rat.castHom ℝ)) A)).FiniteIndex := by
  have h := Subgroup.IsArithmetic.conj (Γ : Subgroup (GL (Fin 2) ℝ)) A⁻¹
  rw [map_inv] at h
  exact Subgroup.IsArithmetic.finiteIndex_comap _
private lemma conj_domain {A : (GL (Fin 2) ℝ)} {Γ Δ : Subgroup SL(2, ℤ)}
    (F : SiegelDomain (Γ ⊓ conjGL Δ A)) :
    IsFundamentalDomain (↥(Δ ⊓ conjGL Γ A⁻¹)) (A • F.carrier) volume := by
  refine .mk' (F.measurableSet.const_smul A).nullMeasurableSet (fun z => ?_)
  obtain ⟨⟨x,hx⟩,hxz,hu⟩ := F.unique (A⁻¹ • z)
  obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx.2
  have hy' : y ∈ conjGL Γ A⁻¹ :=
    mem_conjGL.mpr ⟨x,hx.1,by rw [e]; group⟩
  refine ⟨⟨y,hy,hy'⟩, ⟨_,hxz, ?_⟩, ?_⟩
  · change A • ((x : (GL (Fin 2) ℝ)) • _) = (y : (GL (Fin 2) ℝ)) • z
    rw [e,mul_smul,mul_smul]
  rintro ⟨y',hy'⟩ ⟨w,hw,ew⟩
  change A • w = (y' : (GL (Fin 2) ℝ)) • z at ew
  obtain ⟨x',hx',e'⟩ := mem_conjGL.mp hy'.2
  have e'' : (y' : (GL (Fin 2) ℝ)) = A * x' * A⁻¹ := by rw [e']; group
  have xx : x' = x := by
    refine congr_arg Subtype.val (hu ⟨x',hx', mem_conjGL.mpr ⟨_,hy'.1,e''⟩⟩ ?_)
    change (x' : (GL (Fin 2) ℝ)) • (A⁻¹ • z) ∈ F.carrier
    rw [e', mul_smul, inv_smul_smul, mul_smul, ← ew, inv_smul_smul]
    exact hw
  apply Subtype.ext
  exact SpecialLinearGroup.mapGL_injective (S := ℝ) (e''.trans (xx.symm ▸ e.symm))
lemma symmetricMean_comp (a : GL (Fin 2) ℚ) (G : Subgroup SL(2, ℤ)) [G.FiniteIndex]
    (f : ℍ → ℂ) (hc : Continuous f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (inv : ∀ g ∈ G, ∀ z, f (g • z) = f z) :
    symmetricMean (fun z => f ((GeneralLinearGroup.map (Rat.castHom ℝ)) a • z)) = symmetricMean f := by
  let A := (GeneralLinearGroup.map (Rat.castHom ℝ)) a
  let Γ := Gamma1 5
  let Δ := Γ ⊓ G
  let H := Γ ⊓ conjGL Δ A
  let K := Δ ⊓ conjGL Γ A⁻¹
  have : (conjGL Δ A).FiniteIndex := index_conjGL a Δ
  have : (conjGL Γ A⁻¹).FiniteIndex := by
    simpa only [map_inv] using index_conjGL a⁻¹ Γ
  let := domainSpec
  obtain ⟨F⟩ := DomainSpec.nonempty H le_rfl inf_le_left
  obtain ⟨T⟩ := DomainSpec.nonempty K le_rfl (inf_le_left.trans inf_le_left)
  have invK : ∀ g ∈ K, ∀ z, f (g • z) = f z := fun _ hg => inv _ hg.1.2
  have invH : ∀ g ∈ H, ∀ z, f (A • (g • z)) = f (A • z) := by
    intro g hg z
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hg.2
    convert inv y hy.2 (A • z) using 2
    change A • ((g : (GL (Fin 2) ℝ)) • z) = (y : (GL (Fin 2) ℝ)) • (A • z)
    rw [e,mul_smul,inv_smul_smul,mul_smul]
  obtain ⟨C,hC⟩ := hb
  rw [symmetricMean_spec K T f hc ⟨_,hC⟩ invK,
      symmetricMean_spec H F (fun z => f (A • z)) (hc.comp (continuous_const_smul _))
        ⟨C,fun _ => hC _⟩ invH]
  have ht : IsFundamentalDomain K (A • F.carrier) volume := conj_domain F
  have mp := (measurePreserving_smul A volume).restrict_image_emb
    (measurableEmbedding_const_smul _) F.carrier
  rw [T.fundamental.setIntegral_eq ht (fun g => invK _ g.property)]
  unfold Measure.real
  rw [T.fundamental.measure_eq ht,measure_smul]
  exact congrArg (· / _) (mp.integral_comp (measurableEmbedding_const_smul _) f)
end Conjugate
open ModularForm
lemma petersson_two_norm (f g : ℍ → ℂ) (z : ℍ) :
    ‖petersson 2 f g z‖ = ‖f z‖ * z.im * (‖g z‖ * z.im) := by
  simp [petersson, zpow_ofNat, abs_of_pos z.im_pos]
  ring
lemma petersson_two_self (f : ℍ → ℂ) (z : ℍ) :
    petersson 2 f f z = (((‖f z‖ * z.im)^2 : ℝ) : ℂ) := by
  simp [petersson, zpow_ofNat, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_pow]
lemma slash_two_norm (f : ℍ → ℂ) (a : (GL (Fin 2) ℝ)) (z : ℍ) :
    ‖(f ∣[(2:ℤ)] a) z‖ * z.im = ‖f (a • z)‖ * (a • z).im := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), sq, sq, ← petersson_two_norm, petersson_slash]
  simp [petersson_two_norm]
lemma slash_two_cont {f : ℍ → ℂ} (hf : Continuous f) (a : (GL (Fin 2) ℝ)) :
    Continuous (f ∣[(2:ℤ)] a) := by
  change Continuous (fun z => (f ∣[(2:ℤ)] a) z)
  simp_rw [slash_def]
  fun_prop (disch := simp [denom_ne_zero])
theorem boundedSpec : BoundedSpec where
  zero := ⟨continuous_zero, ⟨0, by simp⟩, ⊤, inferInstance, fun _ _ => SlashAction.zero_slash ..⟩
  add := by
    rintro f g ⟨cf,⟨C,hC⟩,Γ,i,hf⟩ ⟨cg,⟨D,hD⟩,Δ,j,hg⟩
    refine ⟨cf.add cg, ⟨C+D, fun z => ?_⟩, Γ ⊓ Δ, inferInstance, fun x hx => ?_⟩
    · exact (mul_le_mul_of_nonneg_right (norm_add_le ..) z.im_pos.le).trans
        ((add_mul ..).le.trans (add_le_add (hC z) (hD z)))
    · rw [SlashAction.add_slash, hf x hx.1, hg x hx.2]
  smul := by
    rintro f c ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨continuous_const.smul cf, ⟨‖c‖*C, fun z => ?_⟩, Γ,i,fun x hx => ?_⟩
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
    · rw [SL_smul_slash, hf x hx]
  slash := by
    rintro f a ⟨cf,⟨C,hC⟩,Γ,i,hf⟩
    refine ⟨slash_two_cont cf _, ⟨C, fun z => (slash_two_norm ..).trans_le (hC _)⟩,
      conjGL Γ ((GeneralLinearGroup.map (Rat.castHom ℝ)) a), index_conjGL .., fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := mem_conjGL.mp hx
    rw [SL_slash, ← SlashAction.slash_mul, ← eq_mul_inv_iff_mul_eq.mp e,
        SlashAction.slash_mul, ← SL_slash, hf y hy]
  cusp := by
    intro Γ _ f
    obtain ⟨C,hC⟩ := CuspFormClass.exists_bound f
    refine ⟨(ModularFormClass.holo f).continuous, ⟨C,fun z => ?_⟩,
      Γ.comap (SpecialLinearGroup.mapGL ℝ), inferInstance, fun x hx => ?_⟩
    · apply (le_div_iff₀ z.im_pos).mp
      simpa using hC z
    · exact SlashInvariantFormClass.slash_action_eq f x hx
lemma petersson_bound {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g) :
    ∃ C, ∀ z, ‖petersson 2 f g z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  refine ⟨C*D, fun z => ?_⟩
  rw [petersson_two_norm]
  exact mul_le_mul (hC z) (hD z) (by positivity) ((by positivity : 0 ≤ ‖f z‖ * z.im).trans (hC z))
lemma petr_eq_integral {f g} (hf : BoundedAutomorphic f) (hg : BoundedAutomorphic g)
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (inv : ∀ x ∈ Γ, ∀ z, petersson 2 f g (x • z) = petersson 2 f g z) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier := by
  have c := petersson_continuous 2 hf.continuous hg.continuous
  obtain ⟨C,hC⟩ := petersson_bound hf hg
  exact ⟨Integrable.of_bound c.aestronglyMeasurable C (.of_forall hC),
    symmetricMean_spec Γ F _ c ⟨C,hC⟩ inv⟩
open scoped ComplexOrder
lemma petr_pos {f} (hf : BoundedAutomorphic f) (hn : f ≠ 0) : 0 < petr f f := by
  obtain ⟨G,i,iv⟩ := hf.invariant
  obtain ⟨Γ,l,j,⟨F⟩⟩ := exists_refinement G
  have inv : ∀ x ∈ Γ, ∀ z, petersson 2 f f (x • z) = petersson 2 f f z := by
    intro x hx z; rw [← petersson_slash_SL, iv x (l hx)]
  obtain ⟨hi,e⟩ := petr_eq_integral hf hf F inv
  let p z := (‖f z‖ * z.im)^2
  have eq : petersson 2 f f = (fun z => (p z : ℂ)) := funext (petersson_two_self f)
  rw [eq] at inv hi
  rw [e, eq, integral_complex_ofReal, ← Complex.ofReal_div]
  suffices h : 0 < ∫ z in F.carrier, p z from by exact_mod_cast div_pos h F.pos
  have hint : IntegrableOn p F.carrier := hi.re
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => sq_nonneg _) hint).mpr
  have cp : Continuous p := (hf.continuous.norm.mul continuous_im).pow 2
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
  have zp : z ∈ Function.support p := pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hz) z.im_ne_zero)
  have pos := cp.isOpen_support.measure_pos volume ⟨z,zp⟩
  refine pos_iff_ne_zero.mpr (fun h => pos.ne' (F.fundamental.measure_zero_of_invariant _ ?_ h))
  intro g
  ext y
  rw [← inv_inv g, mem_inv_smul_set_iff, Function.mem_support, Function.mem_support,
      show p (g⁻¹ • y) = p y from Complex.ofReal_injective (inv _ (g⁻¹).property y)]
private lemma symmetricMean_sigma (A : (GL (Fin 2) ℝ)) (f : ℍ → ℂ) :
    symmetricMean (fun z => σ A (f z)) = σ A (symmetricMean f) := by
  unfold σ
  split
  · rfl
  · exact symmetricMean_star f
theorem petrSpec : PetrSpec where
  extendsMean := symmetricMean_spec
  pos := petr_pos
  nonneg := by
    intro f hf
    rcases eq_or_ne f 0 with rfl|hn
    · simp
    · exact (petr_pos hf hn).le
  slash := by
    intro f g hf hg a
    obtain ⟨Γ,i,if'⟩ := hf.invariant
    obtain ⟨Δ,j,ig⟩ := hg.invariant
    have h := symmetricMean_comp a (Γ ⊓ Δ) (petersson 2 f g)
      (petersson_continuous 2 hf.continuous hg.continuous) (petersson_bound hf hg) (by
        intro x hx z; rw [← petersson_slash_SL, if' _ hx.1, ig _ hx.2])
    rw [petr_apply, petr_apply, ← h, ← symmetricMean_sigma]
    exact congr_arg _ (funext fun z => by simp [petersson_slash])
  cusp_eq := by
    intro Γ H i j le F f g
    let := boundedSpec
    apply petr_eq_integral (BoundedSpec.cusp f) (BoundedSpec.cusp g) F
    intro x hx z
    rw [← petersson_slash_SL, SL_slash, SL_slash]
    have xG : (x : (GL (Fin 2) ℝ)) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) := ⟨_,le hx,rfl⟩
    rw [SlashInvariantFormClass.slash_action_eq f x xG, SlashInvariantFormClass.slash_action_eq g x xG]
theorem PetrSpec.assemblyStep : PetrSpec := petrSpec
theorem DomainSpec.assemblyStep : DomainSpec := domainSpec
theorem BoundedSpec.assemblyStep : BoundedSpec := boundedSpec
end OAI.NumberTheory.Transcendence.MixedTate.Rankin
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Unfold ===
section
section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Pointwise ENNReal
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
section
variable {G : Type*} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
lemma tile [Group G] [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h • x ∈ t := by
  have : ProperlyDiscontinuousSMul H G :=
    H.properlyDiscontinuousSMul_of_tendsto_cofinite (by
      rw [← cocompact_eq_cofinite]
      have : IsClosed (H : Set G) := inferInstance
      exact this.isClosedEmbedding_subtypeVal.tendsto_cocompact)
  have : Countable H := countable_of_Lindelof_of_discrete
  exact MixedTate.Rankin.exact_tile H G
    (fun h _ hx => Subtype.ext (mul_right_cancel (hx.trans (one_mul _).symm))) s hs hm
lemma tile_add [AddGroup G] [IsTopologicalAddGroup G] (H : AddSubgroup G) [DiscreteTopology H]
    (s : Set G) (hs : MeasurableSet s) (hm : ∀ x, ∃ h : H, h +ᵥ x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x, ∃! h : H, h +ᵥ x ∈ t := by
  let H' := H.toSubgroup
  have : DiscreteTopology H' := inferInstanceAs (DiscreteTopology H)
  exact @tile (Multiplicative G) _ ‹T2Space G› ‹SecondCountableTopology G›
    ‹LocallyCompactSpace G› (inferInstanceAs (MeasurableSpace G)) ‹BorelSpace G› _ _ H' _ s hs hm
end
lemma unfold_periodize {G X E Γ : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X]
    {μ : Measure X} [SMulInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ • x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ • x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ • x)) ν :=
    ((measurePreserving_smul (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g • x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ • x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g • x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne
lemma unfold_periodize_add {G X E Γ : Type*} [AddGroup G] [Countable G] [AddAction G X]
    [MeasurableSpace X] [MeasurableConstVAdd G X]
    {μ : Measure X} [VAddInvariantMeasure G X μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsAddFundamentalDomain G s μ) (e : Γ ≃ G)
    {f : X → E} (hf : Integrable f μ) :
    let ν := μ.restrict s
    let F x := ∑' γ, f (e γ +ᵥ x)
    Integrable F ν ∧
    ((∫ x, F x ∂ν) = ∫ x, f x ∂μ) ∧
    ((∫ x, ‖F x‖ ∂ν) ≤ ∫ x, ‖f x‖ ∂μ) ∧
    (∀ᵐ x ∂ν, Summable (fun γ => ‖f (e γ +ᵥ x)‖)) := by
  intro ν F
  have : Countable Γ := Countable.of_equiv G e.symm
  have hm γ : AEStronglyMeasurable (fun x => f (e γ +ᵥ x)) ν :=
    ((measurePreserving_vadd (e γ) μ).integrable_comp_of_integrable hf).restrict.1
  have ha : ∑' γ, ∫⁻ x, ‖f (e γ +ᵥ x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [hs.lintegral_eq_tsum'']
    exact e.tsum_eq (fun g => ∫⁻ x, ‖f (g +ᵥ x)‖ₑ ∂ν)
  have hb : ∫⁻ x, ∑' γ, ‖f (e γ +ᵥ x)‖ₑ ∂ν = ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_tsum (fun γ => (hm γ).enorm)).trans ha
  have hc : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans hb.le
  have hi : Integrable F ν := ⟨.tsum hm, hc.trans_lt hf.2⟩
  refine ⟨hi, (integral_tsum hm (ha.trans_lt hf.2).ne).trans ?_, ?_, ?_⟩
  · rw [hs.integral_eq_tsum'' f hf]
    exact e.tsum_eq (fun g => ∫ x, f (g +ᵥ x) ∂ν)
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_norm_eq_lintegral_enorm hi, ofReal_integral_norm_eq_lintegral_enorm hf]
  · filter_upwards [ae_lt_top' (.tsum fun γ => (hm γ).enorm) (hb.trans_lt hf.2).ne]
      with x hx
    simpa using ENNReal.summable_toReal hx.ne
section
variable {G E : Type*} [CommGroup G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant]
  {H : Subgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma shift (hs : IsFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h • x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g * x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g * x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g * ·) := (MeasurableEquiv.mulLeft g).measurableEmbedding
  have m := (measurePreserving_mul_left μ g).restrict_image_emb e s
  have h : IsFundamentalDomain H ((g * ·) '' s) μ := hs.smul_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩
lemma invert [MeasurableInv G] [μ.IsInvInvariant] (hs : IsFundamentalDomain H s μ)
    (f : G → E) (hf : ∀ (h : H) x, f (h • x) = f x) :
    (IntegrableOn (fun x => f x⁻¹) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f x⁻¹ ∂μ) = ∫ x in s, f x ∂μ := by
  have m := μ.measurePreserving_inv.restrict_image_emb measurableEmbedding_inv s
  have h : IsFundamentalDomain H (Inv.inv '' s) μ :=
    hs.image_of_equiv (Equiv.inv G)
      μ.measurePreserving_inv.quasiMeasurePreserving (Equiv.inv H) fun h x => by
        change ((h : G)⁻¹ * x)⁻¹ = h.val * x⁻¹
        simp [mul_comm]
  exact ⟨(m.integrable_comp_emb measurableEmbedding_inv).trans (h.integrableOn_iff hs hf),
    (m.integral_comp measurableEmbedding_inv f).trans (h.setIntegral_eq hs hf)⟩
end
section
variable {G E : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant]
  {H : AddSubgroup G} [Countable H] {s : Set G}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma shift_add (hs : IsAddFundamentalDomain H s μ) (f : G → E)
    (hf : ∀ (h : H) x, f (h +ᵥ x) = f x) (g : G) :
    (IntegrableOn (fun x => f (g + x)) s μ ↔ IntegrableOn f s μ) ∧
    (∫ x in s, f (g + x) ∂μ) = ∫ x in s, f x ∂μ := by
  have e : MeasurableEmbedding (g + ·) := (MeasurableEquiv.addLeft g).measurableEmbedding
  have m := (measurePreserving_add_left μ g).restrict_image_emb e s
  have h : IsAddFundamentalDomain H ((g + ·) '' s) μ := hs.vadd_of_comm g
  exact ⟨(m.integrable_comp_emb e).trans (h.integrableOn_iff hs hf),
    (m.integral_comp e f).trans (h.setIntegral_eq hs hf)⟩
end
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.FourierSeries ===
section
section
noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology Pointwise
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
section Series
variable {X Γ : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Γ]
lemma span_dense (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y) :
    Dense (Submodule.span ℂ (range χ) : Set C(X, ℂ)) := by
  let M : Submonoid C(X, ℂ) :=
    { carrier := range χ
      one_mem' := ⟨_, h0⟩
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨_, hadd i j⟩ }
  have hstar : star (range χ) ⊆ range χ := by
    intro f hf
    obtain ⟨i, hi⟩ := show star f ∈ range χ from hf
    rw [← star_star f, ← hi]
    refine ⟨-i, ContinuousMap.ext fun x => ?_⟩
    rw [ContinuousMap.star_apply, Complex.star_def, ← Complex.inv_eq_conj (hn i x)]
    exact eq_inv_of_mul_eq_one_left (by rw [← ContinuousMap.mul_apply,
      ← hadd, neg_add_cancel, h0, ContinuousMap.one_apply])
  let A := StarAlgebra.adjoin ℂ (range χ)
  have he : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range χ) := by
    rw [StarAlgebra.adjoin_toSubalgebra, union_eq_self_of_subset_right hstar, Algebra.adjoin_eq_span]
    rw [show range χ = M from rfl, Submonoid.closure_eq]
  rw [← he]
  intro f
  change f ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · trivial
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp (mt (hs x y) hxy)
  exact ⟨_, ⟨χ i, StarAlgebra.subset_adjoin ℂ (range χ) ⟨_, rfl⟩, rfl⟩, hi⟩
variable [MeasurableSpace X] [BorelSpace X]
open scoped InnerProductSpace
lemma series (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (χ : Γ → C(X, ℂ))
    (h0 : χ 0 = 1) (hadd : ∀ i j, χ (i+j) = χ i * χ j)
    (hn : ∀ i x, ‖χ i x‖ = 1) (hs : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (orth : ∀ i, i ≠ 0 → ∫ x, χ i x ∂μ = 0)
    (f : C(X, ℂ)) (c : Γ → ℂ) (hc : Summable c)
    (coeff : ∀ i, ∫ x, f x * χ (-i) x ∂μ = c i) :
    HasSum (fun i => c i • χ i) ((μ.real univ : ℂ) • f) := by
  have : Summable (fun i => c i • χ i) := by
    apply hc.norm.of_norm_bounded
    intro i
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (((χ i).norm_le zero_le_one).mpr
      (fun x => (hn i x).le))
  obtain ⟨g, hg⟩ := this
  let u : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let d := g - (μ.real univ : ℂ) • f
  suffices ⟪u d, u d⟫_ℂ = 0 by
    have hd : d = 0 :=
      ContinuousMap.toLp_injective μ ((inner_self_eq_zero.mp this).trans (map_zero u).symm)
    rw [← sub_eq_zero.mp hd]
    exact hg
  have key : ∀ i, ⟪u (χ i), u d⟫_ℂ = 0 := by
    intro i
    have hi x : starRingEnd ℂ (χ i x) = χ (-i) x := by
      rw [← Complex.inv_eq_conj (hn i x)]
      symm
      exact eq_inv_of_mul_eq_one_left (by
        rw [← ContinuousMap.mul_apply, ← hadd, neg_add_cancel, h0]
        rfl)
    have inner (v) : ⟪u (χ i), u v⟫_ℂ = ∫ x, v x * χ (-i) x ∂μ := by
      simpa only [hi] using ContinuousMap.inner_toLp μ (χ i) v
    have hχ (j) : ⟪u (χ i), u (χ j)⟫_ℂ = ∫ x, χ (j-i) x ∂μ := by
      rw [inner, sub_eq_add_neg, hadd]; rfl
    rw [show d = _ from rfl, map_sub, inner_sub_right, sub_eq_zero, map_smul,
      inner_smul_right, inner f, coeff]
    refine ((hg.mapL u).mapL (innerSL ℂ (u (χ i)))).unique ?_
    simp only [map_smul, innerSL_apply_apply, hχ, smul_eq_mul]
    rw [show (μ.real univ : ℂ) * c i = c i * ∫ x, χ (i-i) x ∂μ by simp [h0, mul_comm]]
    exact hasSum_single i (fun j h => by rw [orth _ (sub_ne_zero.mpr h), mul_zero])
  refine closure_minimal (t := {x | ⟪u x, u d⟫_ℂ = 0}) ?_
    (isClosed_eq (by fun_prop) continuous_const) (span_dense χ h0 hadd hn hs d)
  intro x hx
  change ⟪u x, u d⟫_ℂ = 0
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact key i
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, inner_smul_left, ha, mul_zero]
end Series
section Quotient
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] {H : AddSubgroup G}
private lemma lift_periodic (f : G → ℂ) (hf : Continuous f)
    (h : ∀ (g : H) x, f (g +ᵥ x) = f x) :
    ∃ F : C(G ⧸ H, ℂ), ∀ x : G, F x = f x := by
  let F : G ⧸ H → ℂ := Quotient.lift f (by
    intro a b hab
    rw [← h ⟨-a+b, QuotientAddGroup.eq.mp (Quotient.sound hab)⟩ a]
    change f (-a+b+a) = _
    congr 1; abel)
  exact ⟨⟨F, (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hf⟩, fun _ => rfl⟩
variable [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [Countable H]
  {μ : Measure G} [μ.IsAddHaarMeasure] {s : Set G}
private lemma quotient_pos [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (hs : IsAddFundamentalDomain H s μ) :
    ((μ.restrict s).map (QuotientAddGroup.mk' H)).IsOpenPosMeasure := by
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  refine ⟨fun U ho hn => ?_⟩
  have op := ho.preimage hq.continuous
  rw [Measure.map_apply hq.continuous.measurable ho.measurableSet,
    Measure.restrict_apply op.measurableSet]
  intro hz
  apply (op.measure_pos μ (hn.preimage hq.surjective)).ne'
  refine hs.measure_zero_of_invariant _ (fun g => ?_) hz
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change q (-g.val + x) ∈ U ↔ q x ∈ U
  rw [map_add, map_neg, show q g.val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr g.property,
    neg_zero, zero_add]
variable [CompactSpace (G ⧸ H)] {Γ : Type*} [AddCommGroup Γ]
lemma quotient_series (hs : IsAddFundamentalDomain H s μ) (hvol : μ s ≠ ⊤)
    (χ : Γ → AddChar G ℂ) (hc : ∀ i, Continuous (χ i))
    (h0 : ∀ x, χ 0 x = 1)
    (hadd : ∀ i j x, χ (i+j) x = χ i x * χ j x)
    (hn : ∀ i x, ‖χ i x‖ = 1)
    (hper : ∀ i (g : H), χ i g = 1)
    (hsep : ∀ x, (∀ i, χ i x = 1) → x ∈ H)
    (hne : ∀ i, i ≠ 0 → ∃ x, χ i x ≠ 1)
    (f : G → ℂ) (hf : Continuous f) (hp : ∀ (g : H) x, f (g +ᵥ x) = f x)
    (c : Γ → ℂ) (hsum : Summable c)
    (coeff : ∀ i, ∫ x in s, f x * χ (-i) x ∂μ = c i) :
    ∑' i, c i = (μ.real s : ℂ) * f 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' H
  have hq : Topology.IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk H
  let ν := (μ.restrict s).map q
  have hv : ν univ = μ s := by
    simp [ν, Measure.map_apply hq.continuous.measurable]
  have : IsFiniteMeasure ν := ⟨hv.trans_lt (lt_top_iff_ne_top.mpr hvol)⟩
  have : ν.IsOpenPosMeasure := quotient_pos hs
  have hi {u : G ⧸ H → ℂ} (hu : Continuous u) :
      ∫ x, u x ∂ν = ∫ x in s, u (x : G ⧸ H) ∂μ :=
    integral_map hq.continuous.measurable.aemeasurable hu.aestronglyMeasurable
  obtain ⟨F, hF⟩ := lift_periodic f hf hp
  have hp' (i) (g : H) (x) : χ i (g +ᵥ x) = χ i x := by
    change χ i (g.val + x) = _
    rw [AddChar.map_add_eq_mul, hper, one_mul]
  choose P hP using fun i => lift_periodic _ (hc i) (hp' i)
  have main : HasSum (fun i => c i • P i) ((ν.real univ : ℂ) • F) := by
    refine series ν P ?_ ?_ ?_ ?_ ?_ F c hsum ?_
    · ext ⟨x⟩; exact (hP 0 x).trans (h0 x)
    · intro i j; ext ⟨x⟩
      change P (i + j) (x : G ⧸ H) = P i (x : G ⧸ H) * P j (x : G ⧸ H)
      rw [hP, hP, hP, hadd]
    · rintro i ⟨x⟩
      exact (congrArg norm (hP i x)).trans (hn i x)
    · rintro ⟨x⟩ ⟨y⟩ hxy
      refine QuotientAddGroup.eq.mpr (hsep _ fun i => ?_)
      have eq := (hP i x).symm.trans ((hxy i).trans (hP i y))
      rw [AddChar.map_add_eq_mul, ← eq, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one]
    · intro i hi0
      rw [hi (P i).continuous]
      simp_rw [hP]
      obtain ⟨x, hx⟩ := hne i hi0
      have he := (shift_add hs (χ i) (hp' i) x).2
      simp_rw [AddChar.map_add_eq_mul, integral_const_mul] at he
      by_contra h
      exact hx (mul_right_cancel₀ h (he.trans (one_mul _).symm))
    · intro i
      rw [hi (u := fun x => F x * P (-i) x) (F.continuous.mul (P _).continuous)]
      simp_rw [hF, hP]; apply coeff
  have eval := main.mapL (ContinuousMap.evalCLM ℂ ((0 : G) : G ⧸ H))
  change HasSum (fun i => c i * P i ↑(0 : G)) (↑(ν.real univ) * F ↑(0 : G)) at eval
  simpa only [hP, AddChar.map_zero_eq_one, mul_one, hF, Measure.real, hv] using eval.tsum_eq
end Quotient
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Measure ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Adele
variable (K)
lemma exists_dx : ∃ μ : Measure (Adele K), μ.IsAddHaarMeasure ∧ RProd.Projective μ Place.dx := by
  let A (v : Place K) := v.subring.toAddSubgroup
  obtain ⟨μ, hμ, h⟩ := RProd.exists_normalized_addHaar (A := A)
    (Place.eventually_not_isInf.mono fun v => v.isCompact_subring) Place.dx
  exact ⟨μ, hμ, RProd.projective_of_addHaar (A := A) μ _ Place.eventually_dx_subring h⟩
public def dx : Measure (Adele K) := (exists_dx K).choose
public instance : (dx K).IsAddHaarMeasure := (exists_dx K).choose_spec.1
lemma projective : RProd.Projective (dx K) Place.dx := (exists_dx K).choose_spec.2
public def principalEquiv : K ≃ principal K :=
  Equiv.ofInjective _ (algebraMap K (Adele K)).injective
public instance principal_countable : Countable (principal K) := countable_of_Lindelof_of_discrete
lemma exists_domain :
    ∃ s, IsAddFundamentalDomain (principal K) s (dx K) ∧ dx K s ≠ ⊤ := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  obtain ⟨s, hs, hm, hu⟩ := Thesis.tile_add (principal K) S hc.measurableSet fun x => by
    obtain ⟨a, ha⟩ := hS x
    exact ⟨-(principalEquiv K a), by
      change -(algebraMap _ _ a) + x ∈ S
      rwa [add_comm, ← sub_eq_add_neg]⟩
  exact ⟨s, .mk' hm.nullMeasurableSet hu, ((measure_mono hs).trans_lt hc.measure_lt_top).ne⟩
lemma compact_quotient : CompactSpace (Adele K ⧸ principal K) := by
  obtain ⟨S, hc, hS⟩ := compact_reps K
  let q := QuotientAddGroup.mk' (principal K)
  have he : q '' S = univ := by
    apply eq_univ_of_forall
    rintro ⟨x⟩
    obtain ⟨a, ha⟩ := hS x
    have hq : q (algebraMap _ _ a) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
    exact ⟨_, ha, by rw [map_sub, hq, sub_zero]; rfl⟩
  exact ⟨he ▸ hc.image (show Continuous q from QuotientAddGroup.continuous_mk)⟩
end Adele
lemma Place.eventually_dmul_one :
    ∀ᶠ v : Place K in cofinite, v.dmul v.subgroup = 1 :=
  Place.eventually_iff_fin.mpr (.of_forall Place.dmul_units)
namespace Idele
variable (K)
lemma correct_volume : CorrectVolume (dmul K) := by
  unfold dmul
  split
  · next h => exact h.choose_spec.2
  · next h =>
    exact (h (RProd.exists_normalized_haar (A := Place.subgroup)
      (Place.eventually_not_isInf.mono fun v => v.isCompact_subgroup) Place.dmul)).elim
lemma projective : RProd.Projective (dmul K) Place.dmul :=
  RProd.projective_of_haar (A := Place.subgroup) _ _ Place.eventually_dmul_one (correct_volume K)
public def principalEquiv : Kˣ ≃ (diag (K := K)).range :=
  Equiv.ofInjective _ diag_injective
public instance principal_countable : Countable (diag (K := K)).range := countable_of_Lindelof_of_discrete
lemma domain : IsFundamentalDomain (diag (K := K)).range (fund K) (dmul K) := by
  obtain ⟨s, -, hm, hu⟩ := Thesis.tile (diag (K := K)).range univ MeasurableSet.univ
    (fun _ => ⟨1, trivial⟩)
  exact Classical.epsilon_spec (show ∃ t, IsFundamentalDomain (diag (K := K)).range t (dmul K)
    from ⟨s, .mk' hm.nullMeasurableSet hu⟩)
variable {K}
lemma periodize_unfold {f : Idele K → ℂ} (hf : Integrable f (dmul K)) :
    Integrable (periodize f) (classSlice K) ∧
    ((∫ t, periodize f t ∂classSlice K) = ∫ t, f t ∂dmul K) ∧
    (∫ t, ‖periodize f t‖ ∂classSlice K) ≤ ∫ t, ‖f t‖ ∂dmul K := by
  have he : periodize f = fun t => ∑' x, f (principalEquiv K x • t) := by
    funext t
    apply tsum_congr
    intro x
    rw [mul_comm]
    rfl
  rw [he]
  have h := Thesis.unfold_periodize (domain K) (principalEquiv K) hf
  exact ⟨h.1, h.2.1, h.2.2.1⟩
public def Periodic {E : Type*} (F : Idele K → E) : Prop :=
  ∀ (t : Idele K) (x : Kˣ), F (t * diag x) = F t
lemma Periodic.smul {E : Type*} {F : Idele K → E} (h : Periodic F)
    (x : (diag (K := K)).range) (t : Idele K) : F (x • t) = F t := by
  obtain ⟨_, x, rfl⟩ := x
  change F (diag x * t) = _
  rw [mul_comm, h]
lemma Periodic.shift {F : Idele K → ℂ} (h : Periodic F) (a : Idele K) :
    (Integrable (fun t => F (a * t)) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F (a * t) ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.shift (domain K) F h.smul a
lemma Periodic.invert {F : Idele K → ℂ} (h : Periodic F) :
    (Integrable (fun t => F t⁻¹) (classSlice K) ↔ Integrable F (classSlice K)) ∧
    (∫ t, F t⁻¹ ∂classSlice K) = ∫ t, F t ∂classSlice K :=
  Thesis.invert (domain K) F h.smul
end Idele
namespace Thesis
lemma tensorMul_integrals (f : ∀ v : Place K, v.Completionˣ → ℂ)
    (hi : ∀ v, Integrable (f v) v.dmul)
    (he : ∀ᶠ v in cofinite,
      f v = (v.subgroup : Set _).indicator (fun _ => 1)) :
    Integrable (tensorMul f) (Idele.dmul K) ∧
    (∫ t, tensorMul f t ∂Idele.dmul K) = (∏ᶠ v, ∫ x, f v x ∂v.dmul) ∧
    (∫ t, ‖tensorMul f t‖ ∂Idele.dmul K) = ∏ᶠ v, ∫ x, ‖f v x‖ ∂v.dmul :=
  (Idele.projective K).integral_basic f hi (by
    filter_upwards [he, Place.eventually_dmul_one] with v hv hm
    exact ⟨v.isOpen_subgroup.measurableSet, hm, hv⟩)
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Functional ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K]
namespace Tate
open CFT Idele
public def twist (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) (t : Idele K) : ℂ :=
  f t * ψ.zetaTwist s t
public def zeta (f : Idele K → ℂ) (ψ : Hecke K) (s : ℂ) : ℂ :=
  ∫ t, twist f ψ s t ∂classSlice K
public structure Regular (f : Idele K → ℂ) : Prop where
  periodic : Periodic f
  int (ψ : Hecke K) {s : ℂ} : 1 < s.re → Integrable (twist f ψ s) (classSlice K)
public def Pair (f g : Idele K → ℂ) (u v : ℂ) : Prop :=
  ∀ t, f t + u = (moduleCharacter t : ℂ)⁻¹ * (g t⁻¹ + v)
variable {f g : Idele K → ℂ} {u v : ℂ} (ψ : Hecke K)
lemma Regular.periodic_twist (hf : Regular f) (s) : Periodic (twist f ψ s) := by
  intro t x
  simp [twist, hf.periodic t x]
lemma mc_ne (t : Idele K) : (moduleCharacter t : ℂ) ≠ 0 := by
  exact_mod_cast (moduleCharacter_pos t).ne'
lemma Pair.symm (hp : Pair f g u v) : Pair g f v u := by
  intro t
  rw [hp, inv_inv, map_inv, Complex.ofReal_inv, inv_inv, inv_mul_cancel_left₀ (mc_ne _)]
lemma twist_invert (s) (t) :
    ψ⁻¹.zetaTwist (1-s) t⁻¹ = (moduleCharacter t : ℂ)⁻¹ * ψ.zetaTwist s t := by
  rw [map_inv, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply, Hecke.inv_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one]
  simp [div_eq_mul_inv]
  ring
lemma Pair.center_twist (hp : Pair f g 0 0) (s) :
    twist f ψ s = fun t => twist g ψ⁻¹ (1-s) t⁻¹ := by
  funext t
  have h := hp t
  simp only [add_zero] at h
  rw [twist, twist, twist_invert, h]
  ring
lemma Pair.center_zeta (hp : Pair f g 0 0) (hg : Regular g) (s) :
    zeta f ψ s = zeta g ψ⁻¹ (1-s) := by
  rw [zeta, hp.center_twist]
  exact (hg.periodic_twist ψ⁻¹ _).invert.2
lemma Pair.center_integrable (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    Integrable (twist f ψ s) (classSlice K) := by
  obtain ⟨r, hr⟩ := exists_gt (max 1 |s.re|)
  have hr1 := (le_max_left ..).trans_lt hr
  have ⟨hm, hp'⟩ := abs_lt.mp ((le_max_right ..).trans_lt hr)
  have i₁ : Integrable (twist f ψ r) (classSlice K) := hf.int _ (by simpa)
  have i₂ : Integrable (twist f ψ (-r)) (classSlice K) := by
    rw [hp.center_twist, (hg.periodic_twist ψ⁻¹ _).invert.1]
    exact hg.int _ (by simp; linarith)
  refine (i₁.norm.add i₂.norm).mono' ?_ (.of_forall fun t => ?_)
  · have he : twist f ψ s =
        fun t => (twist f ψ r t * ψ.zetaTwist r t⁻¹) * ψ.zetaTwist s t := by
      funext t
      rw [twist, twist, mul_assoc (f t) _ (ψ.zetaTwist r t⁻¹),
        ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [he]
    exact (i₁.1.mul ((ψ.continuous_zetaTwist _).comp continuous_inv).aestronglyMeasurable).mul
      (ψ.continuous_zetaTwist _).aestronglyMeasurable
  simp only [twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.ofReal_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hp'.le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hm.le)
lemma Pair.center_analytic (hp : Pair f g 0 0) (hf : Regular f) (hg : Regular g) (s) :
    AnalyticAt ℂ (zeta f ψ) s := by
  unfold zeta twist
  simp_rw [Hecke.zetaTwist_apply, ← mul_assoc]
  refine analyticAt_power_integral _ continuous_moduleCharacter.measurable moduleCharacter_pos
    (fun t => f t * (ψ t : ℂ)) (fun u => ?_) s
  simp_rw [mul_assoc]
  exact hp.center_integrable ψ hf hg u
public def diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (t) := f t - k * f (a*t)
lemma Pair.diff (hp : Pair f g u v) (a : Idele K) (k : ℂ) :
    Pair (diff f a k) (diff g a⁻¹ (k / moduleCharacter a)) ((1-k)*u)
      ((1 - k/moduleCharacter a)*v) := by
  intro t
  have ha := hp (a*t)
  rw [map_mul, Complex.ofReal_mul, mul_inv, mul_inv] at ha
  unfold Tate.diff
  rw [div_eq_mul_inv]
  linear_combination hp t - k * ha
lemma twist_diff (f : Idele K → ℂ) (a : Idele K) (k : ℂ) (s) :
    twist (diff f a k) ψ s =
      fun t => twist f ψ s t - (k * ψ.zetaTwist s a⁻¹) * twist f ψ s (a*t) := by
  funext t
  unfold twist diff
  rw [mul_mul_mul_comm k, ← map_mul, inv_mul_cancel_left]
  exact sub_mul ..
lemma Regular.diff (hf : Regular f) (a : Idele K) (k : ℂ) : Regular (diff f a k) where
  periodic t x := by
    unfold Tate.diff
    rw [← mul_assoc, hf.periodic, hf.periodic]
  int φ s hs := by
    rw [twist_diff]
    have hi := hf.int φ hs
    exact hi.sub ((((hf.periodic_twist φ s).shift a).1.mpr hi).const_mul _)
lemma Regular.zeta_diff (hf : Regular f) (a : Idele K) (k : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.diff f a k) ψ s = (1 - k * ψ.zetaTwist s a⁻¹) * zeta f ψ s := by
  have hp := (hf.periodic_twist ψ s).shift a
  have hi := hf.int ψ hs
  rw [zeta, twist_diff, integral_sub hi ((hp.1.mpr hi).const_mul _), integral_const_mul, hp.2,
    sub_mul, one_mul]
  rfl
public def centered (f : Idele K → ℂ) (a : Idele K) :=
  diff (diff f a 1) a (moduleCharacter a)
lemma Regular.centered (hf : Regular f) (a : Idele K) : Regular (centered f a) :=
  (hf.diff _ _).diff _ _
lemma Pair.centered (hp : Pair f g u v) (a : Idele K) :
    Pair (centered f a) (centered g a⁻¹) 0 0 := by
  have h := (hp.diff a 1).diff a (moduleCharacter a)
  rw [div_self (mc_ne _), sub_self, zero_mul, zero_mul, mul_zero] at h
  convert! h using 1
  funext t
  unfold Tate.centered Tate.diff
  rw [map_inv, Complex.ofReal_inv, one_div]
  ring
lemma exists_exp (x : ℝ) :
    ∃ a, moduleCharacter a = Real.exp x ∧ ψ a = 1 := by
  let w : InfinitePlace K := Classical.ofNonempty
  let v := Place.inf w
  let y := Real.exp (x / v.deg / 2)
  let z : v.Completionˣ := Units.mk0 (algebraMap ℝ _ y) (by
    exact ((map_ne_zero _).mpr (Real.exp_pos _).ne'))
  refine ⟨single v (z ^ 2), ?_, ?_⟩
  · rw [moduleCharacter_single, Place.moduleCharacter_def, Units.val_pow_eq_pow_val, norm_pow]
    have : ‖z.val‖ = y :=
      (norm_algebraMap' _ _).trans (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    rw [this, show y = _ from rfl, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have : (v.deg : ℝ) ≠ 0 := by exact_mod_cast v.deg_pos.ne'
    congr 1
    push_cast
    field_simp
  · change ψ.component (Place.inf w) (z ^ 2) = _
    rw [Hecke.component_inf, if_pos (Place.Infinity.sign_sq w _)]
variable (K) in
lemma exists_mc_ne : ∃ a : Idele K, moduleCharacter a ≠ 1 := by
  obtain ⟨a, ha, -⟩ := exists_exp (1 : Hecke K) 1
  exact ⟨a, by simp [ha]⟩
public def delta (a : Idele K) (s : ℂ) : ℂ :=
  1 - ψ.zetaTwist s a⁻¹
public def denom (a : Idele K) (s : ℂ) : ℂ :=
  delta ψ a s * delta ψ a (s-1)
lemma exists_delta_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0) :
    ∃ a, moduleCharacter a ≠ 1 ∧ delta ψ a s ≠ 0 := by
  by_contra! h
  have hd a (ha : moduleCharacter a ≠ 1) : ψ.zetaTwist s a = 1 := by
    have he := h a ha
    rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
    exact he
  have hall a : ψ.zetaTwist s a = 1 := by
    by_cases ha : moduleCharacter a = 1
    · obtain ⟨b, hb⟩ := exists_mc_ne K
      have e := hd (a*b) (by simpa [ha])
      simpa [hd b hb] using e
    exact hd a ha
  have eq : (fun x : ℝ => Complex.exp ((x : ℂ)*s)) = fun _ => 1 := by
    funext x
    obtain ⟨a, ha, he⟩ := exists_exp ψ x
    rw [← show Real.log (moduleCharacter a) = x by rw [ha, Real.log_exp]]
    simpa [Hecke.zetaTwist_apply, he, Complex.cpow_def_of_ne_zero (mc_ne a),
      ← Complex.ofReal_log (moduleCharacter_pos _).le] using hall a
  have der := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const s).cexp
  rw [eq] at der
  have : s = 0 := by simpa using der.unique (hasDerivAt_const _ _)
  subst s
  exact hs (Hecke.ext fun a => Subtype.ext (by
    simpa [Hecke.zetaTwist_apply] using hall a)) rfl
lemma delta_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s.re ≠ 0) : delta ψ a s ≠ 0 := by
  intro he
  rw [delta, map_inv, sub_eq_zero, eq_comm, inv_eq_one] at he
  have h := congrArg (fun z => Real.log ‖z‖) he
  rw [Hecke.norm_zetaTwist, Real.log_rpow (moduleCharacter_pos _), norm_one, Real.log_one] at h
  exact mul_ne_zero hs (Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos _) ha) h
lemma denom_ne {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) : denom ψ a s ≠ 0 :=
  mul_ne_zero (delta_ne ψ ha (by linarith))
    (delta_ne ψ ha (by rw [Complex.sub_re, Complex.one_re]; linarith))
lemma exists_denom_ne (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    ∃ a, moduleCharacter a ≠ 1 ∧ denom ψ a s ≠ 0 := by
  by_cases h : s.re = 0
  · obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ s (fun he => (hs he).1)
    exact ⟨a, ha, mul_ne_zero hsa (delta_ne ψ ha (by simp [h]))⟩
  obtain ⟨a,ha,hsa⟩ := exists_delta_ne ψ (s-1) (fun he => sub_ne_zero.mpr (hs he).2)
  exact ⟨a, ha, mul_ne_zero (delta_ne ψ ha h) hsa⟩
lemma delta_analytic (a : Idele K) (s) : AnalyticAt ℂ (delta ψ a) s := by
  unfold delta
  simp_rw [Hecke.zetaTwist_apply, Complex.cpow_def_of_ne_zero (mc_ne _)]
  fun_prop
lemma denom_analytic (a : Idele K) (s) : AnalyticAt ℂ (denom ψ a) s :=
  (delta_analytic ..).mul ((delta_analytic ..).comp (analyticAt_id.sub analyticAt_const))
lemma delta_order {a : Idele K} (ha : moduleCharacter a ≠ 1) :
    meromorphicOrderAt (delta 1 a) 0 = 1 := by
  let z : ℂ := Real.log (moduleCharacter a⁻¹)
  have he : delta 1 a = fun s => 1 - Complex.exp (z*s) := by
    funext s
    simp only [delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (mc_ne _), ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul]
  have hd : deriv (delta 1 a) 0 ≠ 0 := by
    rw [he, ((((hasDerivAt_id' _).const_mul z).cexp).const_sub 1).deriv]
    have h := Real.log_ne_zero_of_pos_of_ne_one (moduleCharacter_pos a⁻¹) (by rwa [map_inv, Ne, inv_eq_one])
    have hz : z ≠ 0 := by unfold z; exact_mod_cast h
    simpa
  rw [(delta_analytic ..).meromorphicOrderAt_eq,
    (delta_analytic ..).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [he]) hd]
  simp
lemma denom_order {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : s = 0 ∨ s = 1) : meromorphicOrderAt (denom 1 a) s = 1 := by
  let D := delta 1 a
  have hr : AnalyticAt ℂ (fun t => t-1) s := by fun_prop
  have hh t : AnalyticAt ℂ D t := delta_analytic ..
  have ho : meromorphicOrderAt D 0 = 1 := delta_order ha
  have hn {t : ℂ} (h : t.re ≠ 0) : meromorphicOrderAt D t = 0 :=
    (hh t).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (delta_ne _ ha h)
  change meromorphicOrderAt (D * (D ∘ (fun t => t-1))) _ = _
  rw [meromorphicOrderAt_mul (hh s).meromorphicAt ((hh _).comp hr).meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hr (by simp)]
  rcases hs with rfl|rfl
  · rw [ho, hn (by simp), add_zero]
  · rw [sub_self, ho, hn (by simp), zero_add]
lemma delta_shift (a : Idele K) (s) :
    delta ψ a (s-1) = 1 - moduleCharacter a * ψ.zetaTwist s a⁻¹ := by
  rw [delta, Hecke.zetaTwist_apply, Hecke.zetaTwist_apply,
    Complex.cpow_sub _ _ (mc_ne _), Complex.cpow_one,
    map_inv moduleCharacter, Complex.ofReal_inv, div_eq_mul_inv, inv_inv]
  ring
lemma denom_dual (a : Idele K) (s) :
    denom ψ⁻¹ a⁻¹ (1-s) = denom ψ a s := by
  rw [denom, denom, delta_shift, delta_shift]
  simp only [delta]
  rw [show ψ⁻¹.zetaTwist (1-s) a⁻¹⁻¹ = _ from twist_invert ψ s a⁻¹, map_inv, Complex.ofReal_inv,
    inv_inv, inv_mul_cancel_left₀ (mc_ne _), mul_comm]
lemma Regular.zeta_centered (hf : Regular f) (a : Idele K) {s : ℂ} (hs : 1 < s.re) :
    zeta (Tate.centered f a) ψ s = denom ψ a s * zeta f ψ s := by
  rw [Tate.centered, (hf.diff ..).zeta_diff _ _ _ hs, hf.zeta_diff _ _ _ hs, one_mul,
    denom, delta_shift, delta, ← mul_assoc, mul_comm (1 - (moduleCharacter a : ℂ) * _)]
public def raw (f : Idele K → ℂ) (ψ : Hecke K) (a : Idele K) : ℂ → ℂ :=
  zeta (centered f a) ψ / denom ψ a
public def completed (f : Idele K → ℂ) (ψ : Hecke K) : ℂ → ℂ :=
  toMeromorphicNFOn (raw f ψ (exists_mc_ne K).choose) univ
lemma completed_nf (f : Idele K → ℂ) (ψ : Hecke K) :
    MeromorphicNFOn (completed f ψ) univ :=
  meromorphicNFOn_toMeromorphicNFOn ..
lemma Regular.raw_eq (hf : Regular f) {a : Idele K} (ha : moduleCharacter a ≠ 1)
    {s : ℂ} (hs : 1 < s.re) :
    raw f ψ a s = zeta f ψ s := by
  rw [raw, Pi.div_apply, hf.zeta_centered ψ a hs, mul_div_cancel_left₀ _ (denom_ne ψ ha hs)]
public structure ZetaPair (f g : Idele K → ℂ) : Prop where
  left : Regular f
  right : Regular g
  pair : ∃ u v, Pair f g u v
namespace ZetaPair
lemma symm (h : ZetaPair f g) : ZetaPair g f := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact ⟨h.right, h.left, _, _, hp.symm⟩
lemma center_analytic (h : ZetaPair f g) (a : Idele K) (s) :
    AnalyticAt ℂ (zeta (centered f a) ψ) s := by
  obtain ⟨_, _, hp⟩ := h.pair
  exact (hp.centered a).center_analytic ψ (h.left.centered _) (h.right.centered _) _
lemma raw_mero (h : ZetaPair f g) (a : Idele K) : MeromorphicOn (raw f ψ a) univ :=
  fun _ _ => (h.center_analytic ψ a _).meromorphicAt.div (denom_analytic ..).meromorphicAt
lemma completed_eq_raw (h : ZetaPair f g) {a : Idele K} (ha : moduleCharacter a ≠ 1) (s) :
    completed f ψ =ᶠ[𝓝[≠] s] raw f ψ a := by
  let b := (exists_mc_ne K).choose
  have hb : moduleCharacter b ≠ 1 := (exists_mc_ne K).choose_spec
  refine ((h.raw_mero ψ b).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)).trans
    (mero_eq (x := 2) (h.raw_mero ψ b) (h.raw_mero ψ a) ?_ s)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num)))] with t ht
  exact (h.left.raw_eq ψ hb ht).trans (h.left.raw_eq ψ ha ht).symm
lemma completed_eq (h : ZetaPair f g) {s : ℂ} (hs : 1 < s.re) :
    completed f ψ s = zeta f ψ s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hn : MeromorphicNFAt (raw f ψ a) s :=
    ((h.center_analytic ψ a s).div (denom_analytic ..) (denom_ne ψ ha hs)).meromorphicNFAt
  exact (mero_eval (completed_nf f ψ (mem_univ s)) hn
    (h.completed_eq_raw ψ ha s)).trans (h.left.raw_eq ψ ha hs)
lemma completed_analytic (h : ZetaPair f g) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (completed f ψ) s := by
  obtain ⟨a, ha, hn⟩ := exists_denom_ne ψ s hs
  exact mero_analytic (completed_nf f ψ (mem_univ _))
    ((h.center_analytic ψ a s).div (denom_analytic ..) hn) (h.completed_eq_raw ψ ha s)
lemma completed_order (h : ZetaPair f g) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (completed f 1) s := by
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have hc := h.center_analytic 1 a s
  rw [meromorphicOrderAt_congr (h.completed_eq_raw 1 ha s), raw,
    meromorphicOrderAt_div hc.meromorphicAt (denom_analytic ..).meromorphicAt,
    denom_order ha hs, sub_eq_add_neg]
  simpa using add_le_add_left hc.meromorphicOrderAt_nonneg (-1)
lemma completed_fe (h : ZetaPair f g) (s : ℂ) :
    completed f ψ s = completed g ψ⁻¹ (1-s) := by
  let j := fun t : ℂ => 1-t
  have hj : AnalyticAt ℂ j s := analyticAt_const.sub analyticAt_id
  have ht : Tendsto j (𝓝[≠] s) (𝓝[≠] (j s)) :=
    hj.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun t h => mt (sub_right_inj.mp) h)
  obtain ⟨a, ha⟩ := exists_mc_ne K
  have ha' : moduleCharacter a⁻¹ ≠ 1 := by rwa [map_inv, Ne, inv_eq_one]
  refine mero_eval (completed_nf f ψ (mem_univ _))
    ((completed_nf g ψ⁻¹ (mem_univ _)).comp_analyticAt hj) ?_
  obtain ⟨_, _, hp⟩ := h.pair
  filter_upwards [h.completed_eq_raw ψ ha s,
    ht.eventually (h.symm.completed_eq_raw ψ⁻¹ ha' (j s))] with t h₁ h₂
  rw [h₁, Function.comp_apply, h₂]
  dsimp only [j, raw, Pi.div_apply]
  rw [denom_dual, (hp.centered a).center_zeta ψ (h.right.centered _)]
end ZetaPair
end Tate
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Growth ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable
namespace Adele
open Place
public def decay (x : Adele K) : ℝ := (x.height ^ 3)⁻¹
lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)
lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl
lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))
lemma height_mul (x y : Adele K) : (x*y).height ≤ x.height * y.height := by
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine finprod_le_finprod (x*y).finite_height (by intro; positivity)
    (x.finite_height.mul y.finite_height) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)
  · change v.moduleCharacter (x v * y v) ≤ _
    rw [map_mul]
    exact mul_le_mul (le_max_right ..) (le_max_right ..) (v.moduleCharacter_nonneg _) (by positivity)
lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]
variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _
variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh
end Adele
namespace Thesis
variable {f : Tests K}
lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => if_pos hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply]; positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _
lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x
lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _
lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Poisson ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K]
namespace Thesis
lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul (v.continuous_psi.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩
lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv
public def traceSum (f : Tests K) : ℂ := ∑' x : K, tensor f (algebraMap K (Adele K) x)
lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2
lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))
lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]
lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]
end Thesis
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Thesis.Zeta ===
section
noncomputable section
open Filter MeasureTheory Set NumberField
open scoped Classical Topology
namespace OAI.NumberTheory.Transcendence.Arith.Thesis
variable {K : Type*} [Field K] [NumberField K]
open CFT Idele
public def thetaStar (f : Tests K) : Idele K → ℂ :=
  periodize (fun t => tensor f (toAdele t))
lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))
variable {f : Tests K}
lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (if_pos rfl)
  exact ⟨Units.mk0 x hx', rfl⟩
lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t
variable (ψ : Hecke K)
lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩
lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩
lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩
lemma thetaZeta_hasProd (hf : Test f) (h₀ : tensor f 0 = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s) := by
  simp_rw [Hecke.thetaZeta, ← hf.thetaStar_add, h₀, add_zero]
  exact (hf.unfolded ψ hs).2
lemma thetaZeta_centered (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K) ∧
    AnalyticAt ℂ (ψ.thetaZeta f) s := by
  have hp := hf.thetaStar_pair
  rw [h₀, h₁] at hp
  unfold Hecke.thetaZeta
  simp_rw [← hf.thetaStar_add, h₀, add_zero]
  exact ⟨hp.center_integrable ψ hf.regular hf.hat.regular s,
    hp.center_analytic ψ hf.regular hf.hat.regular s⟩
public def Z (f : Tests K) (ψ : Hecke K) : ℂ → ℂ :=
  Tate.completed (thetaStar f) ψ
lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..
lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs
lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs
lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2
lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s
end OAI.NumberTheory.Transcendence.Arith.Thesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def ===
section
noncomputable section
namespace PadicComplex
public structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))
public def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)
end PadicComplex
public def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc ===
section
public noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))
public def OAI.NumberTheory.Transcendence.PadicLogarithms.ExpRadiusCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]),
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (NormedSpace.exp x) ↔
    ‖x‖ < PadicComplex.expRadius p
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series ===
section
noncomputable section
namespace PadicComplex
open Topology Filter
namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p
lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
lemma norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
lemma norm_natCast {n : ℕ} (hn : 0 < n) :
    ‖(n : K)‖ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
lemma inv_norm_natCast_le (n : ℕ) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [norm_natCast p K hn, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))
lemma tendsto_pow_p : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p K)
variable {K}
omit p in
private lemma summable_bound {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖^(n+1)) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖x‖‖ < 1 from by simpa)
  simpa using (summable_nat_add_iff 1).mpr this
private lemma norm_term_le {c : K} (hc : ‖c‖ ≤ 1) (x : K) (n : ℕ) :
    ‖c * x ^ (n+1) / ((n : K) + 1)‖ ≤ ((n : ℝ) + 1) * ‖x‖^(n+1) := by
  rw [norm_div, norm_mul, norm_pow, div_eq_inv_mul]
  nth_rw 2 [← one_mul (‖x‖^(n+1))]
  gcongr
  simpa using inv_norm_natCast_le p K (n+1)
private lemma sum_series [CompleteSpace K] {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1)^n * x^(n+1) / ((n : K) + 1)) :=
  (summable_bound h).of_norm_bounded fun n => norm_term_le p (by simp) x n
variable [CharZero K]
omit p in
private lemma choose_shift {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m.choose (k+1) : K) = m * ((m-1).choose k : K) / ((k : K) + 1) := by
  cases m with
  | zero => cases hm
  | succ m =>
    rw [Nat.succ_sub_one]
    apply (eq_div_iff (show (k : K) + 1 ≠ 0 by exact_mod_cast k.succ_ne_zero)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
private lemma choose_limit (k : ℕ) :
    Tendsto (fun n => ((p^n-1).choose k : K)) atTop (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, ← zero_sub]
    have little := ((tendsto_pow_p p K).mul ih).div_const ((k : K)+1)
    rw [zero_mul, zero_div] at little
    refine (little.sub ih).congr fun n => ?_
    have hp' : 0 < p^n := pow_pos hp.out.pos n
    rw [← Nat.cast_pow, ← choose_shift hp', Nat.choose_succ_right _ _ hp', Nat.cast_add,
      add_sub_cancel_left]
omit p in
private lemma tsum_choose {m : ℕ} (hm : 0 < m) (x : K) :
    (∑' k : ℕ, ((m-1).choose k : K) * x^(k+1) / ((k : K) + 1)) =
    ((1+x)^m - 1) / m := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_shift hm]
    have : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m-1 < k by omega)]
variable [CompleteSpace K] [IsUltrametricDist K]
private lemma limit_series {x : K} (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => ((1+x) ^ (p^n) - 1) / (p : K)^n) atTop
      (𝓝 (∑' k : ℕ, (-1)^k * x^(k+1) / ((k : K)+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound h)
    (fun k => ((choose_limit p k).mul_const (x^(k+1))).div_const ((k : K)+1))
    (Eventually.of_forall fun n k =>
      norm_term_le p (IsUltrametricDist.norm_natCast_le_one _ _) x k)).congr ?_
  intro n
  rw [tsum_choose (pow_pos hp.out.pos n), Nat.cast_pow]
public def localLog {L : Type*} [NormedField L] (x : L) : L :=
  ∑' k : ℕ, (-1)^k * (x-1)^(k+1) / ((k : L)+1)
omit [CharZero K] [IsUltrametricDist K] in
lemma hasSum_localLog {x : K} (h : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (-1)^k * x^(k+1) / ((k : K)+1)) (localLog (1+x)) := by
  rw [localLog, add_sub_cancel_left]
  exact (sum_series p h).hasSum
lemma tendsto_localLog {x : K} (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => (x ^ (p^n) - 1) / (p : K)^n) atTop (𝓝 (localLog x)) := by
  simpa only [localLog, add_sub_cancel] using limit_series p h
section
omit p [CharZero K] [CompleteSpace K]
open IsUltrametricDist
lemma norm_eq_of_sub_lt {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne
lemma close_norm {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using hx)
lemma close_ne {x : K} (hx : ‖x-1‖ < 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [close_norm hx]; exact one_ne_zero)
lemma close_mul {r : ℝ} (hr : r ≤ 1) {x y : K} (hx : ‖x-1‖ < r) (hy : ‖y-1‖ < r) :
    ‖x*y-1‖ < r := by
  rw [show x*y-1 = (x-1)*y + (y-1) by ring]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, close_norm (hy.trans_le hr), mul_one]
lemma close_inv {r : ℝ} (hr : r ≤ 1) {x : K} (hx : ‖x-1‖ < r) : ‖x⁻¹-1‖ < r := by
  have hne := close_ne (hx.trans_le hr)
  rwa [show x⁻¹-1 = -(x-1)/x by field_simp; ring, norm_div, norm_neg, close_norm (hx.trans_le hr),
    div_one]
end
lemma tendsto_pow_pow {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_p p K)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_add_cancel]
lemma localLog_mul {x y : K} (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    localLog (x*y) = localLog x + localLog y := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_pow p hy)).add (tendsto_localLog p hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_localLog p (close_mul le_rfl hx hy)) (h.congr fun n => ?_)
  rw [mul_pow]
  ring
end LogTheory
end PadicComplex
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Approximation ===
section
namespace PadicComplex
namespace LogTheory
public def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]
section Compact
variable [NormedAlgebra ℚ_[p] K]
private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩
lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact
lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx
open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz
lemma approximation_padics : Approximation p ℚ_[p] :=
  approximation_of_proper p
lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩
end LogTheory
lemma exists_power_close {p : ℕ} [Fact p.Prime]
    {x : ℂ_[p]} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ z - 1‖ < r :=
  LogTheory.approximation_cp p r hr x hx
end PadicComplex
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic ===
section
noncomputable section
namespace PadicComplex
open LogTheory
variable {K : Type*} [NormedField K]
section Extension
variable [IsUltrametricDist K]
private def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp
private theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl
theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [dif_pos hx, dif_pos hy, dif_pos (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [dif_pos hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [dif_pos (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx
end Extension
namespace IsLog
variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf
lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)
lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]
lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]
lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow]; ring
variable [hp : Fact p.Prime] [CharZero K]
lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]
lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i) (x : K) :
    i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [hf.balanced hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    hg.balanced ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
lemma unique (hap : Approximation p K) {g} (hg : IsLog p g) : f = g :=
  funext (hf.map hg hap (.id K) isometry_id)
end IsLog
variable {p : ℕ} [Fact p.Prime]
variable (p) in
lemma isLog : IsLog p (log : ℂ_[p] → ℂ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)
lemma log_zero : log (0 : ℂ_[p]) = 0 := (isLog p).at_zero
lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one
lemma log_p : log (p : ℂ_[p]) = 0 := (isLog p).at_p
lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy
lemma log_inv (x : ℂ_[p]) : log x⁻¹ = -log x := (isLog p).inv x
lemma log_pow (x : ℂ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n
lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z
lemma hasSum_log {x : ℂ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℂ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end PadicComplex
namespace Padic
open PadicComplex (IsLog)
variable {p : ℕ} [Fact p.Prime]
variable (p) in
lemma isLog : IsLog p (log : ℚ_[p] → ℚ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)
lemma log_zero : log (0 : ℚ_[p]) = 0 := (isLog p).at_zero
lemma log_one : log (1 : ℚ_[p]) = 0 := (isLog p).one
lemma log_p : log (p : ℚ_[p]) = 0 := (isLog p).at_p
lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy
lemma log_inv (x : ℚ_[p]) : log x⁻¹ = -log x := (isLog p).inv x
lemma log_pow (x : ℚ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n
lemma log_zpow (x : ℚ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z
lemma hasSum_log {x : ℚ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℚ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end Padic
open PadicComplex PadicComplex.LogTheory
lemma PadicComplex.log_algebraMap {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    log (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] (Padic.log x) := by
  symm
  refine (Padic.isLog p).map (isLog p) (approximation_padics p) _ ?_ x
  refine Isometry.of_dist_eq fun _ _ => ?_
  rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm]
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
theorem logCorrect : LogCorrect := by
  intro p _
  constructor
  · exact fun f => ⟨fun h => h.unique (approximation_cp p) (isLog p), by rintro rfl; exact isLog p⟩
  · exact fun f => ⟨fun h => h.unique (approximation_padics p) (Padic.isLog p),
      by rintro rfl; exact Padic.isLog p⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp ===
section
noncomputable section
namespace PadicComplex
open Filter NormedSpace Topology
variable (p : ℕ) [hp : Fact p.Prime]
include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _
lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))
lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]
lemma inv_p_le_expRadius : (p : ℝ)⁻¹ ≤ expRadius p := by
  rw [← expRadius_pow]
  exact pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne'
namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]
lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))
private lemma norm_factorial_pow (k : ℕ) :
    ‖((p^k).factorial : K)‖ = expRadius p ^ (p^k-1) := by
  have h : (p.digits (p ^ k)).sum = 1 := by
    rw [← mul_one (p^k), Nat.digits_base_pow_mul hp.out.one_lt zero_lt_one]
    simp [Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]
  rw [norm_factorial p, sub_one_mul_padicValNat_factorial, h]
lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)
variable {p K}
lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)
variable [CompleteSpace K]
lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)
omit [CompleteSpace K] in
lemma norm_lt_of_exp_summable {x : K}
    (hx : Summable (fun n : ℕ => x^n / (n.factorial : K))) :
    ‖x‖ < expRadius p := by
  by_contra! h
  have lim := hx.tendsto_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
  obtain ⟨k, hk⟩ := (lim.eventually (Metric.ball_mem_nhds _ (expRadius_pos p))).exists
  rw [dist_zero_right, Function.comp_apply, norm_div, norm_pow,
    norm_factorial_pow, div_lt_iff₀ (pow_pos (expRadius_pos p) _),
    ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)] at hk
  exact hk.not_ge (pow_le_pow_left₀ (expRadius_pos p).le h _)
lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx
lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]
section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))
omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr
private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end
lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))
lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)
section
omit [CompleteSpace K]
variable {f : K → K}
lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)
lemma norm_log_sub_log (hf : IsLog p f) {x y : K}
    (hx : ‖x-1‖ < expRadius p) (hy : ‖y-1‖ < expRadius p) :
    ‖f x - f y‖ = ‖x-y‖ := by
  have h := expRadius_lt_one p
  have hy' := close_inv h.le hy
  rw [sub_eq_add_neg, ← hf.inv, ← hf.mul (close_ne (hx.trans h)) (close_ne (hy'.trans h)),
    norm_log hf (close_mul h.le hx hy'), ← div_eq_mul_inv,
    div_sub_one (close_ne (hy.trans h)), norm_div, close_norm (hy.trans h), div_one]
end
variable {f : K → K}
private lemma norm_log_exp_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (exp x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have he := norm_exp_sub_one hx
  have h := norm_log_error hf (he.trans_lt hx)
  rw [add_sub_cancel, he] at h
  rw [← sub_add_sub_cancel (f (exp x)) (exp x - 1) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (norm_exp_error hx))
lemma log_exp (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    f (exp x) = x := by
  have lim := (tendsto_pow_p p K).norm.mul_const (‖x‖^2 / expRadius p)
  rw [norm_zero, zero_mul] at lim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' lim fun n => ?_
  have h := norm_log_exp_error hf (nat_mul_close hx (p^n))
  rw [exp_nat_mul hx, hf.pow, ← mul_sub, Nat.cast_pow, norm_mul, norm_mul,
    mul_pow, mul_div_assoc, sq, mul_assoc] at h
  refine le_of_mul_le_mul_left h ?_
  rw [norm_pow, norm_p]
  have := hp.out.pos
  positivity
lemma exp_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    exp (f x) = x := by
  have h := (norm_log hf hx).trans_lt hx
  have := norm_log_sub_log hf ((norm_exp_sub_one h).trans_lt h) hx
  rw [log_exp hf h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this
section
omit [CompleteSpace K]
lemma kernel [CharZero K] (hf : IsLog p f) (ha : Approximation p K)
    {x : K} (hx : x ≠ 0) :
    f x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : K)^z := by
  constructor
  · intro h
    obtain ⟨m, hm, z, hz⟩ := ha _ (expRadius_pos p) x hx
    refine ⟨m, hm, -z, ?_⟩
    have := (norm_log hf hz).symm
    rw [hf.balanced hx, h, mul_zero, norm_zero, norm_eq_zero, sub_eq_zero] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  · rintro ⟨m, hm, z, h⟩
    apply_fun f at h
    rw [hf.pow, hf.zpow, hf.at_p, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
lemma continuousAt_log (hf : IsLog p f) {x : K} (hx : x ≠ 0) :
    ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (expRadius p) * ‖x‖, mul_pos (lt_min hε (expRadius_pos p)) (by positivity), ?_⟩
  intro y hy
  have h : ‖y/x-1‖ < min ε (expRadius p) := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ (by positivity), ← dist_eq_norm]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rw [← div_mul_cancel₀ y hx, hf.mul (close_ne (h₂.trans (expRadius_lt_one p))) hx,
    dist_eq_norm, add_sub_cancel_right, norm_log hf h₂]
  exact h₁
end
end LogTheory
variable {p}
lemma hasSum_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (exp x) :=
  LogTheory.hasSum_exp hx
lemma log_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : log (exp x) = x :=
  LogTheory.log_exp (isLog p) hx
lemma exp_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : exp (log x) = x :=
  LogTheory.exp_log (isLog p) hx
lemma norm_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : ‖log x‖ = ‖x-1‖ :=
  LogTheory.norm_log (isLog p) hx
lemma log_eq_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    log x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : ℂ_[p])^z :=
  LogTheory.kernel (isLog p) (LogTheory.approximation_cp p) hx
lemma continuousAt_log {x : ℂ_[p]} (hx : x ≠ 0) : ContinuousAt log x :=
  LogTheory.continuousAt_log (isLog p) hx
lemma exp_ne_zero {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : exp x ≠ 0 :=
  LogTheory.close_ne ((LogTheory.norm_exp_sub_one hx).trans_lt (hx.trans (expRadius_lt_one p)))
end PadicComplex
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex
theorem expRadiusCorrect : ExpRadiusCorrect :=
  fun _ _ _ => ⟨fun h => LogTheory.norm_lt_of_exp_summable h.summable, hasSum_exp⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Log ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open PadicComplex PadicComplex.LogTheory
open Filter Topology
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]
public def FinPlace.log (v : FinPlace K) : v.place.Completion → v.place.Completion :=
  Classical.epsilon (IsLog v.resPrime.val)
namespace PPlace
variable (v : PPlace K p)
public instance : Algebra ℤ_[p] v.place.Completion :=
  ((algebraMap ℚ_[p] _).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
public instance : IsScalarTower ℤ_[p] ℚ_[p] v.place.Completion :=
  IsScalarTower.of_algebraMap_eq' rfl
omit [Fact p.Prime] in
public def log : v.place.Completion → v.place.Completion := FinPlace.log v.val
lemma isLog : IsLog p v.log := by
  change IsLog p (Classical.epsilon (IsLog v.val.resPrime.val)
    : v.place.Completion → v.place.Completion)
  rw [v.property]
  exact Classical.epsilon_spec (exists_log p)
lemma map_log {F : Type*} [NormedField F] [CharZero F] {g : F → F} (hg : IsLog p g)
    (i : v.place.Completion →+* F) (hi : Isometry i) (x : v.place.Completion) :
    i (v.log x) = g (i x) :=
  v.isLog.map hg (approximation_of_proper p) i hi _
lemma log_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] ℂ_[p]) (x : v.place.Completion) :
    τ (v.log x) = PadicComplex.log (τ x) :=
  v.map_log (PadicComplex.isLog p) τ.toRingHom
    (AddMonoidHomClass.isometry_of_norm _ (v.norm_algHom τ)) _
lemma log_algebraMap (x : ℚ_[p]) :
    v.log (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ (Padic.log x) :=
  ((Padic.isLog p).map v.isLog (approximation_padics p) _
    (AddMonoidHomClass.isometry_of_norm _ (fun _ => norm_algebraMap' ..)) x).symm
lemma continuousAt_log {x : v.place.Completion} (hx : x ≠ 0) :
    ContinuousAt v.log x := LogTheory.continuousAt_log v.isLog hx
lemma continuous_log_units :
    Continuous (fun x : v.place.Completionˣ => v.log x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (v.continuousAt_log x.ne_zero).comp (Units.continuous_val.continuousAt)
end PPlace
namespace FinPlace
variable (w : FinPlace K)
lemma isLog : IsLog w.resPrime.val w.log :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isLog
public def logAdd : Additive w.place.Completionˣ →+ w.place.Completion where
  toFun x := w.log x.toMul
  map_zero' := w.isLog.one
  map_add' x y := w.isLog.mul x.toMul.ne_zero y.toMul.ne_zero
@[simp] lemma logAdd_ofMul (x : w.place.Completionˣ) :
    w.logAdd (.ofMul x) = w.log x := rfl
end FinPlace
namespace PPlace
variable (v : PPlace K p)
omit [Fact p.Prime] in
public def logAdd : Additive v.place.Completionˣ →+ v.place.Completion := FinPlace.logAdd v.val
omit [Fact p.Prime] in
@[simp] lemma logAdd_ofMul (x : v.place.Completionˣ) :
    v.logAdd (.ofMul x) = v.log x := rfl
lemma continuous_logAdd : Continuous v.logAdd := v.continuous_log_units
public def rationalPrime : v.place.Completionˣ := Units.mk0 p (Nat.cast_ne_zero.mpr
  (Fact.out : p.Prime).ne_zero)
lemma exists_compact_mod_rationalPrime :
    ∃ s : Set v.place.Completionˣ, IsCompact s ∧ ∀ x, ∃ n : ℤ, x * v.rationalPrime ^ n ∈ s := by
  let s := {x : v.place.Completion | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ p}
  have hs : IsCompact s :=
    (isCompact_closedBall 0 p).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
       (isClosed_le continuous_norm continuous_const))
      (by simp [s, Set.subset_def])
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hne (x : s) : x.val ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le x.property.1)
  let u (x : s) := Units.mk0 x.val (hne x)
  have hc : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_subtype_val, by simp only [Units.val_inv_eq_inv_val]; exact continuous_subtype_val.inv₀ hne⟩
  refine ⟨_, isCompact_range hc, fun x => ?_⟩
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  obtain ⟨n,hnf,hnt⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hp1
  have hpn : 0 < (p : ℝ) ^ n := by positivity
  have hm : x.val * p ^ n ∈ s := by
    have e : ‖(p : v.place.Completion)‖ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    simpa only [s, Set.mem_ofPred_eq, norm_mul, norm_zpow, e, inv_zpow, ← div_eq_mul_inv,
      le_div_iff₀ hpn, div_le_iff₀ hpn, one_mul, mul_comm (p : ℝ), ← zpow_add_one₀ hp0.ne']
      using And.intro hnf hnt.le
  refine ⟨n, ⟨_,hm⟩, Units.ext ?_⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl
lemma bounded_log : ∃ C : ℝ, ∀ x, ‖v.log x‖ ≤ C := by
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn v.continuous_log_units.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  obtain rfl|hx := eq_or_ne x 0
  · simp [v.isLog.at_zero]
  have hp := (Fact.out : p.Prime)
  obtain ⟨n,hn⟩ := hm (Units.mk0 x hx)
  have h : ‖v.log (x * p ^ n)‖ ≤ C := by simpa [rationalPrime] using hC _ hn
  rw [v.isLog.mul hx (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)),
    v.isLog.zpow, v.isLog.at_p, mul_zero, add_zero] at h
  exact h.trans (le_max_left _ _)
public def exp (x : v.place.Completion) : v.place.Completionˣ :=
  if h : ‖x‖ < expRadius p then
    Units.mk0 (NormedSpace.exp x) (close_ne (by
      rw [norm_exp_sub_one h]
      exact h.trans (expRadius_lt_one p)))
  else 1
lemma exp_val {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    (v.exp x).val = NormedSpace.exp x := by simp [exp, hx]
lemma close_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val - 1‖ < expRadius p := by
  rwa [v.exp_val hx, norm_exp_sub_one hx]
lemma norm_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    ‖(v.exp x).val‖ = 1 :=
  close_norm ((v.close_exp hx).trans (expRadius_lt_one p))
lemma log_exp {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    v.log (v.exp x) = x := by
  rw [v.exp_val hx, LogTheory.log_exp v.isLog hx]
lemma exp_log (x : v.place.Completionˣ) (hx : ‖x.val - 1‖ < expRadius p) :
    v.exp (v.log x) = x := by
  have h : ‖v.log x‖ < expRadius p := by rwa [LogTheory.norm_log v.isLog hx]
  apply Units.ext
  rw [v.exp_val h, LogTheory.exp_log v.isLog hx]
lemma exp_add {x y : v.place.Completion} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    v.exp (x+y) = v.exp x * v.exp y := by
  have h := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  apply Units.ext
  rw [v.exp_val h, Units.val_mul, v.exp_val hx, v.exp_val hy, LogTheory.exp_add hx hy]
lemma injOn_exp : Set.InjOn v.exp (Metric.ball 0 (expRadius p)) :=
  Set.LeftInvOn.injOn (f := v.exp) (f₁' := fun x => v.log x)
    (fun _ hx => v.log_exp (by simpa using hx))
lemma exp_image (ε : ℝ) (hε : 0 < ε) :
    v.exp '' Metric.ball 0 ε ∈ 𝓝 1 := by
  change ∀ᶠ x in 𝓝 (1 : v.place.Completionˣ), ∃ y ∈ Metric.ball 0 ε, v.exp y = x
  have h : Tendsto Units.val (𝓝 (1 : v.place.Completionˣ)) (𝓝 1) :=
    Units.continuous_val.tendsto _
  filter_upwards [h (Metric.ball_mem_nhds (1 : v.place.Completion)
    (lt_min (expRadius_pos p) hε))] with x hx
  change x.val ∈ Metric.ball _ _ at hx
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hx
  exact ⟨v.log x, by simpa [LogTheory.norm_log v.isLog hx.1] using hx.2, v.exp_log x hx.1⟩
lemma exp_map {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    (i : v.place.Completion →+* w.place.Completion) (hi : Isometry i)
    {x : v.place.Completion} (hx : ‖x‖ < expRadius p) :
    i (v.exp x) = (w.exp (i x)).val := by
  rw [← v.log_exp hx, v.exp_log _ (v.close_exp hx), v.map_log w.isLog _ hi]
  let y := Units.map i.toMonoidHom (v.exp x)
  have h : ‖y.val - 1‖ < expRadius p := by
    change ‖i (v.exp x) - 1‖ < _
    simpa using (hi.norm_map_of_map_zero (map_zero i) ((v.exp x).val - 1)).trans_lt
      (v.close_exp hx)
  exact congrArg Units.val (w.exp_log y h).symm
lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : v.place.Completionˣ => x ^ n)) := by
  let f : v.place.Completionˣ →* _ := powMonoidHom n
  refine f.range.isOpen_of_mem_nhds (g := 1) ?_
  have hn0 : (n : v.place.Completion) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    (((continuous_id'.div_const (n : v.place.Completion)).tendsto 0)
      (by simpa using Metric.ball_mem_nhds (0 : v.place.Completion) (expRadius_pos p) :
        Metric.ball 0 (expRadius p) ∈ 𝓝 (0 / (n : v.place.Completion))))
  refine mem_of_superset (v.exp_image _ (lt_min hε (expRadius_pos p))) ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hx
  have hxn : ‖x / n‖ < expRadius p := by
    simpa using (show x / n ∈ Metric.ball 0 (expRadius p) from h (by simpa using hx.1))
  refine ⟨v.exp (x/n), Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, v.exp_val hxn, v.exp_val hx.2,
    ← LogTheory.exp_nat_mul hxn, mul_div_cancel₀ _ hn0]
end PPlace
namespace FinPlace
variable (w : FinPlace K)
lemma isOpen_pow_range {n : ℕ} (hn : n ≠ 0) :
    IsOpen (Set.range (fun x : w.place.Completionˣ => x ^ n)) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).isOpen_pow_range hn
lemma exists_small_equivariant_exp :
    ∃ f : w.place.Completion → w.place.Completionˣ, ∃ r > 0,
      (∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) ∧
      Set.InjOn f (Metric.ball 0 r) ∧
      (∀ ε > 0, f '' Metric.ball 0 ε ∈ 𝓝 1) ∧
      (∀ x, ‖x‖ < r → ∀ e : w.place.Completion →+* w.place.Completion, Isometry e →
        e (f x).val = (f (e x)).val ∧ ‖(f x).val‖ = 1) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  let v : PPlace K w.resPrime.val := ⟨w,rfl⟩
  ⟨v.exp, _, expRadius_pos w.resPrime.val, fun _ _ => v.exp_add, v.injOn_exp, v.exp_image,
    fun _ hx _ he => ⟨v.exp_map v _ he hx, v.norm_exp hx⟩⟩
end FinPlace
lemma _root_.PadicComplex.IsLog.prod {F : Type*} [NormedField F] {g : F → F}
    {q : ℕ} (hg : IsLog q g) {ι : Type*} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : g (∏ i ∈ s, x i) = ∑ i ∈ s, g (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg.one]
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hx
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hg.mul hx.1 (Finset.prod_ne_zero_iff.mpr hx.2),
      ih hx.2]
namespace PPlace
variable (v : PPlace K p)
lemma log_norm_formula {F : Type*} [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Algebra F v.place.Completion] [IsScalarTower ℚ_[p] F v.place.Completion]
    (g : F → F) (τ : F →ₐ[ℚ_[p]] ℂ_[p]) (hτ : ∀ x, τ (g x) = PadicComplex.log (τ x))
    (x : v.place.Completion) :
    g (Algebra.norm F x) = Algebra.trace F _ (v.log x) := by
  have : FiniteDimensional F v.place.Completion := Module.Finite.of_restrictScalars_finite ℚ_[p] _ _
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] F ℂ_[p] := IsScalarTower.of_algebraMap_eq (τ.commutes · |>.symm)
  apply (algebraMap F ℂ_[p]).injective
  change ∀ x, (algebraMap F ℂ_[p]) (g x) = PadicComplex.log ((algebraMap F ℂ_[p]) x) at hτ
  rw [hτ]
  obtain rfl|hx := eq_or_ne x 0
  · simp [v.isLog.at_zero, PadicComplex.log_zero]
  rw [Algebra.norm_eq_prod_embeddings, (PadicComplex.isLog p).prod, trace_eq_sum_embeddings]
  · exact Finset.sum_congr rfl fun σ _ => (v.log_algHom (σ.restrictScalars ℚ_[p]) _).symm
  · exact fun σ _ => (map_ne_zero σ).mpr hx
lemma log_norm (x : v.place.Completion) :
    Padic.log (Algebra.norm ℚ_[p] x) = Algebra.trace ℚ_[p] _ (v.log x) :=
  v.log_norm_formula Padic.log (Algebra.ofId ℚ_[p] ℂ_[p])
    (fun _ => (PadicComplex.log_algebraMap _).symm) x
lemma log_norm_rel {L : Type*} [Field L] [NumberField L] (w : PPlace L p)
    [Algebra v.place.Completion w.place.Completion]
    [IsScalarTower ℚ_[p] v.place.Completion w.place.Completion]
    (x : w.place.Completion) :
    v.log (Algebra.norm v.place.Completion x) = Algebra.trace v.place.Completion _ (w.log x) :=
  w.log_norm_formula v.log (IsAlgClosed.lift (R := ℚ_[p])) (v.log_algHom _) x
end PPlace
section
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
lemma nsmul_index_of_finite_coker (n : ℕ) (ha : Function.Injective (fun a : A => n • a))
    (i : A →+ B) (hi : Function.Injective i) (hfin : i.range.FiniteIndex) :
    (nsmulAddMonoidHom (α := B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index *
        Nat.card (nsmulAddMonoidHom (α := B) n).ker := by
  let f : A →+ A := nsmulAddMonoidHom n
  let g : B →+ B := nsmulAddMonoidHom n
  have h : i.range.relIndex (i.range ⊔ g.ker) = Nat.card g.ker := by
    have he : i.range.addSubgroupOf g.ker = ⊥ := by
      refine bot_unique ?_
      rintro ⟨b,hb⟩ ⟨a,rfl⟩
      change n • i a = 0 at hb
      rw [← map_nsmul, ← map_zero i] at hb
      have ha0 : a = 0 := ha (by simpa using hi hb)
      exact AddSubgroup.mem_bot.mpr (Subtype.ext (show i a = 0 from by simp [ha0]))
    rw [AddSubgroup.relIndex_sup_left, AddSubgroup.relIndex, he, AddSubgroup.index_bot]
  have hl := i.range.relIndex_mul_index (show i.range ≤ i.range ⊔ g.ker from le_sup_left)
  rw [h] at hl
  have he := congrArg (fun f : A →+ B => f.range.index)
    (show i.comp f = g.comp i from AddMonoidHom.ext fun a => map_nsmul i n a)
  simp only [AddMonoidHom.range_comp, AddSubgroup.index_map,
    (AddMonoidHom.ker_eq_bot_iff _).mpr hi, sup_bot_eq] at he
  change g.range.index = f.range.index * Nat.card g.ker
  apply mul_left_cancel₀ hfin.index_ne_zero
  calc
    _ = Nat.card g.ker * ((i.range ⊔ g.ker).index * g.range.index) := by rw [← mul_assoc, hl]
    _ = _ := by rw [← he]; ac_rfl
lemma nsmul_index_int (n : ℕ) :
    (nsmulAddMonoidHom (α := ℤ) n).range.index = n := by
  have he : (nsmulAddMonoidHom (α := ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext
    simp [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, mul_comm]
  rw [he, Int.index_zmultiples, Int.natAbs_natCast]
lemma nsmul_index_prod (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index * (nsmulAddMonoidHom (α := B) n).range.index := by
  rw [← AddSubgroup.index_prod]
  congr 1
  ext x
  simp [AddSubgroup.mem_prod, AddMonoidHom.mem_range, Prod.ext_iff, exists_and_right, exists_and_left]
lemma nsmul_index_pi_const (n : ℕ) (ι : Type*) [Fintype ι] :
    (nsmulAddMonoidHom (α := ι → A) n).range.index =
      (nsmulAddMonoidHom (α := A) n).range.index ^ Fintype.card ι := by
  have h : (nsmulAddMonoidHom (α := ι → A) n).range =
      AddSubgroup.pi Set.univ (fun _ => (nsmulAddMonoidHom n).range) := by
    ext
    simp [AddSubgroup.mem_pi, AddMonoidHom.mem_range, funext_iff, Classical.skolem]
  rw [h, AddSubgroup.index_pi, Finset.prod_const, Finset.card_univ]
variable (p)
lemma nsmul_index_padicInt {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := ℤ_[p]) n).range.index = p ^ padicValNat p n := by
  let m := padicValNat p n
  let f := (PadicInt.toZModPow m (p := p)).toAddMonoidHom
  have he : (nsmulAddMonoidHom n).range = f.ker := by
    have hd : (n : ℤ_[p]).valuation = m := by
      rw [← Int.ofNat_inj, ← PadicInt.valuation_coe, PadicInt.coe_natCast,
        Padic.valuation_natCast]
    ext x
    change _ ↔ x ∈ RingHom.ker (PadicInt.toZModPow m)
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, nsmul_eq_mul, eq_comm (b := x), ← dvd_def]
    rw [PadicInt.unitCoeff_spec (Nat.cast_ne_zero.mpr hn), hd, Units.mul_left_dvd]
  have hsur : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr fun x =>
    ⟨(x.val : ℤ_[p]), by simp [f]⟩
  rw [he, AddSubgroup.index_ker, hsur, AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]
end
lemma exists_small_padic_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] {d : ℕ} (hd : Module.finrank ℚ_[p] E = d)
    {s : Set E} (hs : s ∈ 𝓝 0) :
    ∃ i : (Fin d → ℤ_[p]) →+ E,
      Function.Injective i ∧ (∀ x, i x ∈ s) ∧ Set.range i ∈ 𝓝 0 := by
  let e : (Fin d → ℚ_[p]) ≃L[ℚ_[p]] E := .ofFinrankEq (by simp [hd])
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp
    ((e.continuous.tendsto 0) (show s ∈ _ from by simpa using hs))
  obtain ⟨c,c0,cε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  have cn := norm_pos_iff.mp c0
  let coe (x : Fin d → ℤ_[p]) := fun j => (x j : ℚ_[p])
  let i := AddMonoidHom.mk' (fun x => e (c • coe x)) fun x y => by
    have : coe (x + y) = coe x + coe y := by ext; simp [coe]
    rw [this, smul_add, map_add]
  refine ⟨i, fun x y he => ?_, fun x => ?_, ?_⟩
  · have : coe x = coe y := smul_right_injective _ cn (e.injective he)
    exact funext fun j => Subtype.ext (congrFun this j)
  · have hx : ‖coe x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (x j).property
    have hx' : ‖c‖ * ‖coe x‖ < ε := (mul_le_of_le_one_right c0.le hx).trans_lt cε
    exact h (show c • coe x ∈ _ by simpa [norm_smul] using hx')
  · have ht : Tendsto (fun x => c⁻¹ • e.symm x) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_const_smul c⁻¹ |>.comp e.symm.continuous).tendsto 0
    refine mem_of_superset (ht (Metric.closedBall_mem_nhds _ zero_lt_one)) ?_
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one] at hy
    refine ⟨fun j => ⟨_,hy j⟩, ?_⟩
    change e (c • c⁻¹ • e.symm y) = y
    rw [smul_inv_smul₀ cn, ContinuousLinearEquiv.apply_symm_apply]
namespace PPlace
variable (v : PPlace K p)
lemma finiteIndex_of_isOpen_of_rationalPrime
    (H : AddSubgroup (Additive v.place.Completionˣ))
    (ho : IsOpen (H : Set (Additive v.place.Completionˣ)))
    (h : Additive.ofMul v.rationalPrime ∈ H) : H.FiniteIndex := by
  let q := QuotientAddGroup.mk' H
  obtain ⟨s,hs,hm⟩ := v.exists_compact_mod_rationalPrime
  have : DiscreteTopology (Additive v.place.Completionˣ ⧸ H) := QuotientAddGroup.discreteTopology_iff.mpr ho
  have e : (fun x => q (.ofMul x)) '' s = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨n,hn⟩ := hm x.toMul
    refine ⟨_, hn, ?_⟩
    change q (x + n • Additive.ofMul v.rationalPrime) = q x
    rw [map_add, show q (n • _) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (H.zsmul_mem h n)]
    exact add_zero (q x)
  have hc : Continuous q := QuotientAddGroup.continuous_mk
  have : CompactSpace (Additive v.place.Completionˣ ⧸ H) := ⟨e ▸ hs.image hc⟩
  have : Finite (Additive v.place.Completionˣ ⧸ H) := finite_of_compact_of_discrete
  exact ⟨Nat.card_pos.ne'⟩
lemma exists_lattice :
    ∃ f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ,
      Function.Injective f ∧ f.range.FiniteIndex := by
  obtain ⟨i,hi,hsmall,ho⟩ := exists_small_padic_lattice v.finrank
    (Metric.ball_mem_nhds 0 (expRadius_pos p))
  simp only [Metric.mem_ball, dist_zero_right] at hsmall
  let g := AddMonoidHom.mk' (fun x => Additive.ofMul (v.exp (i x))) fun x y => by
    rw [map_add, v.exp_add (hsmall x) (hsmall y)]
    rfl
  let P := Additive.ofMul v.rationalPrime
  let f : (ℤ × (Fin v.val.deg → ℤ_[p])) →+ Additive v.place.Completionˣ :=
    AddMonoidHom.mk' (fun x => x.1 • P + g x.2) fun x y => by
      rw [Prod.fst_add, Prod.snd_add, add_smul x.1 y.1 P, map_add, add_add_add_comm]
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_,
    v.finiteIndex_of_isOpen_of_rationalPrime _ ?_ ⟨(1,0), by
      change (1 : ℤ) • P + g 0 = P; simp⟩⟩
  · rintro ⟨n,x⟩ he
    change n • P + g x = 0 at he
    have hxlog := congrArg v.logAdd he
    have hP : v.logAdd P = 0 := v.isLog.at_p
    rw [map_add, map_zsmul, hP, smul_zero, zero_add, show v.logAdd (g x) = i x from
      v.log_exp (hsmall x), map_zero, ← i.map_zero] at hxlog
    obtain rfl := hi hxlog
    rw [map_zero, add_zero] at he
    change v.rationalPrime ^ n = 1 at he
    have hn := congrArg (fun x => ‖Units.val x‖) he
    simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_one, norm_one] at hn
    have hanti := zpow_right_strictAnti₀ (norm_pos_iff.mpr v.rationalPrime.ne_zero)
      (LogTheory.norm_p_lt_one p _)
    have : n = 0 := hanti.injective (hn.trans (zpow_zero _).symm)
    rw [this]
    rfl
  · apply f.range.isOpen_of_mem_nhds (g := 0)
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ho
    refine mem_of_superset (v.exp_image ε hε) ?_
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := he hy
    refine ⟨(0,x),?_⟩
    change (0 : ℤ) • P + g x = g x
    simp
lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := v.place.Completionˣ) n).range.index =
      n * (p ^ padicValNat p n)^v.val.deg * Nat.card (rootsOfUnity n v.place.Completion) := by
  obtain ⟨i,hi,hf⟩ := v.exists_lattice
  have ha : Function.Injective (fun x : ℤ × (Fin v.val.deg → ℤ_[p]) => n • x) :=
    nsmul_right_injective hn
  have h := nsmul_index_of_finite_coker n ha i hi hf
  rw [nsmul_index_prod, nsmul_index_int, nsmul_index_pi_const,
    nsmul_index_padicInt p hn, Fintype.card_fin] at h
  exact h
end PPlace
namespace FinPlace
variable (w : FinPlace K)
lemma index_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.index =
      n * (w.resPrime.val ^ padicValNat w.resPrime.val n)^w.deg *
        Nat.card (rootsOfUnity n w.place.Completion) :=
  letI : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
  (show PPlace K w.resPrime.val from ⟨w,rfl⟩).index_pow_range hn
lemma finiteIndex_pow_range {n : ℕ} (hn : n ≠ 0) :
    (powMonoidHom (α := w.place.Completionˣ) n).range.FiniteIndex := by
  have : NeZero n := ⟨hn⟩
  exact ⟨by
    rw [w.index_pow_range hn]
    exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ (pow_ne_zero _ w.resPrime.property.ne_zero)))
      Nat.card_pos.ne'⟩
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.LocalIndex ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open Function Filter Topology Set
open scoped Classical
section
lemma field_index_ne_zero {L : Type*} [NormedField L] [ProperSpace L]
    (U : Subgroup Lˣ) (ho : IsOpen (U : Set Lˣ))
    (u : Lˣ) (hu : u ∈ U) (hn : 1 < ‖(u : L)‖) :
    U.index ≠ 0 := by
  let V : Set Lˣ := {x | ‖(x : L)‖ ∈ Icc 1 ‖(u : L)‖}
  have hc : IsCompact V := by
    have e : Units.val '' V = {x : L | ‖x‖ ∈ Icc 1 ‖(u : L)‖} := by
      ext x
      constructor
      · rintro ⟨_,h,rfl⟩; exact h
      · exact fun h ↦ ⟨Units.mk0 x (norm_pos_iff.mp (zero_lt_one.trans_le h.1)), h, rfl⟩
    rw [Units.isEmbedding_val₀.isCompact_iff, e]
    exact (isCompact_closedBall (0 : L) ‖(u : L)‖).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
  let f := QuotientGroup.mk' U
  have := QuotientGroup.discreteTopology_iff.mpr ho
  have : Finite (Lˣ ⧸ U) := by
    have hf : Continuous f := QuotientGroup.continuous_mk
    refine finite_univ_iff.mp ((hc.image hf).finite_of_discrete.subset (fun x _ ↦ ?_))
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hn
    have hp := zero_lt_one.trans hn
    refine ⟨x / u^n, ?_, ?_⟩
    · simp only [V, mem_ofPred_eq, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        norm_div, norm_zpow]
      rw [zpow_add₀ hp.ne', zpow_one, mul_comm] at h₂
      exact ⟨(one_le_div (zpow_pos hp _)).mpr h₁, (div_le_iff₀ (zpow_pos hp _)).mpr h₂.le⟩
    · have : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
      rw [map_div, map_zpow, this, one_zpow, div_one]
  exact (show Nat.card (Lˣ ⧸ U) ≠ 0 from Nat.card_pos.ne')
open MAction
section
variable (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic Gal(L/K)] [ProperSpace L]
private lemma of_regular (A : Type) [CommGroup A]
    (j : (Gal(L/K) → A) →* Lˣ)
    (hi : Injective j) (ho : (j.range : Set Lˣ) ∈ 𝓝 1)
    (hn : ∀ x, ‖(j x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, field K L g (j x) = j (perm _ _ A g x)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  obtain ⟨t,ht⟩ := NormedField.exists_one_lt_norm K
  let u : Lˣ := Units.mk0 (algebraMap K L t)
    ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans ht)))
  have hu : 1 < ‖(u : L)‖ := by simpa [u] using ht
  let f : ((Gal(L/K) → A) × Multiplicative ℤ) →* Lˣ :=
    MonoidHom.mk' (fun x ↦ j x.1 * u ^ x.2.toAdd) (by
      intros; simp [zpow_add, mul_mul_mul_comm])
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨ha,hb⟩ := regular Gal(L/K) A hg
  rw [← field_h0,
    ← transfer _ _ hg (H90_prod _ _ ha (H90_Z g)) (field_H90 K L hg) f,
    h0_prod, hb, one_mul, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
  · refine (injective_iff_map_eq_one f).mpr ?_
    rintro ⟨x,n⟩ (e : j x * u ^ n.toAdd = 1)
    have hz : n = 1 := by
      apply Multiplicative.toAdd.injective
      apply (zpow_right_strictMono₀ hu).injective
      simpa [norm_mul, hn] using congrArg (fun y : Lˣ ↦ ‖(y : L)‖) e
    refine Prod.ext (hi ?_) hz
    simpa [hz] using e
  · refine field_index_ne_zero _ (f.range.isOpen_of_mem_nhds (g := 1) ?_) u
      ⟨(1, Multiplicative.ofAdd 1), by simp [f]⟩ hu
    refine mem_of_superset ho ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1), by simp [f]⟩
  · rintro g ⟨x,n⟩
    have hfix : field K L g u = u := Units.ext (g.commutes t)
    change field K L g (j x * u ^ n.toAdd) = _
    rw [map_mul, map_zpow, hfix, he]
    rfl
lemma nonarch_index [CompleteSpace K]
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f : L → Lˣ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y)
    (hi : InjOn f (Metric.ball 0 r))
    (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ 𝓝 1)
    (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let b := IsGalois.normalBasis K L
  let e := b.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt (x := 0)
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  let A : AddSubgroup K :=
    { carrier := {x | ‖x‖ < δ}
      add_mem' hx hy := (hu _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp [hδ]
      neg_mem' := by simp }
  let val (x : Gal(L/K) → Multiplicative A) : Gal(L/K) → K :=
    fun g ↦ (x g).toAdd
  have hv (x) : ‖e (val x)‖ < r := by
    rw [← mem_ball_zero_iff]
    apply h
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    exact fun g ↦ (x g).toAdd.property
  let j := MonoidHom.mk' (fun x ↦ f (e (val x))) (by
    intro x y
    rw [← hf _ _ (hv x) (hv y), ← map_add]; rfl)
  refine of_regular K L _ j ?_ ?_ (fun x ↦ hn _ (hv x)) ?_
  · intro x y hxy
    have w := e.injective
      (hi (mem_ball_zero_iff.mpr (hv x)) (mem_ball_zero_iff.mpr (hv y)) hxy)
    exact funext (fun g ↦ Multiplicative.toAdd.injective (Subtype.ext (congrFun w g)))
  · obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
      (e.symm.continuous.continuousAt (x := 0) (by rw [map_zero]; exact Metric.ball_mem_nhds _ hδ))
    refine mem_of_superset (ho t ht) ?_
    rintro _ ⟨y,hy,rfl⟩
    have hy' := hsub hy
    rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff hδ] at hy'
    exact ⟨fun g ↦ Multiplicative.ofAdd ⟨_,hy' g⟩, congrArg f (e.apply_symm_apply y)⟩
  · intro g x
    have m (a) : g (b a) = b (g*a) := by
      unfold b
      rw [IsGalois.normalBasis_apply a, IsGalois.normalBasis_apply (g*a)]
      rfl
    have w : g (e (val x)) = e (val (perm _ _ _ g x)) := by
      change g (b.equivFun.symm _) = b.equivFun.symm _
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a ↦ by simp [val, m, perm_apply])
    apply Units.ext
    change g (f (e (val x))) = _
    rw [he g _ (hv x), w]
    rfl
end
open Place
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {v : FinPlace K} {w : FinPlace L}
lemma open_fin_norm {i : K →+* L} (h : (fin w).comap i = fin v) :
    IsOpen ((normMap h).range : Set (fin v).Completionˣ) := by
  have ho : IsOpen ((powMonoidHom (α := (fin v).Completionˣ) ((fin w).relDeg i)).range :
      Set (fin v).Completionˣ) :=
    v.isOpen_pow_range ((fin w).relDeg_pos i).ne'
  refine Subgroup.isOpen_mono ?_ ho
  rintro _ ⟨x,rfl⟩
  exact ⟨mapUnits h x, normMap_mapUnits h x⟩
variable [Algebra K L] [IsGalois K L]
lemma index_fin_norm
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))] :
    (normMap h).range.index = (fin w).relDeg (algebraMap K L) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  obtain ⟨f,r,hr,hf,hi,ho,he⟩ := w.exists_small_equivariant_exp
  have : IsCyclic Gal((fin w).Completion/(fin v).Completion) :=
    isCyclic_of_surjective _ (stabilizerEquiv h).surjective
  rw [← finrank_eq h]
  refine nonarch_index _ _ IsUltrametricDist.norm_add_le_max f r hr hf hi ho
    (fun x hx ↦ (he x hx (RingHom.id _) isometry_id).2) ?_
  intro g x hx
  obtain ⟨a,rfl⟩ := (stabilizerEquiv h).surjective g
  exact (he x hx _ (map_isometry _ (stabilizer_comap a))).1
open Subgroup
lemma norm_iff_unram_of_isCyclic
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))]
    (he : w.relE (algebraMap K L) = 1) (x : (fin v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.relF (algebraMap K L) : ℤ) ∣ v.ord x := by
  let f := w.relF (algebraMap K L)
  let H := (powMonoidHom f).range.comap v.ordHom
  have mem (y) : y ∈ H ↔ (f : ℤ) ∣ v.ord y := by
    change (∃ z : ℤ, f • z = v.ord y) ↔ _
    simp [dvd_def, @eq_comm _ _ (v.ord y)]
  have hle : (normMap h).range ≤ H := by
    rintro _ ⟨y,rfl⟩
    rw [mem, FinPlace.ord_normMap]
    exact dvd_mul_right _ _
  have hs : Surjective v.ordHom := fun x ↦ v.ord_surjective x.toAdd
  have hr := relIndex_mul_index hle
  rw [index_fin_norm, FinPlace.relDeg_fin, he, one_mul,
    index_comap_of_surjective _ hs, index_pow_Z] at hr
  have hge : H ≤ (normMap h).range := by
    rw [← relIndex_eq_one]
    exact mul_right_cancel₀ (w.relF_pos (algebraMap K L)).ne'
      (hr.trans (one_mul _).symm)
  rw [le_antisymm hle hge]
  exact mem _
end
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.CFT.Lower ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.CFT
open MAction Place Filter Function
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {s : Set Nat.Primes}
private lemma abv_descend (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (x : Lˣ)
    (hx : ∀ (g : Gal(L/K)) (w : FinPlace L), w.resPrime ∉ s →
      w.abv x = w.abv (g x)) :
    ∃ a : Kˣ, ∀ w : FinPlace L, w.resPrime ∉ s →
      w.abv x = w.abv (algebraMap K L a) := by
  have lift (v : FinPlace K) :
      ∃ u : (fin v).Completionˣ, ∀ w : FinPlace L, v.resPrime ∉ s →
        w.comap (algebraMap K L) = v → w.abv x = ‖u.val‖ := by
    obtain ⟨w,rfl⟩ := FinPlace.comap_surjective (algebraMap K L) v
    obtain ⟨a,ha⟩ := (w.comap (algebraMap K L)).exists_norm_eq_step_zpow
      ((w.valuation L x).log)
    refine ⟨Units.mk0 a (norm_pos_iff.mp (by rw [ha]; exact zpow_pos (FinPlace.step_pos _) _)),
      ?_⟩
    intro z hw hz
    rw [FinPlace.resPrime_comap] at hw
    obtain ⟨g,rfl⟩ := FinPlace.exists_smul hz.symm
    change _ = ‖a‖
    rw [FinPlace.abv_smul, ← hx g.symm w hw, ha, ← FinPlace.step_pow_relE rfl, he w hw, pow_one]
    exact w.abv_eq_step x.ne_zero
  choose u hu using lift
  let U (v : Place K) : v.Completionˣ := match v with
    | .inf _ => 1
    | .fin v => u v
  have hU : ∀ᶠ v in cofinite, U v ∈ v.subgroup := by
    have hf : ∀ᶠ w : Place L in cofinite, w.abv x = 1 := hasFiniteMulSupport x.ne_zero
    rw [eventually_iff_fin] at hf ⊢
    filter_upwards [eventually_iff_fin.mp (places_finite (K := K) hs).eventually_cofinite_notMem,
      FinPlace.eventually_above (algebraMap K L) hf] with v hv h
    obtain ⟨w⟩ := (inferInstance : Nonempty (FinPlace.Above (algebraMap K L) v))
    exact (mem_subgroup _ _).mpr fun _ ↦ (hu v _ hv w.property).symm.trans (h w)
  obtain ⟨y,hy,a,h⟩ := hc.factor ⟨U,hU⟩
  refine ⟨a, fun w hw ↦ ?_⟩
  let v := w.comap (algebraMap K L)
  have hv : v.resPrime ∉ s := by simpa [v] using hw
  have e₁ := (mem_subgroup (fin v) _).mp (Idele.mem_level.mp hy _ hv) (by simp)
  have e₂ : u v = y (fin v) * Idele.diag a (fin v) :=
    congrArg (fun x : Idele K ↦ x (fin v)) h
  rw [hu v w hv rfl, e₂, Units.val_mul, norm_mul, e₁, one_mul, Idele.diag_apply_val,
    Place.norm_algebraMap]
  exact FinPlace.abv_comap _ _ _
private def sun (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MAction Gal(L/K) (SUnits L s) where
  toFun g := SUnits.map g.toAlgHom.toRingHom
  map_one' := rfl
  map_mul' _ _ := rfl
omit [IsGalois K L] in
private lemma N_sun_val (x : SUnits L s) :
    ((sun K L s).N x).val = (field K L).N x.val := by
  rw [N_apply, N_apply]
  exact map_prod (SUnits L s).subtype _ _
private lemma h0_sun :
    (sun K L s).h0 = (SUnits.norm (S := s) (L := L) K).range.index := by
  let i := SUnits.map (S := s) (algebraMap K L)
  refine h0_eq _ i ?_ ?_ _ ?_
  · intro a b h
    exact Subtype.ext (Units.map_injective (algebraMap K L).injective
      (congrArg Subtype.val h))
  · apply le_antisymm
    · rintro _ ⟨a,rfl⟩ g
      exact Subtype.ext (Units.ext (g.commutes _))
    intro x hx
    have : x.val ∈ (field K L).fixed := fun g ↦ congrArg Subtype.val (hx g)
    rw [field_fixed] at this
    obtain ⟨a,ha⟩ := this
    exact ⟨⟨a,(map_mem_SUnits _ _).mp (ha.symm ▸ x.property)⟩, Subtype.ext ha⟩
  · intro x
    apply Subtype.ext
    rw [N_sun_val, field_N]
    rfl
private lemma H90_sun (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] {g : Gal(L/K)} (hg : ∀ a, a ∈ Subgroup.zpowers g) :
    (sun K L s).H90 g := by
  intro y (hy : (sun K L s).N y = 1)
  have : y.val ∈ (field K L).N.ker := by
    rw [MonoidHom.mem_ker, ← N_sun_val, hy]; rfl
  obtain ⟨x,hx⟩ := field_H90 K L hg this
  have e (w : FinPlace L) (hw : w.resPrime ∉ s) : w.abv x = w.abv (g x) := by
    have h := y.property w hw
    rw [← hx, D_apply, Units.val_div_eq_div_val, map_div₀,
      div_eq_one_iff_eq (w.abv.pos (Units.ne_zero _)).ne'] at h
    exact h
  have ex (a : Gal(L/K)) (w : FinPlace L) (hw : w.resPrime ∉ s) :
      w.abv x = w.abv (a x) := by
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hg a)
    change _ = w.abv ((g ^ n) x)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      have := e (w.comap (g ^ n : Gal(L/K)).toAlgHom.toRingHom) (by simp [hw])
      rw [FinPlace.abv_comap, FinPlace.abv_comap] at this
      exact this
  obtain ⟨a,ha⟩ := abv_descend hs hc he x ex
  let b := Units.map (algebraMap K L).toMonoidHom a
  have hb : field K L g b = b := Units.ext (g.commutes _)
  have hm : x / b ∈ SUnits L s := by
    intro w hw
    rw [Units.val_div_eq_div_val, map_div₀, div_eq_one_iff_eq (w.abv.pos b.ne_zero).ne']
    exact ha w hw
  refine ⟨⟨x / b, hm⟩, Subtype.ext ?_⟩
  change (field K L).D g (x / b) = _
  rw [map_div, hx, D_apply, hb, div_self', div_one]
private abbrev placeAction (K L : Type) [Field K] [Field L] [NumberField L]
    [Algebra K L] (s : Set Nat.Primes) :
    MulAction Gal(L/K) (places L s) where
  smul g w := ⟨g • w.val, (comap_mem_places _ _).mpr w.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
local instance _inst_placeAction (K L : Type) [Field K] [Field L] [NumberField L] [Algebra K L] (s : Set Nat.Primes) : MulAction Gal(L/K) (places L s) := placeAction K L s
section
variable [Fintype (places L s)]
private def embed : (places L s → Multiplicative ℤ) →* SUnits L s × Multiplicative ℤ :=
  MonoidHom.mk' (fun x ↦
    let (a,n) := SUnits.augmented (fun w ↦ (x w).toAdd)
    (a.toMul, Multiplicative.ofAdd n)) (by
      intro x y
      simp only
      rw [show (fun w ↦ ((x*y) w).toAdd) =
        (fun w ↦ (x w).toAdd) + (fun w ↦ (y w).toAdd) from rfl, map_add]
      rfl)
private lemma embed_injective : Injective (embed (L := L) (s := s)) :=
  SUnits.augmented_injective (K := L) (S := s)
private lemma embed_index : (embed (L := L) (s := s)).range.index ≠ 0 := by
  have : Finite (_ ⧸ (embed (L := L) (s := s)).range) :=
    SUnits.augmented_cokernel_finite (K := L) (S := s)
  exact (Nat.card_pos (α := _ ⧸ (embed (L := L) (s := s)).range)).ne'
private lemma embed_apply (x : places L s → Multiplicative ℤ) :
    embed x = (∏ w, SUnits.family w ^ (x w).toAdd, ∏ w, x w) := by
  simp [embed, SUnits.augmented_apply]
omit [IsGalois K L] [NumberField K] in
private lemma embed_equiv (g : Gal(L/K)) (x : places L s → Multiplicative ℤ) :
    MAction.prod (sun K L s) (Z Gal(L/K)) g (embed x) =
      embed (perm _ _ _ g x) := by
  rw [embed_apply, embed_apply]
  apply Prod.ext
  · change sun K L s g (∏ w, _) = ∏ w, _
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ ?_)
    rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul, map_zpow]
    congr 1
    exact SUnits.family_equivariant g.toRingEquiv (comap_smul_self g w.val)
  · exact Fintype.prod_equiv (MulAction.toPerm g) _ _ (fun w ↦ by
      rw [perm_apply, MulAction.toPerm_apply, inv_smul_smul])
end
lemma index_sunits (hs : s.Finite) (hc : Idele.Clears K s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    [IsCyclic Gal(L/K)] [Fintype (places K s)]
    (z : ∀ v : places K s, Above (algebraMap K L) v.val) :
    (SUnits.norm (S := s) (L := L) K).range.index * Module.finrank K L =
      ∏ v, (z v).val.relDeg (algebraMap K L) := by
  let := (places_finite (K := L) hs).fintype
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let b (w : places L s) : places K s :=
    ⟨_, (comap_mem_places (algebraMap K L) _).mpr w.property⟩
  let r (v : places K s) : places L s :=
    ⟨(z v).val, (comap_mem_places (algebraMap K L) _).mp (by
      rw [(z v).property]; exact v.property)⟩
  have ho (w) : ∃ a : Gal(L/K), a • w = r (b w) := by
    obtain ⟨a,ha⟩ := Place.exists_smul (z (b w)).property.symm
    exact ⟨a,Subtype.ext ha⟩
  have hd (v) : (z v).val.relDeg (algebraMap K L) =
      Nat.card (MulAction.stabilizer Gal(L/K) (r v)) := by
    have e : MulAction.stabilizer Gal(L/K) (r v) = MulAction.stabilizer Gal(L/K) (z v).val :=
      Subgroup.ext (fun _ ↦ Subtype.ext_iff)
    rw [e, Place.card_stabilizer]
  obtain ⟨ha,hb⟩ := herbrand_perm (Multiplicative ℤ) hg b r
    (fun a w ↦ Subtype.ext (comap_smul a w.val)) (fun v ↦ Subtype.ext (z v).property)
    ho _ hd (fun _ ↦ pow_left_injective (relDeg_pos _ _).ne')
  have transfer_eq := transfer _ _ hg ha
    (H90_prod _ _ (H90_sun hs hc he hg) (H90_Z g)) embed embed_injective embed_index embed_equiv
  rw [hb, h0_prod, h0_sun, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at transfer_eq
  simpa [index_pow_Z] using transfer_eq.symm
lemma mem_norm_id (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range := by
  constructor
  · rintro ⟨y,rfl⟩ v w h
    rw [Idele.normMap_apply]
    refine prod_mem (fun z _ ↦ ?_)
    rw [Place.range_normMap_eq h z.property]
    exact ⟨_, rfl⟩
  intro hx
  have hv (v : Place K) : ∃ y : Idele L,
      Idele.normMap (algebraMap K L) y v = x v ∧
      (x v ∈ v.subgroup → ∀ w, y w ∈ w.subgroup) := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Above (algebraMap K L) v))
    obtain ⟨a,ha⟩ := hx _ _ z.property
    refine ⟨Idele.single z.val a, ?_, fun h w ↦ ?_⟩
    · rw [Idele.normMap_single z.property, Idele.single_same, ha]
    · obtain rfl | hw := eq_or_ne w z.val
      · rwa [Idele.single_same, ← Place.normMap_mem z.property, ha]
      rw [Idele.single_ne hw]; exact one_mem _
  choose y hy hmem using hv
  refine ⟨⟨fun w ↦ y (w.comap (algebraMap K L)) w, ?_⟩, Idele.ext (fun v ↦ ?_)⟩
  · filter_upwards [(Place.tendsto_comap (algebraMap K L)).eventually x.2] with w hw
    exact hmem _ hw _
  erw [← hy v, Idele.normMap_apply, Idele.normMap_apply]
  exact Finset.prod_congr rfl (fun z _ ↦
    congrArg (fun t ↦ normMap z.property (y t z.val)) z.property)
open Subgroup
lemma index_pi_dep {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Group (A i)]
    (H : ∀ i, Subgroup (A i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp only [index, ← Nat.card_pi]
  apply Nat.card_congr
  refine Equiv.trans ?_ (Setoid.piQuotientEquiv _).symm
  apply Quotient.congrRight
  intro x y
  rw [QuotientGroup.leftRel_pi]
omit [IsGalois K L] in
private lemma diag_norm (x : Lˣ) :
    Idele.normMap (algebraMap K L) (Idele.diag x) =
      Idele.diag (Units.map (Algebra.norm K) x) :=
  Idele.ext (fun v ↦ prod_normMap v x)
private lemma global_index [IsCyclic Gal(L/K)] (hs : s.Finite)
    (hc : Idele.Clears K s) (hc' : Idele.Clears L s)
    (he : ∀ w : FinPlace L, w.resPrime ∉ s → w.relE (algebraMap K L) = 1)
    (z : ∀ v, Above (algebraMap K L) v)
    (U : ∀ v : Place K, Subgroup v.Completionˣ)
    (hu : (Idele.normMap (algebraMap K L)).range = Idele.box U)
    (hi : ∀ v, (U v).index = (z v).val.relDeg (algebraMap K L))
    (ho : ∀ v ∉ places K s, v.subgroup ≤ U v) :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k := by
  let H := (Idele.normMap (algebraMap K L)).range ⊓ Idele.restricted K s
  have hrepl : Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range =
      H ⊔ Idele.diag.range := by
    rw [sup_comm]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup inf_le_left le_rfl)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,a,rfl⟩ := hc'.factor x
    rw [map_mul, diag_norm]
    exact mul_mem (mem_sup_left ⟨⟨_,rfl⟩, Idele.normMap_mem_restricted _ hy⟩)
      (mem_sup_right ⟨_,rfl⟩)
  have ht : Idele.tail (places K s) ≤ H := by
    intro x hx
    refine ⟨?_, (Idele.mem_tail.mp hx).1⟩
    rw [hu]
    apply Idele.mem_box.mpr
    obtain ⟨h₁,h₂⟩ := Idele.mem_tail_iff.mp hx
    intro v
    by_cases hv : v ∈ places K s
    · rw [h₂ v hv]; exact one_mem _
    exact ho v hv (h₁ v)
  have hf := places_finite (K := K) hs
  let V := Subgroup.pi Set.univ (fun v : places K s ↦ U v.val)
  have hp : H.comap (Idele.packs _ hf) = V := by
    ext x
    rw [Subgroup.mem_comap, show H = Idele.box U ⊓ Idele.restricted K s from by rw [← hu],
      Subgroup.mem_inf, and_iff_left (Idele.packs_mem_level _ x), Idele.mem_box]
    constructor
    · intro h v _
      specialize h v.val
      rwa [Idele.packs_of_mem _ _ v.property] at h
    · intro h v
      by_cases hv : v ∈ places K s
      · rw [Idele.packs_of_mem _ _ hv]
        exact h ⟨_,hv⟩ trivial
      · rw [Idele.packs_of_notMem _ _ hv]
        exact one_mem _
  rw [hrepl, hc.ray_index hs ht inf_le_right, hp]
  let D := (Idele.block (places K s)).comp Idele.diag
  let W := (SUnits K s).map D
  let j := D.comp (SUnits K s).subtype
  have hW : j.range = W := by
    simp [j, W, MonoidHom.range_comp]
  have hd : V.relIndex W ∣ (SUnits.norm (S := s) (L := L) K).range.index := by
    rw [← hW, ← index_comap]
    apply index_dvd_of_le
    rintro _ ⟨a,rfl⟩ v _
    have : Idele.diag (SUnits.norm K a).val ∈ Idele.box U := by
      rw [← hu]
      exact ⟨_, diag_norm a.val⟩
    exact (Idele.mem_box.mp this) v.val
  let := hf.fintype
  have hv : V.index = ∏ v : places K s, (z v.val).val.relDeg (algebraMap K L) := by
    simp [V, index_pi_dep, hi]
  have e := relIndex_mul_index (show V ≤ V ⊔ W from le_sup_left)
  rw [relIndex_sup_left, hv] at e
  have nz : V.relIndex W ≠ 0 ∧ (V ⊔ W).index ≠ 0 :=
    mul_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ (relDeg_pos _ _).ne'))
  refine ⟨nz.2, ?_⟩
  change _ ∣ (V ⊔ W).index
  apply (mul_dvd_mul_iff_left nz.1).mp
  rw [e, ← index_sunits hs hc he (fun v ↦ z v.val)]
  exact mul_dvd_mul_right hd _
lemma lower_of_local
    (open_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v),
      IsOpen ((normMap h).range : Set v.Completionˣ))
    (index_local : ∀ v w (h : (w : Place L).comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)],
      (normMap h).range.index = w.relDeg (algebraMap K L))
    (units_unram : ∀ (v : FinPlace K) (w : FinPlace L)
      (h : (fin w).comap (algebraMap K L) = fin v),
      w.relE (algebraMap K L) = 1 →
      (fin v).subgroup ≤ (normMap h).range)
    (ck : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears K s)
    (cl : ∃ s : Set Nat.Primes, s.Finite ∧ Idele.Clears L s) :
    NormBoundAt K L := by
  obtain ⟨k,hfk,hck⟩ := ck
  obtain ⟨l,hfl,hcl⟩ := cl
  let r := {w : FinPlace L | w.relE (algebraMap K L) ≠ 1}
  have hr : r.Finite := FinPlace.eventually_relE _
  let s := k ∪ l ∪ FinPlace.resPrime '' r
  have hs := (hfk.union hfl).union (hr.image FinPlace.resPrime)
  have he (w : FinPlace L) (hw : w.resPrime ∉ s) : w.relE (algebraMap K L) = 1 :=
    by_contra fun h ↦ hw (.inr ⟨w,h,rfl⟩)
  let z (v) : Above (algebraMap K L) v := Classical.ofNonempty
  let U v := (normMap (z v).property).range
  have hu : (Idele.normMap (algebraMap K L)).range = Idele.box U := by
    ext x
    rw [mem_norm_id, Idele.mem_box]
    refine ⟨fun h v ↦ h _ _ (z v).property, fun h v w hv ↦ ?_⟩
    rw [range_normMap_eq hv (z v).property]
    exact h v
  have ho (v) (hv : v ∉ places K s) : v.subgroup ≤ U v := by
    obtain (_|v) := v
    · exact (hv trivial).elim
    unfold U
    obtain ⟨w,hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    rw [range_normMap_eq (z (fin v)).property (FinPlace.over_ hw)]
    refine units_unram _ _ _ (he w ?_)
    rw [← FinPlace.resPrime_comap (algebraMap K L), hw]
    exact hv
  refine ⟨?_, mem_norm_id, ?_, index_local⟩
  · rw [hu]
    exact Idele.isOpen_box (fun v ↦ open_local _ _ _)
      ((places_finite hs).eventually_cofinite_notMem.mono ho)
  intro _
  exact global_index hs (hck.mono (fun _ h ↦ .inl (.inl h)))
    (hcl.mono (fun _ h ↦ .inl (.inr h))) he z U hu (fun v ↦ index_local _ _ _) ho
theorem NormBound.assemblyStep : NormBound := by
  intro K L _ _ _ _ _ _
  refine lower_of_local ?_ ?_ ?_ (Idele.exists_clears K) (Idele.exists_clears L)
  · rintro v (w|w) h <;> subst v
    · exact Infinity.isOpen_range_normMap rfl
    · exact open_fin_norm rfl
  · rintro v (w|w) h inst <;> subst v
    · exact Infinity.index_range_normMap rfl
    · exact index_fin_norm rfl
  · intro v w h he x hx
    have := FinPlace.isCyclic_stabilizer he
    rw [norm_iff_unram_of_isCyclic h he x, Idele.mem_subgroup_ord.mpr hx]
    exact dvd_zero _
end OAI.NumberTheory.Transcendence.Arith.CFT
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
open Arith Filter
open Arith.Prime.PIT
open Arith.Prime.PIT.Analytic (normReal norm_eq norm_two norm_pos R R_sum card_bound
  fiberSum expansion)
open scoped Classical Topology
universe u
variable {K : Type u} [Field K] [NumberField K]
public def weight (χ : CFT.Hecke K) (p : Nat.Primes) : ℂ :=
  ∑ v ∈ ones K p, (χ.euler v : ℂ)
public def summand (w : Nat.Primes → ℂ) (p : Nat.Primes) (s : ℂ) :=
  w p * Real.log p.val * Complex.exp (-s * Real.log p.val)
public def BoundaryAt (w : Nat.Primes → ℂ) (a : ℂ) : Prop :=
  ∃ f, ContinuousOn f {s : ℂ | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re →
    HasSum (fun p => summand w p s) (f s + a / (s-1))
variable (χ : CFT.Hecke K)
public def L := χ.L ∅
public def x (v : FinPlace K) (s : ℂ) :=
  (χ.euler v : ℂ) * Complex.exp (-s * Real.log (normReal v))
public def d (v : FinPlace K) (s : ℂ) := 1 + -x χ v s
theorem d_eq (v : FinPlace K) (s : ℂ) :
    d χ v s = χ.eulerDen v s := by
  rw [CFT.Hecke.eulerDen, ← Complex.ofReal_natCast]
  change _ = 1 - _ * (normReal v : ℂ) ^ (-s)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (norm_pos v).ne'),
    ← Complex.ofReal_log (norm_pos v).le, mul_comm _ (-s)]
  simp [d, x, sub_eq_add_neg]
theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x χ v s‖ ≤ normReal v ^ (-r) := by
  rw [x, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_euler_le v)).trans
    (Analytic.x_bound v h)
theorem x_small (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖x χ v s‖ ≤ (normReal v)⁻¹ := by
  simpa [Real.rpow_neg (norm_pos v).le] using x_bound χ v hs
theorem d_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    1/2 ≤ ‖d χ v s‖ := by
  have hx := (x_small χ v hs).trans (inv_anti₀ (by norm_num) (norm_two v))
  have h := norm_add_le (d χ v s) (x χ v s)
  rw [show d χ v s + x χ v s = 1 by simp [d], norm_one] at h
  linarith
theorem d_ne (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    d χ v s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (d_bound χ v hs))
theorem logDerivative [Thesis.LTheory.{u}] {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v : FinPlace K => logDeriv (d χ v) s) (logDeriv (L χ)⁻¹ s) := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  let U := {z : ℂ | r < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : MultipliableLocallyUniformlyOn (d χ) U :=
    Summable.multipliableLocallyUniformlyOn_one_add hU (FinPlace.summable_absNorm K hr)
      (Eventually.of_forall fun v z hz => by simpa [normReal] using x_bound χ v (le_of_lt hz))
      (fun _ => by unfold x; fun_prop)
  have hn (z : ℂ) (hz : z ∈ U) : L χ z ≠ 0 :=
    CFT.Hecke.L_ne_zero _ _ (hr.trans hz)
  have h : HasProdLocallyUniformlyOn (d χ) (L χ)⁻¹ U := by
    apply TendstoLocallyUniformlyOn.congr_right hm.hasProdLocallyUniformlyOn
    intro z hz
    apply HasProd.tprod_eq
    have h' : HasProd (fun v : FinPlace K => (d χ v z)⁻¹) (L χ z) := by
      simp_rw [d_eq]
      exact CFT.Hecke.L_empty_hasProd _ (hr.trans hz)
    refine (Tendsto.inv₀ h' (hn z hz)).congr fun t => ?_
    simp
  refine (Complex.logDeriv_tendsto hU hrs h
    (Eventually.of_forall fun t => by unfold d x; fun_prop)
    (inv_ne_zero (hn s hrs))).congr fun t => ?_
  exact logDeriv_prod (f := d χ) (fun v _ => d_ne χ v hs.le)
    (fun _ _ => by unfold d x; fun_prop)
public def main (v : FinPlace K) (s : ℂ) : ℂ :=
  if v.f = 1 then Real.log (normReal v) * x χ v s else 0
public def error (v : FinPlace K) (s : ℂ) : ℂ :=
  Real.log (normReal v) * (x χ v s) ^ (if v.f = 1 then 2 else 1 : ℕ) / d χ v s
theorem diff (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (d χ v) s - error χ v s = main χ v s := by
  have hd : HasDerivAt (d χ v) (x χ v s * Real.log (normReal v)) s := by
    unfold d x
    simpa [mul_assoc] using
      ((((((hasDerivAt_id' s).neg.mul_const (Real.log (normReal v) : ℂ)).cexp).const_mul
        (χ.euler v : ℂ)).neg).const_add 1)
  rw [logDeriv, Pi.div_apply, hd.deriv, error, main]
  split
  · field_simp [d_ne χ v hs]; unfold d; ring
  · ring
theorem error_cts (v : FinPlace K) :
    ContinuousOn (error χ v) {s | 1 ≤ s.re} := by
  unfold error
  exact .div (by unfold x; fun_prop) (by unfold d x; fun_prop) (fun _ => d_ne χ v)
theorem error_bound (v : FinPlace K) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖error χ v s‖ ≤ R v.resPrime := by
  let j : ℕ := if v.f = 1 then 2 else 1
  have nh := norm_pos v
  have ph : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  rw [error, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith [norm_two v]))]
  calc
    _ ≤ normReal v ^ (1/4 : ℝ) / (1/4) * ((normReal v) ^ (-1 : ℝ)) ^ j / (1/2) := by
      gcongr
      · exact Real.log_le_rpow_div nh.le (by norm_num)
      · exact x_bound χ v hs
      · exact d_bound χ v hs
    _ = 8 * normReal v ^ (1/4 + -1 * (j : ℝ)) := by
      rw [Real.rpow_add nh, Real.rpow_mul_natCast nh.le]; ring
    _ ≤ R v.resPrime := by
      rw [norm_eq, ← Real.rpow_natCast_mul (by positivity), R]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ph.le ?_) (by norm_num)
      unfold j
      split
      · next h => rw [h]; norm_num
      · have : 2 ≤ (v.f : ℝ) := by exact_mod_cast (show 2 ≤ v.f by have := v.f_pos; omega)
        push_cast
        linarith
public def term (p : Nat.Primes) (s : ℂ) := ∑ v ∈ pPlaces K p.val, error χ v s
theorem term_bound (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖term χ p s‖ ≤ Module.finrank ℚ K * R p := by
  refine (norm_sum_le_of_le _ (n := fun _ => R p) (fun v hv => ?_)).trans ?_
  · have he : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
    exact he ▸ error_bound χ v hs
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_bound K p) (by unfold R; positivity)
public def E (s : ℂ) := ∑' p, term χ p s
theorem E_cts : ContinuousOn (E χ) {s | 1 ≤ s.re} :=
  continuousOn_tsum (fun _ => continuousOn_finsetSum _ (fun _ _ => error_cts χ _))
    (R_sum.mul_left _) (term_bound χ)
public def F (s : ℂ) := logDeriv (L χ)⁻¹ s - E χ s
variable [Thesis.LTheory.{u}]
theorem F_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p => summand (weight χ) p s) (F χ s) := by
  have he : Summable (fun p => term χ p s) :=
    (R_sum.mul_left _).of_norm_bounded (fun p => term_bound χ p s hs.le)
  refine ((fiberSum (logDerivative χ hs)).sub he.hasSum).congr_fun ?_
  intro p
  simp only [term, ← Finset.sum_sub_distrib, diff χ _ hs.le, main,
    ← Finset.sum_filter]
  rw [summand, weight, ones, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  rw [x, norm_eq, mem_pPlaces.mp h1, h2, pow_one]
  ring
theorem order_one : meromorphicOrderAt (L χ) 1 =
    if χ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  simpa [L] using χ.L_order_one ∅
public def res (s : ℂ) : ℤ := -(meromorphicOrderAt (L χ) s).untop₀
theorem res_one : res χ 1 = if χ = 1 then 1 else 0 := by
  simp only [res, order_one]; split <;> simp
theorem order_eq (s : ℂ) :
    meromorphicOrderAt (L χ) s = ((-res χ s : ℤ) : WithTop ℤ) := by
  rw [res, neg_neg, WithTop.coe_untop₀_of_ne_top]
  have hm : MeromorphicOn (L χ) Set.univ := CFT.Hecke.L_meromorphicOn _ _
  exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) (by rw [order_one]; split <;> simp)
theorem res_nonpos {s} (h : s ≠ 1) : res χ s ≤ 0 := by
  have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => h)
  have hp := ha.meromorphicOrderAt_nonneg
  rw [order_eq, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hp
  exact hp
theorem pole (s : ℂ) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv (L χ)⁻¹ z = res χ s / (z-s) + g z := by
  have hm : MeromorphicAt (L χ) s := CFT.Hecke.L_meromorphicAt _ _ _
  refine expansion hm.inv ?_
  rw [meromorphicOrderAt_inv, order_eq]
  simp
theorem limit {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun r : ℝ => r * (F χ (s+r)).re) (𝓝[>] 0) (𝓝 (res χ s)) := by
  obtain ⟨g, hg, he⟩ := pole χ s
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hz := ht.const_add s
  rw [add_zero] at hz
  have hw := tendsto_nhdsWithin_iff.mpr ⟨hz, show ∀ᶠ r : ℝ in 𝓝[>] 0, s + r ∈ ({s} : Set ℂ)ᶜ from by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simpa using hr.ne'⟩
  have hE := (E_cts χ s hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact show 1 ≤ (s + r).re by simp; linarith⟩)
  have hl := (Complex.continuous_re.tendsto _).comp
    ((ht.mul ((hg.tendsto.comp hz).sub hE)).const_add (res χ s : ℂ))
  rw [zero_mul, add_zero, Complex.intCast_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, self_mem_nhdsWithin] with r hr (hp : 0 < r)
  simp only [Function.comp_apply, F, hr, add_sub_cancel_left]
  rw [← Complex.re_ofReal_mul]
  congr 1
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring
omit [Thesis.LTheory.{u}] in
theorem local_nonneg (v : FinPlace K) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * ((χ.euler v : ℂ) * z).re + (((χ ^ 2).euler v : ℂ) * z ^ 2).re := by
  by_cases h : χ.euler v = 0
  · rw [h]
    have t := (abs_le.mp (Complex.abs_re_le_norm (((χ ^ 2).euler v : ℂ) * z ^ 2))).1
    rw [norm_mul, norm_pow, hz, one_pow, mul_one] at t
    have u : ‖((χ ^ 2).euler v : ℂ)‖ ≤ 1 := (χ ^ 2).norm_euler_le v
    rw [show ((0 : qbar) : ℂ) = 0 from rfl, zero_mul, Complex.zero_re]
    linarith
  have hu : χ.Unramified v := CFT.Hecke.euler_ne_zero.mp h
  rw [hu.euler_pow, IntermediateField.coe_pow, ← mul_pow]
  have hw : ‖(χ.euler v : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, hz, mul_one]
    exact χ.norm_euler_le v
  generalize (χ.euler v : ℂ) * z = w at *
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
  rw [sq, Complex.mul_re]
  linarith [sq_nonneg (1 + w.re)]
omit [Thesis.LTheory.{u}] in
theorem summand_re (p : Nat.Primes) (t : ℂ) (r : ℝ) :
    (summand (weight χ) p (t+r)).re =
      Real.log p.val * Real.exp (-(1+r)*Real.log p.val) *
      ∑ v ∈ ones K p, ((χ.euler v : ℂ) * Complex.exp ((1-t)*Real.log p.val)).re := by
  rw [summand, show -(t + r)*↑(Real.log p.val) =
    ((-(1+r)*Real.log p.val : ℝ) : ℂ) + (1-t)*Real.log p.val by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Complex.re_sum,
    ← Complex.re_ofReal_mul, ← Finset.sum_mul]
  congr 1
  rw [Complex.ofReal_mul, weight]
  ring
theorem combo {s : ℂ} (hs : s.re = 1) {r : ℝ} (hr : 0 < r) :
    0 ≤ 3 * (F (1 : CFT.Hecke K) (1+r)).re + 4 * (F χ (s+r)).re +
      (F (χ ^ 2) ((2*s-1)+r)).re := by
  let h (χ : CFT.Hecke K) (t : ℂ) (ht : t.re = 1) := Complex.hasSum_re (F_sum χ
    (show 1 < (t+r).re by simpa [ht] using hr))
  refine HasSum.nonneg ?_ (((h 1 1 rfl).mul_left 3).add ((h _ s hs).mul_left 4) |>.add
    (h _ (2*s-1) (by simp [hs]; norm_num)))
  intro p
  rw [summand_re, summand_re, summand_re, show (1-(2*s-1)) * Real.log p.val =
    ((2 : ℕ) : ℂ) * ((1-s) * Real.log p.val) by push_cast; ring, Complex.exp_nat_mul]
  rw [mul_left_comm 3, mul_left_comm 4, ← mul_add, ← mul_add]
  have hp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  apply mul_nonneg (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro v _
  rw [CFT.Hecke.euler_one, sub_self, zero_mul, Complex.exp_zero, mul_one,
    IntermediateField.coe_one, Complex.one_re, mul_one]
  generalize Real.log (p.val : ℝ) = x
  exact local_nonneg χ v (by simp [Complex.norm_exp, hs])
theorem edge {s : ℂ} (hs : s.re = 1) (hn : s ≠ 1) :
    res χ s = 0 := by
  have ht : 1 ≤ (2*s-1).re := by norm_num [hs]
  have hp : (0 : ℝ) ≤ 3 * res (1 : CFT.Hecke K) 1 + 4 * res χ s + res (χ ^ 2) (2*s-1) := by
    refine ge_of_tendsto (((limit (1 : CFT.Hecke K) le_rfl).const_mul 3).add
      ((limit χ hs.ge).const_mul 4) |>.add (limit (χ ^ 2) ht)) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine (mul_nonneg hr.le (combo χ hs hr)).trans_eq ?_
    ring
  rw [res_one, if_pos rfl] at hp
  norm_cast at hp
  have ht' : 2*s-1 ≠ 1 := fun he => hn (by linear_combination he / 2)
  have := res_nonpos χ hn
  have := res_nonpos (χ ^ 2) ht'
  omega
theorem nonvanishing {s : ℂ} (hs : 1 ≤ s.re) (hn : s ≠ 1) :
    L χ s ≠ 0 := by
  rcases hs.lt_or_eq with hs|hs
  · exact CFT.Hecke.L_ne_zero _ _ hs
  have hm : MeromorphicNFAt (L χ) s := CFT.Hecke.L_meromorphicNFAt _ _ _
  apply hm.meromorphicOrderAt_eq_zero_iff.mp
  simp [order_eq, edge χ hs.symm hn]
theorem boundary : BoundaryAt (weight χ) (res χ 1) := by
  obtain ⟨g, hg, he⟩ := pole χ 1
  let f (s : ℂ) := logDeriv (L χ)⁻¹ s - res χ 1 / (s-1)
  let G (s : ℂ) := if s = 1 then g s else f s
  have hc (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt G s := by
    by_cases hn : s = 1
    · subst s
      apply hg.congr
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with z hz
      unfold G
      split
      · rfl
      · next h => simp [f, hz h]
    have ha : AnalyticAt ℂ (L χ) s := CFT.Hecke.L_analyticAt _ _ (fun _ => hn)
    have h := nonvanishing χ hs hn
    have hi := ha.inv h
    have hf : ContinuousAt f s :=
      ((hi.deriv.div hi (inv_ne_zero h)).continuousAt).sub
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hn))
    apply hf.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    simp [G, hz]
  refine ⟨fun s => G s - E χ s, ContinuousOn.sub
    (fun _ hs => (hc _ hs).continuousWithinAt) (E_cts χ), ?_⟩
  intro s hs
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [show G s - E χ s + res χ 1 / (s-1) = F χ s by
    simp only [F, G, if_neg hn, f]; ring]
  exact F_sum χ hs
omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.congr {w w' : Nat.Primes → ℂ} {a}
    (h : BoundaryAt w a) (e : w =ᶠ[cofinite] w') :
    BoundaryAt w' a := by
  obtain ⟨f, hc, hs⟩ := h
  have ht : {p | ¬w p = w' p}.Finite := e
  refine ⟨fun s => f s + ∑ p ∈ ht.toFinset, (summand w' p s - summand w p s),
    hc.add (continuousOn_finsetSum _ fun p _ => by unfold summand; fun_prop), ?_⟩
  intro s hs'
  rw [add_right_comm]
  refine ((hs s hs').add (hasSum_sum_of_ne_finset_zero
    (f := fun p => summand w' p s - summand w p s) (fun p hp => ?_))).congr_fun fun _ => ?_
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hp
    rw [summand, summand, hp, sub_self]
  · rw [add_sub_cancel]
omit [Thesis.LTheory.{u}] in
lemma BoundaryAt.linear {I : Type*} [Fintype I] {w : I → Nat.Primes → ℂ} {a : I → ℂ}
    (h : ∀ i, BoundaryAt (w i) (a i)) (c : I → ℂ) :
    BoundaryAt (fun p => ∑ i, c i * w i p) (∑ i, c i * a i) := by
  choose f hc hs using h
  refine ⟨_, continuousOn_finsetSum Finset.univ (fun i _ => (hc i).const_mul (c i)), ?_⟩
  intro s he
  simpa only [mul_add, mul_assoc, mul_div_assoc, summand, Finset.sum_add_distrib,
    Finset.sum_div, Finset.sum_mul] using
    hasSum_sum (s := Finset.univ) (fun i _ => (hs i s he).mul_left (c i))
theorem weight_boundary {I : Type*} [Fintype I] (ψ : I → CFT.Hecke K) (c : I → ℂ)
    (hc : (∑ i, if ψ i = 1 then c i else 0) = 1)
    (w : Nat.Primes → ℝ)
    (he : ∀ᶠ p in cofinite, (∑ i, c i * weight (ψ i) p) = w p) :
    Boundary w := by
  have h := BoundaryAt.linear (fun i => boundary (ψ i)) c
  have : (∑ i, c i * (res (ψ i) 1 : ℂ)) = 1 := by simpa [res_one] using hc
  rw [this] at h
  obtain ⟨f, hf, hf'⟩ := h.congr (w' := fun p => w p) he
  exact ⟨f, hf, fun s hs => by simpa only [Complex.ofReal_mul, summand] using hf' s hs⟩
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.CharacterSums
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Density ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Filter Topology Arith
public structure Scale (α : Type*) where
  height : α → ℕ
  finite (n : ℕ) : {x | height x ≤ n}.Finite
  infinite : Infinite α
variable {α : Type*} (w : Scale α)
public def Scale.ratio (S : Set α) (n : ℕ) : ℝ :=
  {x | w.height x ≤ n ∧ x ∈ S}.ncard / ({x | w.height x ≤ n}.ncard : ℝ)
public def HasDensity (S : Set α) (d : ℝ) : Prop :=
  Tendsto (w.ratio S) atTop (𝓝 d)
namespace Scale
lemma total_atTop : Tendsto (fun n => ({x | w.height x ≤ n}.ncard : ℝ)) atTop atTop := by
  have := w.infinite
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k => ?_)
  obtain ⟨s, -, hs, rfl⟩ := (Set.infinite_univ (α := α)).exists_subset_ncard_eq k
  obtain ⟨N, hN⟩ := (hs.image w.height).bddAbove
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Set.ncard_le_ncard (fun x hx => (hN (Set.mem_image_of_mem _ hx)).trans hn) (w.finite n)
lemma ratio_nonneg (S : Set α) (n) : 0 ≤ w.ratio S n := by
  unfold ratio
  positivity
lemma ratio_mono {S T : Set α} (h : S ⊆ T) (n) :
    w.ratio S n ≤ w.ratio T n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ h) ((w.finite n).inter_of_left _))) (by positivity)
lemma ratio_union_le (S T : Set α) (n) :
    w.ratio (S ∪ T) n ≤ w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).le.trans
    (Set.ncard_union_le ..)
lemma ratio_union {S T : Set α} (h : Disjoint S T) (n) :
    w.ratio (S ∪ T) n = w.ratio S n + w.ratio T n := by
  unfold ratio
  rw [← add_div, ← Nat.cast_add]
  refine congrArg (fun k : ℕ => (k : ℝ) / _) ?_
  exact (congrArg Set.ncard (Set.inter_union_distrib_left _ S T)).trans
    (Set.ncard_union_eq (h.mono Set.inter_subset_right Set.inter_subset_right)
      ((w.finite n).inter_of_left _) ((w.finite n).inter_of_left _))
lemma hasDensity_finite {S : Set α} (hs : S.Finite) : HasDensity w S 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop w.total_atTop (a := S.ncard)) (w.ratio_nonneg S) ?_
  intro n
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    Set.inter_subset_right hs)) (by positivity)
lemma hasDensity_univ : HasDensity w Set.univ 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [w.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  simp [ratio, div_self hn.ne']
end Scale
namespace HasDensity
variable {w} {S T : Set α} {a b : ℝ}
lemma unique (hs : HasDensity w S a) (ht : HasDensity w S b) : a = b :=
  tendsto_nhds_unique hs ht
lemma le (hs : HasDensity w S a) (ht : HasDensity w T b) (h : S ⊆ T) :
    a ≤ b :=
  le_of_tendsto_of_tendsto' hs ht (w.ratio_mono h)
lemma infinite (hs : HasDensity w S a) (ha : a ≠ 0) : S.Infinite :=
  fun h => ha (hs.unique (w.hasDensity_finite h))
lemma squeeze {U : Set α} (hs : HasDensity w S a) (ht : HasDensity w T a)
    (hl : S ⊆ U) (hr : U ⊆ T) : HasDensity w U a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht (w.ratio_mono hl) (w.ratio_mono hr)
lemma superset_one (hs : HasDensity w S 1) (h : S ⊆ T) : HasDensity w T 1 :=
  hs.squeeze w.hasDensity_univ h (Set.subset_univ _)
lemma subset_zero (hs : HasDensity w S 0) (h : T ⊆ S) : HasDensity w T 0 :=
  (w.hasDensity_finite Set.finite_empty).squeeze hs (Set.empty_subset _) h
lemma union (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : Disjoint S T) : HasDensity w (S ∪ T) (a + b) :=
  (Tendsto.add hs ht).congr (fun n => (w.ratio_union h n).symm)
lemma sdiff (hs : HasDensity w S a) (ht : HasDensity w T b)
    (h : T ⊆ S) : HasDensity w (S \ T) (a - b) := by
  refine (Tendsto.sub hs ht).congr ?_
  intro n
  rw [sub_eq_iff_eq_add, ← w.ratio_union Set.disjoint_sdiff_left, Set.sdiff_union_of_subset h]
lemma compl (hs : HasDensity w S a) : HasDensity w Sᶜ (1 - a) := by
  simpa [Set.sdiff_eq] using w.hasDensity_univ.sdiff hs (Set.subset_univ _)
lemma union_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S ∪ T) a := by
  simpa only [Set.union_sdiff_self, add_zero] using
    hs.union (ht.subset_zero (Set.sdiff_subset (t := S))) Set.disjoint_sdiff_right
lemma sdiff_zero (hs : HasDensity w S a) (ht : HasDensity w T 0) :
    HasDensity w (S \ T) a := by
  simpa [Set.sdiff_eq] using (hs.compl.union_zero ht).compl
lemma inter_one (hs : HasDensity w S a) (ht : HasDensity w T 1) :
    HasDensity w (S ∩ T) a := by
  simpa [Set.sdiff_eq] using hs.sdiff_zero (by simpa using ht.compl : HasDensity w Tᶜ 0)
end HasDensity
namespace Scale
public def full : Filter α where
  sets := {S | HasDensity w S 1}
  univ_sets := w.hasDensity_univ
  sets_of_superset := fun h => HasDensity.superset_one h
  inter_sets := HasDensity.inter_one
lemma mem_full {S : Set α} : S ∈ w.full ↔ HasDensity w S 1 := Iff.rfl
lemma frequently_full {P : α → Prop} :
    (∃ᶠ x in w.full, P x) ↔ ¬ HasDensity w {x | P x} 0 := by
  apply not_congr
  change HasDensity w {x | P x}ᶜ 1 ↔ _
  constructor <;> intro h <;> simpa using h.compl
lemma full_le_cofinite : w.full ≤ cofinite := by
  intro S h
  rw [mem_full]
  change Sᶜ.Finite at h
  simpa using (w.hasDensity_finite h).compl
public instance : w.full.NeBot :=
  neBot_iff.mpr (mt empty_mem_iff_bot.mpr (fun h =>
    one_ne_zero (((w.mem_full).mp h).unique (w.hasDensity_finite Set.finite_empty))))
end Scale
variable {w}
lemma HasDensity.frequently {S : Set α} {a : ℝ} (hs : HasDensity w S a) (ha : a ≠ 0) :
    ∃ᶠ x in w.full, x ∈ S :=
  w.frequently_full.mpr fun h => ha (hs.unique h)
lemma HasDensity.congr {S T : Set α} {a : ℝ} (hs : HasDensity w S a)
    (h : ∀ᶠ x in w.full, x ∈ S ↔ x ∈ T) : HasDensity w T a := by
  rw [Filter.eventually_iff, w.mem_full] at h
  have hn : HasDensity w {x | x ∈ S ↔ x ∈ T}ᶜ 0 := by simpa using h.compl
  refine (hs.inter_one h).squeeze (hs.union_zero hn) (fun x hx => hx.2.mp hx.1) ?_
  intro x hx
  exact or_iff_not_imp_left.mpr fun hr e => hr (e.mpr hx)
lemma density_preimage_bijective {β : Type*} {v : Scale β} (f : α → β)
    (hf : Function.Bijective f) (he : w.height = v.height ∘ f) (S : Set β) (a) :
    HasDensity w (f ⁻¹' S) a ↔ HasDensity v S a := by
  have E (T : Set β) : (f ⁻¹' T).ncard = T.ncard := by
    rw [← Set.ncard_image_of_injective _ hf.injective,
      Set.image_preimage_eq _ hf.surjective]
  have : w.ratio (f ⁻¹' S) = v.ratio S := by
    funext n
    simp only [Scale.ratio, he]
    conv => rhs; arg 1; rw [← E]
    conv => rhs; arg 2; rw [← E]
    rfl
  rw [HasDensity, this, HasDensity]
variable (K : Type*) [Field K] [NumberField K]
lemma infinite_places : Infinite (FinPlace K) :=
  Infinite.of_surjective _ FinPlace.resPrime_surjective
public def placeScale : Scale (FinPlace K) where
  height v := Ideal.absNorm v.asIdeal
  finite n := (Ideal.finite_setOfPred_absNorm_le n).preimage
    (f := IsDedekindDomain.HeightOneSpectrum.asIdeal)
    (fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext)
  infinite := infinite_places K
public def primeScale : Scale Nat.Primes where
  height p := p.val
  finite n := (Set.finite_Iic n).preimage (f := fun p : Nat.Primes => p.val)
    (fun _ _ _ _ => Subtype.ext)
  infinite := inferInstance
variable {K}
public abbrev PlaceDensity (S : Set (FinPlace K)) (d : ℝ) : Prop :=
  HasDensity (placeScale K) S d
public abbrev PrimeDensity (S : Set Nat.Primes) (d : ℝ) : Prop :=
  HasDensity primeScale S d
variable (K) in
public abbrev fullPlaces : Filter (FinPlace K) := (placeScale K).full
public abbrev fullPrimes : Filter Nat.Primes := primeScale.full
lemma placeDensity_iff {S : Set (FinPlace K)} {d : ℝ} :
    PlaceDensity S d ↔
      Tendsto (fun n =>
        {v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S}.ncard /
        ({v : FinPlace K | Ideal.absNorm v.asIdeal ≤ n}.ncard : ℝ))
        atTop (𝓝 d) :=
  Iff.rfl
lemma primeDensity_iff {S : Set Nat.Primes} {d : ℝ} :
    PrimeDensity S d ↔
      Tendsto (fun n =>
        {p : Nat.Primes | p.val ≤ n ∧ p ∈ S}.ncard /
        ({p : Nat.Primes | p.val ≤ n}.ncard : ℝ)) atTop (𝓝 d) :=
  Iff.rfl
lemma placeDensity_rank_one (h : Module.finrank ℚ K = 1)
    {S : Set Nat.Primes} {d : ℝ} :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ S} d ↔ PrimeDensity S d :=
  density_preimage_bijective FinPlace.resPrime
    ⟨FinPlace.resPrime_injective h, FinPlace.resPrime_surjective⟩
    (funext fun v => v.absNorm_of_rank_one h) S d
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Arith Arith.Local Filter
variable {K : IntermediateField ℚ ℂ} [NumberField K]
public def Frobs (v : FinPlace K) : Set (GK K) :=
  {σ | ∃ p : Nat.Primes, ∃ ι : qbar →+* Qpbar p, finPlace K ι = v ∧ IsGeoFrobK K ι σ}
lemma frobs_nonempty (v : FinPlace K) : (Frobs v).Nonempty :=
  let ⟨σ, hσ⟩ := exists_geoFrobK K (pointAt v)
  ⟨σ, v.resPrime, pointAt v, finPlace_pointAt _, hσ⟩
public def ClassSet {G : Type*} [Group G] (s : Set G) :=
  ∀ (a : G) ⦃x⦄, x ∈ s → a * x * a⁻¹ ∈ s
section
variable {G : Type*} [Group G] {s : Set G}
lemma ClassSet.iff (h : ClassSet s) (a x) :
    a * x * a⁻¹ ∈ s ↔ x ∈ s := by
  constructor
  · intro hx; simpa [← mul_assoc] using h a⁻¹ hx
  · exact fun hx => h _ hx
lemma ClassSet.compl (h : ClassSet s) : ClassSet sᶜ :=
  fun a x hx => mt (h.iff a x).mp hx
end
lemma classSet_frobs (v : FinPlace K) : ClassSet (Frobs v) := by
  rintro a σ ⟨p, ι, he, hσ⟩
  refine ⟨p, ι.comp (a⁻¹).val.toRingHom,
    ((finPlace_eq_iff ..).mpr (samePlace_pre ι a⁻¹).symm).trans he, ?_⟩
  rw [isGeoFrobK_pre K ι a⁻¹]
  simpa [← mul_assoc] using hσ
public class Chebot : Prop where
  exists_density {K : IntermediateField ℚ ℂ} [NumberField K]
      {G : Type} [Group G] [Finite G]
      (q : GK K →* G) (surj : Function.Surjective q)
      (ho : IsOpen (q.ker : Set (GK K))) {s : Set G} (hs : ClassSet s) :
    PlaceDensity {v | ∃ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ))
  degree (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∀ᶠ v in fullPlaces K, v.f = 1
  tendsto_resPrime (K : IntermediateField ℚ ℂ) [NumberField K] :
    Tendsto FinPlace.resPrime (fullPlaces K) fullPrimes
lemma one_sub_compl {G : Type*} [Nonempty G] [Finite G] (s : Set G) :
    (1 : ℝ) - sᶜ.ncard / Nat.card G = s.ncard / Nat.card G := by
  have hp : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, Set.ncard_add_ncard_compl, div_self hp]
namespace Chebot
variable [Chebot] {G : Type} [Group G] [Finite G]
variable (q : GK K →* G) (surj : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K))) {s : Set G}
include surj ho
lemma forall_density (hs : ClassSet s) :
    PlaceDensity {v | ∀ σ ∈ Frobs v, q σ ∈ s} (s.ncard / (Nat.card G : ℝ)) := by
  simpa [one_sub_compl, Set.compl_ofPred] using (exists_density q surj ho hs.compl).compl
lemma frequently_lift (g : G) :
    ∃ᶠ v in fullPlaces K, ∃ σ ∈ Frobs v, q σ = g := by
  let s := {x | ∃ a, a * x * a⁻¹ = g}
  have hs : ClassSet s := by
    rintro a x ⟨b, hb⟩
    exact ⟨b * a⁻¹, by simpa [← mul_assoc] using hb⟩
  have hn : 0 < s.ncard := (Set.ncard_pos s.toFinite).mpr ⟨g, 1, by simp⟩
  have : 0 < Nat.card G := Nat.card_pos
  refine ((exists_density q surj ho hs).frequently (by positivity)).mono ?_
  rintro v ⟨σ, hσ, a, ha⟩
  obtain ⟨τ, rfl⟩ := surj a
  exact ⟨_, classSet_frobs v τ hσ, by rwa [map_mul, map_mul, map_inv]⟩
end Chebot
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
open Arith Arith.Local Arith.CFT Arith.Prime.PIT Filter
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {G : Type} [Group G]
lemma mem_ones (p : Nat.Primes) (v : FinPlace K) :
    v ∈ ones K p ↔ v.resPrime = p ∧ v.f = 1 := by
  erw [ones, Finset.mem_filter, mem_pPlaces, ← Subtype.ext_iff]
  rfl
namespace Abelian
variable (q : GK K →* G) (sur : Function.Surjective q)
    (ho : IsOpen (q.ker : Set (GK K)))
public def hits (g : G) (p : Nat.Primes) :=
  (ones K p).filter fun v => ∃ σ ∈ Frobs v, q σ = g
public def eval (χ : G →* (↥qbar)ˣ) : G →* ℂ :=
  (qbar.val.toMonoidHom.comp (Units.coeHom _)).comp χ
public def gal (χ : G →* (↥qbar)ˣ) : GalChar K :=
  ⟨(Units.coeHom _).comp (χ.comp q), Subgroup.isOpen_mono
    (fun x hx => by
      change ((χ (q x)) : qbar) = 1
      rw [MonoidHom.mem_ker.mp hx, map_one, Units.val_one]) ho⟩
open scoped IsMulCommutative in
lemma orthog [IsMulCommutative G] [Finite G] [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∑ χ, eval χ g = if g = 1 then (Nat.card G : ℂ) else 0 := by
  split_ifs with h
  · rw [h, ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G qbar]
    simp [Nat.card_eq_fintype_card]
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G qbar h
  have ne : eval χ g ≠ 1 :=
    fun he => hχ (Units.ext (Subtype.ext he))
  by_contra hn
  apply ne
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl
variable [Reciprocity]
public def ψ (χ : G →* (↥qbar)ˣ) : Hecke K := (gal q ho χ).hecke
include sur in
lemma ψ_eq_one (χ : G →* (↥qbar)ˣ) :
    ψ q ho χ = 1 ↔ χ = 1 := by
  rw [ψ, ← GalChar.hecke_one, GalChar.injective_hecke.eq_iff]
  constructor
  · intro he
    refine MonoidHom.ext fun g => ?_
    obtain ⟨σ, rfl⟩ := sur g
    exact Units.ext (show gal q ho χ σ = 1 from he ▸ rfl)
  · rintro rfl; exact CFT.Char.ext fun _ => rfl
variable [Finite G] [IsMulCommutative G]
lemma local_sum [Fintype (G →* (↥qbar)ˣ)] (g : G) (v : FinPlace K)
    (hu : ∀ χ, (ψ q ho χ).Unramified v) (σ : GK K) (hσ : σ ∈ Frobs v) :
    ∑ χ, eval χ g * ((ψ q ho χ).euler v : ℂ) =
      if q σ = g then (Nat.card G : ℂ) else 0 := by
  obtain ⟨p, ι, rfl, hσ⟩ := hσ
  refine (Finset.sum_congr rfl (fun χ _ => show _ = eval χ (g * (q σ)⁻¹) by
    rw [ψ, (gal q ho χ).match_hecke.euler ι (hu χ)
      (g := σ⁻¹) (by rwa [inv_inv]), map_mul, ← map_inv q]
    rfl)).trans ?_
  rw [orthog, mul_inv_eq_one, eq_comm (a := g)]
lemma expansion [Fintype (G →* (↥qbar)ˣ)] (g : G) :
    ∀ᶠ p in cofinite, ∑ χ, eval χ g * CharacterSums.weight (ψ q ho χ) p =
      (↑(Nat.card G) * ↑(hits q g p).card : ℂ) := by
  have hu := eventually_all.mpr (fun χ => (ψ q ho χ).eventually_unramified)
  filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
    with p hp
  simp_rw [CharacterSums.weight, Finset.mul_sum]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, hits, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have huv : ∀ χ, (ψ q ho χ).Unramified v :=
    by_contra fun hn => hp ⟨v, hn, ((mem_ones ..).mp hv).1⟩
  split_ifs with h
  · obtain ⟨σ, hσ, he⟩ := h
    rw [local_sum q ho g v huv σ hσ, if_pos he]
  · obtain ⟨σ, hσ⟩ := frobs_nonempty v
    rw [local_sum q ho g v huv σ hσ, if_neg fun he => h ⟨σ, hσ, he⟩]
include sur ho
open scoped IsMulCommutative in
lemma hasMean [Thesis.LTheory.{0}] (g : G) :
    HasMean (fun p => (Nat.card G : ℝ) * (hits q g p).card) 1 := by
  have : Finite (G →* (↥qbar)ˣ) := (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2
  let := Fintype.ofFinite (G →* (↥qbar)ˣ)
  apply Boundary.hasMean (C := (Nat.card G : ℝ) * Module.finrank ℚ K)
  · refine CharacterSums.weight_boundary (ψ q ho) (fun χ => eval χ g) ?_ _ ?_
    · simp [ψ_eq_one q sur ho, eval]
    · simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using expansion q ho g
  · intro; positivity
  · intro p
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
    exact (Finset.card_filter_le ..).trans ((Finset.card_filter_le ..).trans
      (card_pPlaces_le K p.val))
end Abelian
lemma fiber_agree (p : Nat.Primes) (ι : qbar →+* Qpbar p)
    (σ τ : GQ) (hu : inertia p.val ≤ localGal K (ι.comp σ.toRingHom))
    (hf : (finPlace K (ι.comp σ.toRingHom)).f = 1)
    (he : finPlace K (ι.comp σ.toRingHom) = finPlace K (ι.comp τ.toRingHom)) :
    σ⁻¹ * τ ∈ GK K := by
  have htop : localGal K (ι.comp σ.toRingHom) = ⊤ := by
    rw [← localField_eq_bot, localField_eq_bot_iff, FinPlace.deg,
      (inertia_le_localGal_iff ..).mp hu, one_mul, hf]
  obtain ⟨g, hg⟩ := ((finPlace_eq_iff ..).mp he).exists_post_eq
  have hg' : g ∈ localGal K (ι.comp σ.toRingHom) := htop ▸ trivial
  rw [mem_GK]
  intro x hx
  have e := hg x hx
  rw [← resQ_apply, (mem_GK K).mp ((mem_localGal ..).mp hg') x hx] at e
  change σ.symm (τ x) = x
  rw [← show σ x = τ x from ι.injective e, σ.symm_apply_apply]
section
variable [Fintype G] (q : GK K →* G) (fr : FinPlace K → GK K)
public def pairs (g : G) (p : Nat.Primes) :=
  ((ones K p) ×ˢ Finset.univ).filter fun (v, x) => x⁻¹ * q (fr v) * x = g
lemma mem_pairs (g : G) (p : Nat.Primes) (v : FinPlace K) (x : G) :
    (v, x) ∈ pairs q fr g p ↔ v ∈ ones K p ∧ x⁻¹ * q (fr v) * x = g := by
  simp [pairs]
variable {q fr} (sur : Function.Surjective q)
    (hfr : ∀ v, fr v ∈ Frobs v)
include sur hfr
lemma pair_bound {g : G} (H : Subgroup G) (hg : g ∈ H)
    {L : IntermediateField ℚ ℂ} [NumberField L] (h : K ≤ L)
    (he : GKrel K L = H.comap q)
    (q' : GK L →* H) (hq' : ∀ σ, (q' σ).val = q (Subgroup.inclusion (GK_antitone h) σ))
    (p : Nat.Primes) (hu : ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal L ι) :
    (pairs q fr g p).card ≤ Nat.card H * (Abelian.hits q' ⟨g, hg⟩ p).card := by
  have ex : ∀ v ∈ ones K p, ∃ ι : qbar →+* Qpbar p,
      finPlace K ι = v ∧ IsGeoFrobK K ι (fr v) := by
    intro v hv
    obtain ⟨r, ι, rfl, hι⟩ := hfr v
    have rp : r = p := (Subtype.ext (by simp) : (finPlace K ι).resPrime = r).symm.trans
      ((mem_ones ..).mp hv).1
    subst r
    exact ⟨ι, rfl, hι⟩
  choose! i hi hf using ex
  choose τ hτ using sur
  let j v x := (i v).comp (τ x).val.toRingHom
  have mem σ : (σ : GK K).val ∈ GK L ↔ q σ ∈ H := by
    rw [← mem_GKrel, he, Subgroup.mem_comap]
  have hj v (hv : v ∈ ones K p) x : finPlace K (j v x) = v := by
    exact ((finPlace_eq_iff ..).mpr (samePlace_pre (i v) (τ x)).symm).trans (hi v hv)
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun a => finPlace L (j a.1 a.2))
    ?_ _ ?_
  · rintro ⟨v, x⟩ hx
    obtain ⟨hv, hx⟩ := (mem_pairs ..).mp hx
    let σ := (τ x)⁻¹ * fr v * τ x
    have qs : q σ = g := by simpa [σ, hτ] using hx
    have sl : σ.val ∈ GK L := (mem _).mpr (by rwa [qs])
    have sf : IsGeoFrobK K (j v x) σ := by
      rw [isGeoFrobK_pre K _ (τ x)]
      simpa [σ, ← mul_assoc] using hf v hv
    have hd := sf.resDeg_eq h sl
    rw [resDeg_eq_f, resDeg_eq_f, hj v hv, ((mem_ones ..).mp hv).2] at hd
    exact Finset.mem_filter.mpr ⟨(mem_ones ..).mpr ⟨Subtype.ext (by simp), hd⟩, ⟨_, sl⟩,
      ⟨p, _, rfl, sf.baseChange h sl⟩,
      Subtype.ext ((hq' _).trans qs)⟩
  · intro w hw
    let t := {a ∈ pairs q fr g p | finPlace L (j a.1 a.2) = w}
    change t.card ≤ _
    rcases t.eq_empty_or_nonempty with he | ⟨⟨v, x⟩, hx⟩
    · rw [he, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨hx0, hx⟩ := Finset.mem_filter.mp hx
    have hv := ((mem_pairs ..).mp hx0).1
    have hd : (finPlace L (j v x)).f = 1 :=
      hx ▸ ((mem_ones ..).mp (Finset.mem_filter.mp hw).1).2
    have rel {u y} (hy : (u, y) ∈ t) : v = u ∧ x⁻¹ * y ∈ H := by
      obtain ⟨hy0, hy⟩ := Finset.mem_filter.mp hy
      have e := hx.trans hy.symm
      have e' := ((finPlace_eq_iff ..).mp e).of_le h
      have : v = u := by
        simpa only [hj v hv, hj u ((mem_pairs ..).mp hy0).1] using (finPlace_eq_iff ..).mpr e'
      subst u
      have hm := fiber_agree p (i v) (τ x) (τ y) (hu _) hd e
      exact ⟨rfl, by simpa only [map_mul, map_inv, hτ] using (mem ((τ x)⁻¹ * τ y)).mp hm⟩
    rw [← Set.ncard_coe_finset t, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun a => ⟨x⁻¹ * a.val.2, (rel a.prop).2⟩)
      (fun a b hab => Subtype.ext (Prod.ext
        ((rel a.prop).1.symm.trans (rel b.prop).1)
        (mul_left_cancel (congrArg Subtype.val hab))))
variable [Reciprocity] [Thesis.LTheory.{0}]
lemma majorant (ho : IsOpen (q.ker : Set (GK K))) (g : G) :
    ∃ w, HasMean w 1 ∧ ∀ᶠ p in cofinite, ((pairs q fr g p).card : ℝ) ≤ w p := by
  let H := Subgroup.zpowers g
  obtain ⟨L, _, h, he⟩ := exists_GKrel_eq (H.comap q) (Subgroup.isOpen_mono
    (fun σ hσ => Subgroup.mem_comap.mpr (by rw [MonoidHom.mem_ker.mp hσ]; exact H.one_mem))
    ho)
  let i := Subgroup.inclusion (GK_antitone h)
  let q' : GK L →* H := (q.comp i).codRestrict _ (fun σ =>
    Subgroup.mem_comap.mp (he ▸ mem_GKrel.mpr σ.prop : i σ ∈ H.comap q))
  have sur' : Function.Surjective q' := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := sur x
    have : σ.val ∈ GK L := mem_GKrel.mp (he.symm ▸ Subgroup.mem_comap.mpr hx)
    exact ⟨⟨σ, this⟩, Subtype.ext rfl⟩
  have ho' : IsOpen (q'.ker : Set (GK L)) := by
    rw [show (q'.ker : Set (GK L)) = i ⁻¹' (q.ker : Set (GK K)) from
      Set.ext fun σ => MonoidHom.mem_ker.trans Subtype.ext_iff]
    exact ho.preimage (continuous_subtype_val.subtype_mk _)
  refine ⟨_, Abelian.hasMean q' sur' ho' ⟨g, Subgroup.mem_zpowers _⟩, ?_⟩
  filter_upwards [eventually_inertia_le L] with p hp
  exact_mod_cast pair_bound sur hfr H (Subgroup.mem_zpowers g) h he q' (fun _ => rfl) p hp
end
lemma log_nn (n : ℕ) : 0 ≤ Real.log n / n := by
  rcases n with _|n
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) (by positivity)
lemma hasMean_zero : HasMean (fun _ => 0) 0 := by
  simp [HasMean]
lemma sub {f g : Nat.Primes → ℝ} {x y} (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun p => f p - g p) (x - y) :=
  (Tendsto.sub hf hg).congr fun n => by rw [Finset.sum_sub_distrib, mul_sub]
lemma squeeze {f g h : Nat.Primes → ℝ} {x} (hf : HasMean f x) (hh : HasMean h x)
    (l : ∀ p, f p ≤ g p) (r : ∀ p, g p ≤ h p) : HasMean g x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hf hh
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => l p) (log_nn n))
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => r p) (log_nn n))
lemma squeeze_of_sum {I : Type} [Fintype I] (f : I → Nat.Primes → ℝ) (a : I → ℝ)
    (hs : HasMean (fun p => ∑ i, f i p) (∑ i, a i))
    (hm : ∀ i, ∃ w, HasMean w (a i) ∧ ∀ᶠ p in cofinite, f i p ≤ w p)
    (i : I) : HasMean (f i) (a i) := by
  choose v hv hm using hm
  let w i p := max (v i p) (f i p)
  have hw i : HasMean (w i) (a i) :=
    (hv i).congr ((hm i).mono fun p hp => (max_eq_left hp).symm)
  have sum0 : HasMean (fun p => ∑ i, (w i p - f i p)) 0 := by
    simpa [Finset.sum_sub_distrib] using sub (HasMean.sum hw) hs
  have term_nn i p : 0 ≤ w i p - f i p := sub_nonneg.mpr (le_max_right ..)
  have term0 : HasMean (fun p => w i p - f i p) 0 :=
    squeeze hasMean_zero sum0 (term_nn i)
      (fun p => Finset.single_le_sum (fun j _ => term_nn j p) (Finset.mem_univ i))
  simpa using sub (hw i) term0
section
variable [Fintype G]
variable (q : GK K →* G) (sur : Function.Surjective q)
  (ho : IsOpen (q.ker : Set (GK K)))
  (fr : FinPlace K → GK K) (hfr : ∀ v, fr v ∈ Frobs v)
lemma sum_pairs {s : Finset G} (hs : ClassSet (s : Set G)) (p : Nat.Primes) :
    ∑ g ∈ s, ((pairs q fr g p).card : ℝ) =
      Fintype.card G * ((ones K p).filter fun v => q (fr v) ∈ s).card := by
  rw [← Nat.cast_sum, ← Nat.cast_mul, mul_comm, ← Finset.card_univ, ← Finset.card_product]
  let F (a : FinPlace K × G) := a.2⁻¹ * q (fr a.1) * a.2
  congr 1
  refine (Finset.sum_card_fiberwise_eq_card_filter ((ones K p) ×ˢ Finset.univ) s F).trans ?_
  congr 1
  ext ⟨v, x⟩
  have : F (v,x) ∈ s ↔ q (fr v) ∈ s := by simpa [F] using hs.iff x⁻¹ (q (fr v))
  simp [this]
variable [Reciprocity] [Thesis.LTheory.{0}]
include sur ho hfr
lemma hasMean_pairs (g : G) : HasMean (fun p => ((pairs q fr g p).card : ℝ)) 1 := by
  refine squeeze_of_sum _ (fun _ => 1) ?_ (majorant sur hfr ho) g
  have hs : ClassSet ((Finset.univ : Finset G) : Set G) := by
    intro _ _ _; simp
  simp_rw [sum_pairs q fr hs]
  simpa using (hasMean_ones K).const_mul (Fintype.card G)
lemma hasMean_classSet {s : Finset G} (hs : ClassSet (s : Set G)) :
    HasMean (fun p => (((ones K p).filter fun v => q (fr v) ∈ s).card : ℝ))
      (s.card / (Fintype.card G : ℝ)) := by
  have h : HasMean (fun p => ∑ g ∈ s, ((pairs q fr g p).card : ℝ)) s.card := by
    simp_rw [← Finset.sum_attach s]
    simpa using HasMean.sum (fun g : s => hasMean_pairs q sur ho fr hfr g)
  simp_rw [sum_pairs q fr hs] at h
  simpa [div_eq_inv_mul, ← mul_assoc] using h.const_mul (Fintype.card G : ℝ)⁻¹
end
open Topology
public def count (S : Set (FinPlace K)) (n : ℕ) :=
  (((placeScale K).finite n).toFinset).filter fun v => v ∈ S
lemma mem_count {S : Set (FinPlace K)} {v : FinPlace K} {n} :
    v ∈ count S n ↔ Ideal.absNorm v.asIdeal ≤ n ∧ v ∈ S := by
  rw [count, Finset.mem_filter, Set.Finite.mem_toFinset]
  rfl
lemma resPrime_le (v : FinPlace K) : v.resPrime.val ≤ v.asIdeal.absNorm := by
  rw [v.absNorm_eq]
  exact le_self_pow₀ v.resPrime.property.one_lt.le v.f_pos.ne'
lemma card_le (s : Finset (FinPlace K)) (t : Finset Nat.Primes)
    (h : ∀ v ∈ s, v.resPrime ∈ t) :
    s.card ≤ Module.finrank ℚ K * t.card :=
  Finset.card_le_mul_card_image_of_maps_to h _ fun p _ =>
    (Finset.card_le_card (fun _ hv =>
      mem_pPlaces.mpr (congrArg (fun a : Nat.Primes => a.val) (Finset.mem_filter.mp hv).2))).trans
      (card_pPlaces_le K p.val)
public def high (S : Set (FinPlace K)) (n : ℕ) := (count S n).filter fun v => ¬ v.f = 1
lemma card_primes_le (n : ℕ) : (primes n).card ≤ n := by
  conv => rhs; rw [← Nat.card_Ioc 0 n |>.trans (Nat.sub_zero _)]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun p hp => Finset.mem_Ioc.mpr ⟨p.property.pos, mem_primes.mp hp⟩)
    Subtype.val_injective.injOn
lemma high_le (S : Set (FinPlace K)) (n : ℕ) :
    (high S n).card ≤ Module.finrank ℚ K * n.sqrt := by
  refine (card_le _ (primes n.sqrt) ?_).trans (Nat.mul_le_mul_left _ (card_primes_le _))
  intro v hv
  obtain ⟨hv, hf⟩ := Finset.mem_filter.mp hv
  rw [mem_primes, Nat.le_sqrt, ← sq]
  refine le_trans ?_ (mem_count.mp hv).1
  rw [v.absNorm_eq]
  exact pow_le_pow_right₀ v.resPrime.property.one_lt.le (by have := v.f_pos; omega)
public def onesIn (S : Set (FinPlace K)) (p : Nat.Primes) :=
  (ones K p).filter fun v => v ∈ S
lemma count_eq (S : Set (FinPlace K)) (n : ℕ) :
    (count S n).card = ∑ p ∈ primes n, (onesIn S p).card + (high S n).card := by
  rw [← Finset.card_filter_add_card_filter_not (p := fun v => v.f = 1)]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (t := primes n) (f := FinPlace.resPrime)]
  · refine Finset.sum_congr rfl fun p hp => congrArg Finset.card ?_
    ext v
    simp only [onesIn, Finset.mem_filter, mem_count, mem_ones]
    exact ⟨fun ⟨⟨⟨_, hv⟩, hf⟩, he⟩ => ⟨⟨he, hf⟩, hv⟩,
      fun ⟨⟨he,hf⟩,hv⟩ => ⟨⟨⟨by simpa [v.absNorm_eq,hf,he] using mem_primes.mp hp,hv⟩,hf⟩,he⟩⟩
  · exact fun v hv => mem_primes.mpr
      ((resPrime_le v).trans (mem_count.mp (Finset.mem_filter.mp hv).1).1)
lemma tendsto_high (S : Set (FinPlace K)) :
    Tendsto (fun n : ℕ => Real.log n / n * (high S n).card) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hm := h.const_mul (Module.finrank ℚ K : ℝ)
  rw [mul_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun n => mul_nonneg (log_nn n) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hle : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
  calc
    _ ≤ Real.log n / n * (Module.finrank ℚ K * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast high_le S n)
        (mul_le_mul_of_nonneg_left hle (by positivity))) (log_nn n)
    _ = _ := by field_simp; rw [Real.sq_sqrt (by positivity)]; ring
lemma tendsto_count {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    Tendsto (fun n : ℕ => Real.log n / n * (count S n).card) atTop (𝓝 a) := by
  simpa only [count_eq, Nat.cast_add, Nat.cast_sum, mul_add, add_zero] using
    Tendsto.add h (tendsto_high S)
variable [Thesis.LTheory.{0}]
lemma density {S : Set (FinPlace K)} {a}
    (h : HasMean (fun p => ((onesIn S p).card : ℝ)) a) :
    PlaceDensity S a := by
  have hu : HasMean (fun p => ((onesIn (Set.univ : Set (FinPlace K)) p).card : ℝ)) 1 := by
    simpa [onesIn] using hasMean_ones K
  have ht := (tendsto_count h).div (tendsto_count hu) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log n / n ≠ 0 := div_ne_zero (Real.log_pos hn').ne' (lt_trans zero_lt_one hn').ne'
  rw [Pi.div_apply, Scale.ratio, mul_div_mul_left _ _ hl]
  have e (T : Set (FinPlace K)) :
      (count T n : Set _) = {v | (placeScale K).height v ≤ n ∧ v ∈ T} :=
    Set.ext fun _ => mem_count
  simp_rw [← Set.ncard_coe_finset, e]
  simp
lemma prime_mean : HasMean (fun _ => 1) 1 := by
  simpa using Cyclic.total (1 : GQ →* Unit) (fun _ => ⟨1, rfl⟩) (.const _)
lemma prime_mean_ind {s : Set Nat.Primes} {a : ℝ} (hs : PrimeDensity s a) :
    HasMean (fun p => if p ∈ s then 1 else 0) a := by
  have h := Tendsto.mul prime_mean hs
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [primeScale.total_atTop.eventually (eventually_gt_atTop 0)] with n hn
  have e : {p | primeScale.height p ≤ n} = primes n := Set.ext fun _ => mem_primes.symm
  rw [e, Set.ncard_coe_finset] at hn
  rw [Scale.ratio, e, show {p | primeScale.height p ≤ n ∧ p ∈ s} =
    (primes n).filter (· ∈ s) by ext; simp [mem_primes, primeScale],
    Set.ncard_coe_finset, Set.ncard_coe_finset, ← Finset.sum_filter]
  simp [mul_assoc, mul_div_cancel₀ _ hn.ne']
variable (K) in
lemma density_pull {s : Set Nat.Primes} (hs : PrimeDensity s 0) :
    PlaceDensity {v : FinPlace K | v.resPrime ∈ s} 0 := by
  have h := (prime_mean_ind hs).const_mul (Module.finrank ℚ K)
  rw [mul_zero] at h
  refine density (squeeze hasMean_zero h (fun _ => Nat.cast_nonneg _) fun p => ?_)
  split_ifs with hp
  · rw [mul_one, Nat.cast_le]
    exact (Finset.card_filter_le ..).trans
      ((Finset.card_filter_le ..).trans (card_pPlaces_le K p.val))
  · rw [mul_zero, Nat.cast_nonpos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hv, (hv' : v.resPrime ∈ s)⟩ := Finset.mem_filter.mp hv
    exact hp (((mem_ones ..).mp hv).1 ▸ hv')
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
open Arith Chebotarev
theorem Chebot.of_hypotheses [CFT.Reciprocity] [Thesis.LTheory.{0}] : Chebot where
  degree K _ := by
    refine density ?_
    have e p : onesIn {v : FinPlace K | v.f = 1} p = Prime.PIT.ones K p := by
      ext v
      simp [onesIn, mem_ones]
    simp_rw [e]
    exact Prime.PIT.hasMean_ones K
  tendsto_resPrime K _ := by
    intro s (hs : PrimeDensity s 1)
    change PlaceDensity (FinPlace.resPrime ⁻¹' s) 1
    have hc : PrimeDensity sᶜ 0 := by simpa using hs.compl
    simpa [Set.preimage, Set.compl_ofPred] using (density_pull K hc).compl
  exists_density {K} _ {G} _ _ q sur ho {s} hs := by
    classical
    let := Fintype.ofFinite G
    have sel (v) : ∃ σ ∈ Frobs v, (q σ ∈ s ↔ ∃ τ ∈ Frobs v, q τ ∈ s) := by
      by_cases h : ∃ τ ∈ Frobs v, q τ ∈ s
      · obtain ⟨τ, hτ, ht⟩ := h
        exact ⟨τ, hτ, (iff_of_true ht ⟨τ,hτ,ht⟩)⟩
      · obtain ⟨τ, hτ⟩ := frobs_nonempty v
        exact ⟨τ, hτ, iff_of_false (fun ht => h ⟨τ,hτ,ht⟩) h⟩
    choose fr hfr he using sel
    refine density ?_
    rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card]
    simpa only [onesIn, Set.mem_ofPred_eq, Set.mem_toFinset, he] using
      hasMean_classSet q sur ho fr hfr (s := s.toFinset) (by simpa)
end OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobExpansion ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Finset Filter Module NumberField
open OAI.NumberTheory.Transcendence Arith Local PeriodRelations.Frobenius Chebotarev.Abelian
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]
open IntermediateField in
omit [IsGalois ℚ K] in
lemma abelian_subextension (g : Gal(K/ℚ)) :
    ∃ L : IntermediateField ℚ ℂ, ∃ h : L ≤ K, NumberField L ∧
      letI := incAlg h
      IsMulCommutative Gal(K/L) ∧ ∃ x : Gal(K/L), x.restrictScalars ℚ = g := by
  let H := Subgroup.zpowers g
  let L := (fixedField H).map K.val
  have h : L ≤ K := by
    rintro _ ⟨x, -, rfl⟩
    exact x.prop
  let := incAlg h
  refine ⟨L, h, NumberField.of_tower ℚ K L, ?_, ?_⟩
  · have hmem (x : Gal(K/L)) : x.restrictScalars ℚ ∈ H := by
      rw [← fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
      intro a ha
      exact x.commutes ⟨a, a, ha, rfl⟩
    refine ⟨⟨fun x y => AlgEquiv.restrictScalars_injective ℚ ?_⟩⟩
    change x.restrictScalars ℚ * y.restrictScalars ℚ =
      y.restrictScalars ℚ * x.restrictScalars ℚ
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨j, hj⟩ := hmem y
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  · refine ⟨{ g with commutes' := ?_ }, rfl⟩
    rintro ⟨_, a, ha, rfl⟩
    exact (mem_fixedField_iff H a).mp ha g (Subgroup.mem_zpowers g)
section
variable [NumberField L] (h : L ≤ K) [(GKrel L K).Normal]
lemma IsFrob.lift {v : FinPlace K} {g} (hg : IsFrob v g)
    (hf : (v.comap (inc h)).f = 1) :
    letI := incAlg h
    ∃ σ ∈ Frobs (v.comap (inc h)), g = ((restrictRel h σ)⁻¹).restrictScalars ℚ := by
  let := incAlg h
  have : IsGalois L K := galoisRel h
  obtain ⟨ι, he⟩ := exists_finPlace K v
  obtain ⟨σ, hσ⟩ := exists_geoFrobK L ι
  refine ⟨σ, ⟨v.resPrime, ι, ?_, hσ⟩, ?_⟩
  · simpa only [he] using (comap_finPlace ι h).symm
  · apply hg.eq_relative hf
    simpa only [he, map_inv] using isArithFrobAt_restrictRel h ι σ⁻¹ (by rwa [inv_inv])
end
open scoped IsMulCommutative in
lemma finite_dual (G : Type) [Group G] [IsMulCommutative G] [Finite G] :
    Finite (G →* (↥qbar)ˣ) :=
  (Nat.card_pos_iff.mp
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos)).2
theorem frobExpansion [CFT.Reciprocity] (g : Gal(K/ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (I : Type) (_ : Fintype I) (χ : I → CFT.Hecke L) (c : I → ℂ),
      (∑ i, if χ i = 1 then c i else 0) = 1 ∧
      ∀ᶠ p : Nat.Primes in cofinite,
        ∑ i, c i * CharacterSums.weight (χ i) p = finrank ℚ K * (mass g p : ℂ) := by
  obtain ⟨L, h, hL, hc, x, hx⟩ := abelian_subextension g
  let := incAlg h
  have : IsGalois L K := IsGalois.tower_top_of_isGalois ℚ _ _
  have : (GKrel L K).Normal := (normal_GKrel_iff h).mpr inferInstance
  have ho : IsOpen ((restrictRel h).ker : Set (GK L)) := by
    rw [ker_restrictRel]
    exact isOpen_GKrel
  have := finite_dual Gal(K/L)
  let := Fintype.ofFinite (Gal(K/L) →* (↥qbar)ˣ)
  let χ := ψ (restrictRel h) ho
  let c := (eval · x⁻¹)
  refine ⟨L, hL, _, inferInstance, χ, c, ?_, ?_⟩
  · simp [χ, c, ψ_eq_one _ (restrictRel_surjective h) ho, eval]
  let C (g' : Gal(K/ℚ)) : ℂ := if g' = g then (Nat.card Gal(K/L) : ℂ) else 0
  let W u := ∑ i, c i * ((χ i).euler u : ℂ)
  have hloc : ∀ᶠ p : Nat.Primes in cofinite,
      ∀ v ∈ pPlaces K p.val, ∀ g', IsFrob v g' →
        C g' = if (v.comap (inc h)).f = 1 then W (v.comap (inc h)) else 0 := by
    have hu := eventually_all.mpr (fun i => (χ i).eventually_unramified)
    filter_upwards [((eventually_cofinite.mp hu).image FinPlace.resPrime).compl_mem_cofinite]
      with p hp v hv g' hg
    split
    · rename_i hf
      have huv : ∀ i, (χ i).Unramified (v.comap (inc h)) :=
        of_not_not fun hn => hp ⟨_, hn, by simp [mem_pPlaces_iff.mp hv]⟩
      obtain ⟨σ, hσ, rfl⟩ := hg.lift h hf
      dsimp only [W, χ, c, C]
      rw [local_sum _ ho _ _ huv σ hσ, ← hx,
        (AlgEquiv.restrictScalars_injective ℚ).eq_iff, inv_eq_iff_eq_inv]
    · rename_i hf
      refine if_neg ?_
      rintro rfl
      exact hf ((hg.fixes_iff _).mp (by rw [← hx]; exact x.commutes))
  let := Fintype.ofFinite Gal(K/ℚ)
  filter_upwards [eventually_sum_ones _ C W hloc] with p hp
  simp only [CharacterSums.weight, mul_sum]
  rw [sum_comm, hp, ← finrank_mul_finrank ℚ L K, ← IsGalois.card_aut_eq_finrank L K]
  simp [C, mul_assoc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

namespace OAI.ERH
public def _m4 : Prop := 0 < OAI.NumberTheory.ExtendedRiemannHypothesis.widthCoordCost ℚ
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m4
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 => h2 hm1 hm2 hm3 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1
