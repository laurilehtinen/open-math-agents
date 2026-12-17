import OMAStatements.S_mo_471913

namespace MO471913Proof

open OMA.S_mo_471913
open scoped BigOperators

section Helpers

lemma elt_eq_single {n : ℕ} (g : Sym n) :
    elt g = MonoidAlgebra.single g (1 : ℂ) := rfl

lemma elt_one (n : ℕ) : elt (1 : Sym n) = 1 :=
  (MonoidAlgebra.of ℂ (Sym n)).map_one

lemma elt_mul {n : ℕ} (g h : Sym n) : elt (g * h) = elt g * elt h :=
  (MonoidAlgebra.of ℂ (Sym n)).map_mul g h

lemma coeff_elt {n : ℕ} (u g : Sym n) :
    (elt u).coeff g = if u = g then (1 : ℂ) else 0 := by
  rw [elt_eq_single]
  exact Finsupp.single_apply

lemma coeff_smul {n : ℕ} (c : ℂ) (x : Alg n) (g : Sym n) :
    (c • x).coeff g = c * x.coeff g := by
  simp

lemma coeff_add {n : ℕ} (x y : Alg n) (g : Sym n) :
    (x + y).coeff g = x.coeff g + y.coeff g := by
  simp

lemma coeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Alg n) (g : Sym n) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma weight_mul {n : ℕ} (signed : Bool) (g h : Sym n) :
    weight signed (g * h) = weight signed g * weight signed h := by
  cases signed <;> simp [weight, map_mul]

lemma alg_eq_sum {n : ℕ} (x : Alg n) :
    x = ∑ u : Sym n, x.coeff u • elt u := by
  ext g
  rw [coeff_sum]
  simp [coeff_elt]

lemma coeff_elt_inv_mul_one {n : ℕ} (h : Sym n) (a : Alg n) :
    (elt h⁻¹ * a).coeff 1 = a.coeff h := by
  conv_lhs => rw [alg_eq_sum a]
  rw [Finset.mul_sum, coeff_sum]
  have hterm : ∀ u : Sym n,
      (elt h⁻¹ * (a.coeff u • elt u)).coeff 1 = if u = h then a.coeff u else 0 := by
    intro u
    rw [mul_smul_comm, ← elt_mul, coeff_smul, coeff_elt]
    have hiff : h⁻¹ * u = 1 ↔ u = h := by
      constructor
      · intro hu
        calc
          u = h * (h⁻¹ * u) := by group
          _ = h * 1 := by rw [hu]
          _ = h := mul_one h
      · intro hu
        subst hu
        simp
    by_cases hu : u = h
    · simp [hu]
    · have hne : h⁻¹ * u ≠ 1 := fun hc => hu (hiff.mp hc)
      simp [hne, hu]
  simp only [hterm]
  simp

end Helpers

section Clause1

lemma clause1 (n : ℕ) (R C : Subgroup (Sym n)) (signed : Bool) (g : Sym n) :
    (average (subgroupSum R signed * subgroupSum C signed)).coeff g =
      coeffFormula R C signed g := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype C := Fintype.ofFinite C
  have hprod : subgroupSum R signed * subgroupSum C signed =
      ∑ r : R, ∑ c : C, weight signed (r.val * c.val) • elt (r.val * c.val) := by
    unfold subgroupSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_smul_comm, ← weight_mul, ← elt_mul]
  have hconj : ∀ h : Sym n,
      elt h * (subgroupSum R signed * subgroupSum C signed) * elt h⁻¹ =
        ∑ r : R, ∑ c : C,
          weight signed (r.val * c.val) • elt (h * (r.val * c.val) * h⁻¹) := by
    intro h
    rw [hprod, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← elt_mul, ← elt_mul]
  have havg : (average (subgroupSum R signed * subgroupSum C signed)).coeff g =
      (Fintype.card (Sym n) : ℂ)⁻¹ *
        ∑ h : Sym n, ∑ r : R, ∑ c : C,
          weight signed (r.val * c.val) *
            (if h * (r.val * c.val) * h⁻¹ = g then (1 : ℂ) else 0) := by
    unfold average
    rw [coeff_smul, coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hconj h, coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coeff_smul, coeff_elt]
  rw [havg]
  have hswap1 :
      (∑ h : Sym n, ∑ r : R, ∑ c : C,
        weight signed (r.val * c.val) *
          (if h * (r.val * c.val) * h⁻¹ = g then (1 : ℂ) else 0)) =
      ∑ r : R, ∑ c : C,
        weight signed (r.val * c.val) * (conjugators (r.val * c.val) g : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold conjugators
    simp [Finset.sum_boole]
  rw [hswap1]
  unfold coeffFormula
  rw [div_eq_inv_mul]

end Clause1

section Clause2

private noncomputable def phiLift {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (φ : Module.Dual ℂ V) : V →ₗ[ℂ] Alg n where
  toFun v := ∑ g : Sym n, φ (ρ g⁻¹ v) • elt g
  map_add' v w := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul, smul_assoc, Finset.smul_sum, RingHom.id_apply]

private lemma phiLift_map_rho {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (φ : Module.Dual ℂ V) (h : Sym n) (v : V) :
    phiLift ρ φ (ρ h v) = elt h * phiLift ρ φ v := by
  change ∑ g : Sym n, φ (ρ g⁻¹ (ρ h v)) • elt g =
    elt h * ∑ k : Sym n, φ (ρ k⁻¹ v) • elt k
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinv : (h * k)⁻¹ * h = k⁻¹ := by group
  have hact : ρ (h * k)⁻¹ (ρ h v) = ρ k⁻¹ v := by
    rw [← Module.End.mul_apply, ← map_mul, hinv]
  change φ (ρ (h * k)⁻¹ (ρ h v)) • elt (h * k) = elt h * (φ (ρ k⁻¹ v) • elt k)
  rw [hact, elt_mul, mul_smul_comm]

private lemma asAlgebraHom_eq_sum {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (x : Alg n) :
    ρ.asAlgebraHom x = ∑ u : Sym n, x.coeff u • ρ u := by
  conv_lhs => rw [alg_eq_sum x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, elt_eq_single, Representation.asAlgebraHom_single, one_smul]

private lemma phiLift_mul_coeff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (φ : Module.Dual ℂ V) (x : Alg n) (v : V) (h : Sym n) :
    (phiLift ρ φ v * x).coeff h = φ ((ρ.asAlgebraHom x) (ρ h⁻¹ v)) := by
  have hexp : phiLift ρ φ v * x =
      ∑ g : Sym n, ∑ u : Sym n, (φ (ρ g⁻¹ v) * x.coeff u) • elt (g * u) := by
    change (∑ g : Sym n, φ (ρ g⁻¹ v) • elt g) * x = _
    conv_lhs => rw [alg_eq_sum x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_smul_comm, ← elt_mul]
  rw [hexp, coeff_sum]
  have h1 : (∑ g : Sym n, (∑ u : Sym n, (φ (ρ g⁻¹ v) * x.coeff u) • elt (g * u)).coeff h) =
      ∑ u : Sym n, x.coeff u * φ (ρ u (ρ h⁻¹ v)) := by
    trans ∑ g : Sym n, ∑ u : Sym n,
        (φ (ρ g⁻¹ v) * x.coeff u) * (if g * u = h then (1 : ℂ) else 0)
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [coeff_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [coeff_smul, coeff_elt]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ∀ g : Sym n, g * u = h ↔ g = h * u⁻¹ := fun g =>
        eq_mul_inv_iff_mul_eq.symm
      have hterm : ∀ g : Sym n,
          (φ (ρ g⁻¹ v) * x.coeff u) * (if g * u = h then (1 : ℂ) else 0) =
            if g = h * u⁻¹ then x.coeff u * φ (ρ u (ρ h⁻¹ v)) else 0 := by
        intro g
        by_cases hg : g = h * u⁻¹
        · subst hg
          have hmul : h * u⁻¹ * u = h := by group
          have hinv : (h * u⁻¹)⁻¹ = u * h⁻¹ := by group
          have hact : ρ (h * u⁻¹)⁻¹ v = ρ u (ρ h⁻¹ v) := by
            rw [hinv, map_mul, Module.End.mul_apply]
          rw [hmul, hact]
          simp [mul_comm]
        · have hne : g * u ≠ h := fun hc => hg ((hiff g).mp hc)
          simp [hg, hne]
      simp only [hterm]
      simp
  rw [h1, asAlgebraHom_eq_sum]
  simp [LinearMap.sum_apply, map_sum, map_smul]

private noncomputable def psiMap {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (x : Alg n) :
    Module.Dual ℂ V →ₗ[ℂ] ρ.IntertwiningMap (leftRep x) where
  toFun φ :=
    { toLinearMap :=
        { toFun := fun v => ⟨phiLift ρ φ v * x, phiLift ρ φ v, rfl⟩
          map_add' := fun v w => by
            apply Subtype.ext
            simp [map_add, add_mul]
          map_smul' := fun c v => by
            apply Subtype.ext
            simp [map_smul] }
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change phiLift ρ φ (ρ g v) * x = elt g * (phiLift ρ φ v * x)
        rw [phiLift_map_rho, mul_assoc] }
  map_add' φ₁ φ₂ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (∑ g : Sym n, (φ₁ (ρ g⁻¹ v) + φ₂ (ρ g⁻¹ v)) • elt g) * x =
      (∑ g : Sym n, φ₁ (ρ g⁻¹ v) • elt g) * x + (∑ g : Sym n, φ₂ (ρ g⁻¹ v) • elt g) * x
    simp [add_smul, Finset.sum_add_distrib, add_mul]
  map_smul' c φ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (∑ g : Sym n, (c * φ (ρ g⁻¹ v)) • elt g) * x =
      c • ((∑ g : Sym n, φ (ρ g⁻¹ v) • elt g) * x)
    simp [mul_smul, ← Finset.smul_sum]

private lemma psiMap_surjective {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (x : Alg n) :
    Function.Surjective (psiMap ρ x) := by
  let π : Alg n →ₗ[ℂ] leftIdeal x := (LinearMap.mulRight ℂ x).rangeRestrict
  have hπ_surj : Function.Surjective π := fun z =>
    ⟨z.property.choose, Subtype.ext z.property.choose_spec⟩
  obtain ⟨s₀, hs₀⟩ := LinearMap.exists_rightInverse_of_surjective π
    (LinearMap.range_eq_top.mpr hπ_surj)
  have hs₀_mul : ∀ z : leftIdeal x, s₀ z * x = z.val := fun z => by
    have hz : π (s₀ z) = z := LinearMap.congr_fun hs₀ z
    exact congrArg Subtype.val hz
  let cardC : ℂ := (Fintype.card (Sym n) : ℂ)
  have hcard_ne : cardC ≠ 0 := by
    dsimp [cardC]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let s : leftIdeal x →ₗ[ℂ] Alg n :=
    { toFun := fun z => cardC⁻¹ • ∑ h : Sym n, elt h * s₀ (action x h⁻¹ z)
      map_add' := fun z₁ z₂ => by
        simp only [map_add, mul_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c z => by
        simp only [map_smul, mul_smul_comm, ← Finset.smul_sum, RingHom.id_apply]
        rw [smul_comm] }
  have hs_mul : ∀ z : leftIdeal x, s z * x = z.val := fun z => by
    change (cardC⁻¹ • ∑ h : Sym n, elt h * s₀ (action x h⁻¹ z)) * x = z.val
    rw [smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ h : Sym n, elt h * s₀ (action x h⁻¹ z) * x = z.val := fun h => by
      rw [mul_assoc, hs₀_mul]
      change elt h * (elt h⁻¹ * z.val) = z.val
      rw [← mul_assoc, ← elt_mul, mul_inv_cancel, elt_one, one_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    change (cardC⁻¹ * cardC) • z.val = z.val
    rw [inv_mul_cancel₀ hcard_ne, one_smul]
  have hs_equiv : ∀ (g : Sym n) (z : leftIdeal x), s (action x g z) = elt g * s z := by
    intro g z
    change cardC⁻¹ • ∑ h : Sym n, elt h * s₀ (action x h⁻¹ (action x g z)) =
      elt g * (cardC⁻¹ • ∑ k : Sym n, elt k * s₀ (action x k⁻¹ z))
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hact : action x (g * k)⁻¹ (action x g z) = action x k⁻¹ z := by
      apply Subtype.ext
      change elt (g * k)⁻¹ * (elt g * z.val) = elt k⁻¹ * z.val
      rw [← mul_assoc, ← elt_mul]
      have hinv : (g * k)⁻¹ * g = k⁻¹ := by group
      rw [hinv]
    change elt (g * k) * s₀ (action x (g * k)⁻¹ (action x g z)) =
      elt g * (elt k * s₀ (action x k⁻¹ z))
    rw [hact, elt_mul, mul_assoc]
  intro f
  let F : V →ₗ[ℂ] Alg n := s.comp f.toLinearMap
  have hF_equiv : ∀ (g : Sym n) (v : V), F (ρ g v) = elt g * F v := by
    intro g v
    change s (f.toLinearMap (ρ g v)) = elt g * s (f.toLinearMap v)
    have hf : f.toLinearMap (ρ g v) = action x g (f.toLinearMap v) :=
      LinearMap.congr_fun (f.isIntertwining' g) v
    rw [hf, hs_equiv]
  have hF_mul : ∀ v : V, F v * x = (f.toLinearMap v).val := fun v =>
    hs_mul (f.toLinearMap v)
  let φ : Module.Dual ℂ V :=
    { toFun := fun v => (F v).coeff 1
      map_add' := fun v w => by simp [map_add]
      map_smul' := fun c v => by simp [map_smul] }
  refine ⟨φ, ?_⟩
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change phiLift ρ φ v * x = (f.toLinearMap v).val
  have hphi_eq : phiLift ρ φ v = F v := by
    ext h
    change (∑ g : Sym n, (F (ρ g⁻¹ v)).coeff 1 • elt g).coeff h = (F v).coeff h
    rw [coeff_sum]
    simp only [coeff_smul, coeff_elt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hF_equiv, coeff_elt_inv_mul_one]
  rw [hphi_eq, hF_mul]

private lemma mem_ker_psiMap_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Sym n) V) (x : Alg n) (φ : Module.Dual ℂ V) :
    φ ∈ LinearMap.ker (psiMap ρ x) ↔ ∀ w ∈ (ρ.asAlgebraHom x).range, φ w = 0 := by
  constructor
  · intro hker w hw
    rcases hw with ⟨v, rfl⟩
    have h0 : (psiMap ρ x φ).toLinearMap v = 0 := by
      rw [LinearMap.mem_ker.mp hker]
      rfl
    have hv : phiLift ρ φ v * x = 0 := congrArg Subtype.val h0
    have hcoeff := congrArg (fun a : Alg n => a.coeff 1) hv
    rw [phiLift_mul_coeff] at hcoeff
    simpa using hcoeff
  · intro hvan
    rw [LinearMap.mem_ker]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change phiLift ρ φ v * x = 0
    ext h
    rw [phiLift_mul_coeff]
    have hmem : (ρ.asAlgebraHom x) (ρ h⁻¹ v) ∈ (ρ.asAlgebraHom x).range := ⟨ρ h⁻¹ v, rfl⟩
    rw [hvan _ hmem]
    rfl

lemma clause2 (n : ℕ) (x : Alg n) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Sym n) V) (_hρ : ρ.IsIrreducible) :
    Module.finrank ℂ (ρ.IntertwiningMap (leftRep x)) =
      Module.finrank ℂ (ρ.asAlgebraHom x).range := by
  let W : Submodule ℂ V := (ρ.asAlgebraHom x).range
  obtain ⟨Q, hWQ⟩ := Submodule.exists_isCompl W
  let proj : V →ₗ[ℂ] W := Submodule.projectionOnto W Q hWQ
  let extendMap : Module.Dual ℂ W →ₗ[ℂ] Module.Dual ℂ V :=
    { toFun := fun ψ => ψ.comp proj
      map_add' := fun ψ₁ ψ₂ => by ext v; rfl
      map_smul' := fun c ψ => by ext v; rfl }
  let L : Module.Dual ℂ W →ₗ[ℂ] ρ.IntertwiningMap (leftRep x) :=
    (psiMap ρ x).comp extendMap
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ψ hψ
    have hker : extendMap ψ ∈ LinearMap.ker (psiMap ρ x) := hψ
    rw [mem_ker_psiMap_iff] at hker
    ext w
    have hw := hker w.val w.property
    change ψ (proj w.val) = 0 at hw
    have hp : proj w.val = w := Submodule.projectionOnto_apply_left hWQ w
    rw [hp] at hw
    exact hw
  have hL_surj : Function.Surjective L := by
    intro f
    obtain ⟨φ, rfl⟩ := psiMap_surjective ρ x f
    let ψ : Module.Dual ℂ W := φ.comp W.subtype
    refine ⟨ψ, ?_⟩
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change phiLift ρ (extendMap ψ) v * x = phiLift ρ φ v * x
    ext h
    rw [phiLift_mul_coeff, phiLift_mul_coeff]
    have hmem : (ρ.asAlgebraHom x) (ρ h⁻¹ v) ∈ W := ⟨ρ h⁻¹ v, rfl⟩
    have hp : proj ((ρ.asAlgebraHom x) (ρ h⁻¹ v)) = ⟨_, hmem⟩ :=
      Submodule.projectionOnto_apply_left hWQ ⟨_, hmem⟩
    change ψ (proj ((ρ.asAlgebraHom x) (ρ h⁻¹ v))) = φ ((ρ.asAlgebraHom x) (ρ h⁻¹ v))
    rw [hp]
    rfl
  let e : Module.Dual ℂ W ≃ₗ[ℂ] ρ.IntertwiningMap (leftRep x) :=
    LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  rw [← LinearEquiv.finrank_eq e, Subspace.dual_finrank_eq]

end Clause2

section Clause3

private def r3 : Sym 3 := Equiv.swap 0 1
private def c3 : Sym 3 := Equiv.swap 0 2
private def g3 : Sym 3 := r3 * c3

private lemma r3_mul_r3 : r3 * r3 = 1 := by decide
private lemma g3_pow_three : g3 ^ 3 = 1 := by decide
private lemma g3_mul_g3 : g3 * g3 = g3 ^ 2 := by decide
private lemma card_sym3 : Fintype.card (Sym 3) = 6 := by decide

private lemma conj_one_g3 :
    (Finset.univ.filter fun h : Sym 3 => h * 1 * h⁻¹ = g3).card = 0 := by decide
private lemma conj_r3_g3 :
    (Finset.univ.filter fun h : Sym 3 => h * r3 * h⁻¹ = g3).card = 0 := by decide
private lemma conj_c3_g3 :
    (Finset.univ.filter fun h : Sym 3 => h * c3 * h⁻¹ = g3).card = 0 := by decide
private lemma conj_g3_g3 :
    (Finset.univ.filter fun h : Sym 3 => h * g3 * h⁻¹ = g3).card = 3 := by decide

private lemma sym3_cases (h : Sym 3) :
    h = 1 ∨ h = g3 ∨ h = g3 ^ 2 ∨ h = r3 ∨ h = g3 * r3 ∨ h = g3 ^ 2 * r3 := by
  revert h
  decide

private lemma sym3_distinct_01 : (1 : Sym 3) ≠ g3 := by decide
private lemma sym3_distinct_02 : (1 : Sym 3) ≠ g3 ^ 2 := by decide
private lemma sym3_distinct_12 : g3 ≠ g3 ^ 2 := by decide
private lemma sym3_r3_not_a3 : r3 ≠ 1 ∧ r3 ≠ g3 ∧ r3 ≠ g3 ^ 2 := by decide
private lemma sym3_c3_not_a3 : c3 ≠ 1 ∧ c3 ≠ g3 ∧ c3 ≠ g3 ^ 2 := by decide
private lemma sym3_gr_not_a3 : g3 * r3 ≠ 1 ∧ g3 * r3 ≠ g3 ∧ g3 * r3 ≠ g3 ^ 2 := by decide
private lemma sym3_gc_not_a3 : g3 * c3 ≠ 1 ∧ g3 * c3 ≠ g3 ∧ g3 * c3 ≠ g3 ^ 2 := by decide
private lemma sym3_g2r_not_a3 : g3 ^ 2 * r3 ≠ 1 ∧ g3 ^ 2 * r3 ≠ g3 ∧ g3 ^ 2 * r3 ≠ g3 ^ 2 := by
  decide
private lemma sym3_g2c_not_a3 : g3 ^ 2 * c3 ≠ 1 ∧ g3 ^ 2 * c3 ≠ g3 ∧ g3 ^ 2 * c3 ≠ g3 ^ 2 := by
  decide

private lemma weight_r3_sq (signed : Bool) :
    weight signed r3 * weight signed r3 = 1 := by
  cases signed <;> simp [weight, r3]

private lemma weight_r3_mul_c3 (signed : Bool) :
    weight signed r3 * weight signed c3 = 1 := by
  cases signed <;> simp [weight, r3, c3]

private lemma exampleProduct_expand (signed : Bool) :
    exampleProduct signed =
      elt (1 : Sym 3) + weight signed r3 • elt r3 +
        weight signed c3 • elt c3 + elt g3 := by
  unfold exampleProduct
  change (1 + weight signed r3 • elt r3) * (1 + weight signed c3 • elt c3) = _
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm,
    ← elt_mul, weight_r3_mul_c3, one_smul, ← elt_one 3]
  change elt (1 : Sym 3) + weight signed c3 • elt c3 +
      (weight signed r3 • elt r3 + elt g3) =
    elt (1 : Sym 3) + weight signed r3 • elt r3 + weight signed c3 • elt c3 + elt g3
  abel

private lemma elt_r3_mul_exampleProduct (signed : Bool) :
    elt r3 * exampleProduct signed = weight signed r3 • exampleProduct signed := by
  unfold exampleProduct
  change elt r3 * ((1 + weight signed r3 • elt r3) * (1 + weight signed c3 • elt c3)) =
    weight signed r3 • ((1 + weight signed r3 • elt r3) * (1 + weight signed c3 • elt c3))
  rw [← mul_assoc, ← smul_mul_assoc]
  congr 1
  rw [mul_add, mul_one, mul_smul_comm, ← elt_mul, r3_mul_r3, elt_one, smul_add,
    smul_smul, weight_r3_sq, one_smul, add_comm]

private lemma average_exampleProduct_coeff_g3 (signed : Bool) :
    (average (exampleProduct signed)).coeff g3 = (1 : ℂ) / 2 := by
  have hsum_conj : ∀ u : Sym 3,
      (∑ h : Sym 3, elt h * elt u * elt h⁻¹).coeff g3 =
        ((Finset.univ.filter fun h : Sym 3 => h * u * h⁻¹ = g3).card : ℂ) := by
    intro u
    rw [coeff_sum]
    trans ∑ h : Sym 3, (if h * u * h⁻¹ = g3 then (1 : ℂ) else 0)
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [← elt_mul, ← elt_mul, coeff_elt]
    · simp [Finset.sum_boole]
  unfold average
  rw [coeff_smul, exampleProduct_expand]
  have hlin :
      (∑ h : Sym 3, elt h *
        (elt 1 + weight signed r3 • elt r3 + weight signed c3 • elt c3 + elt g3) * elt h⁻¹) =
      (∑ h : Sym 3, elt h * elt 1 * elt h⁻¹) +
        weight signed r3 • (∑ h : Sym 3, elt h * elt r3 * elt h⁻¹) +
        weight signed c3 • (∑ h : Sym 3, elt h * elt c3 * elt h⁻¹) +
        (∑ h : Sym 3, elt h * elt g3 * elt h⁻¹) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_add_distrib,
      Finset.smul_sum]
  rw [hlin, coeff_add, coeff_add, coeff_add, coeff_smul, coeff_smul,
    hsum_conj 1, hsum_conj r3, hsum_conj c3, hsum_conj g3,
    conj_one_g3, conj_r3_g3, conj_c3_g3, conj_g3_g3, card_sym3]
  norm_num

private noncomputable def basisVec (signed : Bool) (k : Fin 3) :
    leftIdeal (exampleProduct signed) :=
  ⟨elt (g3 ^ k.val) * exampleProduct signed, elt (g3 ^ k.val), rfl⟩

private lemma basisVec_val_expand (signed : Bool) (k : Fin 3) :
    (basisVec signed k).val =
      elt (g3 ^ k.val) + weight signed r3 • elt (g3 ^ k.val * r3) +
        weight signed c3 • elt (g3 ^ k.val * c3) + elt (g3 ^ k.val * g3) := by
  change elt (g3 ^ k.val) * exampleProduct signed = _
  rw [exampleProduct_expand]
  simp only [mul_add, mul_smul_comm, ← elt_mul, mul_one]

private lemma basisVec_linearIndependent (signed : Bool) :
    LinearIndependent ℂ (basisVec signed) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hval : (∑ k : Fin 3, f k • (basisVec signed k).val) = 0 := by
    have := congrArg Subtype.val hf
    simpa [AddSubmonoidClass.coe_finsetSum] using this
  have hcoeff : ∀ u : Sym 3, (∑ k : Fin 3, f k • (basisVec signed k).val).coeff u = 0 := by
    intro u
    rw [hval]
    rfl
  have h1 : g3 ^ 2 * g3 = 1 := by
    calc
      g3 ^ 2 * g3 = g3 ^ 3 := by group
      _ = 1 := g3_pow_three
  have hc0 : f 0 + f 2 = 0 := by
    have h := hcoeff 1
    rw [Fin.sum_univ_three, coeff_add, coeff_add, coeff_smul, coeff_smul, coeff_smul,
      basisVec_val_expand, basisVec_val_expand, basisVec_val_expand] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, h1, g3_mul_g3,
      coeff_add, coeff_smul, coeff_elt,
      sym3_distinct_01.symm, sym3_distinct_02.symm, sym3_r3_not_a3.1, sym3_c3_not_a3.1,
      sym3_gr_not_a3.1, sym3_gc_not_a3.1, sym3_g2r_not_a3.1, sym3_g2c_not_a3.1,
      ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] at h
    exact h
  have hc1 : f 0 + f 1 = 0 := by
    have h := hcoeff g3
    rw [Fin.sum_univ_three, coeff_add, coeff_add, coeff_smul, coeff_smul, coeff_smul,
      basisVec_val_expand, basisVec_val_expand, basisVec_val_expand] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, h1, g3_mul_g3,
      coeff_add, coeff_smul, coeff_elt,
      sym3_distinct_01, sym3_distinct_12.symm, sym3_r3_not_a3.2.1, sym3_c3_not_a3.2.1,
      sym3_gr_not_a3.2.1, sym3_gc_not_a3.2.1, sym3_g2r_not_a3.2.1, sym3_g2c_not_a3.2.1,
      ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] at h
    exact h
  have hc2 : f 1 + f 2 = 0 := by
    have h := hcoeff (g3 ^ 2)
    rw [Fin.sum_univ_three, coeff_add, coeff_add, coeff_smul, coeff_smul, coeff_smul,
      basisVec_val_expand, basisVec_val_expand, basisVec_val_expand] at h
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, h1, g3_mul_g3,
      coeff_add, coeff_smul, coeff_elt,
      sym3_distinct_02, sym3_distinct_12, sym3_r3_not_a3.2.2, sym3_c3_not_a3.2.2,
      sym3_gr_not_a3.2.2, sym3_gc_not_a3.2.2, sym3_g2r_not_a3.2.2, sym3_g2c_not_a3.2.2,
      ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] at h
    exact h
  have hf0 : f 0 = 0 := by
    have h2f : (2 : ℂ) * f 0 = 0 := by
      calc
        (2 : ℂ) * f 0 = (f 0 + f 1) + (f 0 + f 2) - (f 1 + f 2) := by ring
        _ = 0 + 0 - 0 := by rw [hc1, hc0, hc2]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2f).resolve_left (by norm_num)
  have hf1 : f 1 = 0 := by
    rw [hf0, zero_add] at hc1
    exact hc1
  have hf2 : f 2 = 0 := by
    rw [hf0, zero_add] at hc0
    exact hc0
  intro k
  fin_cases k
  · exact hf0
  · exact hf1
  · exact hf2

private lemma basisVec_span (signed : Bool) :
    ⊤ ≤ Submodule.span ℂ (Set.range (basisVec signed)) := by
  intro z _
  rcases z with ⟨y, a, hy⟩
  have hz : (⟨y, ⟨a, hy⟩⟩ : leftIdeal (exampleProduct signed)) =
      ∑ h : Sym 3, a.coeff h •
        (⟨elt h * exampleProduct signed, elt h, rfl⟩ : leftIdeal (exampleProduct signed)) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    change y = ∑ h : Sym 3, a.coeff h • (elt h * exampleProduct signed)
    rw [← hy]
    change a * exampleProduct signed = ∑ h : Sym 3, a.coeff h • (elt h * exampleProduct signed)
    conv_lhs => rw [alg_eq_sum a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_mul_assoc]
  rw [hz]
  refine Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ ?_
  rcases sym3_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Submodule.subset_span ⟨0, by apply Subtype.ext; simp [basisVec]⟩
  · exact Submodule.subset_span ⟨1, by apply Subtype.ext; simp [basisVec]⟩
  · exact Submodule.subset_span ⟨2, by apply Subtype.ext; simp [basisVec]⟩
  · have hmem : (⟨elt r3 * exampleProduct signed, elt r3, rfl⟩ :
        leftIdeal (exampleProduct signed)) = weight signed r3 • basisVec signed 0 := by
      apply Subtype.ext
      change elt r3 * exampleProduct signed =
        weight signed r3 • (elt (g3 ^ 0) * exampleProduct signed)
      rw [pow_zero, elt_one, one_mul, elt_r3_mul_exampleProduct]
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · have hmem : (⟨elt (g3 * r3) * exampleProduct signed, elt (g3 * r3), rfl⟩ :
        leftIdeal (exampleProduct signed)) = weight signed r3 • basisVec signed 1 := by
      apply Subtype.ext
      change elt (g3 * r3) * exampleProduct signed =
        weight signed r3 • (elt (g3 ^ 1) * exampleProduct signed)
      rw [pow_one, elt_mul, mul_assoc, elt_r3_mul_exampleProduct, mul_smul_comm]
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · have hmem : (⟨elt (g3 ^ 2 * r3) * exampleProduct signed, elt (g3 ^ 2 * r3), rfl⟩ :
        leftIdeal (exampleProduct signed)) = weight signed r3 • basisVec signed 2 := by
      apply Subtype.ext
      change elt (g3 ^ 2 * r3) * exampleProduct signed =
        weight signed r3 • (elt (g3 ^ 2) * exampleProduct signed)
      rw [elt_mul, mul_assoc, elt_r3_mul_exampleProduct, mul_smul_comm]
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

private lemma character_exampleProduct_g3 (signed : Bool) :
    (leftRep (exampleProduct signed)).character g3 = 0 := by
  let b : Module.Basis (Fin 3) ℂ (leftIdeal (exampleProduct signed)) :=
    Module.Basis.mk (basisVec_linearIndependent signed) (basisVec_span signed)
  have hb_eq : ∀ k : Fin 3, b k = basisVec signed k := fun k => by
    simp [b]
  have hb0 : leftRep (exampleProduct signed) g3 (b 0) = b 1 := by
    rw [hb_eq 0, hb_eq 1]
    apply Subtype.ext
    change elt g3 * (elt (g3 ^ 0) * exampleProduct signed) = elt (g3 ^ 1) * exampleProduct signed
    rw [pow_zero, pow_one, elt_one, one_mul]
  have hb1 : leftRep (exampleProduct signed) g3 (b 1) = b 2 := by
    rw [hb_eq 1, hb_eq 2]
    apply Subtype.ext
    change elt g3 * (elt (g3 ^ 1) * exampleProduct signed) = elt (g3 ^ 2) * exampleProduct signed
    rw [pow_one, ← mul_assoc, ← elt_mul, g3_mul_g3]
  have hb2 : leftRep (exampleProduct signed) g3 (b 2) = b 0 := by
    rw [hb_eq 2, hb_eq 0]
    apply Subtype.ext
    change elt g3 * (elt (g3 ^ 2) * exampleProduct signed) = elt (g3 ^ 0) * exampleProduct signed
    rw [pow_zero, ← mul_assoc, ← elt_mul]
    have hg3 : g3 * g3 ^ 2 = 1 := by
      calc
        g3 * g3 ^ 2 = g3 ^ 3 := by group
        _ = 1 := g3_pow_three
    rw [hg3]
  change LinearMap.trace ℂ (leftIdeal (exampleProduct signed))
    (leftRep (exampleProduct signed) g3) = 0
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hb0, hb1, hb2,
    Module.Basis.repr_self, Finsupp.single_apply, h01, h12, h20, ↓reduceIte, add_zero]

lemma clause3 (signed : Bool) :
    ¬ ∃ z : ℂ, ∀ g : Sym 3,
      (average (exampleProduct signed)).coeff g =
        z * (leftRep (exampleProduct signed)).character g := by
  rintro ⟨z, hz⟩
  have hg := hz g3
  rw [average_exampleProduct_coeff_g3, character_exampleProduct_g3, mul_zero] at hg
  norm_num at hg

end Clause3

end MO471913Proof

theorem OMA.solution : type_of% @OMA.S_mo_471913.main :=
  ⟨MO471913Proof.clause1, MO471913Proof.clause2, MO471913Proof.clause3⟩
