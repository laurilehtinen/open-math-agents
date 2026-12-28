import OMAStatements.S_wp_zauner_s_conjecture
/-!
-- Source: https://github.com/marozols/SIC-existence (commit 91e3a43, Apache-2.0, Lean 4.34.1)
-- Credit: Maris Ozols (SICs existence proof in Lean 4), @laurilehtinen (Lean 4.33.1 port, backport shims, and OMA statement bridge)

Closed 11-reduction chain proving `OMA.S_wp_zauner_s_conjecture.main` via
`SIC.exists_rankOneFiducial` (all dimensions `d ≥ 2`, rank-1 WH-covariant fiducial).
Backport shims for Mathlib v4.33.1 (`Module.IsUnimodular`, `Valued.toNormedField.norm_eq_one_iff`,
`NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap`, `AdeleRing`/`IdeleGroup`/
`IdeleClassGroup`, `Submodule.prodEquiv`, `Subgroup.isClosed_of_isLocallyClosedAt`,
`AlgEquiv.ker_restrictNormalHom`, `IsAbelianGalois.sup`, `AddSubgroup.card_lt_of_lt`,
`Nat.pow_eq_sum_stirlingSecond_mul_descFactorial`) are included in `R2`.
-/
lemma int_sq_emod_four (a:ℤ):a ^ 2 % 4=a % 2:=by
  have h0:=Int.emod_nonneg a (by norm_num:(4:ℤ) ≠ 0)
  have h1:=Int.emod_lt_of_pos a (by norm_num:(0:ℤ) < 4)
  rw [sq,Int.mul_emod,show a % 2=(a % 4) % 2 by omega]
  interval_cases a % 4 <;> norm_num
public def _IsUnimodular_anchor:Prop:=True
namespace Module
public def IsUnimodular (R:Type*) [Semiring R] {M:Type*} [AddCommMonoid M] [Module R M] (w:M):Prop :=
  ∃ φ:M →ₗ[R] R,φ w=1
theorem IsUnimodular.exists_basis_zero_eq {M:Type*} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] (hr:Module.finrank ℤ M=2) {w:M}
    (hw:Module.IsUnimodular ℤ w):∃ b:Basis (Fin 2) ℤ M,b 0=w:=by
  obtain ⟨φ,hφ⟩:=hw
  let b0:Basis (Fin 2) ℤ M:=(Module.finBasis ℤ M).reindex (finCongr hr)
  let e:M ≃ₗ[ℤ] (Fin 2 -> ℤ):=b0.equivFun
  let ψ:(Fin 2 -> ℤ) →ₗ[ℤ] ℤ:=φ.comp e.symm.toLinearMap
  let w0:Fin 2 -> ℤ:=e w
  let u:ℤ:=ψ ![1,0]
  let v:ℤ:=ψ ![0,1]
  have hbez:w0 0*u+w0 1*v=1:=by
    have hdec:w0=w0 0 • ![1,0]+w0 1 • ![0,1]:=by funext i;fin_cases i <;> simp
    have h1:=congrArg ψ hdec
    have hψw:ψ w0=1:=by simp [ψ,w0,hφ]
    rw [hψw,map_add,map_smul,map_smul] at h1
    simpa [u,v,smul_eq_mul] using h1.symm
  let A:Matrix (Fin 2) (Fin 2) ℤ:=![![w0 0,-v],![w0 1,u]]
  let B:Matrix (Fin 2) (Fin 2) ℤ:=![![u,v],![-w0 1,w0 0]]
  have hAB:A*B=1:=by
    ext i j;fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply,Fin.sum_univ_two] <;> dsimp [A,B] <;> simp <;> linarith
  have hBA:B*A=1:=by
    ext i j;fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply,Fin.sum_univ_two] <;> dsimp [A,B] <;> simp <;> linarith
  let f:(Fin 2 -> ℤ) ≃ₗ[ℤ] (Fin 2 -> ℤ):=LinearEquiv.ofLinearMap A.mulVecLin B.mulVecLin
    (LinearMap.ext fun x => funext fun i => by change Matrix.mulVec A (Matrix.mulVec B x) i=x i;rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec])
    (LinearMap.ext fun x => funext fun i => by change Matrix.mulVec B (Matrix.mulVec A x) i=x i;rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec])
  refine ⟨(Pi.basisFun ℤ (Fin 2)).map (f.trans e.symm),?_⟩
  simp only [Module.Basis.map_apply,Pi.basisFun_apply,LinearEquiv.trans_apply]
  suffices f (Pi.single 0 1)=w0 by rw [this];exact e.symm_apply_apply w
  funext i;change Matrix.mulVec A (Pi.single 0 1) i=w0 i
  fin_cases i <;> simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
end Module
namespace Valued.toNormedField
theorem norm_eq_one_iff {L:Type*} [Field L] {Γ₀:Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [val:Valued L Γ₀] [hv:Valuation.RankOne val.v] {x:L}:‖x‖=1 <-> val.v x=1:=by
  rw [le_antisymm_iff,le_antisymm_iff,Valued.toNormedField.norm_le_one_iff,Valued.toNormedField.one_le_norm_iff]
end Valued.toNormedField
namespace NumberField.FinitePlace
open _root_.IsDedekindDomain
lemma equivHeightOneSpectrum_symm_apply_algebraMap
    {K L:Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.1.LiesOver v.1] (x:K) :
    NumberField.FinitePlace.equivHeightOneSpectrum.symm w (algebraMap K L x) =
      NumberField.FinitePlace.equivHeightOneSpectrum.symm v x ^
        (w.1.ramificationIdx (NumberField.RingOfIntegers K)*w.1.inertiaDeg (NumberField.RingOfIntegers K)):=by
  by_cases hx:x=0
  · rw [hx,map_zero,map_zero,map_zero,zero_pow]
    exact (mul_pos (w.asIdeal.ramificationIdx_pos (NumberField.RingOfIntegers K)) (w.asIdeal.inertiaDeg_pos (NumberField.RingOfIntegers K))).ne'
  simp_rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
    NumberField.FinitePlace.norm_embedding,NumberField.HeightOneSpectrum.adicAbv_def]
  rw [<- IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L v,map_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.1 w.1 v.ne_bot,
    WithZeroMulInt.toNNReal_neg_apply _ (by simpa),WithZeroMulInt.toNNReal_neg_apply _ (by simpa),
    <- Ideal.absNorm_pow_inertiaDeg v.1 w.1]
  simp only [Nat.cast_pow,NNReal.coe_zpow,NNReal.coe_pow,<- zpow_natCast,<- zpow_mul,Nat.cast_mul]
  exact congrArg (fun e:ℤ => ((Ideal.absNorm v.asIdeal:ℕ):ℝ) ^ e) (by ring)
end NumberField.FinitePlace
namespace NumberField.InfiniteAdeleRing
public noncomputable def ofCompletion {K:Type*} [Field K] (v:NumberField.InfinitePlace K) :
    v.Completion →* NumberField.InfiniteAdeleRing K :=
  letI:=Classical.decEq (NumberField.InfinitePlace K)
  MonoidHom.mulSingle (fun w:NumberField.InfinitePlace K => w.Completion) v
end NumberField.InfiniteAdeleRing
namespace IsDedekindDomain.FiniteAdeleRing
open scoped RestrictedProduct
public noncomputable def ofAdicCompletion {R:Type*} (K:Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (v:HeightOneSpectrum R) :
    v.adicCompletion K →* FiniteAdeleRing R K :=
  letI:=Classical.decEq (HeightOneSpectrum R)
  { toFun:=fun x => ⟨Pi.mulSingle v x,by
      have hfin:({v}:Set (HeightOneSpectrum R)).Finite:=Set.finite_singleton v
      have hcof:({v}ᶜ:Set (HeightOneSpectrum R)) ∈ Filter.cofinite:=by
        rw [Filter.mem_cofinite,compl_compl];exact hfin
      filter_upwards [hcof] with w hw
      have hwne:w ≠ v:=hw
      change Pi.mulSingle v x w ∈ w.adicCompletionIntegers K
      rw [Pi.mulSingle_eq_of_ne hwne];exact one_mem _⟩
    map_one':=Subtype.ext (funext fun w => by change Pi.mulSingle v (1:v.adicCompletion K) w=1;by_cases h:w=v <;> simp [h])
    map_mul':=fun x y => Subtype.ext (funext fun w => by
      change Pi.mulSingle v (x*y) w=Pi.mulSingle v x w*Pi.mulSingle v y w
      by_cases h:w=v
      · subst h;simp
      · simp [Pi.mulSingle_eq_of_ne h]) }
theorem hasFiniteMulSupport_valued {R K:Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (a:(FiniteAdeleRing R K)ˣ) :
    (fun v:HeightOneSpectrum R => Valued.v (a.1 v)).HasFiniteMulSupport:=by
  simp only [Function.HasFiniteMulSupport,Function.mulSupport,ne_eq]
  exact FiniteAdeleRing.unitsEquiv_finite_valued_eq_one _
end IsDedekindDomain.FiniteAdeleRing
namespace NumberField
open scoped NumberField NumberField.AdeleRing
open IsDedekindDomain
variable (R K:Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
namespace AdeleRing
public noncomputable def ofCompletion (v:InfinitePlace K):v.Completion →* 𝔸[R,K] :=
  .prod (InfiniteAdeleRing.ofCompletion v) 1
public noncomputable def ofAdicCompletion (v:HeightOneSpectrum R):v.adicCompletion K →* 𝔸[R,K] :=
  .prod 1 (FiniteAdeleRing.ofAdicCompletion K v)
end AdeleRing
public abbrev IdeleGroup:=𝔸[R,K]ˣ
namespace IdeleGroup
public noncomputable def unitEmbedding:Kˣ →* IdeleGroup R K :=
  Units.map (algebraMap K 𝔸[R,K]).toMonoidHom
public noncomputable def ofCompletion (v:InfinitePlace K):v.Completionˣ →* IdeleGroup R K :=
  Units.map (AdeleRing.ofCompletion R K v)
public noncomputable def ofAdicCompletion (v:HeightOneSpectrum R):(v.adicCompletion K)ˣ →* IdeleGroup R K :=
  Units.map (AdeleRing.ofAdicCompletion R K v)
public noncomputable abbrev principalSubgroup:Subgroup (IdeleGroup R K) :=
  (IdeleGroup.unitEmbedding R K).range
end IdeleGroup
public abbrev IdeleClassGroup:=IdeleGroup R K ⧸ IdeleGroup.principalSubgroup R K
namespace IdeleClassGroup
public noncomputable def ofCompletion (v:InfinitePlace K):v.Completionˣ →* IdeleClassGroup R K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R K)).comp (IdeleGroup.ofCompletion R K v)
public noncomputable def ofAdicCompletion (v:HeightOneSpectrum R):(v.adicCompletion K)ˣ →* IdeleClassGroup R K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup R K)).comp (IdeleGroup.ofAdicCompletion R K v)
@[simp] theorem ofCompletion_apply (v:InfinitePlace K) (x:v.Completionˣ) :
    ofCompletion R K v x=QuotientGroup.mk (IdeleGroup.ofCompletion R K v x):=rfl
@[simp] theorem ofAdicCompletion_apply (v:HeightOneSpectrum R) (x:(v.adicCompletion K)ˣ) :
    ofAdicCompletion R K v x=QuotientGroup.mk (IdeleGroup.ofAdicCompletion R K v x):=rfl
end IdeleClassGroup
end NumberField
namespace Submodule
public def prodEquiv {R M N:Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (p:Submodule R M) (q:Submodule R N) :
    (p.prod q:Submodule R (M × N)) ≃ₗ[R] p × q where
  toFun x:=(⟨x.1.1,x.2.1⟩,⟨x.1.2,x.2.2⟩)
  invFun y:=⟨(y.1.1,y.2.1),⟨y.1.2,y.2.2⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
end Submodule
namespace Subgroup
theorem isClosed_of_isLocallyClosedAt {G:Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H:Subgroup G) {g:G} (hg:g ∈ H)
    (h:∃ U ∈ nhds g,IsClosed (U ∩ (H:Set G))):IsClosed (H:Set G):=by
  rw [<- closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨U,hU,hcl⟩:=h
  let V:Set G:=(fun w:G => g*w) ⁻¹' interior U
  have hVo:IsOpen V:=isOpen_interior.preimage (continuous_const_mul g)
  have h1V:(1:G) ∈ V:=by change g*1 ∈ interior U;simpa using mem_interior_iff_mem_nhds.mpr hU
  let W:Set G:=V ∩ (Inv.inv ⁻¹' V)
  have hWo:IsOpen W:=hVo.inter (hVo.preimage continuous_inv)
  have h1W:(1:G) ∈ W:=⟨h1V,by change (1:G)⁻¹ ∈ V;simpa using h1V⟩
  have hxW:IsOpen ((fun w:G => x*w) '' W):=(Homeomorph.mulLeft x).isOpenMap W hWo
  obtain ⟨h0,⟨w,hwW,rfl⟩,hh0H⟩:=mem_closure_iff.mp hx _ hxW ⟨1,h1W,by simp⟩
  have hwinv:w⁻¹ ∈ V:=hwW.2
  have hO_mem:x ∈ (fun y:G => g*(x*w)⁻¹*y) ⁻¹' interior U:=by
    change g*(x*w)⁻¹*x ∈ interior U
    have heq:g*(x*w)⁻¹*x=g*w⁻¹:=by group
    rw [heq];exact hwinv
  have hOo:IsOpen ((fun y:G => g*(x*w)⁻¹*y) ⁻¹' interior U) :=
    isOpen_interior.preimage (continuous_const_mul _)
  have hScl:IsClosed ((fun y:G => g*(x*w)⁻¹*y) ⁻¹' (U ∩ (H:Set G))) :=
    hcl.preimage (continuous_const_mul _)
  have hxS:x ∈ (fun y:G => g*(x*w)⁻¹*y) ⁻¹' (U ∩ (H:Set G)):=by
    refine hScl.closure_subset_iff.mpr Set.Subset.rfl ?_
    rw [mem_closure_iff]
    intro O hO_open hxO
    obtain ⟨y,⟨hyO,hyO'⟩,hyH⟩:=mem_closure_iff.mp hx (O ∩ _) (hO_open.inter hOo) ⟨hxO,hO_mem⟩
    refine ⟨y,hyO,interior_subset hyO',?_⟩
    exact H.mul_mem (H.mul_mem hg (H.inv_mem hh0H)) hyH
  have hmemH:g*(x*w)⁻¹*x ∈ H:=hxS.2
  have heq:x=(x*w)*g⁻¹*(g*(x*w)⁻¹*x):=by group
  rw [heq];exact H.mul_mem (H.mul_mem hh0H (H.inv_mem hg)) hmemH
end Subgroup
namespace AlgEquiv
theorem ker_restrictNormalHom {F K₁:Type*} [Field F] [Field K₁] [Algebra F K₁]
    (L:Type*) [Field L] [Algebra F L] [Algebra L K₁] [IsScalarTower F L K₁] [Normal F L] :
    (AlgEquiv.restrictNormalHom (F:=F) (K₁:=K₁) L).ker =
      (IsScalarTower.toAlgHom F L K₁).fieldRange.fixingSubgroup:=by
  ext σ;simp only [MonoidHom.mem_ker,IntermediateField.mem_fixingSubgroup_iff,AlgHom.mem_fieldRange]
  constructor
  · rintro hσ _ ⟨x,rfl⟩
    have hσx:AlgEquiv.restrictNormalHom L σ x=x:=by rw [hσ];rfl
    have h2:algebraMap L K₁ (AlgEquiv.restrictNormalHom L σ x)=σ (algebraMap L K₁ x) :=
      AlgEquiv.restrictNormal_commutes σ L x
    rw [hσx] at h2;exact h2.symm
  · intro hσ;ext x;apply (algebraMap L K₁).injective
    have h1:algebraMap L K₁ (AlgEquiv.restrictNormalHom L σ x)=σ (algebraMap L K₁ x) :=
      AlgEquiv.restrictNormal_commutes σ L x
    rw [h1];exact hσ _ ⟨x,rfl⟩
end AlgEquiv
namespace IsAbelianGalois
theorem sup {F E:Type*} [Field F] [Field E] [Algebra F E]
    (L₁ L₂:IntermediateField F E) [IsAbelianGalois F L₁] [IsAbelianGalois F L₂] :
    IsAbelianGalois F ↥(L₁ ⊔ L₂):=by
  haveI:Normal F ↥(L₁ ⊔ L₂):=inferInstance
  haveI:Algebra.IsSeparable F ↥(L₁ ⊔ L₂):=inferInstance
  haveI:IsGalois F ↥(L₁ ⊔ L₂):={}
  have hcomm:∀ σ τ:↥(L₁ ⊔ L₂) ≃ₐ[F] ↥(L₁ ⊔ L₂),σ*τ=τ*σ:=fun σ τ => by
    letI:Algebra L₁ ↥(L₁ ⊔ L₂):=(IntermediateField.inclusion (show L₁ <= L₁ ⊔ L₂ from le_sup_left)).toAlgebra
    letI:Algebra L₂ ↥(L₁ ⊔ L₂):=(IntermediateField.inclusion (show L₂ <= L₁ ⊔ L₂ from le_sup_right)).toAlgebra
    haveI:IsScalarTower F L₁ ↥(L₁ ⊔ L₂):=IsScalarTower.of_algebraMap_eq' rfl
    haveI:IsScalarTower F L₂ ↥(L₁ ⊔ L₂):=IsScalarTower.of_algebraMap_eq' rfl
    let ρ:↥(L₁ ⊔ L₂) ≃ₐ[F] ↥(L₁ ⊔ L₂):=σ*τ*(τ*σ)⁻¹
    have hfix1:∀ x:L₁,ρ ⟨x.1,(le_sup_left:L₁ ≤ L₁ ⊔ L₂) x.2⟩=⟨x.1,(le_sup_left:L₁ ≤ L₁ ⊔ L₂) x.2⟩:=fun x => by
      have hc:(AlgEquiv.restrictNormalHom (F:=F) (K₁:=↥(L₁ ⊔ L₂)) L₁) ρ=1:=by
        let φ:=AlgEquiv.restrictNormalHom (F:=F) (K₁:=↥(L₁ ⊔ L₂)) L₁
        change φ (σ*τ*(τ*σ)⁻¹)=1
        rw [map_mul,map_mul,map_inv,map_mul,mul_inv_eq_one]
        exact (IsMulCommutative.is_comm (M:=L₁ ≃ₐ[F] L₁)).comm (φ σ) (φ τ)
      have h1:=AlgEquiv.restrictNormal_commutes ρ L₁ x
      change algebraMap L₁ ↥(L₁ ⊔ L₂) ((AlgEquiv.restrictNormalHom (F:=F) (K₁:=↥(L₁ ⊔ L₂)) L₁) ρ x)=ρ (algebraMap L₁ ↥(L₁ ⊔ L₂) x) at h1
      rw [hc,AlgEquiv.one_apply] at h1;exact h1.symm
    have hfix2:∀ y:L₂,ρ ⟨y.1,(le_sup_right:L₂ ≤ L₁ ⊔ L₂) y.2⟩=⟨y.1,(le_sup_right:L₂ ≤ L₁ ⊔ L₂) y.2⟩:=fun y => by
      have hc:(AlgEquiv.restrictNormalHom (F:=F) (K₁:=↥(L₁ ⊔ L₂)) L₂) ρ=1:=by
        let φ:=AlgEquiv.restrictNormalHom (F:=F) (K₁:=↥(L₁ ⊔ L₂)) L₂
        change φ (σ*τ*(τ*σ)⁻¹)=1
        rw [map_mul,map_mul,map_inv,map_mul,mul_inv_eq_one]
        exact (IsMulCommutative.is_comm (M:=L₂ ≃ₐ[F] L₂)).comm (φ σ) (φ τ)
      have h1:=AlgEquiv.restrictNormal_commutes ρ L₂ y
      change algebraMap L₂ ↥(L₁ ⊔ L₂) ((AlgEquiv.restrictNormalHom (F:=F) (K₁:=↥(L₁ ⊔ L₂)) L₂) ρ y)=ρ (algebraMap L₂ ↥(L₁ ⊔ L₂) y) at h1
      rw [hc,AlgEquiv.one_apply] at h1;exact h1.symm
    have hρ1:ρ=1:=by
      let S:IntermediateField F ↥(L₁ ⊔ L₂):=IntermediateField.fixedField (Subgroup.zpowers ρ)
      have hpow:∀ {u:↥(L₁ ⊔ L₂)},ρ u=u -> ∀ k:ℤ,(ρ ^ k) u=u:=fun {u} hu k => by
        induction k using Int.induction_on with
        | zero => rfl
        | succ n ih => rw [zpow_add_one,AlgEquiv.mul_apply,hu,ih]
        | pred n ih =>
          rw [zpow_sub_one,AlgEquiv.mul_apply]
          have hinv:ρ⁻¹ u=u:=by
            change ρ.symm u=u
            exact ρ.symm_apply_eq.mpr hu.symm
          rw [hinv,ih]
      have hsub:L₁ ⊔ L₂ <= S.map (IntermediateField.val (L₁ ⊔ L₂)):=sup_le
        (fun x hx => ⟨⟨x,(le_sup_left:L₁ <= L₁ ⊔ L₂) hx⟩,fun g => by
          obtain ⟨k,hk⟩:=g.2
          change g.1 ⟨x,_⟩=⟨x,_⟩
          rw [<- hk];exact hpow (hfix1 ⟨x,hx⟩) k,rfl⟩)
        (fun y hy => ⟨⟨y,(le_sup_right:L₂ <= L₁ ⊔ L₂) hy⟩,fun g => by
          obtain ⟨k,hk⟩:=g.2
          change g.1 ⟨y,_⟩=⟨y,_⟩
          rw [<- hk];exact hpow (hfix2 ⟨y,hy⟩) k,rfl⟩)
      ext z;obtain ⟨w,hw,hwe⟩:=hsub z.2
      have hwz:w=z:=Subtype.ext hwe
      exact congrArg Subtype.val (hwz ▸ hw ⟨ρ,⟨1,zpow_one ρ⟩⟩)
    exact mul_inv_eq_one.mp hρ1
  exact { toIsGalois:=inferInstance,toIsMulCommutative:=⟨⟨hcomm⟩⟩ }
end IsAbelianGalois
namespace AddSubgroup
theorem card_lt_of_lt {G:Type*} [AddGroup G] [Finite G] {H K:AddSubgroup G} (h:H < K) :
    Nat.card H < Nat.card K:=by
  have hss:(H:Set G) ⊂ (K:Set G):=h
  change Nat.card (H:Set G) < Nat.card (K:Set G)
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
  exact Set.ncard_lt_ncard hss (Set.toFinite _)
end AddSubgroup
namespace Nat
theorem pow_eq_sum_stirlingSecond_mul_descFactorial (n r:ℕ) :
    n ^ r=∑ j ∈ Finset.range (r+1),r.stirlingSecond j*n.descFactorial j:=by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep:∀ j:ℕ,n*n.descFactorial j=n.descFactorial (j+1)+j*n.descFactorial j:=fun j => by
      rw [Nat.descFactorial_succ];by_cases h:j <= n
      · rw [<- add_mul,Nat.sub_add_cancel h]
      · have hz:n.descFactorial j=0:=Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hz]
    have hS2:∑ k ∈ Finset.range (r+1),r.stirlingSecond (k+1)*((k+1)*n.descFactorial (k+1)) =
        ∑ k ∈ Finset.range (r+1),r.stirlingSecond k*(k*n.descFactorial k):=by
      calc ∑ k ∈ Finset.range (r+1),r.stirlingSecond (k+1)*((k+1)*n.descFactorial (k+1))
          = ∑ k ∈ Finset.range r,r.stirlingSecond (k+1)*((k+1)*n.descFactorial (k+1)):=by
              rw [Finset.sum_range_succ,Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self r),zero_mul,add_zero]
        _=∑ k ∈ Finset.range (r+1),r.stirlingSecond k*(k*n.descFactorial k):=by
              rw [Finset.sum_range_succ' (fun k => r.stirlingSecond k*(k*n.descFactorial k)) r];simp
    rw [pow_succ',ih,Finset.mul_sum]
    simp_rw [mul_left_comm n,hstep,mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => (r+1).stirlingSecond j*n.descFactorial j) (r+1)]
    simp only [Nat.stirlingSecond_succ_zero,zero_mul,add_zero,Nat.stirlingSecond_succ_succ]
    simp_rw [add_mul,Finset.sum_add_distrib]
    rw [<- hS2,add_comm _ (∑ x ∈ Finset.range (r+1),r.stirlingSecond x*n.descFactorial (x+1))];congr 1;rw [<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro k _;ring
end Nat
section -- SICs.FieldTheory.ComplexGalois
noncomputable section
namespace SIC
public abbrev ComplexGaloisAutomorphism:=ℂ ≃ₐ[ℚ] ℂ
public def SwitchesSqrt (g:ComplexGaloisAutomorphism) (Δ:ℤ):Prop :=
  g (Real.sqrt (Δ:ℝ))=-(Real.sqrt (Δ:ℝ):ℂ)
theorem map_eq_self_or_neg_of_sq_eq_ratCast (g:ComplexGaloisAutomorphism) {y:ℂ} {r:ℚ}
    (hy:y ^ 2=(r:ℂ)):g y=y \/ g y=-y:=by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [<- map_pow,hy,map_ratCast]
theorem norm_map_eq_of_sq_eq_ratCast (g:ComplexGaloisAutomorphism) {y:ℂ} {r:ℚ}
    (hy:y ^ 2=(r:ℂ)):‖g y‖=‖y‖:=by
  rcases map_eq_self_or_neg_of_sq_eq_ratCast g hy with h | h <;> simp [h]
theorem norm_eq_one_of_norm_pow_eq_one {x:ℂ} {m:ℕ} (hm:m ≠ 0) (h:‖x ^ m‖=1) :
    ‖x‖=1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hm).mp (by rwa [<- norm_pow])
theorem exp_two_pi_I_ratCast_pow_den (q:ℚ) :
    Complex.exp (2*Real.pi*Complex.I*(q:ℂ)) ^ q.den=1 :=
  (Complex.isPrimitiveRoot_exp_rat q).pow_eq_one
lemma exp_two_pi_I_eq_of_sub_intCast (a b:ℂ) (k:ℤ) (hab:a - b=(k:ℂ)) :
    Complex.exp (2*Real.pi*Complex.I*a)=Complex.exp (2*Real.pi*Complex.I*b):=by
  have ha:a=b+(k:ℂ):=by linear_combination hab
  rw [ha,mul_add,Complex.exp_add,
    show (2:ℂ)*Real.pi*Complex.I*(k:ℂ)=(k:ℂ)*(2*Real.pi*Complex.I) from
      by ring,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]
theorem exp_two_pi_I_ratCast_eq_one_iff (q:ℚ) :
    Complex.exp (2*Real.pi*Complex.I*(q:ℂ))=1 <-> ∃ n:ℤ,q=n:=by
  have hf:(2*(Real.pi:ℂ)*Complex.I) ≠ 0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have hc:(q:ℂ)=(n:ℂ):=mul_left_cancel₀ hf (by simpa only [mul_comm] using hn)
    exact_mod_cast hc
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    push_cast
    ring
theorem norm_map_exp_two_pi_I_ratCast (g:ComplexGaloisAutomorphism) (q:ℚ) :
    ‖g (Complex.exp (2*Real.pi*Complex.I*(q:ℂ)))‖=1:=by
  apply Complex.norm_eq_one_of_pow_eq_one (n:=q.den)
  · rw [<- map_pow,exp_two_pi_I_ratCast_pow_den,map_one]
  · exact q.den_ne_zero
end SIC
end
end
section -- SICs.FieldTheory.ComplexAutomorphisms
noncomputable section
namespace SIC
public def algEquivOfRingEquiv (g:ℂ ≃+* ℂ):ComplexGaloisAutomorphism :=
  g.toRatAlgEquiv
theorem exists_ringEquiv_extending (K:Type*) [Field K] [Algebra K ℂ] (σ:K ≃+* K) :
    ∃ g:ℂ ≃+* ℂ,∀ k:K,g (algebraMap K ℂ k)=algebraMap K ℂ (σ k):=by
  have:FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).mpr (algebraMap K ℂ).injective
  obtain ⟨s,hs⟩:=exists_isTranscendenceBasis K ℂ
  have:IsAlgClosure (Algebra.adjoin K (Set.range ((↑):s -> ℂ))) ℂ :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  set e:Algebra.adjoin K (Set.range ((↑):s -> ℂ)) ≃+*
      Algebra.adjoin K (Set.range ((↑):s -> ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv (↥s) σ).trans hs.1.aevalEquiv.toRingEquiv) with he
  have hbase:∀ k:K,
      e (algebraMap K (Algebra.adjoin K (Set.range ((↑):s -> ℂ))) k) =
        algebraMap K (Algebra.adjoin K (Set.range ((↑):s -> ℂ))) (σ k):=by
    intro k
    rw [he]
    simp only [RingEquiv.coe_trans,Function.comp_apply,AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes,MvPolynomial.algebraMap_eq,
      MvPolynomial.mapEquiv_apply,MvPolynomial.map_C,RingEquiv.coe_toRingHom]
    rw [<- MvPolynomial.algebraMap_eq,AlgEquiv.commutes]
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e,fun k => ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑):s -> ℂ))) ℂ k,
    IsAlgClosure.equivOfEquiv_algebraMap,hbase,
    <- IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑):s -> ℂ))) ℂ (σ k)]
theorem exists_algEquiv_extending (K:Type*) [Field K] [Algebra K ℂ] (σ:K ≃+* K) :
    ∃ g:ComplexGaloisAutomorphism,∀ k:K,g (algebraMap K ℂ k)=algebraMap K ℂ (σ k):=by
  obtain ⟨g,hg⟩:=exists_ringEquiv_extending K σ
  exact ⟨algEquivOfRingEquiv g,hg⟩
theorem exists_switchesSqrt {Δ:ℤ} (hΔ:0 < Δ) (hsq:¬ IsSquare Δ) :
    ∃ g:ComplexGaloisAutomorphism,SwitchesSqrt g Δ:=by
  let K:=QuadraticAlgebra ℚ (Δ:ℚ) 0
  haveI:Fact (∀ r:ℚ,r ^ 2 ≠ (Δ:ℚ)+0*r):=⟨fun r hr => hsq (Rat.isSquare_intCast_iff.mp ⟨r,by linarith⟩)⟩
  have:Fact (¬ IsSquare (Δ:ℚ)):=⟨fun h ↦ hsq (Rat.isSquare_intCast_iff.mp h)⟩
  have hroot:(Real.sqrt (Δ:ℝ):ℂ)*(Real.sqrt (Δ:ℝ):ℂ) =
      (Δ:ℚ) • (1:ℂ)+(0:ℚ) • (Real.sqrt (Δ:ℝ):ℂ):=by
    simp only [Algebra.smul_def,map_intCast,mul_one,<- sq]
    rw [<- Complex.ofReal_pow,Real.sq_sqrt (by exact_mod_cast hΔ.le)]
    simp
  let f:K →ₐ[ℚ] ℂ:=QuadraticAlgebra.lift ⟨(Real.sqrt (Δ:ℝ):ℂ),hroot⟩
  letI:Algebra K ℂ:=f.toRingHom.toAlgebra
  have hmap:algebraMap K ℂ (QuadraticAlgebra.omega:K) =
      (Real.sqrt (Δ:ℝ):ℂ):=by
    change f QuadraticAlgebra.omega=_
    change (QuadraticAlgebra.omega:K).re • (1:ℂ) +
      (QuadraticAlgebra.omega:K).im • (Real.sqrt (Δ:ℝ):ℂ)=_
    simp
  have hstar:starRingAut (QuadraticAlgebra.omega:K) =
      -(QuadraticAlgebra.omega:K):=by
    change star (QuadraticAlgebra.omega:K)=_
    ext <;> simp
  obtain ⟨g,hg⟩:=exists_algEquiv_extending K (starRingAut (R:=K))
  refine ⟨g,?_⟩
  have h:=hg (QuadraticAlgebra.omega:K)
  rw [hmap,hstar,map_neg,hmap] at h
  exact h
end SIC
end
end
section -- SICs.Quantum.RootsOfUnity
noncomputable section
namespace SIC
public def dbar (d:ℕ):ℕ:=if d % 2=1 then d else 2*d
lemma dvd_dbar (d:ℕ):d ∣ dbar d:=by
  rw [dbar]
  split_ifs <;> simp
lemma dbar_dvd_two_mul (d:ℕ):dbar d ∣ 2*d:=by
  rw [dbar]
  split_ifs
  · exact Dvd.intro 2 (Nat.mul_comm d 2)
  · exact dvd_rfl
lemma dbar_of_odd {d:ℕ} (hd:Odd d):dbar d=d:=by
  rw [dbar,if_pos (Nat.odd_iff.mp hd)]
lemma dbar_of_even {d:ℕ} (hd:Even d):dbar d=2*d:=by
  rw [dbar,if_neg (by simp [Nat.even_iff.mp hd])]
lemma dbar_ne_zero (d:ℕ) [NeZero d]:dbar d ≠ 0:=by
  have hd:=NeZero.ne d
  unfold dbar
  split <;> omega
public instance instNeZeroDbar (d:ℕ) [NeZero d]:NeZero (dbar d):=⟨dbar_ne_zero d⟩
public def standardRoot (d:ℕ) [_hd:NeZero d]:ℂ :=
  Complex.exp (2*Real.pi*Complex.I / (d:ℂ))
public def displacementPhase (d:ℕ) [_hd:NeZero d]:ℂ :=
  -(Complex.exp (Real.pi*Complex.I / (d:ℂ)))
lemma standardRoot_isPrimitiveRoot (d:ℕ) [NeZero d]:IsPrimitiveRoot (standardRoot d) d:=by
  rw [standardRoot]
  exact Complex.isPrimitiveRoot_exp d (NeZero.ne d)
lemma standardRoot_pow_d (d:ℕ) [NeZero d]:standardRoot d ^ d=1 :=
  (standardRoot_isPrimitiveRoot d).pow_eq_one
lemma standardRoot_pow_mod (d:ℕ) [NeZero d] (n:ℕ) :
    standardRoot d ^ (n % d)=standardRoot d ^ n :=
  pow_eq_pow_of_modEq (Nat.mod_modEq n d) (standardRoot_pow_d d)
@[simp] lemma displacementPhase_sq (d:ℕ) [NeZero d] :
    displacementPhase d ^ 2=standardRoot d:=by
  simp only [displacementPhase,standardRoot,neg_sq,<- Complex.exp_nat_mul]
  congr 1
  ring
lemma displacementPhase_pow_d (d:ℕ) [NeZero d] :
    displacementPhase d ^ d=(-1:ℂ) ^ (d+1):=by
  rw [displacementPhase,neg_pow,<- Complex.exp_nat_mul]
  rw [show (d:ℂ)*(Real.pi*Complex.I / (d:ℂ))=Real.pi*Complex.I by
    field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]]
  rw [Complex.exp_pi_mul_I,pow_succ]
lemma displacementPhase_eq_exp (d:ℕ) [NeZero d] :
    displacementPhase d=Complex.exp (Real.pi*Complex.I+Real.pi*Complex.I / d):=by
  rw [displacementPhase,neg_eq_neg_one_mul,<- Complex.exp_pi_mul_I,<- Complex.exp_add]
lemma displacementPhase_zpow_d_mul (d:ℕ) [NeZero d] (k:ℤ) :
    displacementPhase d ^ ((d:ℤ)*k)=(-1:ℂ) ^ (((d+1:ℕ):ℤ)*k):=by
  rw [_root_.zpow_mul,zpow_natCast,displacementPhase_pow_d,<- zpow_natCast,_root_.zpow_mul]
lemma displacementPhase_zpow_d_sq_mul (d:ℕ) [NeZero d] (k:ℤ) :
    displacementPhase d ^ ((d:ℤ)*((d:ℤ)*k))=1:=by
  rw [show (d:ℤ)*((d:ℤ)*k)=(d:ℤ)*((d:ℤ)*k) from rfl,displacementPhase_zpow_d_mul]
  refine Even.neg_one_zpow ?_
  have hd:Even ((d:ℤ)*((d:ℤ)+1)):=Int.even_mul_succ_self _
  obtain ⟨m,hm⟩:=hd
  refine ⟨m*k,?_⟩
  push_cast
  linear_combination k*hm
lemma displacementPhase_pow_two_d (d:ℕ) [NeZero d]:displacementPhase d ^ (2*d)=1:=by
  rw [pow_mul,displacementPhase_sq,standardRoot_pow_d]
lemma displacementPhase_pow_dbar (d:ℕ) [NeZero d]:displacementPhase d ^ dbar d=1:=by
  rw [dbar]
  split_ifs with hd
  · rw [displacementPhase_pow_d]
    exact (Nat.odd_iff.mpr hd).add_one.neg_one_pow
  · exact displacementPhase_pow_two_d d
lemma displacementPhase_isPrimitiveRoot (d:ℕ) [NeZero d] :
    IsPrimitiveRoot (displacementPhase d) (dbar d):=by
  rcases Nat.even_or_odd d with hd | hd
  · rw [dbar_of_even hd]
    have hd0:(d:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hcop:Nat.Coprime (d+1) (2*d):=by
      have h1:Nat.gcd (d+1) (2*d) ∣ d+1:=Nat.gcd_dvd_left _ _
      have h2:Nat.gcd (d+1) (2*d) ∣ 2*d:=Nat.gcd_dvd_right _ _
      have h3:Nat.gcd (d+1) (2*d) ∣ 2:=by
        have h:=Nat.dvd_sub (h1.mul_left 2) h2
        rwa [show 2*(d+1) - 2*d=2 by omega] at h
      obtain ⟨k,hk⟩:=hd
      rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h | h
      · exact h
      · exfalso;rw [h] at h1;omega
    have hxi:displacementPhase d =
        Complex.exp (2*(Real.pi:ℂ)*Complex.I / ((2*d:ℕ):ℂ)) ^ (d+1):=by
      rw [<- Complex.exp_nat_mul,displacementPhase,
        show ((d+1:ℕ):ℂ)*(2*(Real.pi:ℂ)*Complex.I / ((2*d:ℕ):ℂ)) =
          (Real.pi:ℂ)*Complex.I+(Real.pi:ℂ)*Complex.I / (d:ℂ) by
          push_cast;field_simp,
        Complex.exp_add,Complex.exp_pi_mul_I]
      ring
    rw [hxi]
    exact (Complex.isPrimitiveRoot_exp (2*d) (by simpa using NeZero.ne d)).pow_of_coprime _ hcop
  · rw [dbar_of_odd hd]
    obtain ⟨m,hm⟩:=hd
    have hxi:displacementPhase d=standardRoot d ^ (m+1):=by
      rw [<- displacementPhase_sq,<- pow_mul,show 2*(m+1)=d+1 by omega,
        pow_succ,displacementPhase_pow_d,
        (by exact ⟨m+1,by omega⟩:Even (d+1)).neg_one_pow,one_mul]
    have hcop:Nat.Coprime (m+1) d:=by
      refine Nat.dvd_one.mp ?_
      have h2:=Nat.dvd_sub ((Nat.gcd_dvd_left (m+1) d).mul_left 2)
        (Nat.gcd_dvd_right (m+1) d)
      rwa [show 2*(m+1) - d=1 by omega] at h2
    rw [hxi]
    exact (standardRoot_isPrimitiveRoot d).pow_of_coprime _ hcop
@[simp] lemma norm_standardRoot (d:ℕ) [NeZero d]:‖standardRoot d‖=1 :=
  (standardRoot_isPrimitiveRoot d).norm'_eq_one (NeZero.ne d)
@[simp] lemma norm_displacementPhase (d:ℕ) [NeZero d]:‖displacementPhase d‖=1 :=
  Complex.norm_eq_one_of_pow_eq_one (displacementPhase_pow_two_d d)
    (mul_ne_zero (by norm_num) (NeZero.ne d))
lemma displacementPhase_ne_zero (d:ℕ) [NeZero d]:displacementPhase d ≠ 0:=by
  simp [displacementPhase]
lemma standardRoot_ne_zero (d:ℕ) [NeZero d]:standardRoot d ≠ 0:=by
  rw [standardRoot]
  exact Complex.exp_ne_zero _
lemma standardRoot_zpow_eq_of_dvd_sub {d:ℕ} [NeZero d] {a b:ℤ}
    (h:(d:ℤ) ∣ a - b):standardRoot d ^ a=standardRoot d ^ b:=by
  obtain ⟨t,ht⟩:=h
  have hab:a=b+(d:ℤ)*t:=by linarith
  rw [hab,zpow_add₀ (standardRoot_ne_zero d),_root_.zpow_mul,zpow_natCast,standardRoot_pow_d,
    _root_.one_zpow,mul_one]
lemma displacementPhase_zpow_eq_one_of_dbar_dvd {d:ℕ} [NeZero d]
    {a:ℤ} (ha:(dbar d:ℤ) ∣ a):displacementPhase d ^ a=1:=by
  obtain ⟨k,rfl⟩:=ha
  rw [_root_.zpow_mul,zpow_natCast,displacementPhase_pow_dbar,one_zpow]
lemma displacementPhase_zpow_eq_of_dbar_dvd_sub {d:ℕ} [NeZero d] {a b:ℤ}
    (h:(dbar d:ℤ) ∣ a - b):displacementPhase d ^ a=displacementPhase d ^ b:=by
  obtain ⟨t,ht⟩:=h
  have hab:a=b+(dbar d:ℤ)*t:=by linarith
  rw [hab,zpow_add₀ (displacementPhase_ne_zero d),_root_.zpow_mul,zpow_natCast,
    displacementPhase_pow_dbar,
    _root_.one_zpow,mul_one]
lemma neg_one_zpow_mul_displacementPhase_zpow_eq (d:ℕ) [NeZero d] (sL sR aL aR c u:ℤ)
    (hs:sL=sR - (d+1:ℕ)*c)
    (ha:aL=aR+(d:ℕ)*u)
    (he:Even (((d+1:ℕ):ℤ)*(u - c))) :
    (-1:ℂ) ^ sL*displacementPhase d ^ aL =
      (-1:ℂ) ^ sR*displacementPhase d ^ aR:=by
  rw [hs,show sR - ((d+1:ℕ):ℤ)*c =
      sR+(-((d+1:ℕ):ℤ)*c) by ring,
    zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0),ha,
    zpow_add₀ (displacementPhase_ne_zero d),displacementPhase_zpow_d_mul]
  calc
    _=(-1:ℂ) ^ sR*displacementPhase d ^ aR *
        ((-1:ℂ) ^ (-((d+1:ℕ):ℤ)*c) *
          (-1:ℂ) ^ (((d+1:ℕ):ℤ)*u)):=by ring
    _=(-1:ℂ) ^ sR*displacementPhase d ^ aR *
        (-1:ℂ) ^ (((d+1:ℕ):ℤ)*(u - c)):=by
      rw [show ((d+1:ℕ):ℤ)*(u - c) =
        -((d+1:ℕ):ℤ)*c+((d+1:ℕ):ℤ)*u by ring,
        zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0)]
    _=_:=by rw [he.neg_one_zpow,mul_one]
public def omegaFin (d:ℕ) [NeZero d] (x:Fin d):ℂ :=
  standardRoot d ^ x.val
lemma standardRoot_pow_injective (d:ℕ) [NeZero d] :
    Function.Injective (fun i:Fin d => standardRoot d ^ i.val):=by
  intro i j h
  exact Fin.ext ((standardRoot_isPrimitiveRoot d).pow_inj i.isLt j.isLt h)
lemma omegaFin_add (d:ℕ) [NeZero d] (x y:Fin d) :
    omegaFin d (x+y)=omegaFin d x*omegaFin d y:=by
  unfold omegaFin
  rw [Fin.val_add,standardRoot_pow_mod,pow_add]
lemma omega_pow_mul_eq_omegaFin (d:ℕ) [NeZero d] (x y:Fin d) :
    standardRoot d ^ (x.val*y.val)=omegaFin d (x*y):=by
  unfold omegaFin
  rw [Fin.val_mul,standardRoot_pow_mod]
lemma omegaFin_neg (d:ℕ) [NeZero d] (x:Fin d) :
    omegaFin d (-x)=(omegaFin d x)⁻¹:=by
  apply eq_inv_of_mul_eq_one_right
  rw [<- omegaFin_add,add_neg_cancel]
  simp [omegaFin]
lemma omega_geom_sum (d:ℕ) [NeZero d] (n:Fin d) :
    ∑ j:Fin d,standardRoot d ^ (j.val*n.val) =
      if n=0 then (d:ℂ) else 0:=by
  split_ifs with h
  · subst n;simp
  · simp_rw [mul_comm _ n.val,pow_mul]
    rw [Fin.sum_univ_eq_sum_range,
      geom_sum_eq (by simpa using (standardRoot_pow_injective d).ne h),
      <- pow_mul,mul_comm n.val d,pow_mul,standardRoot_pow_d,
      one_pow,sub_self,zero_div]
lemma sum_omegaFin_mul (d:ℕ) [NeZero d] (x:Fin d) :
    ∑ y:Fin d,omegaFin d (y*x)=if x=0 then (d:ℂ) else 0:=by
  simpa only [<- omega_pow_mul_eq_omegaFin] using omega_geom_sum d x
end SIC
end
end
section -- SICs.Quantum.Characters
noncomputable section
namespace SIC
public def whCharacter (d:ℕ) [NeZero d]
    (p q:Fin d × Fin d):ℂ :=
  omegaFin d (p.2*q.1 - p.1*q.2)
@[simp]
lemma whCharacter_zero_left (d:ℕ) [NeZero d] (q:Fin d × Fin d) :
    whCharacter d 0 q=1:=by
  simp [whCharacter,omegaFin]
@[simp]
lemma whCharacter_zero_right (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    whCharacter d p 0=1:=by
  simp [whCharacter,omegaFin]
lemma whCharacter_add_left (d:ℕ) [NeZero d]
    (p q r:Fin d × Fin d) :
    whCharacter d (p+q) r =
      whCharacter d p r*whCharacter d q r:=by
  rw [whCharacter,whCharacter,whCharacter,<- omegaFin_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  apply (ZMod.finEquiv d).injective
  simp
  ring
lemma whCharacter_add_right (d:ℕ) [NeZero d]
    (p q r:Fin d × Fin d) :
    whCharacter d p (q+r) =
      whCharacter d p q*whCharacter d p r:=by
  rw [whCharacter,whCharacter,whCharacter,<- omegaFin_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  apply (ZMod.finEquiv d).injective
  simp
  ring
theorem sum_whCharacter (d:ℕ) [NeZero d] (q:Fin d × Fin d) :
    ∑ p:Fin d × Fin d,whCharacter d p q =
      if q=0 then (d:ℂ) ^ 2 else 0:=by
  rcases q with ⟨q₁,q₂⟩
  rw [Fintype.sum_prod_type]
  simp_rw [whCharacter,sub_eq_add_neg,omegaFin_add,<- mul_neg]
  calc
    (∑ p₁:Fin d,∑ p₂:Fin d,
        omegaFin d (p₂*q₁)*omegaFin d (p₁*-q₂)) =
        (∑ p₂:Fin d,omegaFin d (p₂*q₁)) *
          ∑ p₁:Fin d,omegaFin d (p₁*-q₂):=by
      simp_rw [<- Finset.sum_mul]
      rw [<- Finset.mul_sum]
    _=(if q₁=0 then (d:ℂ) else 0) *
          (if -q₂=0 then (d:ℂ) else 0):=by
      rw [sum_omegaFin_mul,sum_omegaFin_mul]
    _=if (q₁,q₂)=0 then (d:ℂ) ^ 2 else 0:=by
      by_cases hq₁:q₁=0 <;> by_cases hq₂:q₂=0 <;>
        simp [hq₁,hq₂,pow_two]
theorem sum_whCharacter_sub (d:ℕ) [NeZero d]
    (q r:Fin d × Fin d) :
    ∑ p:Fin d × Fin d,whCharacter d p (q - r) =
      if q=r then (d:ℂ) ^ 2 else 0:=by
  rw [sum_whCharacter]
  simp [sub_eq_zero]
lemma whCharacter_neg_left (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    whCharacter d (-p) q=(whCharacter d p q)⁻¹:=by
  apply eq_inv_of_mul_eq_one_right
  rw [<- whCharacter_add_left,add_neg_cancel,whCharacter_zero_left]
lemma whCharacter_neg_right (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    whCharacter d p (-q)=(whCharacter d p q)⁻¹:=by
  apply eq_inv_of_mul_eq_one_right
  rw [<- whCharacter_add_right,add_neg_cancel,whCharacter_zero_right]
lemma whCharacter_neg_swap (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    whCharacter d (-q) p=whCharacter d p q:=by
  simp only [whCharacter,Prod.fst_neg,Prod.snd_neg]
  congr 1
  apply (ZMod.finEquiv d).injective
  simp
  ring
theorem sum_whCharacter_right (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    ∑ k:Fin d × Fin d,whCharacter d p k =
      if p=0 then (d:ℂ) ^ 2 else 0:=by
  calc
    (∑ k:Fin d × Fin d,whCharacter d p k) =
        ∑ k:Fin d × Fin d,whCharacter d (-k) p:=by
      apply Finset.sum_congr rfl
      intro k _
      exact (whCharacter_neg_swap d p k).symm
    _=∑ k:Fin d × Fin d,whCharacter d k p:=by
      simpa using (Equiv.Perm.sum_comp (Equiv.neg (Fin d × Fin d)) Finset.univ
        (fun k => whCharacter d k p) (by simp))
    _=if p=0 then (d:ℂ) ^ 2 else 0:=sum_whCharacter d p
theorem sum_mul_whCharacter (d:ℕ) [NeZero d] (q r:Fin d × Fin d) :
    ∑ p:Fin d × Fin d,whCharacter d p q*whCharacter d (-p) r =
      if q=r then (d:ℂ) ^ 2 else 0:=by
  simp_rw [whCharacter_neg_left,<- whCharacter_neg_right,
    <- whCharacter_add_right]
  simpa only [sub_eq_add_neg] using sum_whCharacter_sub d q r
public def whFourierTransform (d:ℕ) [NeZero d]
    (f:Fin d × Fin d -> ℂ) (p:Fin d × Fin d):ℂ :=
  ∑ k:Fin d × Fin d,f k*whCharacter d p k
theorem whFourierTransform_inversion (d:ℕ) [NeZero d]
    (f:Fin d × Fin d -> ℂ) (q:Fin d × Fin d) :
    ∑ p:Fin d × Fin d,
        whFourierTransform d f p*whCharacter d (-p) q =
      (d:ℂ) ^ 2*f q:=by
  simp only [whFourierTransform]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,<- Finset.mul_sum]
  simp_rw [sum_mul_whCharacter]
  simp [eq_comm,mul_comm]
theorem whFourierTransform_injective (d:ℕ) [NeZero d] :
    Function.Injective (whFourierTransform d):=by
  intro f g hfg
  funext q
  have hf:=whFourierTransform_inversion d f q
  have hg:=whFourierTransform_inversion d g q
  rw [hfg] at hf
  have hscalar:(d:ℂ) ^ 2 ≠ 0:=by
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne d)
  exact (mul_left_cancel₀ hscalar) (hf.symm.trans hg)
theorem whFourierTransform_ite_zero (d:ℕ) [NeZero d]
    (a b:ℂ) (p:Fin d × Fin d) :
    whFourierTransform d (fun k => if k=0 then a else b) p =
      if p=0 then a+((d:ℂ) ^ 2 - 1)*b else a - b:=by
  classical
  unfold whFourierTransform
  calc
    (∑ k:Fin d × Fin d,(if k=0 then a else b)*whCharacter d p k) =
        ∑ k:Fin d × Fin d,
          ((if k=0 then a - b else 0)+b)*whCharacter d p k:=by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk:k=0 <;> simp [hk]
    _=(a - b)+b*∑ k:Fin d × Fin d,whCharacter d p k:=by
      simp_rw [add_mul,Finset.sum_add_distrib]
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        whCharacter_zero_right,mul_one,add_right_inj]
      rw [Finset.mul_sum]
    _=if p=0 then a+((d:ℂ) ^ 2 - 1)*b else a - b:=by
      rw [sum_whCharacter_right]
      by_cases hp:p=0 <;> simp [hp]
      ring
end SIC
end
end
section -- SICs.Quantum.WeylHeisenberg
noncomputable section
open Matrix
open scoped MatrixGroups
namespace SIC
public def shiftOperator (d:ℕ) [NeZero d]:Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  fun i j => if i=j+1 then 1 else 0
public def phaseOperator (d:ℕ) [NeZero d]:Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  Matrix.diagonal (fun j => standardRoot d ^ (j:ℕ))
public def displacementOperator (d:ℕ) [NeZero d] (p:Fin d × Fin d):Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  displacementPhase d ^ (p.1.val*p.2.val) •
    ((shiftOperator d) ^ p.1.val*(phaseOperator d) ^ p.2.val)
public def parityOperator (d:ℕ):Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  fun i j => if j=-i then 1 else 0
private lemma shiftOperator_pow_apply (d:ℕ) [NeZero d] (a:ℕ) (i j:Fin d) :
    (shiftOperator d ^ a) i j=if i.val=(j.val+a) % d then 1 else 0:=by
  induction a generalizing j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply,Nat.add_zero,Nat.mod_eq_of_lt j.isLt]
    congr 1
    exact propext Fin.ext_iff
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    simp only [shiftOperator]
    simp_rw [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [ih]
    congr 1
    have:(j+1:Fin d).val=(j.val+1) % d:=by simp [Fin.val_add]
    rw [this,Nat.mod_add_mod,Nat.add_assoc,Nat.add_comm 1 n]
private lemma shiftOperator_pow_apply_fin (d:ℕ) [NeZero d] (a i j:Fin d) :
    (shiftOperator d ^ a.val) i j=if i=j+a then 1 else 0:=by
  simpa [Fin.ext_iff,Fin.val_add] using shiftOperator_pow_apply d a.val i j
lemma shiftOperator_pow_d (d:ℕ) [NeZero d]:shiftOperator d ^ d=1:=by
  ext i j
  simp [shiftOperator_pow_apply,Matrix.one_apply,Nat.mod_eq_of_lt j.isLt,
    Fin.ext_iff]
private lemma phaseOperator_pow_eq_diagonal (d:ℕ) [NeZero d] (a:ℕ) :
    phaseOperator d ^ a=Matrix.diagonal (fun i => standardRoot d ^ (i.val*a)):=by
  simp [phaseOperator,Matrix.diagonal_pow,<- pow_mul]
lemma phaseOperator_pow_d (d:ℕ) [NeZero d]:phaseOperator d ^ d=1:=by
  ext i j
  simp [phaseOperator_pow_eq_diagonal,Matrix.diagonal_apply,Matrix.one_apply,mul_comm,
    pow_mul,standardRoot_pow_d]
lemma star_mul_self_of_norm_eq_one (z:ℂ) (hz:‖z‖=1):star z*z=1:=by
  simpa [Complex.star_def,hz] using Complex.conj_mul' z
@[simp] lemma displacementOperator_zero (d:ℕ) [NeZero d] :
    displacementOperator d ((0:Fin d),(0:Fin d))=1:=by
  simp [displacementOperator,phaseOperator]
@[simp] lemma displacementOperator_one_zero (d:ℕ) [NeZero d] :
    displacementOperator d ((1:Fin d),(0:Fin d))=shiftOperator d:=by
  simp only [displacementOperator,Fin.val_zero,mul_zero,pow_zero,one_smul,Matrix.mul_one,
    Fin.val_one']
  simpa using (pow_eq_pow_mod 1 (shiftOperator_pow_d d)).symm
@[simp] lemma displacementOperator_zero_one (d:ℕ) [NeZero d] :
    displacementOperator d ((0:Fin d),(1:Fin d))=phaseOperator d:=by
  simp only [displacementOperator,Fin.val_zero,zero_mul,pow_zero,one_smul,Matrix.one_mul,
    Fin.val_one']
  simpa using (pow_eq_pow_mod 1 (phaseOperator_pow_d d)).symm
lemma displacementOperator_apply_fin (d:ℕ) [NeZero d] (p:Fin d × Fin d) (i j:Fin d) :
    displacementOperator d p i j =
      if i=j+p.1
      then displacementPhase d ^ (p.1.val*p.2.val)*standardRoot d ^ (j.val*p.2.val)
      else 0:=by
  simp [displacementOperator,Matrix.mul_apply,phaseOperator_pow_eq_diagonal,
    shiftOperator_pow_apply_fin,Matrix.diagonal_apply,eq_comm]
lemma displacementOperator_mul_conjTranspose (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    displacementOperator d p*(displacementOperator d p).conjTranspose=1:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,displacementOperator_apply_fin]
  have hshift (a x:Fin d):a=x+p.1 <-> x=a - p.1:=by
    constructor
    · exact fun h => eq_sub_iff_add_eq.mpr h.symm
    · exact fun h => (eq_sub_iff_add_eq.mp h).symm
  simp_rw [hshift]
  by_cases h:i=j
  · subst j
    simpa [mul_comm] using star_mul_self_of_norm_eq_one
      (displacementPhase d ^ (p.1.val*p.2.val) *
        standardRoot d ^ ((i - p.1).val*p.2.val)) (by simp)
  · simp [h]
lemma conjTranspose_mul_displacementOperator (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    (displacementOperator d p).conjTranspose*displacementOperator d p=1 :=
  (Matrix.mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℂ rfl).mpr
    (displacementOperator_mul_conjTranspose d p)
public def displacementMulPhase (d:ℕ) [NeZero d] (p q:Fin d × Fin d):ℂ :=
  displacementPhase d ^ (p.1.val*p.2.val) *
    displacementPhase d ^ (q.1.val*q.2.val) *
    standardRoot d ^ ((p.2*q.1:Fin d).val) *
    (displacementPhase d ^ ((p.1+q.1).val*(p.2+q.2).val))⁻¹
private lemma displacementMulPhase_comm (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    displacementMulPhase d p q=whCharacter d p q*displacementMulPhase d q p:=by
  simp only [displacementMulPhase]
  change
    displacementPhase d ^ (p.1.val*p.2.val)*displacementPhase d ^ (q.1.val*q.2.val) *
          omegaFin d (p.2*q.1) *
          (displacementPhase d ^ ((p.1+q.1).val*(p.2+q.2).val))⁻¹ =
      whCharacter d p q *
        (displacementPhase d ^ (q.1.val*q.2.val)*displacementPhase d ^ (p.1.val*p.2.val) *
          omegaFin d (q.2*p.1) *
          (displacementPhase d ^ ((q.1+p.1).val*(q.2+p.2).val))⁻¹)
  simp only [whCharacter,sub_eq_add_neg,
    omegaFin_add,omegaFin_neg]
  have hω:omegaFin d (p.1*q.2) ≠ 0:=by
    simp [omegaFin,standardRoot]
  rw [mul_comm q.2 p.1,add_comm q.1 p.1,add_comm q.2 p.2]
  field_simp
lemma displacementOperator_mul_displacementOperator (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    displacementOperator d p*displacementOperator d q =
      displacementMulPhase d p q • displacementOperator d (p.1+q.1,p.2+q.2):=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,displacementOperator_apply_fin,
    ite_mul,zero_mul]
  rw [Finset.sum_eq_single (j+q.1)]
  · have hindex:j+q.1+p.1=j+(p.1+q.1):=by abel
    rw [hindex]
    by_cases h:i=j+(p.1+q.1)
    · rw [if_pos h,if_pos h]
      have hphase :
          displacementPhase d ^ (p.1.val*p.2.val) *
              (displacementPhase d ^ (q.1.val*q.2.val) *
                omegaFin d (j*p.2+(j*q.2+q.1*p.2))) =
            standardRoot d ^ (q.1*p.2:Fin d).val *
              (displacementPhase d ^ (p.1.val*p.2.val) *
                (displacementPhase d ^ (q.1.val*q.2.val)*omegaFin d (j*p.2+j*q.2))):=by
        rw [show standardRoot d ^ (q.1*p.2:Fin d).val =
          omegaFin d (q.1*p.2) from rfl]
        simp only [omegaFin_add]
        ring
      simpa [displacementMulPhase,omega_pow_mul_eq_omegaFin,displacementPhase_ne_zero,
        mul_assoc,mul_left_comm,mul_comm,omegaFin_add,mul_add,
        add_left_comm,add_comm] using hphase
    · rw [if_neg h,if_neg h,mul_zero]
  · intro b _ hb
    simp [hb]
  · simp
lemma displacementOperator_commutation (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    displacementOperator d p*displacementOperator d q =
      whCharacter d p q • (displacementOperator d q*displacementOperator d p):=by
  rw [displacementOperator_mul_displacementOperator,
    displacementOperator_mul_displacementOperator,displacementMulPhase_comm]
  simp [smul_smul,add_comm]
@[simp] lemma norm_displacementMulPhase (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    ‖displacementMulPhase d p q‖=1:=by
  simp [displacementMulPhase]
@[simp] lemma displacementMulPhase_ne_zero (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    displacementMulPhase d p q ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)
lemma displacementOperator_conjugation_comp (d:ℕ) [NeZero d]
    (p q:Fin d × Fin d) (M:Matrix (Fin (d)) (Fin (d)) (ℂ)) :
    displacementOperator d p *
        (displacementOperator d q*M*(displacementOperator d q).conjTranspose) *
        (displacementOperator d p).conjTranspose =
      displacementOperator d (p+q)*M*(displacementOperator d (p+q)).conjTranspose:=by
  simp only [Matrix.mul_assoc]
  rw [<- conjTranspose_mul (displacementOperator d p) (displacementOperator d q),
    <- Matrix.mul_assoc (displacementOperator d p) (displacementOperator d q),
    displacementOperator_mul_displacementOperator]
  simp only [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,star_mul_self_of_norm_eq_one _ (norm_displacementMulPhase d p q),
    one_smul]
  rfl
lemma conjTranspose_displacementOperator (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    (displacementOperator d p).conjTranspose =
      (displacementMulPhase d (-p) p)⁻¹ • displacementOperator d (-p):=by
  refine (left_inv_eq_right_inv ?_ (displacementOperator_mul_conjTranspose d p)).symm
  simp [displacementOperator_mul_displacementOperator,smul_smul]
theorem displacementOperator_conj_displacementOperator (d:ℕ) [NeZero d]
    (p k:Fin d × Fin d) :
    displacementOperator d p*displacementOperator d k *
        (displacementOperator d p).conjTranspose =
      whCharacter d p k • displacementOperator d k:=by
  rw [displacementOperator_commutation]
  simp only [smul_mul_assoc,Matrix.mul_assoc,displacementOperator_mul_conjTranspose,
    Matrix.mul_one]
private lemma parityOperator_conj_apply (d:ℕ)
    (M:Matrix (Fin (d)) (Fin (d)) (ℂ)) (i j:Fin d) :
    (parityOperator d*M*(parityOperator d).conjTranspose) i j=M (-i) (-j):=by
  simp [parityOperator,Matrix.mul_apply,Matrix.conjTranspose_apply]
public def displacementParityPhase (d:ℕ) [NeZero d] (p:Fin d × Fin d):ℂ :=
  displacementPhase d ^ (p.1.val*p.2.val) *
    (displacementPhase d ^ ((-p.1).val*(-p.2).val))⁻¹
lemma parityOperator_conjugates_displacementOperator (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    parityOperator d*displacementOperator d p*(parityOperator d).conjTranspose =
      displacementParityPhase d p • displacementOperator d (-p.1,-p.2):=by
  ext i j
  simp [parityOperator_conj_apply,displacementOperator_apply_fin,displacementParityPhase,
    neg_eq_iff_eq_neg,neg_add_rev,add_comm,omega_pow_mul_eq_omegaFin,neg_mul,mul_neg,
    mul_assoc,displacementPhase_ne_zero]
end SIC
end
end
section -- SICs.Quantum.DisplacementBasis
noncomputable section
open Matrix Module
open scoped MatrixGroups
namespace SIC
lemma trace_displacementOperator (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    (displacementOperator d p).trace=if p=0 then (d:ℂ) else 0:=by
  rcases p with ⟨p₁,p₂⟩
  by_cases hp₁:p₁=0 <;>
    simp [Matrix.trace,Matrix.diag,displacementOperator_apply_fin,hp₁,omega_geom_sum]
lemma displacementOperator_HS_orthogonal (d:ℕ) [NeZero d] (p q:Fin d × Fin d) :
    ((displacementOperator d p).conjTranspose*displacementOperator d q).trace =
      if p=q then (d:ℂ) else 0:=by
  rw [conjTranspose_displacementOperator,Matrix.smul_mul,
    displacementOperator_mul_displacementOperator,smul_smul,Matrix.trace_smul,
    trace_displacementOperator]
  rw [show (((-p).1+q.1,(-p).2+q.2):Fin d × Fin d)=-p+q from rfl]
  by_cases hpq:p=q <;> simp [hpq,neg_add_eq_zero]
theorem displacementOperator_linearIndependent (d:ℕ) [NeZero d] :
    LinearIndependent ℂ (displacementOperator d):=by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hp:=congrArg (fun M:Matrix (Fin (d)) (Fin (d)) (ℂ) =>
    ((displacementOperator d p).conjTranspose*M).trace) hc
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    displacementOperator_HS_orthogonal,mul_zero,Matrix.trace_zero] at hp
  have hp':c p*(d:ℂ)=0:=by
    simpa [eq_comm] using hp
  exact (mul_eq_zero.mp hp').resolve_right
    (show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d)
public noncomputable def displacementBasis (d:ℕ) [NeZero d] :
    Basis (Fin d × Fin d) ℂ (Matrix (Fin (d)) (Fin (d)) (ℂ)) :=
  basisOfLinearIndependentOfCardEqFinrank' (displacementOperator d)
    (displacementOperator_linearIndependent d) (by simp [Module.finrank_matrix])
@[simp]
lemma displacementBasis_apply (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    displacementBasis d p=displacementOperator d p:=by
  simp [displacementBasis]
lemma displacementBasis_repr (d:ℕ) [NeZero d]
    (M:Matrix (Fin (d)) (Fin (d)) (ℂ)) (p:Fin d × Fin d) :
    (displacementBasis d).repr M p =
      (d:ℂ)⁻¹*((displacementOperator d p).conjTranspose*M).trace:=by
  have hsum:=congrArg (fun N:Matrix (Fin (d)) (Fin (d)) (ℂ) =>
    ((displacementOperator d p).conjTranspose*N).trace) ((displacementBasis d).sum_repr M)
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    displacementBasis_apply,displacementOperator_HS_orthogonal] at hsum
  have hp:(displacementBasis d).repr M p*(d:ℂ) =
      ((displacementOperator d p).conjTranspose*M).trace:=by
    simpa [eq_comm] using hsum
  rw [<- hp]
  field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]
theorem displacementOperator_reconstruction (d:ℕ) [NeZero d]
    (M:Matrix (Fin (d)) (Fin (d)) (ℂ)) :
    M=∑ p:Fin d × Fin d,
      ((d:ℂ)⁻¹*((displacementOperator d p).conjTranspose*M).trace) •
        displacementOperator d p:=by
  calc
    M=∑ p:Fin d × Fin d,(displacementBasis d).repr M p • displacementOperator d p:=by
      simpa using ((displacementBasis d).sum_repr M).symm
    _=∑ p:Fin d × Fin d,
        ((d:ℂ)⁻¹*((displacementOperator d p).conjTranspose*M).trace) •
          displacementOperator d p:=by
      apply Finset.sum_congr rfl
      intro p _
      rw [displacementBasis_repr]
theorem displacementOperator_expansion (d:ℕ) [NeZero d]
    (M:Matrix (Fin (d)) (Fin (d)) (ℂ)) :
    M=∑ p:Fin d × Fin d,
      ((d:ℂ)⁻¹*(M*(displacementOperator d p).conjTranspose).trace) •
        displacementOperator d p:=by
  calc
    M=∑ p:Fin d × Fin d,
        ((d:ℂ)⁻¹*((displacementOperator d p).conjTranspose*M).trace) •
          displacementOperator d p :=
      displacementOperator_reconstruction d M
    _=∑ p:Fin d × Fin d,
        ((d:ℂ)⁻¹*(M*(displacementOperator d p).conjTranspose).trace) •
          displacementOperator d p:=by
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.trace_mul_comm]
theorem displacementOperator_conjugation_expansion (d:ℕ) [NeZero d]
    (M:Matrix (Fin (d)) (Fin (d)) (ℂ)) (p:Fin d × Fin d) :
    displacementOperator d p*M*(displacementOperator d p).conjTranspose =
      ∑ k:Fin d × Fin d,
        ((d:ℂ)⁻¹*(M*(displacementOperator d k).conjTranspose).trace *
          whCharacter d p k) • displacementOperator d k:=by
  calc
    displacementOperator d p*M*(displacementOperator d p).conjTranspose =
        displacementOperator d p *
          (∑ k:Fin d × Fin d,
            ((d:ℂ)⁻¹*(M*(displacementOperator d k).conjTranspose).trace) •
              displacementOperator d k) *
          (displacementOperator d p).conjTranspose:=by
      rw [<- displacementOperator_expansion d M]
    _=∑ k:Fin d × Fin d,
        ((d:ℂ)⁻¹*(M*(displacementOperator d k).conjTranspose).trace *
          whCharacter d p k) • displacementOperator d k:=by
      simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,smul_mul_assoc,
        displacementOperator_conj_displacementOperator,smul_smul]
private lemma trace_displacementOperator_mul_of_isHermitian (d:ℕ) [NeZero d]
    {M:Matrix (Fin (d)) (Fin (d)) (ℂ)} (hM:M.IsHermitian) (k:Fin d × Fin d) :
    (displacementOperator d k*M).trace =
      star (M*(displacementOperator d k).conjTranspose).trace:=by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hM.eq] using
    Matrix.trace_conjTranspose (M*(displacementOperator d k).conjTranspose)
theorem displacementOperator_conjugation_correlation (d:ℕ) [NeZero d]
    {M:Matrix (Fin (d)) (Fin (d)) (ℂ)} (hM:M.IsHermitian) (p:Fin d × Fin d) :
    ((displacementOperator d p*M*(displacementOperator d p).conjTranspose)*M).trace =
      (d:ℂ)⁻¹*∑ k:Fin d × Fin d,
        whCharacter d p k *
          (Complex.normSq (M*(displacementOperator d k).conjTranspose).trace:ℂ):=by
  rw [displacementOperator_conjugation_expansion]
  simp only [Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [trace_displacementOperator_mul_of_isHermitian d hM]
  change
    ((d:ℂ)⁻¹*(M*(displacementOperator d k).conjTranspose).trace*whCharacter d p k) *
        star (M*(displacementOperator d k).conjTranspose).trace =
      (d:ℂ)⁻¹ *
        (whCharacter d p k *
          (Complex.normSq (M*(displacementOperator d k).conjTranspose).trace:ℂ))
  have hnorm :
      star (M*(displacementOperator d k).conjTranspose).trace *
          (M*(displacementOperator d k).conjTranspose).trace =
        (Complex.normSq (M*(displacementOperator d k).conjTranspose).trace:ℂ):=by
    simpa only [Complex.star_def] using
      (Complex.normSq_eq_conj_mul_self
        (z:=(M*(displacementOperator d k).conjTranspose).trace)).symm
  calc
    (d:ℂ)⁻¹*(M*(displacementOperator d k).conjTranspose).trace*whCharacter d p k *
        star (M*(displacementOperator d k).conjTranspose).trace =
      (d:ℂ)⁻¹*(whCharacter d p k *
        (star (M*(displacementOperator d k).conjTranspose).trace *
          (M*(displacementOperator d k).conjTranspose).trace)):=by ring
    _=(d:ℂ)⁻¹*(whCharacter d p k *
        (Complex.normSq (M*(displacementOperator d k).conjTranspose).trace:ℂ)):=by
      rw [hnorm]
end SIC
end
end
section -- SICs.Quantum.PhaseSpace
noncomputable section
open scoped MatrixGroups
namespace SIC
public abbrev IntPhaseSpace:=Fin 2 -> ℤ
public abbrev PhaseSpaceMod (n:ℕ):=Fin 2 -> ZMod n
public def intPhaseSpaceMod (n:ℕ) (p:IntPhaseSpace):PhaseSpaceMod n :=
  fun i => (p i:ZMod n)
lemma intPhaseSpaceMod_neg (d:ℕ) (p:IntPhaseSpace) :
    intPhaseSpaceMod d (-p)=-(intPhaseSpaceMod d p):=by
  funext i
  simp [intPhaseSpaceMod]
lemma intPhaseSpaceMod_eq_zero_iff_dvd (d:ℕ) (p:IntPhaseSpace) :
    intPhaseSpaceMod d p=0 <-> (d:ℤ) ∣ p 0 /\ (d:ℤ) ∣ p 1:=by
  constructor
  · intro h
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      simpa only [intPhaseSpaceMod,Pi.zero_apply] using congrFun h 0
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      simpa only [intPhaseSpaceMod,Pi.zero_apply] using congrFun h 1
  · rintro ⟨h0,h1⟩
    funext i
    fin_cases i
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h0
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h1
lemma exists_eq_add_smul_of_intPhaseSpaceMod_eq (d:ℕ) {p p':IntPhaseSpace}
    (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    ∃ a:IntPhaseSpace,p'=p+(d:ℤ) • a:=by
  have hdvd:∀ i,(d:ℤ) ∣ p' i - p i:=fun i =>
    Int.ModEq.dvd ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h i)).symm
  refine ⟨fun i => (p' i - p i) / (d:ℤ),?_⟩
  funext i
  have hcancel:=Int.mul_ediv_cancel' (hdvd i)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith
public def canonicalIntPhaseSpaceRep (d:ℕ) (p:IntPhaseSpace):IntPhaseSpace :=
  fun i => p i % (d:ℤ)
lemma canonicalIntPhaseSpaceRep_nonneg {d:ℕ} (hd:0 < d) (p:IntPhaseSpace) (i:Fin 2) :
    0 <= canonicalIntPhaseSpaceRep d p i :=
  Int.emod_nonneg _ (by exact_mod_cast hd.ne')
lemma canonicalIntPhaseSpaceRep_lt {d:ℕ} (hd:0 < d) (p:IntPhaseSpace) (i:Fin 2) :
    canonicalIntPhaseSpaceRep d p i < (d:ℤ) :=
  Int.emod_lt_of_pos _ (by exact_mod_cast hd)
lemma canonicalIntPhaseSpaceRep_emod (d:ℕ) (p:IntPhaseSpace) (i:Fin 2) :
    canonicalIntPhaseSpaceRep d p i % (d:ℤ)=p i % (d:ℤ) :=
  Int.emod_emod_of_dvd _ dvd_rfl
lemma intPhaseSpaceMod_canonicalIntPhaseSpaceRep (d:ℕ) (p:IntPhaseSpace) :
    intPhaseSpaceMod d (canonicalIntPhaseSpaceRep d p)=intPhaseSpaceMod d p:=by
  funext i
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (canonicalIntPhaseSpaceRep_emod d p i)
lemma canonicalIntPhaseSpaceRep_eq_of_mod_eq (d:ℕ) {p p':IntPhaseSpace}
    (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    canonicalIntPhaseSpaceRep d p'=canonicalIntPhaseSpaceRep d p:=by
  funext i
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h i)
@[simp]
lemma canonicalIntPhaseSpaceRep_idem (d:ℕ) (p:IntPhaseSpace) :
    canonicalIntPhaseSpaceRep d (canonicalIntPhaseSpaceRep d p) =
      canonicalIntPhaseSpaceRep d p:=by
  funext i
  exact canonicalIntPhaseSpaceRep_emod d p i
public structure PhaseSpaceTransversal (d:ℕ) where
  repr:PhaseSpaceMod d -> IntPhaseSpace
  residue_repr:∀ q,intPhaseSpaceMod d (repr q)=q
public noncomputable def canonicalPhaseSpaceTransversal (d:ℕ) [NeZero d] :
    PhaseSpaceTransversal d where
  repr q i:=(q i).val
  residue_repr q:=by
    funext i
    simp [intPhaseSpaceMod]
@[simp]
lemma canonicalPhaseSpaceTransversal_repr_zero (d:ℕ) [NeZero d] :
    (canonicalPhaseSpaceTransversal d).repr 0=0:=by
  funext i
  simp [canonicalPhaseSpaceTransversal]
lemma canonicalPhaseSpaceTransversal_repr_mod (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    (canonicalPhaseSpaceTransversal d).repr (intPhaseSpaceMod d p) =
      canonicalIntPhaseSpaceRep d p:=by
  funext i
  change ((((p i:ZMod d)).val:ℕ):ℤ)=p i % (d:ℤ)
  rw [ZMod.val_intCast]
public def intToFin (d:ℕ) [NeZero d] (a:ℤ):Fin d :=
  (ZMod.finEquiv d).symm (a:ZMod d)
@[simp]
lemma intToFin_finVal (d:ℕ) [NeZero d] (a:Fin d) :
    intToFin d (a.val:ℤ)=a:=by
  apply (ZMod.finEquiv d).injective
  unfold intToFin
  rw [RingEquiv.apply_symm_apply,Int.cast_natCast]
  rw [<- ZMod.natCast_zmod_val ((ZMod.finEquiv d) a)]
  congr
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => rfl
lemma intToFin_eq_zero_iff (d:ℕ) [NeZero d] (a:ℤ) :
    intToFin d a=0 <-> (a:ZMod d)=0:=by
  constructor
  · intro h
    have:=congrArg (ZMod.finEquiv d) h
    simpa only [intToFin,RingEquiv.apply_symm_apply,map_zero] using this
  · intro h
    apply (ZMod.finEquiv d).injective
    simpa only [intToFin,RingEquiv.apply_symm_apply,map_zero]
@[simp]
lemma intToFin_cast (d:ℕ) [NeZero d] (a:ℤ) :
    ((intToFin d a).val:ZMod d)=(a:ZMod d):=by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (((a:ZMod (n+1)).val:ℕ):ZMod (n+1)) =
        (a:ZMod (n+1))
      exact ZMod.natCast_zmod_val (a:ZMod (n+1))
public def intPhaseSpaceToFin (d:ℕ) [NeZero d] (p:IntPhaseSpace):Fin d × Fin d :=
  (intToFin d (p 0),intToFin d (p 1))
public def finPhaseSpaceToInt {d:ℕ} (p:Fin d × Fin d):IntPhaseSpace :=
  ![(p.1.val:ℤ),(p.2.val:ℤ)]
@[simp]
lemma intPhaseSpaceToFin_finPhaseSpaceToInt (d:ℕ) [NeZero d]
    (p:Fin d × Fin d) :
    intPhaseSpaceToFin d (finPhaseSpaceToInt p)=p:=by
  ext <;> simp [intPhaseSpaceToFin,finPhaseSpaceToInt]
lemma intToFin_neg (d:ℕ) [NeZero d] (a:ℤ) :
    intToFin d (-a)=-(intToFin d a):=by
  unfold intToFin
  rw [Int.cast_neg,map_neg]
lemma intPhaseSpaceToFin_neg (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    intPhaseSpaceToFin d (-p) =
      (-(intPhaseSpaceToFin d p).1,-(intPhaseSpaceToFin d p).2):=by
  simp [intPhaseSpaceToFin,intToFin_neg]
lemma intPhaseSpaceToFin_eq_zero_iff (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    intPhaseSpaceToFin d p=0 <-> intPhaseSpaceMod d p=0:=by
  constructor
  · intro h
    funext i
    fin_cases i
    · have h₀:=congrArg Prod.fst h
      exact (intToFin_eq_zero_iff d (p 0)).mp (by
        simpa only [intPhaseSpaceToFin,Prod.fst_zero] using h₀)
    · have h₁:=congrArg Prod.snd h
      exact (intToFin_eq_zero_iff d (p 1)).mp (by
        simpa only [intPhaseSpaceToFin,Prod.snd_zero] using h₁)
  · intro h
    apply Prod.ext
    · apply (intToFin_eq_zero_iff d (p 0)).mpr
      have h₀:=congrFun h 0
      simpa only [intPhaseSpaceMod,Pi.zero_apply] using h₀
    · apply (intToFin_eq_zero_iff d (p 1)).mpr
      have h₁:=congrFun h 1
      simpa only [intPhaseSpaceMod,Pi.zero_apply] using h₁
lemma intPhaseSpaceMod_eq_of_intPhaseSpaceToFin_eq {d:ℕ} [NeZero d]
    {r:IntPhaseSpace} {p:Fin d × Fin d} (h:intPhaseSpaceToFin d r=p) :
    intPhaseSpaceMod d r=intPhaseSpaceMod d (finPhaseSpaceToInt p):=by
  subst h
  funext i
  fin_cases i <;>
    simp [intPhaseSpaceMod,finPhaseSpaceToInt,intPhaseSpaceToFin]
lemma intPhaseSpaceToFin_eq_of_mod_eq {d:ℕ} [NeZero d]
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    intPhaseSpaceToFin d p'=intPhaseSpaceToFin d p:=by
  apply Prod.ext
  · apply (ZMod.finEquiv d).injective
    simpa only [intPhaseSpaceToFin,intToFin,RingEquiv.apply_symm_apply,
      intPhaseSpaceMod] using congrFun h 0
  · apply (ZMod.finEquiv d).injective
    simpa only [intPhaseSpaceToFin,intToFin,RingEquiv.apply_symm_apply,
      intPhaseSpaceMod] using congrFun h 1
public def negRes (d:ℕ) (x:ℤ):ℤ:=(-x) % (d:ℤ)
lemma negRes_zero (d:ℕ):negRes d 0=0:=by simp [negRes]
lemma negRes_eq_sub {d:ℕ} (x:ℤ) (hx0:0 < x) (hxd:x < (d:ℤ)) :
    negRes d x=(d:ℤ) - x:=by
  unfold negRes
  rw [Int.neg_emod]
  have hnd:¬ (d:ℤ) ∣ x:=fun h ↦ absurd (Int.le_of_dvd hx0 h) (by omega)
  rw [if_neg hnd,Int.emod_eq_of_lt hx0.le hxd]
  simp
public def intSymplecticForm (p q:IntPhaseSpace):ℤ :=
  p 1*q 0 - p 0*q 1
theorem intSymplecticForm_matrix_mulVec
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (p q:IntPhaseSpace) :
    intSymplecticForm (Matrix.mulVec G p) (Matrix.mulVec G q) =
      G.det*intSymplecticForm p q:=by
  simp only [intSymplecticForm,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring
lemma intPhaseSpaceMod_matrix_mulVec (d:ℕ) (G:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (p:IntPhaseSpace) :
    intPhaseSpaceMod d (Matrix.mulVec G p) =
      Matrix.mulVec (G.map (Int.castRingHom (ZMod d))) (intPhaseSpaceMod d p):=by
  funext i
  exact (Int.castRingHom (ZMod d)).map_mulVec G p i
theorem intPhaseSpaceMod_eq_of_dbar_eq {d:ℕ} {p p':IntPhaseSpace}
    (h:intPhaseSpaceMod (dbar d) p'=intPhaseSpaceMod (dbar d) p) :
    intPhaseSpaceMod d p'=intPhaseSpaceMod d p:=by
  funext i
  rw [<- sub_eq_zero]
  change (p' i:ZMod d) - (p i:ZMod d)=0
  rw [<- Int.cast_sub]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2
  have hdvd:(d:ℤ) ∣ (dbar d:ℤ):=by
    exact_mod_cast dvd_dbar d
  apply dvd_trans hdvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (dbar d)).1
  rw [Int.cast_sub]
  have hi:=congrFun h i
  simpa only [intPhaseSpaceMod,sub_eq_zero] using hi
theorem intPhaseSpaceMod_matrix_mulVec_eq {d:ℕ}
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) {p p':IntPhaseSpace}
    (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    intPhaseSpaceMod d (Matrix.mulVec G p') =
      intPhaseSpaceMod d (Matrix.mulVec G p):=by
  rw [intPhaseSpaceMod_matrix_mulVec,intPhaseSpaceMod_matrix_mulVec,h]
theorem mulVec_map_intCast_injective {d:ℕ} {G:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    (hG:IsCoprime G.det (d:ℤ)) :
    Function.Injective (G.map (Int.castRingHom (ZMod d))).mulVec:=by
  have hdet:IsUnit (G.map (Int.castRingHom (ZMod d))).det:=by
    change IsUnit ((Int.castRingHom (ZMod d)).mapMatrix G).det
    rw [<- (Int.castRingHom (ZMod d)).map_det]
    exact (ZMod.coe_int_isUnit_iff_isCoprime G.det d).mpr hG.symm
  exact Matrix.mulVec_injective_of_isUnit
    ((G.map (Int.castRingHom (ZMod d))).isUnit_iff_isUnit_det.mpr hdet)
theorem isCoprime_of_isCoprime_dbar {d:ℕ} {a:ℤ} (h:IsCoprime a (dbar d:ℤ)) :
    IsCoprime a (d:ℤ) :=
  h.of_isCoprime_of_dvd_right (by exact_mod_cast dvd_dbar d)
theorem intPhaseSpaceMod_matrix_mulVec_ne_zero {d:ℕ}
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (dbar d:ℤ))
    {p:IntPhaseSpace} (hp:intPhaseSpaceMod d p ≠ 0) :
    intPhaseSpaceMod d (Matrix.mulVec G p) ≠ 0:=by
  intro hzero
  apply hp
  apply mulVec_map_intCast_injective (isCoprime_of_isCoprime_dbar hG)
  rw [Matrix.mulVec_zero,<- intPhaseSpaceMod_matrix_mulVec]
  exact hzero
public noncomputable def phaseSpaceModMulVecEquiv {d:ℕ} [NeZero d] (G:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (hG:IsCoprime G.det (d:ℤ)):PhaseSpaceMod d ≃ PhaseSpaceMod d :=
  Equiv.ofBijective (G.map (Int.castRingHom (ZMod d))).mulVec
    (Finite.injective_iff_bijective.mp (mulVec_map_intCast_injective hG))
lemma phaseSpaceModMulVecEquiv_apply {d:ℕ} [NeZero d] (G:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (hG:IsCoprime G.det (d:ℤ)) (q:PhaseSpaceMod d) :
    phaseSpaceModMulVecEquiv G hG q=(G.map (Int.castRingHom (ZMod d))).mulVec q :=
  rfl
lemma intPhaseSpaceMod_mulVec_eq_mulVecEquiv {d:ℕ} [NeZero d]
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (d:ℤ)) (p:IntPhaseSpace) :
    intPhaseSpaceMod d (Matrix.mulVec G p) =
      phaseSpaceModMulVecEquiv G hG (intPhaseSpaceMod d p) :=
  intPhaseSpaceMod_matrix_mulVec d G p
@[simp]
lemma phaseSpaceModMulVecEquiv_eq_zero_iff {d:ℕ} [NeZero d] (G:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (hG:IsCoprime G.det (d:ℤ)) {q:PhaseSpaceMod d} :
    phaseSpaceModMulVecEquiv G hG q=0 <-> q=0:=by
  have h0:phaseSpaceModMulVecEquiv G hG 0=0:=by
    rw [phaseSpaceModMulVecEquiv_apply,Matrix.mulVec_zero]
  exact ⟨fun h => (phaseSpaceModMulVecEquiv G hG).injective (h.trans h0.symm),
    fun h => h ▸ h0⟩
public noncomputable def PhaseSpaceTransversal.map {d:ℕ} [NeZero d] (I:PhaseSpaceTransversal d)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (d:ℤ)):PhaseSpaceTransversal d where
  repr q:=Matrix.mulVec G (I.repr ((phaseSpaceModMulVecEquiv G hG).symm q))
  residue_repr q:=by
    rw [intPhaseSpaceMod_mulVec_eq_mulVecEquiv G hG,I.residue_repr,
      Equiv.apply_symm_apply]
lemma PhaseSpaceTransversal.map_repr_apply {d:ℕ} [NeZero d] (I:PhaseSpaceTransversal d)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (d:ℤ)) (q:PhaseSpaceMod d) :
    (I.map G hG).repr (phaseSpaceModMulVecEquiv G hG q)=Matrix.mulVec G (I.repr q):=by
  simp only [PhaseSpaceTransversal.map,Equiv.symm_apply_apply]
lemma PhaseSpaceTransversal.map_repr_zero {d:ℕ} [NeZero d] (I:PhaseSpaceTransversal d)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (d:ℤ)) (hI0:I.repr 0=0) :
    (I.map G hG).repr 0=0:=by
  have h:=I.map_repr_apply G hG 0
  rw [phaseSpaceModMulVecEquiv_apply G hG 0,Matrix.mulVec_zero,hI0,Matrix.mulVec_zero] at h
  exact h
theorem PhaseSpaceTransversal.sum_ite_map_repr {A:Type*} [AddCommMonoid A] {d:ℕ} [NeZero d]
    (I:PhaseSpaceTransversal d) (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (d:ℤ))
    (F:IntPhaseSpace -> A) (p:PhaseSpaceMod d) :
    (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else F (Matrix.mulVec G (I.repr q))) =
      ∑ q:PhaseSpaceMod d,if q=0 \/ q=phaseSpaceModMulVecEquiv G hG p then 0 else
        F ((I.map G hG).repr q):=by
  conv_rhs => rw [<- Equiv.sum_comp (phaseSpaceModMulVecEquiv G hG)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [phaseSpaceModMulVecEquiv_eq_zero_iff,
    (phaseSpaceModMulVecEquiv G hG).injective.eq_iff,PhaseSpaceTransversal.map_repr_apply]
lemma dvd_intSymplecticForm_of_mod_eq {d:ℕ}
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    (d:ℤ) ∣ intSymplecticForm p' p:=by
  obtain ⟨q,rfl⟩:=exists_eq_add_smul_of_intPhaseSpaceMod_eq d h
  refine ⟨q 1*p 0 - q 0*p 1,?_⟩
  simp only [intSymplecticForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
end SIC
end
end
section -- SICs.Quantum.Projectors
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {d:ℕ}
public structure IsHProjector (P:Matrix (Fin (d)) (Fin (d)) (ℂ)):Prop where
  hermitian:P.IsHermitian
  idempotent:P ^ 2=P
public structure IsRankRHProjector (r:ℕ) (P:Matrix (Fin (d)) (Fin (d)) (ℂ)):Prop where
  isHProjector:IsHProjector P
  rank_eq:P.rank=r
public def IsPHermitian (M:Matrix (Fin (d)) (Fin (d)) (ℂ)):Prop :=
  M.conjTranspose=parityOperator d*M*(parityOperator d).conjTranspose
lemma trace_eq_rank_of_idempotent (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hP:P ^ 2=P) :
    P.trace=(P.rank:ℂ):=by
  have hP':IsIdempotentElem P.toLin':=by
    change P.toLin'.comp P.toLin'=P.toLin'
    rw [<- Matrix.toLin'_mul,<- sq,hP]
  have hproj:LinearMap.IsProj (LinearMap.range P.toLin') P.toLin' :=
    LinearMap.IsIdempotentElem.isProj_range P.toLin' hP'
  rw [<- Matrix.trace_toLin'_eq P,hproj.trace]
  have hrank :=
    P.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
  rw [Matrix.toLin_eq_toLin'] at hrank
  exact_mod_cast hrank.symm
lemma IsRankRHProjector.trace_eq {r:ℕ} {P:Matrix (Fin (d)) (Fin (d)) (ℂ)}
    (hP:IsRankRHProjector r P):P.trace=(r:ℂ):=by
  rw [trace_eq_rank_of_idempotent P hP.isHProjector.idempotent,hP.rank_eq]
lemma IsPHermitian.smul {M:Matrix (Fin (d)) (Fin (d)) (ℂ)}
    (hM:IsPHermitian M) {c:ℂ} (hc:IsSelfAdjoint c) :
    IsPHermitian (c • M):=by
  unfold IsPHermitian at hM ⊢
  rw [Matrix.conjTranspose_smul,hc.star_eq,hM,
    Matrix.mul_smul,Matrix.smul_mul]
lemma matrix_fin_one_eq_trace_smul_one (A:Matrix (Fin (1)) (Fin (1)) (ℂ)) :
    A=A.trace • (1:Matrix (Fin (1)) (Fin (1)) (ℂ)):=by
  ext i j
  simp [Matrix.trace_fin_one,Subsingleton.elim i 0,Subsingleton.elim j 0]
end SIC
end
end
section -- SICs.Quantum.IntegerDisplacement
noncomputable section
open scoped MatrixGroups
namespace SIC
public noncomputable def integerDisplacement (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  let q:=intPhaseSpaceToFin d p
  (displacementPhase d) ^ (p 0*p 1 - (q.1.val:ℤ)*q.2.val) • displacementOperator d q
lemma integerDisplacement_eq_smul (d:ℕ) [NeZero d] (p:IntPhaseSpace) (a b:ℕ)
    (ha:((a:ℕ):ZMod d)=((p 0:ℤ):ZMod d))
    (hb:((b:ℕ):ZMod d)=((p 1:ℤ):ZMod d)) :
    integerDisplacement d p =
      displacementPhase d ^ (p 0*p 1) • (shiftOperator d ^ a*phaseOperator d ^ b):=by
  have hxi:displacementPhase d ≠ 0:=by simp [displacementPhase]
  have hX:shiftOperator d ^ (intToFin d (p 0)).val=shiftOperator d ^ a :=
    pow_eq_pow_of_modEq
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [intToFin_cast,<- ha])) (shiftOperator_pow_d d)
  have hZ:phaseOperator d ^ (intToFin d (p 1)).val=phaseOperator d ^ b :=
    pow_eq_pow_of_modEq
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [intToFin_cast,<- hb])) (phaseOperator_pow_d d)
  simp only [integerDisplacement,intPhaseSpaceToFin,displacementOperator]
  rw [hX,hZ,smul_smul,<- zpow_natCast (displacementPhase d) _,<- zpow_add₀ hxi]
  congr 2
  push_cast
  ring
@[simp]
lemma integerDisplacement_finPhaseSpaceToInt (d:ℕ) [NeZero d]
    (p:Fin d × Fin d) :
    integerDisplacement d (finPhaseSpaceToInt p)=displacementOperator d p:=by
  simp only [integerDisplacement]
  rw [intPhaseSpaceToFin_finPhaseSpaceToInt]
  simp [finPhaseSpaceToInt]
@[simp]
lemma integerDisplacement_zero (d:ℕ) [NeZero d] :
    integerDisplacement d 0=(1:Matrix (Fin (d)) (Fin (d)) (ℂ)):=by
  simp [integerDisplacement,intPhaseSpaceToFin,intToFin]
lemma trace_integerDisplacement_of_mod_ne_zero (d:ℕ) [NeZero d]
    (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p ≠ 0) :
    (integerDisplacement d p).trace=0:=by
  simp only [integerDisplacement,Matrix.trace_smul]
  rw [trace_displacementOperator]
  rw [if_neg]
  · simp
  · rwa [intPhaseSpaceToFin_eq_zero_iff]
private lemma D_adjoint_phase_eq_parity_phase (d:ℕ) [NeZero d]
    (p:Fin d × Fin d) :
    (displacementMulPhase d (-p) p)⁻¹=displacementParityPhase d p:=by
  have hneg :
      (standardRoot d ^ ((-p.2)*p.1:Fin d).val)⁻¹ =
        standardRoot d ^ (p.1.val*p.2.val):=by
    rw [show (-p.2)*p.1=-(p.1*p.2) by simp [mul_comm]]
    change (omegaFin d (-(p.1*p.2)))⁻¹=_
    rw [omegaFin_neg,inv_inv,<- omega_pow_mul_eq_omegaFin]
  have hxi :
      standardRoot d ^ (p.1.val*p.2.val) =
        displacementPhase d ^ (p.1.val*p.2.val)*displacementPhase d ^ (p.1.val*p.2.val):=by
    rw [<- mul_pow,<- pow_two,displacementPhase_sq]
  simp only [displacementMulPhase,displacementParityPhase,Prod.fst_neg,Prod.snd_neg,
    neg_add_cancel,Fin.val_zero,zero_mul,pow_zero,inv_one,mul_one,mul_inv_rev]
  rw [hneg,hxi]
  have hx:displacementPhase d ^ (p.1.val*p.2.val) ≠ 0:=pow_ne_zero _ (by
    simpa only [ne_eq,displacementPhase] using neg_ne_zero.mpr (Complex.exp_ne_zero _))
  field_simp
private lemma displacementOperator_isPHermitian (d:ℕ) [NeZero d] (p:Fin d × Fin d) :
    IsPHermitian (displacementOperator d p):=by
  unfold IsPHermitian
  rw [conjTranspose_displacementOperator,parityOperator_conjugates_displacementOperator,
    D_adjoint_phase_eq_parity_phase]
  rfl
private lemma integerDisplacement_phase_dvd {d:ℕ} [NeZero d]
    (p:IntPhaseSpace) :
    (d:ℤ) ∣ p 0*p 1 -
      ((intPhaseSpaceToFin d p).1.val:ℤ) *
        (intPhaseSpaceToFin d p).2.val:=by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul]
  simp only [Int.cast_natCast]
  change (p 0:ZMod d)*(p 1:ZMod d) -
    ((intToFin d (p 0)).val:ZMod d) *
      ((intToFin d (p 1)).val:ZMod d)=0
  rw [intToFin_cast,intToFin_cast]
  ring
private lemma displacementPhase_pow_d_isSelfAdjoint (d:ℕ) [NeZero d] :
    IsSelfAdjoint (displacementPhase d ^ d):=by
  have hsq:(displacementPhase d ^ d) ^ 2=1:=by
    rw [<- pow_mul,show d*2=2*d by omega,displacementPhase_pow_two_d]
  rcases sq_eq_one_iff.mp hsq with h | h
  · rw [h]
    exact IsSelfAdjoint.one ℂ
  · rw [h]
    exact (IsSelfAdjoint.one ℂ).neg
private lemma integerDisplacement_phase_isSelfAdjoint {d:ℕ} [NeZero d]
    (p:IntPhaseSpace) :
    IsSelfAdjoint
      ((displacementPhase d) ^ (p 0*p 1 -
        ((intPhaseSpaceToFin d p).1.val:ℤ) *
          (intPhaseSpaceToFin d p).2.val)):=by
  rcases integerDisplacement_phase_dvd (d:=d) p with ⟨k,hk⟩
  rw [hk,zpow_mul,zpow_natCast]
  exact (displacementPhase_pow_d_isSelfAdjoint d).zpow₀ k
lemma integerDisplacement_isPHermitian (d:ℕ) [NeZero d]
    (p:IntPhaseSpace):IsPHermitian (integerDisplacement d p):=by
  unfold integerDisplacement
  exact (displacementOperator_isPHermitian d (intPhaseSpaceToFin d p)).smul
    (integerDisplacement_phase_isSelfAdjoint p)
theorem conjTranspose_integerDisplacement (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    (integerDisplacement d p).conjTranspose=integerDisplacement d (-p):=by
  have hxi:displacementPhase d ≠ 0:=by simp [displacementPhase]
  have h:(integerDisplacement d p).conjTranspose =
      parityOperator d*integerDisplacement d p*(parityOperator d).conjTranspose :=
    integerDisplacement_isPHermitian d p
  rw [h,integerDisplacement,Matrix.mul_smul,Matrix.smul_mul,
    parityOperator_conjugates_displacementOperator,
    integerDisplacement,intPhaseSpaceToFin_neg,smul_smul]
  congr 1
  simp only [displacementParityPhase]
  rw [<- zpow_natCast (displacementPhase d)
      ((intPhaseSpaceToFin d p).1.val*(intPhaseSpaceToFin d p).2.val),
    <- zpow_natCast (displacementPhase d)
      ((-(intPhaseSpaceToFin d p).1).val*(-(intPhaseSpaceToFin d p).2).val),
    <- zpow_neg,<- zpow_add₀ hxi,<- zpow_add₀ hxi]
  congr 1
  simp only [Pi.neg_apply]
  push_cast
  ring
lemma integerDisplacement_mul (d:ℕ) [NeZero d] (p q:IntPhaseSpace) :
    integerDisplacement d p*integerDisplacement d q =
      (displacementPhase d) ^ intSymplecticForm p q • integerDisplacement d (p+q):=by
  let P:=intPhaseSpaceToFin d p
  let Q:=intPhaseSpaceToFin d q
  have hfin:intPhaseSpaceToFin d (p+q)=(P.1+Q.1,P.2+Q.2):=by
    apply Prod.ext
    · apply (ZMod.finEquiv d).injective
      simp [P,Q,intPhaseSpaceToFin,intToFin]
    · apply (ZMod.finEquiv d).injective
      simp [P,Q,intPhaseSpaceToFin,intToFin]
  have hD:displacementMulPhase d P Q =
      displacementPhase d ^ ((P.1.val:ℤ)*P.2.val+(Q.1.val:ℤ)*Q.2.val +
        2*((P.2*Q.1:Fin d).val:ℤ) -
        ((P.1+Q.1).val:ℤ)*(P.2+Q.2).val):=by
    rw [displacementMulPhase,<- displacementPhase_sq]
    change displacementPhase d ^ ((P.1.val*P.2.val:ℕ):ℤ) *
        displacementPhase d ^ ((Q.1.val*Q.2.val:ℕ):ℤ) *
        (displacementPhase d ^ (2:ℤ)) ^ (((P.2*Q.1:Fin d).val:ℕ):ℤ) *
        (displacementPhase d ^ (((P.1+Q.1).val*(P.2+Q.2).val:ℕ):ℤ))⁻¹=_
    rw [<- zpow_mul,<- zpow_neg,<- zpow_add₀ (displacementPhase_ne_zero d),
      <- zpow_add₀ (displacementPhase_ne_zero d),<- zpow_add₀ (displacementPhase_ne_zero d)]
    congr 1
  simp only [integerDisplacement,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    displacementOperator_mul_displacementOperator]
  rw [show intPhaseSpaceToFin d p=P from rfl,
    show intPhaseSpaceToFin d q=Q from rfl,hfin,hD]
  simp only [Pi.add_apply,
    <- zpow_add₀ (displacementPhase_ne_zero d)]
  congr 1
  apply displacementPhase_zpow_eq_of_dbar_dvd_sub
  have hdvd:(d:ℤ) ∣ ((P.2*Q.1:Fin d).val:ℤ) - p 1*q 0:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    rw [Int.cast_sub]
    push_cast
    change (((P.2*Q.1:Fin d).val:ZMod d) -
      (p 1:ZMod d)*(q 0:ZMod d))=0
    have hval:(((P.2*Q.1:Fin d).val:ZMod d)) =
        (P.2:ZMod d)*(Q.1:ZMod d):=by
      rw [Fin.val_mul,ZMod.natCast_mod,Nat.cast_mul]
    rw [hval]
    change ((P.2.val:ZMod d)*(Q.1.val:ZMod d) -
      (p 1:ZMod d)*(q 0:ZMod d))=0
    simp [P,Q,intPhaseSpaceToFin]
  obtain ⟨k,hk⟩:=hdvd
  have hdbar:(dbar d:ℤ) ∣ 2*(d:ℤ):=by
    exact_mod_cast dbar_dvd_two_mul d
  obtain ⟨m,hm⟩:=hdbar
  refine ⟨m*k,?_⟩
  simp only [intSymplecticForm]
  calc
    _=2*(((P.2*Q.1:Fin d).val:ℤ) - p 1*q 0):=by ring
    _=2*((d:ℤ)*k):=by rw [hk]
    _=(2*(d:ℤ))*k:=by ring
    _=(dbar d:ℤ)*(m*k):=by rw [hm];ring
theorem integerDisplacement_ne_zero {d:ℕ} [NeZero d] (p:IntPhaseSpace) :
    integerDisplacement d p ≠ 0:=by
  apply left_ne_zero_of_mul_eq_one (b:=integerDisplacement d (-p))
  simpa [intSymplecticForm,mul_comm] using integerDisplacement_mul d p (-p)
private lemma integerDisplacement_eq_phase_smul {d:ℕ} [NeZero d]
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    integerDisplacement d p' =
      (displacementPhase d) ^ (p' 0*p' 1 - p 0*p 1) • integerDisplacement d p:=by
  have hq:=intPhaseSpaceToFin_eq_of_mod_eq h
  simp only [integerDisplacement]
  rw [hq,smul_smul]
  congr 1
  rw [<- zpow_add₀ (by simp [displacementPhase])]
  congr 1
  ring
private lemma dbar_dvd_representativeChangeExponent {d:ℕ}
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    (dbar d:ℤ) ∣
      (p' 0*p' 1 - p 0*p 1)+intSymplecticForm p' p:=by
  obtain ⟨q,rfl⟩:=exists_eq_add_smul_of_intPhaseSpaceMod_eq d h
  by_cases hd:d % 2=1
  · rw [dbar,if_pos hd]
    refine ⟨q 1*(2*p 0+(d:ℤ)*q 0),?_⟩
    simp only [intSymplecticForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · have hd₀:d % 2=0:=by omega
    obtain ⟨k,hk⟩:=(Nat.dvd_iff_mod_eq_zero.mpr hd₀:2 ∣ d)
    rw [dbar,if_neg hd]
    refine ⟨q 1*(p 0+(k:ℤ)*q 0),?_⟩
    simp only [intSymplecticForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast [hk]
    ring
theorem integerDisplacement_change_representative {d:ℕ} [NeZero d]
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    integerDisplacement d p' =
      (displacementPhase d) ^ (-intSymplecticForm p' p) • integerDisplacement d p:=by
  rw [integerDisplacement_eq_phase_smul h]
  congr 1
  obtain ⟨k,hk⟩:=dbar_dvd_representativeChangeExponent h
  have hexp:p' 0*p' 1 - p 0*p 1 =
      -intSymplecticForm p' p+(dbar d:ℤ)*k:=by
    linear_combination hk
  rw [hexp,zpow_add₀ (by simp [displacementPhase]),_root_.zpow_mul,zpow_natCast,
    displacementPhase_pow_dbar,one_zpow,mul_one]
end SIC
end
end
section -- SICs.Ghost.OverlapData
noncomputable section
open scoped MatrixGroups
namespace SIC
public abbrev GhostTwist (d:ℕ):=GL (Fin 2) (ZMod (dbar d))
public def IsGhostTwistLift {d:ℕ} (G:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (g:GhostTwist d):Prop :=
  G.map (Int.castRingHom (ZMod (dbar d))) =
    (g:Matrix (Fin (2)) (Fin (2)) (ZMod (dbar d)))
public def GhostTwist.integerLift {d:ℕ} (g:GhostTwist d) :
    Matrix (Fin (2)) (Fin (2)) (ℤ) :=
  fun i j ↦ (g i j).valMinAbs
theorem GhostTwist.integerLift_isLift {d:ℕ} (g:GhostTwist d) :
    IsGhostTwistLift g.integerLift g:=by
  ext i j
  simp [GhostTwist.integerLift,Matrix.map_apply]
theorem IsGhostTwistLift.det_isCoprime {d:ℕ} {G:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    {g:GhostTwist d} (hG:IsGhostTwistLift G g) :
    IsCoprime G.det (dbar d:ℤ):=by
  have hgdet:IsUnit
      ((g:Matrix (Fin (2)) (Fin (2)) (ZMod (dbar d))).det) :=
    ((g:Matrix (Fin (2)) (Fin (2)) (ZMod (dbar d))).isUnit_iff_isUnit_det).mp g.isUnit
  have hdet:IsUnit (G.det:ZMod (dbar d)):=by
    change IsUnit ((Int.castRingHom (ZMod (dbar d))) G.det)
    rw [(Int.castRingHom (ZMod (dbar d))).map_det]
    change IsUnit (G.map (Int.castRingHom (ZMod (dbar d)))).det
    rwa [hG]
  exact ((ZMod.coe_int_isUnit_iff_isCoprime G.det (dbar d)).mp hdet).symm
public structure GhostOverlapData (d:ℕ) where
  normalized:PhaseSpaceMod (dbar d) -> ℝ
  reciprocal:∀ p:IntPhaseSpace,intPhaseSpaceMod d p ≠ 0 ->
    normalized (intPhaseSpaceMod (dbar d) p)*normalized (intPhaseSpaceMod (dbar d) (-p))=1
public def GhostOverlapData.integerPullback {d:ℕ} (v:GhostOverlapData d) :
    IntPhaseSpace -> ℂ :=
  fun p ↦ v.normalized (intPhaseSpaceMod (dbar d) p)
public structure GhostFiducialData (d:ℕ) where
  overlaps:GhostOverlapData d
  twist:GhostTwist d
public def GhostFiducialData.twistedIndex {d:ℕ} (s:GhostFiducialData d)
    (p:IntPhaseSpace):PhaseSpaceMod (dbar d) :=
  Matrix.mulVec (s.twist:Matrix (Fin (2)) (Fin (2)) (ZMod (dbar d)))
    (intPhaseSpaceMod (dbar d) p)
public def IsGhostOverlapQuasiperiodic (d:ℕ) [NeZero d] (v:IntPhaseSpace -> ℂ):Prop :=
  ∀ p p',intPhaseSpaceMod d p'=intPhaseSpaceMod d p ->
    intPhaseSpaceMod d p ≠ 0 ->
      v p'=(displacementPhase d) ^ intSymplecticForm p' p*v p
theorem IsGhostTwistLift.intPhaseSpaceMod_mulVec {d:ℕ}
    {G:Matrix (Fin (2)) (Fin (2)) (ℤ)} {g:GhostTwist d} (hG:IsGhostTwistLift G g)
    (p:IntPhaseSpace) :
    intPhaseSpaceMod (dbar d) (Matrix.mulVec G p) =
      Matrix.mulVec (g:Matrix (Fin (2)) (Fin (2)) (ZMod (dbar d)))
        (intPhaseSpaceMod (dbar d) p):=by
  rw [intPhaseSpaceMod_matrix_mulVec,hG]
theorem IsGhostTwistLift.intPhaseSpaceMod_mulVec_eq_twistedIndex {d:ℕ}
    (s:GhostFiducialData d) {G:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    (hG:IsGhostTwistLift G s.twist) (p:IntPhaseSpace) :
    intPhaseSpaceMod (dbar d) (Matrix.mulVec G p)=s.twistedIndex p:=by
  rw [GhostFiducialData.twistedIndex,hG.intPhaseSpaceMod_mulVec]
theorem IsGhostTwistLift.intPhaseSpaceMod_mulVec_eq_of_lifts {d:ℕ}
    {G H:Matrix (Fin (2)) (Fin (2)) (ℤ)} {g:GhostTwist d}
    (hG:IsGhostTwistLift G g) (hH:IsGhostTwistLift H g)
    (p:IntPhaseSpace) :
    intPhaseSpaceMod (dbar d) (Matrix.mulVec G p) =
      intPhaseSpaceMod (dbar d) (Matrix.mulVec H p) :=
  (hG.intPhaseSpaceMod_mulVec p).trans (hH.intPhaseSpaceMod_mulVec p).symm
theorem IsGhostOverlapQuasiperiodic.eq_of_dbar_eq
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ}
    (hv:IsGhostOverlapQuasiperiodic d v) {p p':IntPhaseSpace}
    (hmod:intPhaseSpaceMod (dbar d) p'=intPhaseSpaceMod (dbar d) p)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    v p'=v p:=by
  rw [hv p p' (intPhaseSpaceMod_eq_of_dbar_eq hmod) hp]
  have hdvd:(dbar d:ℤ) ∣ intSymplecticForm p' p :=
    dvd_intSymplecticForm_of_mod_eq hmod
  rw [displacementPhase_zpow_eq_one_of_dbar_dvd hdvd,one_mul]
end SIC
end
end
section -- SICs.Quantum.DisplacementSums
noncomputable section
open scoped MatrixGroups
namespace SIC
public def RespectsPhaseSpaceResiduesAwayFromZero {A:Type*} (d:ℕ)
    (f:IntPhaseSpace -> A):Prop :=
  ∀ p p',intPhaseSpaceMod d p'=intPhaseSpaceMod d p ->
    intPhaseSpaceMod d p ≠ 0 -> f p'=f p
lemma transversalDisplacementSum_sq {d:ℕ} [NeZero d]
    (w:IntPhaseSpace -> ℂ)
    (hw:RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p))
    (I:PhaseSpaceTransversal d) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else
        w (I.repr q) • integerDisplacement d (I.repr q)) ^ 2 =
      ∑ p:PhaseSpaceMod d,
        (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else
          displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
            w (I.repr p - I.repr q)*w (I.repr q)) •
          integerDisplacement d (I.repr p):=by
  classical
  let f:PhaseSpaceMod d -> Matrix (Fin (d)) (Fin (d)) (ℂ):=fun q =>
    if q=0 then 0 else w (I.repr q) • integerDisplacement d (I.repr q)
  change (∑ q,f q) ^ 2=_
  rw [pow_two,Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  rw [Finset.sum_comm]
  have hreindex (q:PhaseSpaceMod d) :
      (∑ r:PhaseSpaceMod d,f r*f q) =
        ∑ p:PhaseSpaceMod d,f (p - q)*f q:=by
    let e:=Equiv.addRight q
    have h:=Equiv.sum_comp e (fun p:PhaseSpaceMod d => f (p - q)*f q)
    simpa [e,add_comm,add_left_comm,add_assoc] using h
  simp_rw [hreindex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q=0
  · simp [f,hq]
  by_cases hpq:q=p
  · simp [f,hpq]
  have hpq0:p - q ≠ 0:=sub_ne_zero.mpr (Ne.symm hpq)
  rw [if_neg (not_or_intro hq hpq)]
  dsimp only [f]
  rw [if_neg hq,if_neg hpq0]
  have hmod:intPhaseSpaceMod d (I.repr p - I.repr q)=p - q:=by
    funext i
    have hp:=congrFun (I.residue_repr p) i
    have hq':=congrFun (I.residue_repr q) i
    simpa [intPhaseSpaceMod] using congrArg₂ (· - ·) hp hq'
  have hrep:w (I.repr (p - q)) • integerDisplacement d (I.repr (p - q)) =
      w (I.repr p - I.repr q) • integerDisplacement d (I.repr p - I.repr q):=by
    apply hw
    · rw [I.residue_repr,hmod]
    · rw [hmod]
      exact hpq0
  rw [hrep,Matrix.smul_mul,Matrix.mul_smul,integerDisplacement_mul,smul_smul]
  have hsymp:intSymplecticForm (I.repr p - I.repr q) (I.repr q) =
      intSymplecticForm (I.repr p) (I.repr q):=by
    simp [intSymplecticForm]
    ring
  rw [hsymp]
  ext i j
  simp [mul_assoc,mul_left_comm,mul_comm]
theorem sum_transversal_eq_of_respectsResidues {A:Type*} [AddCommMonoid A]
    {d:ℕ} [NeZero d] (f:IntPhaseSpace -> A)
    (hf:RespectsPhaseSpaceResiduesAwayFromZero d f)
    (I J:PhaseSpaceTransversal d) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else f (I.repr q)) =
      ∑ q:PhaseSpaceMod d,if q=0 then 0 else f (J.repr q):=by
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q=0
  · simp [hq]
  · rw [if_neg hq,if_neg hq]
    apply hf (J.repr q) (I.repr q)
    · rw [I.residue_repr,J.residue_repr]
    · rwa [J.residue_repr]
theorem respectsResidues_of_sum_transversal_eq {A:Type*} [AddCancelCommMonoid A]
    {d:ℕ} [NeZero d] (f:IntPhaseSpace -> A)
    (h:∀ I J:PhaseSpaceTransversal d,
      (∑ q:PhaseSpaceMod d,if q=0 then 0 else f (I.repr q)) =
        ∑ q:PhaseSpaceMod d,if q=0 then 0 else f (J.repr q)) :
    RespectsPhaseSpaceResiduesAwayFromZero d f:=by
  classical
  intro p p' hmod hp
  let I (x:IntPhaseSpace) (hx:intPhaseSpaceMod d x=intPhaseSpaceMod d p) :
      PhaseSpaceTransversal d:={
    repr:=fun q => if q=intPhaseSpaceMod d p then x else
      (canonicalPhaseSpaceTransversal d).repr q
    residue_repr:=by
      intro q
      split_ifs with hq
      · exact hx.trans hq.symm
      · exact (canonicalPhaseSpaceTransversal d).residue_repr q }
  have hh:=h (I p' hmod) (I p rfl)
  rw [<- Finset.sum_erase_add _ _ (Finset.mem_univ (intPhaseSpaceMod d p)),
    <- Finset.sum_erase_add _ _ (Finset.mem_univ (intPhaseSpaceMod d p))] at hh
  have he:(∑ q ∈ Finset.univ.erase (intPhaseSpaceMod d p),
      if q=0 then 0 else f ((I p' hmod).repr q)) =
      ∑ q ∈ Finset.univ.erase (intPhaseSpaceMod d p),
      if q=0 then 0 else f ((I p rfl).repr q):=by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [I,if_neg (Finset.mem_erase.mp hq).1]
  rw [he] at hh
  simpa [I,hp] using add_left_cancel hh
theorem sum_transversal_mulVec_eq_of_respectsResidues {A:Type*} [AddCommMonoid A]
    {d:ℕ} [NeZero d] (f:IntPhaseSpace -> A)
    (hf:RespectsPhaseSpaceResiduesAwayFromZero d f)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (dbar d:ℤ))
    (I:PhaseSpaceTransversal d) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else f (Matrix.mulVec G (I.repr q))) =
      ∑ q:PhaseSpaceMod d,if q=0 then 0 else f (I.repr q):=by
  classical
  let e:=phaseSpaceModMulVecEquiv G (isCoprime_of_isCoprime_dbar hG)
  have key:∀ q:PhaseSpaceMod d,
      (if q=0 then 0 else f (Matrix.mulVec G (I.repr q))) =
        (if e q=0 then 0 else f (I.repr (e q))):=by
    intro q
    by_cases hq:q=0
    · rw [if_pos hq,if_pos ((phaseSpaceModMulVecEquiv_eq_zero_iff _ _).mpr hq)]
    · have hq':e q ≠ 0:=fun h => hq ((phaseSpaceModMulVecEquiv_eq_zero_iff _ _).mp h)
      rw [if_neg hq,if_neg hq']
      refine hf (I.repr (e q)) (Matrix.mulVec G (I.repr q)) ?_ ?_
      · rw [intPhaseSpaceMod_mulVec_eq_mulVecEquiv G _,I.residue_repr,
          I.residue_repr]
      · rw [I.residue_repr];exact hq'
  rw [Finset.sum_congr rfl fun q _ => key q]
  exact Equiv.sum_comp e (fun q => if q=0 then 0 else f (I.repr q))
theorem isHermitian_transversal_sum_of_conj_symm {d:ℕ} [NeZero d]
    (w:IntPhaseSpace -> ℂ)
    (hw:RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p))
    (hconj:∀ p:IntPhaseSpace,intPhaseSpaceMod d p ≠ 0 ->
      w (-p)=starRingEnd ℂ (w p))
    (I:PhaseSpaceTransversal d) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else
      w (I.repr q) • integerDisplacement d (I.repr q)).IsHermitian:=by
  have hneg:∀ p:IntPhaseSpace,
      Matrix.mulVec (-1:Matrix (Fin (2)) (Fin (2)) (ℤ)) p=-p:=by
    intro p
    rw [Matrix.neg_mulVec,Matrix.one_mulVec]
  have step:∀ q:PhaseSpaceMod d,
      (if q=0 then (0:Matrix (Fin (d)) (Fin (d)) (ℂ))
        else w (I.repr q) • integerDisplacement d (I.repr q)).conjTranspose =
      (if q=0 then (0:Matrix (Fin (d)) (Fin (d)) (ℂ))
        else w (Matrix.mulVec (-1:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q)) •
          integerDisplacement d (Matrix.mulVec (-1:Matrix (Fin (2)) (Fin (2)) (ℤ)) (I.repr q))):=by
    intro q
    by_cases hq:q=0
    · simp [hq]
    · rw [if_neg hq,if_neg hq,Matrix.conjTranspose_smul,
        conjTranspose_integerDisplacement,hneg,
        hconj (I.repr q) (by rw [I.residue_repr];exact hq)]
      rfl
  change (∑ q:PhaseSpaceMod d,if q=0 then 0 else
      w (I.repr q) • integerDisplacement d (I.repr q)).conjTranspose=_
  rw [Matrix.conjTranspose_sum,Finset.sum_congr rfl fun q _ => step q]
  exact sum_transversal_mulVec_eq_of_respectsResidues _ hw
    (-1:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (by simpa [Matrix.det_fin_two] using
      (isCoprime_one_left:IsCoprime (1:ℤ) (dbar d:ℤ))) I
theorem sum_ite_eq_zero_zero_one (d:ℕ) [NeZero d] :
    (∑ q:PhaseSpaceMod d,if q=0 then (0:ℂ) else 1)=(d:ℂ) ^ 2 - 1:=by
  rw [Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.filter_ne' Finset.univ 0,Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ]
  have hcard:Fintype.card (PhaseSpaceMod d)=d ^ 2:=by simp [PhaseSpaceMod]
  rw [hcard,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne d)))]
  push_cast
  ring
theorem transversalDisplacementSum_sq_eq_of_reciprocal {d:ℕ} [NeZero d]
    (w:IntPhaseSpace -> ℂ)
    (hw:RespectsPhaseSpaceResiduesAwayFromZero d (fun p => w p • integerDisplacement d p))
    (I:PhaseSpaceTransversal d) (hI0:I.repr 0=0) (C:ℂ)
    (hrecip:∀ p,intPhaseSpaceMod d p ≠ 0 -> w p*w (-p)=1)
    (hconv:∀ p:PhaseSpaceMod d,p ≠ 0 ->
      (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else
        displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
          w (I.repr p - I.repr q)*w (I.repr q))=C*w (I.repr p)) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else
        w (I.repr q) • integerDisplacement d (I.repr q)) ^ 2 =
      ((d:ℂ) ^ 2 - 1) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) +
        C • ∑ q:PhaseSpaceMod d,if q=0 then 0 else
          w (I.repr q) • integerDisplacement d (I.repr q):=by
  have hcoeff (p:PhaseSpaceMod d) :
      (∑ q:PhaseSpaceMod d,if q=0 \/ q=p then 0 else
        displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
          w (I.repr p - I.repr q)*w (I.repr q)) =
        if p=0 then (d:ℂ) ^ 2 - 1 else C*w (I.repr p):=by
    split_ifs with hp
    · subst p
      rw [<- sum_ite_eq_zero_zero_one d]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [or_self]
      split_ifs with hq
      · rfl
      · rw [hI0,zero_sub]
        simp only [intSymplecticForm,Pi.zero_apply,zero_mul,sub_self,zpow_zero,one_mul]
        rw [mul_comm,hrecip _ (by rwa [I.residue_repr])]
    · exact hconv p hp
  have hone:((d:ℂ) ^ 2 - 1) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) =
      ∑ p:PhaseSpaceMod d,if p=0 then
        ((d:ℂ) ^ 2 - 1) • integerDisplacement d (I.repr p) else 0:=by
    rw [Finset.sum_ite_eq' Finset.univ 0,if_pos (Finset.mem_univ _),hI0,
      integerDisplacement_zero]
  rw [transversalDisplacementSum_sq w hw I,hone,Finset.smul_sum,<- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcoeff]
  split_ifs <;> simp [mul_smul]
theorem smul_one_add_smul_sq_eq_self {n:Type*} [Fintype n] [DecidableEq n]
    {S:Matrix n n ℂ} {a b u v:ℂ} (hS:S ^ 2=u • (1:Matrix n n ℂ)+v • S)
    (h₁:a ^ 2+b ^ 2*u=a) (h₂:2*a*b+b ^ 2*v=b) :
    (a • (1:Matrix n n ℂ)+b • S) ^ 2=a • (1:Matrix n n ℂ)+b • S:=by
  rw [pow_two] at hS ⊢
  calc
    (a • (1:Matrix n n ℂ)+b • S)*(a • 1+b • S) =
        (a ^ 2+b ^ 2*u) • (1:Matrix n n ℂ)+(2*a*b+b ^ 2*v) • S:=by
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
        Matrix.mul_one,smul_smul,hS,smul_add]
      module
    _=_:=by rw [h₁,h₂]
theorem trace_transversal_sum_mul_conjTranspose {d:ℕ} [NeZero d]
    (w:IntPhaseSpace -> ℂ)
    (hw:RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p))
    (I:PhaseSpaceTransversal d) (p:Fin d × Fin d) (hp:p ≠ 0) :
    ((∑ q:PhaseSpaceMod d,if q=0 then 0 else
        w (I.repr q) • integerDisplacement d (I.repr q)) *
      (displacementOperator d p).conjTranspose).trace=(d:ℂ)*w (finPhaseSpaceToInt p):=by
  classical
  set P:IntPhaseSpace:=finPhaseSpaceToInt p with hP
  set c:PhaseSpaceMod d:=intPhaseSpaceMod d P with hc
  have hPfin:intPhaseSpaceToFin d P=p:=intPhaseSpaceToFin_finPhaseSpaceToInt d p
  have hcne:c ≠ 0:=by
    intro h
    exact hp (by rw [<- hPfin,intPhaseSpaceToFin_eq_zero_iff];exact h)
  rw [Matrix.sum_mul,Matrix.trace_sum,Finset.sum_eq_single c]
  · rw [if_neg hcne]
    have hrep:w (I.repr c) • integerDisplacement d (I.repr c)
        = w P • integerDisplacement d P :=
      hw P (I.repr c) (by rw [I.residue_repr]) hcne
    rw [hrep,hP,integerDisplacement_finPhaseSpaceToInt,Matrix.smul_mul,Matrix.trace_smul,
      displacementOperator_mul_conjTranspose,Matrix.trace_one]
    simp [mul_comm]
  · intro q _ hq
    by_cases hq0:q=0
    · simp [hq0]
    rw [if_neg hq0]
    have hne:intPhaseSpaceToFin d (I.repr q) ≠ p:=by
      intro h
      apply hq
      have:=intPhaseSpaceMod_eq_of_intPhaseSpaceToFin_eq h
      rwa [I.residue_repr,<- hP,<- hc] at this
    rw [integerDisplacement,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,
      Matrix.trace_smul,Matrix.trace_mul_comm,displacementOperator_HS_orthogonal,
      if_neg (Ne.symm hne)]
    simp
  · intro h
    exact absurd (Finset.mem_univ c) h
end SIC
end
end
section -- SICs.Ghost.TwistedSummands
noncomputable section
open scoped MatrixGroups
namespace SIC
lemma dbar_dvd_det_sub_one_mul_symplectic {d:ℕ}
    {p p':IntPhaseSpace} (h:intPhaseSpaceMod d p'=intPhaseSpaceMod d p)
    (a:ℤ) (ha:IsCoprime a (dbar d:ℤ)) :
    (dbar d:ℤ) ∣ (a - 1)*intSymplecticForm p' p:=by
  obtain ⟨s,hs⟩:=dvd_intSymplecticForm_of_mod_eq h
  by_cases hd:d % 2=1
  · rw [dbar,if_pos hd]
    refine ⟨(a - 1)*s,?_⟩
    rw [hs]
    ring
  · have hc:IsCoprime a ((2:ℤ)*(d:ℤ)):=by
      simpa only [dbar,if_neg hd,Nat.cast_mul,Nat.cast_ofNat] using ha
    have haodd:Odd a:=Int.isCoprime_two_right.mp hc.of_mul_right_left
    obtain ⟨k,hk⟩:=haodd
    rw [dbar,if_neg hd]
    refine ⟨k*s,?_⟩
    rw [hs,hk]
    push_cast
    ring
public noncomputable def rawTwistedNormalizedGhostSummand {d:ℕ} [NeZero d]
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (v:IntPhaseSpace -> ℂ) (p:IntPhaseSpace) :
    Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  v (Matrix.mulVec G p) • integerDisplacement d p
theorem IsGhostOverlapQuasiperiodic.eq_matrix_mulVec_of_isLift
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ}
    (hv:IsGhostOverlapQuasiperiodic d v)
    {G H:Matrix (Fin (2)) (Fin (2)) (ℤ)} {g:GhostTwist d}
    (hG:IsGhostTwistLift G g) (hH:IsGhostTwistLift H g)
    {p:IntPhaseSpace} (hp:intPhaseSpaceMod d p ≠ 0) :
    v (Matrix.mulVec G p)=v (Matrix.mulVec H p):=by
  have hbar:=hG.intPhaseSpaceMod_mulVec_eq_of_lifts hH p
  have hd:=intPhaseSpaceMod_eq_of_dbar_eq hbar
  have hGne:=intPhaseSpaceMod_matrix_mulVec_ne_zero G hG.det_isCoprime hp
  have hv':=hv (Matrix.mulVec G p) (Matrix.mulVec H p) hd.symm hGne
  rw [hv']
  have hphase:displacementPhase d ^ intSymplecticForm (Matrix.mulVec H p)
      (Matrix.mulVec G p)=1 :=
    displacementPhase_zpow_eq_one_of_dbar_dvd (dvd_intSymplecticForm_of_mod_eq hbar.symm)
  rw [hphase,one_mul]
theorem IsGhostOverlapQuasiperiodic.rawTwistedNormalizedGhostSummand_respectsResidues
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ} (hv:IsGhostOverlapQuasiperiodic d v)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (dbar d:ℤ)) :
    RespectsPhaseSpaceResiduesAwayFromZero d
      (rawTwistedNormalizedGhostSummand (d:=d) G v):=by
  intro p p' hpp' hp
  have hGpp':=intPhaseSpaceMod_matrix_mulVec_eq G hpp'
  have hGp:=intPhaseSpaceMod_matrix_mulVec_ne_zero G hG hp
  simp only [rawTwistedNormalizedGhostSummand]
  change v (Matrix.mulVec G p') • integerDisplacement d p' =
    v (Matrix.mulVec G p) • integerDisplacement d p
  rw [hv (Matrix.mulVec G p) (Matrix.mulVec G p') hGpp' hGp]
  rw [intSymplecticForm_matrix_mulVec]
  rw [integerDisplacement_change_representative hpp',smul_smul]
  have hphase:(displacementPhase d) ^
      ((G.det - 1)*intSymplecticForm p' p)=1:=by
    obtain ⟨k,hk⟩:=dbar_dvd_det_sub_one_mul_symplectic hpp' G.det hG
    rw [hk,_root_.zpow_mul,zpow_natCast,displacementPhase_pow_dbar,one_zpow]
  congr 1
  calc
    ((displacementPhase d) ^ (G.det*intSymplecticForm p' p) *
        v (Matrix.mulVec G p)) *
        (displacementPhase d) ^ (-intSymplecticForm p' p) =
        ((displacementPhase d) ^ (G.det*intSymplecticForm p' p) *
          (displacementPhase d) ^ (-intSymplecticForm p' p)) *
          v (Matrix.mulVec G p):=by ring
    _=(displacementPhase d) ^ ((G.det - 1)*intSymplecticForm p' p) *
          v (Matrix.mulVec G p):=by
      rw [<- zpow_add₀ (by simp [displacementPhase])]
      congr 2
      ring
    _=v (Matrix.mulVec G p):=by rw [hphase,one_mul]
theorem IsGhostOverlapQuasiperiodic.rawTwistedNormalizedGhostSummand_eq
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ} (hv:IsGhostOverlapQuasiperiodic d v)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (dbar d:ℤ))
    {p p':IntPhaseSpace} (hpp':intPhaseSpaceMod d p'=intPhaseSpaceMod d p)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    rawTwistedNormalizedGhostSummand (d:=d) G v p' =
      rawTwistedNormalizedGhostSummand (d:=d) G v p :=
  hv.rawTwistedNormalizedGhostSummand_respectsResidues G hG p p' hpp' hp
public noncomputable def rawGhostOverlap (d r:ℕ) (v:IntPhaseSpace -> ℂ)
    (p:IntPhaseSpace):ℂ :=
  if intPhaseSpaceMod d p=0 then r
  else Real.sqrt ((r*(d - r):ℝ) / (d ^ 2 - 1))*v p
public noncomputable def rawTwistedGhostSummand {d:ℕ} [NeZero d] (r:ℕ)
    (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (v:IntPhaseSpace -> ℂ) (p:IntPhaseSpace) :
    Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  rawGhostOverlap d r v (Matrix.mulVec G p) • integerDisplacement d p
theorem IsGhostOverlapQuasiperiodic.rawGhostOverlap_matrix_mulVec_eq_of_isLift
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ}
    (hv:IsGhostOverlapQuasiperiodic d v) (r:ℕ)
    {G H:Matrix (Fin (2)) (Fin (2)) (ℤ)} {g:GhostTwist d}
    (hG:IsGhostTwistLift G g) (hH:IsGhostTwistLift H g)
    {p:IntPhaseSpace} (hp:intPhaseSpaceMod d p ≠ 0) :
    rawGhostOverlap d r v (Matrix.mulVec G p) =
      rawGhostOverlap d r v (Matrix.mulVec H p):=by
  have hGne:=intPhaseSpaceMod_matrix_mulVec_ne_zero G hG.det_isCoprime hp
  have hHne:=intPhaseSpaceMod_matrix_mulVec_ne_zero H hH.det_isCoprime hp
  unfold rawGhostOverlap
  rw [if_neg hGne,if_neg hHne,
    hv.eq_matrix_mulVec_of_isLift hG hH hp]
theorem IsGhostOverlapQuasiperiodic.rawTwistedGhostSummand_eq_of_isLift
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ}
    (hv:IsGhostOverlapQuasiperiodic d v) (r:ℕ)
    {G H:Matrix (Fin (2)) (Fin (2)) (ℤ)} {g:GhostTwist d}
    (hG:IsGhostTwistLift G g) (hH:IsGhostTwistLift H g)
    {p:IntPhaseSpace} (hp:intPhaseSpaceMod d p ≠ 0) :
    rawTwistedGhostSummand (d:=d) r G v p =
      rawTwistedGhostSummand (d:=d) r H v p:=by
  simp only [rawTwistedGhostSummand]
  rw [hv.rawGhostOverlap_matrix_mulVec_eq_of_isLift r hG hH hp]
theorem IsGhostOverlapQuasiperiodic.rawTwistedGhostSummand_respectsResidues
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ} (hv:IsGhostOverlapQuasiperiodic d v)
    (r:ℕ) (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (dbar d:ℤ)) :
    RespectsPhaseSpaceResiduesAwayFromZero d
      (rawTwistedGhostSummand (d:=d) r G v):=by
  intro p p' hpp' hp
  have hp':intPhaseSpaceMod d p' ≠ 0:=by rwa [hpp']
  have hGp:=intPhaseSpaceMod_matrix_mulVec_ne_zero G hG hp
  have hGp':=intPhaseSpaceMod_matrix_mulVec_ne_zero G hG hp'
  have hnorm:=hv.rawTwistedNormalizedGhostSummand_respectsResidues G hG
    p p' hpp' hp
  simp only [rawTwistedNormalizedGhostSummand] at hnorm
  unfold rawTwistedGhostSummand rawGhostOverlap
  rw [if_neg hGp',if_neg hGp]
  simpa only [mul_smul] using congrArg
    (fun M:Matrix (Fin (d)) (Fin (d)) (ℂ) ↦
      (Real.sqrt ((r*(d - r):ℝ) / (d ^ 2 - 1)):ℂ) • M) hnorm
theorem IsGhostOverlapQuasiperiodic.sum_rawTwistedGhostSummand_eq
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ} (hv:IsGhostOverlapQuasiperiodic d v)
    (r:ℕ) (G:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hG:IsCoprime G.det (dbar d:ℤ))
    (I J:PhaseSpaceTransversal d) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else
      rawTwistedGhostSummand (d:=d) r G v (I.repr q)) =
      ∑ q:PhaseSpaceMod d,if q=0 then 0 else
        rawTwistedGhostSummand (d:=d) r G v (J.repr q) :=
  sum_transversal_eq_of_respectsResidues _
    (hv.rawTwistedGhostSummand_respectsResidues r G hG) I J
theorem IsGhostOverlapQuasiperiodic.sum_rawTwistedGhostSummand_eq_of_isLift
    {d:ℕ} [NeZero d] {v:IntPhaseSpace -> ℂ}
    (hv:IsGhostOverlapQuasiperiodic d v) (r:ℕ)
    {G H:Matrix (Fin (2)) (Fin (2)) (ℤ)} {g:GhostTwist d}
    (hG:IsGhostTwistLift G g) (hH:IsGhostTwistLift H g)
    (I:PhaseSpaceTransversal d) :
    (∑ q:PhaseSpaceMod d,if q=0 then 0 else
      rawTwistedGhostSummand (d:=d) r G v (I.repr q)) =
      ∑ q:PhaseSpaceMod d,if q=0 then 0 else
        rawTwistedGhostSummand (d:=d) r H v (I.repr q):=by
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q=0
  · simp [hq]
  · rw [if_neg hq,if_neg hq]
    apply hv.rawTwistedGhostSummand_eq_of_isLift r hG hH
    rwa [I.residue_repr]
end SIC
end
end
section -- SICs.Ghost.Fiducials
noncomputable section
open scoped MatrixGroups
namespace SIC
public def GhostFiducialData.normalizedCoefficient {d:ℕ} (s:GhostFiducialData d)
    (p:IntPhaseSpace):ℂ :=
  s.overlaps.normalized (s.twistedIndex p)
theorem GhostFiducialData.normalizedCoefficient_dbar_periodic {d:ℕ}
    (s:GhostFiducialData d) {p p':IntPhaseSpace}
    (hmod:intPhaseSpaceMod (dbar d) p'=intPhaseSpaceMod (dbar d) p) :
    s.normalizedCoefficient p'=s.normalizedCoefficient p:=by
  simp [GhostFiducialData.normalizedCoefficient,GhostFiducialData.twistedIndex,hmod]
theorem GhostFiducialData.normalizedCoefficient_mul_neg {d:ℕ} [NeZero d]
    (s:GhostFiducialData d) (p:IntPhaseSpace) (hp:intPhaseSpaceMod d p ≠ 0) :
    s.normalizedCoefficient p*s.normalizedCoefficient (-p)=1:=by
  let G:=s.twist.integerLift
  have hG:IsGhostTwistLift G s.twist:=s.twist.integerLift_isLift
  have hpG:intPhaseSpaceMod d (Matrix.mulVec G p) ≠ 0 :=
    intPhaseSpaceMod_matrix_mulVec_ne_zero G hG.det_isCoprime hp
  have hrec:=s.overlaps.reciprocal (Matrix.mulVec G p) hpG
  have hGp:=hG.intPhaseSpaceMod_mulVec_eq_twistedIndex s p
  have hGneg:=hG.intPhaseSpaceMod_mulVec_eq_twistedIndex s (-p)
  have hrecC:=congrArg (fun x:ℝ => (x:ℂ)) hrec
  rw [Complex.ofReal_mul,Complex.ofReal_one] at hrecC
  unfold GhostFiducialData.normalizedCoefficient
  rw [<- hGp,<- hGneg]
  simpa only [Matrix.mulVec_neg] using hrecC
public noncomputable def normalizedGhostSummand {d:ℕ} [NeZero d]
    (s:GhostFiducialData d) (p:IntPhaseSpace):Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  s.overlaps.normalized (s.twistedIndex p) • integerDisplacement d p
public def GhostFiducialData.HasRepresentativeIndependentSummand {d:ℕ} [NeZero d]
    (s:GhostFiducialData d):Prop :=
  RespectsPhaseSpaceResiduesAwayFromZero d (normalizedGhostSummand s)
theorem GhostFiducialData.rawTwistedNormalizedGhostSummand_eq
    {d:ℕ} [NeZero d] (s:GhostFiducialData d)
    {G:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hG:IsGhostTwistLift G s.twist)
    (p:IntPhaseSpace) :
    rawTwistedNormalizedGhostSummand (d:=d) G s.overlaps.integerPullback p =
      normalizedGhostSummand s p:=by
  unfold rawTwistedNormalizedGhostSummand GhostOverlapData.integerPullback
    normalizedGhostSummand
  rw [hG.intPhaseSpaceMod_mulVec_eq_twistedIndex]
  ext i j
  simp [Complex.real_smul]
theorem GhostFiducialData.hasRepresentativeIndependentSummand_of_quasiperiodic
    {d:ℕ} [NeZero d] (s:GhostFiducialData d)
    (hs:IsGhostOverlapQuasiperiodic d s.overlaps.integerPullback) :
    s.HasRepresentativeIndependentSummand:=by
  let G:=s.twist.integerLift
  have hG:IsGhostTwistLift G s.twist:=s.twist.integerLift_isLift
  intro p p' hpp' hp
  rw [<- s.rawTwistedNormalizedGhostSummand_eq hG,
    <- s.rawTwistedNormalizedGhostSummand_eq hG]
  exact hs.rawTwistedNormalizedGhostSummand_eq G hG.det_isCoprime hpp' hp
public noncomputable def ghostFiducialPrefactor (d r:ℕ):ℝ :=
  Real.sqrt ((r*(d - r):ℝ) / (d ^ 2*(d ^ 2 - 1)))
theorem ghostFiducialPrefactor_pos {d r:ℕ} (hr:0 < r) (hrd:r < d) :
    0 < ghostFiducialPrefactor d r:=by
  have hrR:(0:ℝ) < r:=by exact_mod_cast hr
  have hrdR:(r:ℝ) < d:=by exact_mod_cast hrd
  have hdR:(1:ℝ) < d:=by exact_mod_cast (by omega:1 < d)
  apply Real.sqrt_pos.2
  exact div_pos (mul_pos hrR (sub_pos.mpr hrdR))
    (mul_pos (sq_pos_of_pos (lt_trans zero_lt_one hdR)) (by nlinarith))
theorem ghostFiducialPrefactor_eq_div (d r:ℕ) :
    ghostFiducialPrefactor d r=Real.sqrt ((r*(d - r):ℝ) / ((d:ℝ) ^ 2 - 1)) / d:=by
  rw [ghostFiducialPrefactor,mul_comm ((d:ℝ) ^ 2),<- div_div,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg d)]
public noncomputable def ghostFiducialMatrix {d:ℕ} [NeZero d] (r:ℕ)
    (s:GhostFiducialData d) (I:PhaseSpaceTransversal d) :
    Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  ((r:ℂ) / (d:ℂ)) • (1:Matrix (Fin (d)) (Fin (d)) (ℂ)) +
    ghostFiducialPrefactor d r •
      ∑ q:PhaseSpaceMod d,if q=0 then 0 else
        s.overlaps.normalized (s.twistedIndex (I.repr q)) •
          integerDisplacement d (I.repr q)
theorem ghostFiducialMatrix_eq_of_transversal {d:ℕ} [NeZero d]
    (r:ℕ) (s:GhostFiducialData d) (hs:s.HasRepresentativeIndependentSummand)
    (I J:PhaseSpaceTransversal d) :
    ghostFiducialMatrix r s I=ghostFiducialMatrix r s J:=by
  have hsum:=sum_transversal_eq_of_respectsResidues
    (normalizedGhostSummand s) hs I J
  simp only [normalizedGhostSummand] at hsum
  unfold ghostFiducialMatrix
  rw [hsum]
theorem trace_ghostFiducialMatrix {d:ℕ} [NeZero d] (r:ℕ)
    (s:GhostFiducialData d) (I:PhaseSpaceTransversal d) :
    (ghostFiducialMatrix r s I).trace=(r:ℂ):=by
  have hsum :
      (∑ q:PhaseSpaceMod d,if q=0 then 0 else
        s.overlaps.normalized (s.twistedIndex (I.repr q)) •
          integerDisplacement d (I.repr q)).trace=0:=by
    rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro q _
    by_cases hq:q=0
    · simp [hq]
    · rw [if_neg hq,Matrix.trace_smul,
        trace_integerDisplacement_of_mod_ne_zero]
      · simp
      · intro hz
        apply hq
        rw [<- I.residue_repr q,hz]
  rw [ghostFiducialMatrix,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    Matrix.trace_smul,hsum]
  simp [show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]
lemma rank_eq_of_idempotent_of_trace {d r:ℕ}
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (hP:P ^ 2=P) (htrace:P.trace=(r:ℂ)) :
    P.rank=r:=by
  have hcast:(P.rank:ℂ)=(r:ℂ):=by
    rw [<- htrace,trace_eq_rank_of_idempotent P hP]
  exact_mod_cast hcast
public structure IsGhostFiducialWith {d:ℕ} [NeZero d] (r:ℕ)
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (s:GhostFiducialData d):Prop where
  idempotent:P ^ 2=P
  rank_eq:P.rank=r
  expansion:∀ I:PhaseSpaceTransversal d,P=ghostFiducialMatrix r s I
theorem IsGhostFiducialWith.hasRepresentativeIndependentSummand {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s) (hr:0 < r) (hrd:r < d) :
    s.HasRepresentativeIndependentSummand:=by
  classical
  apply respectsResidues_of_sum_transversal_eq
  intro I J
  have hh:=(hP.expansion I).symm.trans (hP.expansion J)
  simp only [ghostFiducialMatrix] at hh
  exact smul_right_injective (Matrix (Fin (d)) (Fin (d)) (ℂ))
    (ne_of_gt (ghostFiducialPrefactor_pos hr hrd)) (add_left_cancel hh)
theorem IsGhostFiducialWith.normalizedCoefficient_quasiperiodic {d r:ℕ} [NeZero d]
    {P:Matrix (Fin (d)) (Fin (d)) (ℂ)} {s:GhostFiducialData d}
    (hP:IsGhostFiducialWith r P s) (hr:0 < r) (hrd:r < d) :
    IsGhostOverlapQuasiperiodic d s.normalizedCoefficient:=by
  intro p p' hmod hp
  have hh:s.normalizedCoefficient p' • integerDisplacement d p' =
      s.normalizedCoefficient p • integerDisplacement d p:=by
    simpa only [normalizedGhostSummand,GhostFiducialData.normalizedCoefficient,
      RCLike.real_smul_eq_coe_smul (K:=ℂ)] using!
      hP.hasRepresentativeIndependentSummand hr hrd p p' hmod hp
  rw [integerDisplacement_change_representative hmod,smul_smul] at hh
  have he:=smul_left_injective ℂ (integerDisplacement_ne_zero p) hh
  have hn:=displacementPhase_ne_zero d
  apply mul_left_injective₀ (zpow_ne_zero _ hn)
  calc
    s.normalizedCoefficient p'*displacementPhase d ^ (-intSymplecticForm p' p) =
        s.normalizedCoefficient p:=he
    _=(displacementPhase d ^ intSymplecticForm p' p*s.normalizedCoefficient p) *
        displacementPhase d ^ (-intSymplecticForm p' p):=by
      rw [mul_right_comm,<- zpow_add₀ hn,add_neg_cancel,zpow_zero,one_mul]
theorem isGhostFiducialWith_of_idempotent {d r:ℕ} [NeZero d]
    (P:Matrix (Fin (d)) (Fin (d)) (ℂ)) (s:GhostFiducialData d)
    (hs:s.HasRepresentativeIndependentSummand)
    (hP:P=ghostFiducialMatrix r s (canonicalPhaseSpaceTransversal d))
    (hidempotent:P ^ 2=P):IsGhostFiducialWith r P s:=by
  have hexpansion:∀ I:PhaseSpaceTransversal d,P=ghostFiducialMatrix r s I:=by
    intro I
    exact hP.trans (ghostFiducialMatrix_eq_of_transversal r s hs _ I)
  have htrace:P.trace=(r:ℂ):=by
    rw [hexpansion (canonicalPhaseSpaceTransversal d),trace_ghostFiducialMatrix]
  exact {
    idempotent:=hidempotent
    rank_eq:=rank_eq_of_idempotent_of_trace P hidempotent htrace
    expansion:=hexpansion
  }
end SIC
end
end
section -- SICs.Quadratic.FundamentalDiscriminants
namespace SIC
public def IsFundamentalDiscriminant (Δ:ℤ):Prop:=(Squarefree Δ /\ Δ % 4=1) \/ ∃ D:ℤ,Squarefree D /\ (D % 4=2 \/ D % 4=3) /\ Δ=4*D
lemma isFundamentalDiscriminant_iff_squarefree {Δ:ℤ}:IsFundamentalDiscriminant Δ <-> (Squarefree Δ /\ Δ % 4=1) \/ ∃ D:ℤ,Squarefree D /\ (D % 4=2 \/ D % 4=3) /\ Δ=4*D:=Iff.rfl
lemma IsFundamentalDiscriminant.emod_four {Δ:ℤ} (h:IsFundamentalDiscriminant Δ) :
    Δ % 4=0 \/ Δ % 4=1 :=
  by rcases h with ⟨_,h⟩ | ⟨D,_,_,rfl⟩ <;> omega
end SIC
end
section -- SICs.Quadratic.Forms
noncomputable section
open scoped MatrixGroups
namespace SIC
public structure BinaryQF where
  a:ℤ
  b:ℤ
  c:ℤ
  deriving DecidableEq
theorem BinaryQF.ext {f g:BinaryQF} (ha:f.a=g.a) (hb:f.b=g.b) (hc:f.c=g.c):f=g:=by cases f;cases g;simp_all
namespace BinaryQF
public def eval (Q:BinaryQF) (x y:ℤ):ℤ:=Q.a*x ^ 2+Q.b*x*y+Q.c*y ^ 2
@[simp]
lemma eval_neg (Q:BinaryQF) (x y:ℤ):Q.eval (-x) (-y)=Q.eval x y:=by
  simp only [eval]
  ring
public def toQuadraticForm (Q:BinaryQF):QuadraticForm ℤ (Fin 2 -> ℤ) :=
  Q.a • QuadraticMap.proj 0 0+Q.b • QuadraticMap.proj 0 1 +
    Q.c • QuadraticMap.proj 1 1
@[simp]
lemma toQuadraticForm_apply (Q:BinaryQF) (v:Fin 2 -> ℤ) :
    Q.toQuadraticForm v=Q.eval (v 0) (v 1):=by
  simp [toQuadraticForm,eval,pow_two]
  ring
lemma toQuadraticForm_injective:Function.Injective toQuadraticForm:=by
  intro Q Q' h
  have ha:Q.a=Q'.a:=by
    simpa [eval] using DFunLike.congr_fun h ![(1:ℤ),0]
  have hc:Q.c=Q'.c:=by
    simpa [eval] using DFunLike.congr_fun h ![(0:ℤ),1]
  have habc:Q.a+Q.b+Q.c=Q'.a+Q'.b+Q'.c:=by
    simpa [eval] using DFunLike.congr_fun h ![(1:ℤ),1]
  have hb:Q.b=Q'.b:=by omega
  cases Q
  cases Q'
  simp_all
public def disc (Q:BinaryQF):ℤ:=discrim Q.a Q.b Q.c
lemma disc_eq_coefficients (Q:BinaryQF):Q.disc=Q.b ^ 2 - 4*Q.a*Q.c:=by
  simp [disc,discrim]
lemma disc_cast_eq_coefficients (Q:BinaryQF) :
    (Q.disc:ℝ)=(Q.b:ℝ) ^ 2 - 4*Q.a*Q.c:=by
  rw [disc_eq_coefficients];push_cast;ring
public def twiceSQ (Q:BinaryQF):Matrix (Fin (2)) (Fin (2)) (ℤ) :=
  !![-Q.b,-2*Q.c;2*Q.a,Q.b]
lemma twiceSQ_injective:Function.Injective twiceSQ:=by
  intro Q Q' h
  have hb:=congrArg (fun M:Matrix (Fin (2)) (Fin (2)) (ℤ) => M 0 0) h
  have hc:=congrArg (fun M:Matrix (Fin (2)) (Fin (2)) (ℤ) => M 0 1) h
  have ha:=congrArg (fun M:Matrix (Fin (2)) (Fin (2)) (ℤ) => M 1 0) h
  simp [twiceSQ] at ha hb hc
  have ha':Q.a=Q'.a:=by omega
  have hc':Q.c=Q'.c:=by omega
  cases Q
  cases Q'
  simp_all
@[simp]
lemma twiceSQ_inj {Q Q':BinaryQF}:Q.twiceSQ=Q'.twiceSQ <-> Q=Q' :=
  twiceSQ_injective.eq_iff
public def IsConductor (Q:BinaryQF) (Δ₀:ℤ) (f:ℕ):Prop :=
  IsFundamentalDiscriminant Δ₀ /\ 0 < Δ₀ /\ 0 < f /\
    Q.disc=(f:ℤ) ^ 2*Δ₀
lemma IsConductor.disc_eq {Q:BinaryQF} {Δ₀:ℤ} {f:ℕ}
    (h:Q.IsConductor Δ₀ f):Q.disc=(f:ℤ) ^ 2*Δ₀ :=
  h.2.2.2
public def IsPrimitive (Q:BinaryQF):Prop :=
  Int.gcd (Int.gcd Q.a Q.b) Q.c=1
public def IsIndefinite (Q:BinaryQF):Prop:=0 < Q.disc
public def IsIrreducible (Q:BinaryQF):Prop:=¬ IsSquare Q.disc
public def IsAdmissible (Q:BinaryQF):Prop :=
  Q.IsPrimitive /\ Q.IsIndefinite /\ Q.IsIrreducible
lemma IsAdmissible.isPrimitive {Q:BinaryQF} (hQ:Q.IsAdmissible):Q.IsPrimitive :=
  hQ.1
lemma IsAdmissible.isIndefinite {Q:BinaryQF} (hQ:Q.IsAdmissible):Q.IsIndefinite :=
  hQ.2.1
lemma IsAdmissible.isIrreducible {Q:BinaryQF} (hQ:Q.IsAdmissible):Q.IsIrreducible :=
  hQ.2.2
lemma isAdmissible_of_disc {Q:BinaryQF} (hprim:Q.IsPrimitive) (hpos:0 < Q.disc)
    (hnsq:¬ IsSquare Q.disc):Q.IsAdmissible :=
  ⟨hprim,hpos,hnsq⟩
lemma IsIndefinite.disc_pos {Q:BinaryQF} (hQ:Q.IsIndefinite):0 < Q.disc :=
  hQ
lemma IsAdmissible.disc_pos {Q:BinaryQF} (hQ:Q.IsAdmissible):0 < Q.disc :=
  hQ.isIndefinite.disc_pos
public noncomputable def rootPlus (Q:BinaryQF):ℝ :=
  (-Q.b+Real.sqrt Q.disc) / (2*Q.a)
public noncomputable def rootMinus (Q:BinaryQF):ℝ :=
  (-Q.b - Real.sqrt Q.disc) / (2*Q.a)
lemma two_mul_a_mul_rootPlus (Q:BinaryQF) (ha:Q.a ≠ 0) :
    2*(Q.a:ℝ)*Q.rootPlus=-(Q.b:ℝ)+Real.sqrt Q.disc:=by
  have ha':(Q.a:ℝ) ≠ 0:=Int.cast_ne_zero.mpr ha
  rw [rootPlus]
  field_simp
lemma IsIrreducible.a_ne_zero {Q:BinaryQF} (hQ:Q.IsIrreducible):Q.a ≠ 0:=by
  intro ha
  apply hQ
  refine ⟨Q.b,?_⟩
  simp [disc,discrim,ha,pow_two]
lemma IsAdmissible.a_ne_zero {Q:BinaryQF} (hQ:Q.IsAdmissible):Q.a ≠ 0 :=
  hQ.isIrreducible.a_ne_zero
lemma IsIrreducible.rootPlus_irrational {Q:BinaryQF} (hQ:Q.IsIrreducible)
    (hdisc:0 <= Q.disc):Irrational Q.rootPlus:=by
  have hsqrt:Irrational (Real.sqrt Q.disc) :=
    (irrational_sqrt_intCast_iff_of_nonneg hdisc).2 hQ
  have hden:(2*Q.a:ℤ) ≠ 0:=mul_ne_zero (by norm_num) hQ.a_ne_zero
  rw [rootPlus]
  simpa only [Int.cast_neg,Int.cast_mul,Int.cast_ofNat] using
    (hsqrt.intCast_add (-Q.b)).div_intCast hden
lemma IsAdmissible.rootPlus_irrational {Q:BinaryQF} (hQ:Q.IsAdmissible) :
    Irrational Q.rootPlus :=
  hQ.isIrreducible.rootPlus_irrational hQ.disc_pos.le
lemma rootPlus_satisfies_quadratic_of_disc_nonneg (Q:BinaryQF)
    (ha:Q.a ≠ 0) (hdisc:0 <= Q.disc) :
    Q.a*Q.rootPlus ^ 2+Q.b*Q.rootPlus+Q.c=0:=by
  have ha':(Q.a:ℝ) ≠ 0:=by exact_mod_cast ha
  have hdisc':(0:ℝ) <= Q.disc:=by exact_mod_cast hdisc
  have hsqrt:discrim (Q.a:ℝ) Q.b Q.c =
      Real.sqrt Q.disc*Real.sqrt Q.disc:=by
    calc
      _=(Q.disc:ℝ):=by rw [discrim,disc_cast_eq_coefficients]
      _=Real.sqrt Q.disc ^ 2:=(Real.sq_sqrt hdisc').symm
      _=_:=pow_two _
  simpa only [pow_two] using
    (quadratic_eq_zero_iff ha' hsqrt Q.rootPlus).2 (Or.inl rfl)
lemma rootMinus_satisfies_quadratic_of_disc_nonneg (Q:BinaryQF)
    (ha:Q.a ≠ 0) (hdisc:0 <= Q.disc) :
    Q.a*Q.rootMinus ^ 2+Q.b*Q.rootMinus+Q.c=0:=by
  have ha':(Q.a:ℝ) ≠ 0:=by exact_mod_cast ha
  have hdisc':(0:ℝ) <= Q.disc:=by exact_mod_cast hdisc
  have hsqrt:discrim (Q.a:ℝ) Q.b Q.c =
      Real.sqrt Q.disc*Real.sqrt Q.disc:=by
    calc
      _=(Q.disc:ℝ):=by rw [discrim,disc_cast_eq_coefficients]
      _=Real.sqrt Q.disc ^ 2:=(Real.sq_sqrt hdisc').symm
      _=_:=pow_two _
  simpa only [pow_two] using
    (quadratic_eq_zero_iff ha' hsqrt Q.rootMinus).2 (Or.inr rfl)
lemma rootPlus_satisfies_quadratic (Q:BinaryQF) (hQ:Q.IsAdmissible) :
    Q.a*Q.rootPlus ^ 2+Q.b*Q.rootPlus+Q.c=0 :=
  rootPlus_satisfies_quadratic_of_disc_nonneg Q hQ.a_ne_zero hQ.disc_pos.le
lemma rootMinus_satisfies_quadratic (Q:BinaryQF) (hQ:Q.IsAdmissible) :
    Q.a*Q.rootMinus ^ 2+Q.b*Q.rootMinus+Q.c=0 :=
  rootMinus_satisfies_quadratic_of_disc_nonneg Q hQ.a_ne_zero hQ.disc_pos.le
lemma two_mul_a_mul_rootMinus (Q:BinaryQF) (ha:Q.a ≠ 0) :
    2*(Q.a:ℝ)*Q.rootMinus=-(Q.b:ℝ) - Real.sqrt Q.disc:=by
  have ha':(Q.a:ℝ) ≠ 0:=Int.cast_ne_zero.mpr ha
  rw [rootMinus]
  field_simp
lemma rootPlus_add_rootMinus {Q:BinaryQF} (ha:Q.a ≠ 0) :
    Q.rootPlus+Q.rootMinus=-(Q.b:ℝ) / Q.a:=by
  have ha':(Q.a:ℝ) ≠ 0:=Int.cast_ne_zero.mpr ha
  simp only [rootPlus,rootMinus]
  field_simp
  ring
lemma rootPlus_mul_rootMinus {Q:BinaryQF} (ha:Q.a ≠ 0) (hdisc:0 <= Q.disc) :
    Q.rootPlus*Q.rootMinus=(Q.c:ℝ) / Q.a:=by
  have ha':(Q.a:ℝ) ≠ 0:=Int.cast_ne_zero.mpr ha
  have hs2:Real.sqrt (Q.disc:ℝ) ^ 2=(Q.disc:ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hdisc)
  simp only [rootPlus,rootMinus]
  field_simp
  nlinarith [hs2,disc_cast_eq_coefficients Q]
lemma quadratic_factorization (Q:BinaryQF) (x:ℝ) (ha:Q.a ≠ 0) (hdisc:0 <= Q.disc) :
    (Q.a:ℝ)*x ^ 2+Q.b*x+Q.c=Q.a*(x - Q.rootPlus)*(x - Q.rootMinus):=by
  have ha':(Q.a:ℝ) ≠ 0:=Int.cast_ne_zero.mpr ha
  have hsum:=rootPlus_add_rootMinus ha
  have hprod:=rootPlus_mul_rootMinus ha hdisc
  rw [eq_div_iff ha'] at hsum hprod
  linear_combination x*hsum - hprod
lemma eval_one_factorization (Q:BinaryQF) (x:ℤ) (ha:Q.a ≠ 0) (hdisc:0 <= Q.disc) :
    (Q.eval x 1:ℝ)=Q.a*((x:ℝ) - Q.rootPlus)*((x:ℝ) - Q.rootMinus):=by
  rw [<- quadratic_factorization Q x ha hdisc]
  simp [eval]
lemma eq_of_rootPlus_eq_of_disc_eq {Q Q':BinaryQF} (hQ:Q.IsIrreducible) (hdisc:0 <= Q.disc)
    (ha:0 < Q.a) (ha':0 < Q'.a) (hd:Q'.disc=Q.disc) (hρ:Q'.rootPlus=Q.rootPlus) :
    Q'=Q:=by
  have hsqrt:Irrational (Real.sqrt Q.disc) :=
    (irrational_sqrt_intCast_iff_of_nonneg hdisc).2 hQ
  have h1:=two_mul_a_mul_rootPlus Q ha.ne'
  have h2:=two_mul_a_mul_rootPlus Q' ha'.ne'
  rw [hd,hρ] at h2
  have hlin:((Q.a - Q'.a:ℤ):ℝ)*Real.sqrt Q.disc =
      ((Q.a*Q'.b - Q'.a*Q.b:ℤ):ℝ):=by
    push_cast
    linear_combination (Q'.a:ℝ)*h1 - (Q.a:ℝ)*h2
  have haa:Q.a=Q'.a:=by
    by_contra hne
    exact (hsqrt.intCast_mul (sub_ne_zero.mpr hne))
      ⟨(Q.a*Q'.b - Q'.a*Q.b:ℤ),by rw [hlin];push_cast;ring⟩
  have hbb:Q.b=Q'.b:=by
    have h0:(Q'.a*Q'.b - Q'.a*Q.b:ℤ)=0:=by
      have:=hlin
      rw [haa,sub_self,Int.cast_zero,zero_mul] at this
      exact_mod_cast this.symm
    have:Q'.a*(Q'.b - Q.b)=0:=by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha'.ne'
    · linarith
  have hcc:Q.c=Q'.c:=by
    rw [disc_eq_coefficients,disc_eq_coefficients,<- haa,<- hbb] at hd
    have:4*Q.a*(Q.c - Q'.c)=0:=by linear_combination hd
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · linarith
  exact (BinaryQF.ext haa hbb hcc).symm
public def sign (Q:BinaryQF):ℤ:=Int.sign Q.a
public def signMatrix (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℤ :=
  let γ:=M 1 0
  let δ:=M 1 1
  if γ ≠ 0 then Int.sign γ else Int.sign δ
@[simp]
lemma signMatrix_of_lowerLeft_ne {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} (h:M 1 0 ≠ 0) :
    signMatrix M=Int.sign (M 1 0):=by
  simp [signMatrix,h]
end BinaryQF
end SIC
end
end
section -- SICs.Quadratic.DegreeTwoAlgebras
noncomputable section
namespace SIC
namespace DegreeTwoAlgebra
public noncomputable def basisFinTwo (R M:Type*) [Semiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hfin:Module.finrank R M=2):Module.Basis (Fin 2) R M :=
  Module.finBasisOfFinrankEq R M hfin
lemma charpoly_lmul_eq_trace_norm_of_basis (R S:Type*) [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (b:Module.Basis (Fin 2) R S) (x:S) :
    (Algebra.lmul R S x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (Algebra.trace R S x)*Polynomial.X +
        Polynomial.C (Algebra.norm R x):=by
  rw [<- LinearMap.charpoly_toMatrix (Algebra.lmul R S x) b]
  change (Algebra.leftMulMatrix b x).charpoly=_
  rw [Matrix.charpoly_fin_two,Algebra.trace_eq_matrix_trace b,
    Algebra.norm_eq_matrix_det b]
lemma sq_eq_trace_mul_sub_norm_of_basis (R S:Type*) [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (b:Module.Basis (Fin 2) R S) (x:S) :
    x ^ 2=algebraMap R S (Algebra.trace R S x)*x -
      algebraMap R S (Algebra.norm R x):=by
  have h:=Algebra.aeval_self_charpoly_lmul (R:=R) x
  rw [charpoly_lmul_eq_trace_norm_of_basis R S b x] at h
  simp only [map_sub,map_add,map_mul,map_pow,Polynomial.aeval_X,
    Polynomial.aeval_C] at h
  linear_combination h
end DegreeTwoAlgebra
end SIC
end
end
section -- SICs.Quadratic.Discriminants
noncomputable section
namespace SIC
open Module NumberField
variable {K:Type*} [Field K] [NumberField K]
private lemma exists_quadraticIntegralBasisOne (hfin:Module.finrank ℚ K=2) :
    ∃ b:Basis (Fin 2) ℤ (NumberField.RingOfIntegers K),b 0=1:=by
  let O:=NumberField.RingOfIntegers K
  have hr:Module.finrank ℤ O=2:=by rw [NumberField.RingOfIntegers.rank,hfin]
  let b0:Basis (Fin 2) ℤ O:=(Module.finBasis ℤ O).reindex (finCongr hr)
  let c0:ℤ:=b0.repr 1 0
  let c1:ℤ:=b0.repr 1 1
  have h1:(1:O)=c0 • b0 0+c1 • b0 1:=by
    have h:=b0.sum_repr (1:O);rw [Fin.sum_univ_two] at h;exact h.symm
  have hdvd:Int.gcd c0 c1=1:=by
    set g:ℤ:=(Int.gcd c0 c1:ℤ)
    obtain ⟨q0,hq0⟩:=Int.gcd_dvd_left c0 c1
    obtain ⟨q1,hq1⟩:=Int.gcd_dvd_right c0 c1
    let x:O:=q0 • b0 0+q1 • b0 1
    have hgx:g • x=1:=by rw [h1];dsimp [x];rw [zsmul_add,smul_smul,smul_smul,<- hq0,<- hq1]
    have hnorm:Algebra.norm ℤ (g • x)=1:=by rw [hgx,map_one]
    have hpow:g ^ Module.finrank ℤ O*Algebra.norm ℤ x=1:=by
      have:=Algebra.norm_algebraMap (S:=O) (R:=ℤ) g
      have heq:(g • x:O)=algebraMap ℤ O g*x:=by rw [Algebra.smul_def]
      rw [heq,map_mul,this] at hnorm;exact hnorm
    rw [hr] at hpow
    have hgdvd:g ∣ 1:=⟨g*Algebra.norm ℤ x,by linarith⟩
    have hgnn:0 <= g:=Int.natCast_nonneg _
    have hgle:g <= 1:=Int.le_of_dvd zero_lt_one hgdvd
    have hgne:g ≠ 0:=fun h0 => by rw [h0] at hgdvd;simp at hgdvd
    exact Int.ofNat.inj (by dsimp [g] at *;omega)
  exact Module.IsUnimodular.exists_basis_zero_eq hr ⟨
    ((Int.gcdA c0 c1) • ((LinearMap.proj (R:=ℤ) (φ:=fun _:Fin 2 => ℤ) 0).comp b0.equivFun.toLinearMap) +
     (Int.gcdB c0 c1) • ((LinearMap.proj (R:=ℤ) (φ:=fun _:Fin 2 => ℤ) 1).comp b0.equivFun.toLinearMap)),by
    have hbez:c0*Int.gcdA c0 c1+c1*Int.gcdB c0 c1=1:=by
      have:=Int.gcd_eq_gcd_ab c0 c1;rw [hdvd] at this;exact this.symm
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      LinearEquiv.coe_coe,Module.Basis.equivFun_apply,smul_eq_mul]
    change Int.gcdA c0 c1*c0+Int.gcdB c0 c1*c1=1
    linarith⟩
public noncomputable def quadraticIntegralBasisOne (hfin:Module.finrank ℚ K=2) :
    Basis (Fin 2) ℤ (NumberField.RingOfIntegers K) :=
  (exists_quadraticIntegralBasisOne hfin).choose
@[simp]
lemma quadraticIntegralBasisOne_zero (hfin:Module.finrank ℚ K=2) :
    quadraticIntegralBasisOne hfin 0=1 :=
  (exists_quadraticIntegralBasisOne hfin).choose_spec
public noncomputable def quadraticIntegralGenerator (hfin:Module.finrank ℚ K=2) :
    NumberField.RingOfIntegers K :=
  quadraticIntegralBasisOne hfin 1
lemma quadratic_sq_eq_trace_mul_sub_norm (hfin:Module.finrank ℚ K=2)
    (x:NumberField.RingOfIntegers K) :
    x ^ 2=algebraMap ℤ (NumberField.RingOfIntegers K)
        (Algebra.trace ℤ (NumberField.RingOfIntegers K) x)*x -
      algebraMap ℤ (NumberField.RingOfIntegers K)
        (Algebra.norm ℤ x):=by
  let b:=quadraticIntegralBasisOne hfin
  exact DegreeTwoAlgebra.sq_eq_trace_mul_sub_norm_of_basis ℤ _ b x
lemma quadratic_discr_eq_trace_sq_sub_four_norm (hfin:Module.finrank ℚ K=2) :
    NumberField.discr K =
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (quadraticIntegralGenerator hfin) ^ 2 -
        4*Algebra.norm ℤ (quadraticIntegralGenerator hfin):=by
  let b:=quadraticIntegralBasisOne hfin
  let w:=quadraticIntegralGenerator hfin
  let t:=Algebra.trace ℤ (NumberField.RingOfIntegers K) w
  let n:=Algebra.norm ℤ w
  have hfinO:Module.finrank ℤ (NumberField.RingOfIntegers K)=2:=by
    rw [NumberField.RingOfIntegers.rank,hfin]
  have hone:Algebra.trace ℤ (NumberField.RingOfIntegers K) 1=2:=by
    simpa [hfinO] using
      (Algebra.trace_algebraMap (R:=ℤ) (S:=NumberField.RingOfIntegers K) 1)
  have hsq:=congrArg (Algebra.trace ℤ (NumberField.RingOfIntegers K))
    (quadratic_sq_eq_trace_mul_sub_norm hfin w)
  have htrsq:Algebra.trace ℤ (NumberField.RingOfIntegers K) (w ^ 2)=t ^ 2 - 2*n:=by
    simp only [map_sub] at hsq
    rw [<- Algebra.smul_def] at hsq
    simp only [map_smul,Algebra.trace_algebraMap,hfinO,nsmul_eq_mul,
      Nat.cast_ofNat,smul_eq_mul] at hsq
    simpa [t,n,pow_two] using hsq
  change NumberField.discr K=t ^ 2 - 4*n
  rw [<- NumberField.discr_eq_discr K b,Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  change Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 0*b 0) *
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 1*b 1) -
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 0*b 1) *
        Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 1*b 0)=t ^ 2 - 4*n
  have hb0:b 0=1:=quadraticIntegralBasisOne_zero hfin
  have hb1:b 1=w:=rfl
  rw [hb0,hb1]
  simp only [one_mul,mul_one]
  rw [<- pow_two,htrsq,hone]
  change 2*(t ^ 2 - 2*n) - t*t=t ^ 2 - 4*n
  ring
private lemma isUnit_of_isIntegral_generator_sub_div (hfin:Module.finrank ℚ K=2)
    (p r:ℤ) (hp:p ≠ 0)
    (hint:IsIntegral ℤ
      ((algebraMap ℤ K p)⁻¹ *
        ((quadraticIntegralGenerator hfin:NumberField.RingOfIntegers K):K) -
          (algebraMap ℤ K p)⁻¹*algebraMap ℤ K r)) :
    IsUnit p:=by
  let b:=quadraticIntegralBasisOne hfin
  let w:=quadraticIntegralGenerator hfin
  let x:K:=(algebraMap ℤ K p)⁻¹*(w:K) -
    (algebraMap ℤ K p)⁻¹*algebraMap ℤ K r
  let ox:NumberField.RingOfIntegers K:=⟨x,hint⟩
  have hpK:algebraMap ℤ K p ≠ 0:=by
    simpa using (Int.cast_ne_zero.mpr hp:(p:K) ≠ 0)
  have heq:p • ox=w - algebraMap ℤ (NumberField.RingOfIntegers K) r:=by
    have heqK:(p:K)*x=(w:K) - (r:K):=by
      dsimp [x]
      field_simp
    apply Subtype.ext
    change algebraMap (NumberField.RingOfIntegers K) K (p • ox) =
      algebraMap (NumberField.RingOfIntegers K) K
        (w - algebraMap ℤ (NumberField.RingOfIntegers K) r)
    rw [map_sub,map_zsmul]
    simp only [<- RingOfIntegers.coe_eq_algebraMap]
    have hox:((ox:NumberField.RingOfIntegers K):K)=x:=rfl
    rw [hox]
    simpa [smul_eq_mul] using heqK
  have hcoord:=congrArg (fun z:NumberField.RingOfIntegers K ↦ b.repr z 1) heq
  have hb0:b 0=1:=quadraticIntegralBasisOne_zero hfin
  have hb1:b 1=w:=rfl
  have honeCoord:b.repr (1:NumberField.RingOfIntegers K) 1=0:=by
    rw [<- hb0,Basis.repr_self]
    simp
  have hwCoord:b.repr w 1=1:=by
    rw [<- hb1,Basis.repr_self]
    simp
  have hrCoord:b.repr (r:NumberField.RingOfIntegers K) 1=0:=by
    have hr:(r:NumberField.RingOfIntegers K) =
        r • (1:NumberField.RingOfIntegers K):=by
      simp [Algebra.smul_def]
    rw [hr]
    rw [map_smul]
    simp [Finsupp.smul_apply,honeCoord]
  have hmul:p*b.repr ox 1=1:=by
    rw [map_smul,map_sub] at hcoord
    simpa [Finsupp.smul_apply,hwCoord,hrCoord] using hcoord
  rw [isUnit_iff_exists_inv]
  exact ⟨b.repr ox 1,hmul⟩
private lemma isIntegral_generator_sub_div_of_relations (hfin:Module.finrank ℚ K=2)
    (p r q c:ℤ) (hp:p ≠ 0)
    (ht:2*r -
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (quadraticIntegralGenerator hfin)=p*q)
    (hn:r ^ 2 -
        Algebra.trace ℤ (NumberField.RingOfIntegers K) (quadraticIntegralGenerator hfin)*r +
        Algebra.norm ℤ (quadraticIntegralGenerator hfin)=p ^ 2*c) :
    IsIntegral ℤ
      ((algebraMap ℤ K p)⁻¹ *
        ((quadraticIntegralGenerator hfin:NumberField.RingOfIntegers K):K) -
          (algebraMap ℤ K p)⁻¹*algebraMap ℤ K r):=by
  let w:=quadraticIntegralGenerator hfin
  let t:=Algebra.trace ℤ (NumberField.RingOfIntegers K) w
  let n:=Algebra.norm ℤ w
  let x:K:=(algebraMap ℤ K p)⁻¹*(w:K) -
    (algebraMap ℤ K p)⁻¹*algebraMap ℤ K r
  refine ⟨Polynomial.X ^ 2+Polynomial.C q*Polynomial.X+Polynomial.C c,
    by monicity <;> norm_num,?_⟩
  have hpK:(p:K) ≠ 0:=Int.cast_ne_zero.mpr hp
  have hwO:=quadratic_sq_eq_trace_mul_sub_norm hfin w
  have hw:(w:K) ^ 2=(t:K)*(w:K) - (n:K):=by
    have:=congrArg (algebraMap (NumberField.RingOfIntegers K) K) hwO
    simpa [t,n,Algebra.smul_def,<- RingOfIntegers.coe_eq_algebraMap] using this
  have htK:=congrArg (fun z:ℤ ↦ (z:K)) ht
  have hnK:=congrArg (fun z:ℤ ↦ (z:K)) hn
  change Polynomial.eval₂ (algebraMap ℤ K) x
    (Polynomial.X ^ 2+Polynomial.C q*Polynomial.X+Polynomial.C c)=0
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_C]
  dsimp [x]
  field_simp
  push_cast at htK hnK
  change (2:K)*(r:K) - (t:K)=(p:K)*(q:K) at htK
  change (r:K) ^ 2 - (t:K)*(r:K)+(n:K) =
    (p:K) ^ 2*(c:K) at hnK
  linear_combination hw - hnK - ((w:K) - (r:K))*htK
theorem isFundamentalDiscriminant_numberField_discr
    (hfin:Module.finrank ℚ K=2) :
    IsFundamentalDiscriminant (NumberField.discr K):=by
  rw [isFundamentalDiscriminant_iff_squarefree]
  let w:=quadraticIntegralGenerator hfin
  let t:=Algebra.trace ℤ (NumberField.RingOfIntegers K) w
  let n:=Algebra.norm ℤ w
  have hdisc:NumberField.discr K=t ^ 2 - 4*n :=
    quadratic_discr_eq_trace_sq_sub_four_norm hfin
  have htwo:¬ IsUnit (2:ℤ):=by
    rw [Int.isUnit_iff]
    omega
  rcases t.even_or_odd with htEven | htOdd
  · rcases htEven with ⟨s,hs⟩
    have ht:t=2*s:=by omega
    let D:=s ^ 2 - n
    have hdiscD:NumberField.discr K=4*D:=by
      rw [hdisc,ht]
      dsimp [D]
      ring
    refine Or.inr ⟨D,?_,?_,hdiscD⟩
    · intro x hx
      by_cases hx0:x=0
      · subst x
        have hD0:D=0:=by simpa using hx
        exact False.elim (NumberField.discr_ne_zero K (by simp [hdiscD,hD0]))
      obtain ⟨u,hu⟩:=hx
      have hD:D=x ^ 2*u:=by
        simpa [pow_two] using hu
      have hIntegral:=isIntegral_generator_sub_div_of_relations hfin x s 0 (-u) hx0
        (by change 2*s - t=x*0;omega) (by
          change s ^ 2 - t*s+n=x ^ 2*-u
          rw [ht]
          have:s ^ 2 - n=x ^ 2*u:=by simpa [D] using hD
          linear_combination -this)
      exact isUnit_of_isIntegral_generator_sub_div hfin x s hx0 hIntegral
    · have hnonneg:0 <= D % 4:=Int.emod_nonneg D (by norm_num)
      have hlt:D % 4 < 4:=Int.emod_lt_of_pos D (by norm_num)
      have hcases:D % 4=0 \/ D % 4=1 \/ D % 4=2 \/ D % 4=3:=by omega
      rcases hcases with h0 | h1 | h2 | h3
      · exfalso
        have hdvd:(4:ℤ) ∣ D:=Int.dvd_iff_emod_eq_zero.mpr h0
        obtain ⟨u,hu⟩:=hdvd
        have hIntegral:=isIntegral_generator_sub_div_of_relations hfin 2 s 0 (-u)
          (by norm_num) (by change 2*s - t=2*0;omega) (by
            change s ^ 2 - t*s+n=(2:ℤ) ^ 2*-u
            rw [ht]
            have hDu:D=4*u:=by simpa [mul_comm] using hu
            dsimp [D] at hDu
            linear_combination -hDu)
        exact htwo (isUnit_of_isIntegral_generator_sub_div hfin 2 s (by norm_num) hIntegral)
      · exfalso
        have hsubmod:(D - 1) % 4=0:=by omega
        have hdvd:(4:ℤ) ∣ D - 1:=Int.dvd_iff_emod_eq_zero.mpr hsubmod
        obtain ⟨u,hu⟩:=hdvd
        have hIntegral:=isIntegral_generator_sub_div_of_relations hfin 2 (s+1) 1 (-u)
          (by norm_num) (by change 2*(s+1) - t=2*1;omega) (by
            change (s+1) ^ 2 - t*(s+1)+n=(2:ℤ) ^ 2*-u
            rw [ht]
            have hDu:D - 1=4*u:=by simpa [mul_comm] using hu
            dsimp [D] at hDu
            linear_combination -hDu)
        exact htwo
          (isUnit_of_isIntegral_generator_sub_div hfin 2 (s+1) (by norm_num) hIntegral)
      · exact Or.inl h2
      · exact Or.inr h3
  · rcases htOdd with ⟨s,hs⟩
    have ht:t=2*s+1:=by omega
    refine Or.inl ⟨?_,?_⟩
    · intro x hx
      obtain ⟨u,hu⟩:=hx
      have hxu:NumberField.discr K=x ^ 2*u:=by
        simpa [pow_two] using hu
      rcases x.even_or_odd with hxEven | hxOdd
      · rcases hxEven with ⟨k,hk⟩
        have hxk:x=2*k:=by omega
        exfalso
        rw [hdisc,ht,hxk] at hxu
        have hcontra:4*(s ^ 2+s - n)+1=4*(k ^ 2*u):=by
          calc
            4*(s ^ 2+s - n)+1=(2*s+1) ^ 2 - 4*n:=by ring
            _=(2*k) ^ 2*u:=hxu
            _=4*(k ^ 2*u):=by ring
        omega
      · rcases hxOdd with ⟨k,hk⟩
        have hxk:x=2*k+1:=by omega
        let r:=(k+1)*t
        let c:=n+k*(k+1)*u
        have htsq:t ^ 2=4*n+x ^ 2*u:=by
          calc
            t ^ 2=(t ^ 2 - 4*n)+4*n:=by ring
            _=NumberField.discr K+4*n:=by rw [hdisc]
            _=x ^ 2*u+4*n:=by rw [hxu]
            _=4*n+x ^ 2*u:=by ring
        have hIntegral:=isIntegral_generator_sub_div_of_relations hfin x r t c
          (by
            intro hx0
            rw [hx0] at hxk
            omega)
          (by
            dsimp [r]
            rw [hxk]
            ring)
          (by
            dsimp [r,c]
            calc
              ((k+1)*t) ^ 2 - t*((k+1)*t)+n =
                  k*(k+1)*t ^ 2+n:=by ring
              _=k*(k+1)*(4*n+x ^ 2*u)+n:=by rw [htsq]
              _=x ^ 2*(n+k*(k+1)*u):=by rw [hxk];ring)
        exact isUnit_of_isIntegral_generator_sub_div hfin x r
          (by
            intro hx0
            rw [hx0] at hxk
            omega) hIntegral
    · have heq:NumberField.discr K=4*(s ^ 2+s - n)+1:=by
        rw [hdisc,ht]
        ring
      rw [heq]
      omega
theorem not_isSquare_numberField_discr (hfin:Module.finrank ℚ K=2) :
    ¬ IsSquare (NumberField.discr K):=by
  rintro ⟨m,hm⟩
  have hgt:2 < |NumberField.discr K| :=
    NumberField.abs_discr_gt_two (by rw [hfin];norm_num)
  rcases isFundamentalDiscriminant_iff_squarefree.mp
    (isFundamentalDiscriminant_numberField_discr (K:=K) hfin) with
    ⟨hsq,-⟩ | ⟨D,hD,hD4,hDeq⟩
  ·
    have hu:IsUnit m:=hsq m ⟨1,by rw [hm];ring⟩
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> rw [hm] at hgt <;> norm_num at hgt
  ·
    rw [hDeq] at hm
    have hmeven:∃ k:ℤ,m=2*k:=by
      rcases Int.even_or_odd m with ⟨k,hk⟩ | ⟨k,hk⟩
      · exact ⟨k,by omega⟩
      · exfalso
        obtain ⟨u,hu⟩:∃ u:ℤ,m*m=4*u+1:=⟨k*k+k,by rw [hk];ring⟩
        omega
    obtain ⟨k,rfl⟩:=hmeven
    have hDk:D=k*k:=by nlinarith
    have hu:IsUnit k:=hD k ⟨1,by rw [hDk];ring⟩
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> rw [hDk] at hD4 <;> omega
theorem exists_int_add_mul_quadraticIntegralGenerator
    (hfin:Module.finrank ℚ K=2) (x:NumberField.RingOfIntegers K) :
    ∃ a b:ℤ,(x:K)=(a:K) +
      (b:K)*((quadraticIntegralGenerator hfin:NumberField.RingOfIntegers K):K):=by
  let basis:=quadraticIntegralBasisOne hfin
  refine ⟨basis.repr x 0,basis.repr x 1,?_⟩
  have hx:x =
      basis.repr x 0 • (1:NumberField.RingOfIntegers K) +
        basis.repr x 1 • quadraticIntegralGenerator hfin:=by
    calc
      x=∑ i,basis.repr x i • basis i:=(basis.sum_repr x).symm
      _=basis.repr x 0 • (1:NumberField.RingOfIntegers K) +
          basis.repr x 1 • quadraticIntegralGenerator hfin:=by
        simp [Fin.sum_univ_two,basis,quadraticIntegralGenerator]
  have hxK:=congrArg (algebraMap (NumberField.RingOfIntegers K) K) hx
  simpa [map_zsmul,zsmul_eq_mul,<- RingOfIntegers.coe_eq_algebraMap] using hxK
end SIC
end
end
section -- SICs.Quadratic.RealFields
noncomputable section
namespace SIC
open NumberField NumberField.InfinitePlace
public noncomputable def realEmbeddingAt (K:Type*) [Field K] [_numberFieldK:NumberField K]
    [NumberField.IsTotallyReal K] (w:InfinitePlace K):K →+* ℝ :=
  embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
lemma realEmbeddingAt_coe_ne_zero {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {a:NumberField.RingOfIntegers K} (ha:a ≠ 0)
    (w:InfinitePlace K):realEmbeddingAt K w (a:K) ≠ 0 :=
  (map_ne_zero (realEmbeddingAt K w)).mpr
    (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
lemma irrational_realEmbeddingAt_of_ne {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {v w:InfinitePlace K} {x:K}
    (h:realEmbeddingAt K v x ≠ realEmbeddingAt K w x) :
    Irrational (realEmbeddingAt K v x):=by
  rintro ⟨q,hq⟩
  apply h
  have hx:x=(q:K):=(realEmbeddingAt K v).injective (by simpa using hq.symm)
  rw [hx,map_ratCast,map_ratCast]
lemma realEmbeddingAt_injective {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K]:Function.Injective (realEmbeddingAt K):=by
  intro v w h
  calc
    v=InfinitePlace.mk v.embedding:=(InfinitePlace.mk_embedding v).symm
    _=InfinitePlace.mk w.embedding:=by
      congr 1
      apply RingHom.ext
      intro x
      calc
        v.embedding x=((realEmbeddingAt K v x:ℝ):ℂ) :=
          (embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal v) x).symm
        _=((realEmbeddingAt K w x:ℝ):ℂ) :=
          congrArg Complex.ofReal (RingHom.congr_fun h x)
        _=w.embedding x :=
          embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal w) x
    _=w:=InfinitePlace.mk_embedding w
lemma apply_eq_realEmbeddingAt_of_mk_eq {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {φ:K →+* ℂ} {w:InfinitePlace K}
    (h:InfinitePlace.mk φ=w) (x:K):φ x=(realEmbeddingAt K w x:ℂ):=by
  have hmk:InfinitePlace.mk φ=InfinitePlace.mk w.embedding :=
    h.trans (InfinitePlace.mk_embedding w).symm
  have heq:φ=w.embedding:=by
    rcases InfinitePlace.mk_eq_iff.mp hmk with hφ | hφ
    · exact hφ
    · calc
        φ=ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) :=
          (ComplexEmbedding.involutive_conjugate K φ).symm
        _=ComplexEmbedding.conjugate w.embedding:=congrArg _ hφ
        _=w.embedding:=ComplexEmbedding.isReal_iff.mp
          (InfinitePlace.isReal_iff.mp (NumberField.IsTotallyReal.isReal w))
  calc
    φ x=w.embedding x:=RingHom.congr_fun heq x
    _=(realEmbeddingAt K w x:ℂ) :=
      (InfinitePlace.embedding_of_isReal_apply
        (NumberField.IsTotallyReal.isReal w) x).symm
theorem mk_realEmbeddingAt {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (w:InfinitePlace K) :
    InfinitePlace.mk (Complex.ofRealHom.comp (realEmbeddingAt K w))=w:=by
  calc
    _=InfinitePlace.mk w.embedding:=by
      congr 1
      apply RingHom.ext
      intro x
      exact InfinitePlace.embedding_of_isReal_apply
        (NumberField.IsTotallyReal.isReal w) x
    _=w:=InfinitePlace.mk_embedding w
public structure RealQuadraticFieldData (K:Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] where
  finrank_eq_two:Module.finrank ℚ K=2
  place:InfinitePlace K
variable {K:Type*} [Field K] [NumberField K]
theorem sq_eq_trace_mul_sub_norm (hfin:Module.finrank ℚ K=2) (β:K) :
    β ^ 2=(Algebra.trace ℚ K β:K)*β - (Algebra.norm ℚ β:K):=by
  simpa only [eq_ratCast] using
    DegreeTwoAlgebra.sq_eq_trace_mul_sub_norm_of_basis ℚ K
      (DegreeTwoAlgebra.basisFinTwo ℚ K hfin) β
theorem map_sq_eq_trace_mul_sub_norm (hfin:Module.finrank ℚ K=2) (f:K →+* ℝ) (β:K) :
    f β ^ 2=(Algebra.trace ℚ K β:ℝ)*f β - (Algebra.norm ℚ β:ℝ):=by
  have h:=congrArg f (sq_eq_trace_mul_sub_norm hfin β)
  simpa only [map_pow,map_mul,map_sub,map_ratCast] using h
namespace RealQuadraticFieldData
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
lemma discr_fundamental (F:RealQuadraticFieldData K) :
    IsFundamentalDiscriminant (NumberField.discr K) :=
  isFundamentalDiscriminant_numberField_discr F.finrank_eq_two
lemma discr_pos (_F:RealQuadraticFieldData K):0 < NumberField.discr K:=by
  have hsign:=NumberField.sign_discr K
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero] at hsign
  norm_num at hsign
  exact hsign
lemma card_infinitePlace_eq_two (F:RealQuadraticFieldData K) :
    Fintype.card (InfinitePlace K)=2:=by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero]
  rw [<- NumberField.IsTotallyReal.finrank K,F.finrank_eq_two]
lemma exists_ne_place (F:RealQuadraticFieldData K):∃ w:InfinitePlace K,w ≠ F.place:=by
  have h:1 < Fintype.card (InfinitePlace K):=by rw [F.card_infinitePlace_eq_two];omega
  exact Fintype.exists_ne_of_one_lt_card h F.place
public noncomputable def otherPlace (F:RealQuadraticFieldData K):InfinitePlace K :=
  Classical.choose F.exists_ne_place
lemma otherPlace_ne_place (F:RealQuadraticFieldData K):F.otherPlace ≠ F.place :=
  Classical.choose_spec F.exists_ne_place
lemma eq_place_or_eq (F:RealQuadraticFieldData K) {w₂:InfinitePlace K} (hw₂:w₂ ≠ F.place)
    (w:InfinitePlace K):w=F.place \/ w=w₂:=by
  classical
  by_cases hw:w=F.place
  · exact Or.inl hw
  · right
    by_contra hw'
    have hcard:({F.place,w₂,w}:Finset (InfinitePlace K)).card=3:=by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_pair (Ne.symm hw')]
      · simp only [Finset.mem_insert,Finset.mem_singleton]
        exact not_or_intro (Ne.symm hw₂) (Ne.symm hw)
    have hle:=Finset.card_le_univ ({F.place,w₂,w}:Finset (InfinitePlace K))
    rw [hcard,F.card_infinitePlace_eq_two] at hle
    omega
lemma eq_place_or_eq_otherPlace (F:RealQuadraticFieldData K) (w:InfinitePlace K) :
    w=F.place \/ w=F.otherPlace :=
  F.eq_place_or_eq F.otherPlace_ne_place w
lemma apply_eq_realEmbeddingAt_otherPlace (F:RealQuadraticFieldData K) {φ:K →+* ℂ}
    (hφ:∃ z:K,φ z ≠ (realEmbeddingAt K F.place z:ℂ)) (x:K) :
    φ x=(realEmbeddingAt K F.otherPlace x:ℂ):=by
  rcases F.eq_place_or_eq_otherPlace (InfinitePlace.mk φ) with hplace | hother
  · obtain ⟨z,hz⟩:=hφ
    exact (hz (apply_eq_realEmbeddingAt_of_mk_eq hplace z)).elim
  · exact apply_eq_realEmbeddingAt_of_mk_eq hother x
private def complexEmbeddingAt (w:InfinitePlace K):K →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp (realEmbeddingAt K w)).toRatAlgHom
private lemma complexEmbeddingAt_ne {v w:InfinitePlace K} (h:v ≠ w) :
    complexEmbeddingAt v ≠ complexEmbeddingAt w:=by
  intro heq
  apply h
  apply realEmbeddingAt_injective
  ext x
  apply Complex.ofReal_injective
  exact DFunLike.congr_fun heq x
private lemma univ_complexEmbeddings [DecidableEq (K →ₐ[ℚ] ℂ)]
    (F:RealQuadraticFieldData K) {w₂:InfinitePlace K}
    (hw₂:w₂ ≠ F.place) :
    (Finset.univ:Finset (K →ₐ[ℚ] ℂ)) =
      {complexEmbeddingAt F.place,complexEmbeddingAt w₂}:=by
  classical
  symm
  apply Finset.eq_univ_iff_forall.mpr
  intro σ
  rcases F.eq_place_or_eq hw₂ (InfinitePlace.mk σ.toRingHom) with h | h
  · have heq:σ=complexEmbeddingAt F.place:=by
      ext x
      exact apply_eq_realEmbeddingAt_of_mk_eq h x
    simp [heq]
  · have heq:σ=complexEmbeddingAt w₂:=by
      ext x
      exact apply_eq_realEmbeddingAt_of_mk_eq h x
    simp [heq]
theorem add_eq_and_mul_eq_realEmbeddingAt (F:RealQuadraticFieldData K)
    {w₂:InfinitePlace K} (hw₂:w₂ ≠ F.place) {β:K} :
    realEmbeddingAt K F.place β+realEmbeddingAt K w₂ β =
        ((Algebra.trace ℚ K β:ℚ):ℝ) /\
      realEmbeddingAt K F.place β*realEmbeddingAt K w₂ β =
        ((Algebra.norm ℚ β:ℚ):ℝ):=by
  classical
  have hne:=complexEmbeddingAt_ne hw₂.symm
  constructor
  · apply Complex.ofReal_injective
    have h:=trace_eq_sum_embeddings (K:=ℚ) (L:=K) ℂ (x:=β)
    rw [F.univ_complexEmbeddings hw₂,Finset.sum_pair hne] at h
    simpa only [complexEmbeddingAt,RingHom.toRatAlgHom_apply,RingHom.comp_apply,
      Complex.ofRealHom_eq_coe,Complex.ofReal_add,Complex.ofReal_ratCast,
      eq_ratCast] using h.symm
  · apply Complex.ofReal_injective
    have h:=Algebra.norm_eq_prod_embeddings ℚ ℂ β
    rw [F.univ_complexEmbeddings hw₂,Finset.prod_pair hne] at h
    simpa only [complexEmbeddingAt,RingHom.toRatAlgHom_apply,RingHom.comp_apply,
      Complex.ofRealHom_eq_coe,Complex.ofReal_mul,Complex.ofReal_ratCast,
      eq_ratCast] using h.symm
theorem add_realEmbeddingAt_eq_trace (F:RealQuadraticFieldData K)
    {w₂:InfinitePlace K} (hw₂:w₂ ≠ F.place) {β:K} :
    realEmbeddingAt K F.place β+realEmbeddingAt K w₂ β =
      ((Algebra.trace ℚ K β:ℚ):ℝ) :=
  (F.add_eq_and_mul_eq_realEmbeddingAt hw₂).1
theorem mul_realEmbeddingAt_eq_norm (F:RealQuadraticFieldData K)
    {w₂:InfinitePlace K} (hw₂:w₂ ≠ F.place) {β:K} :
    realEmbeddingAt K F.place β*realEmbeddingAt K w₂ β =
      ((Algebra.norm ℚ β:ℚ):ℝ) :=
  (F.add_eq_and_mul_eq_realEmbeddingAt hw₂).2
theorem sub_sq_realEmbeddingAt_eq (F:RealQuadraticFieldData K)
    {w₂:InfinitePlace K} (hw₂:w₂ ≠ F.place) {β:K} :
    (realEmbeddingAt K F.place β - realEmbeddingAt K w₂ β) ^ 2 =
      ((Algebra.trace ℚ K β:ℚ):ℝ) ^ 2 - 4*((Algebra.norm ℚ β:ℚ):ℝ):=by
  rw [<- F.add_realEmbeddingAt_eq_trace hw₂,<- F.mul_realEmbeddingAt_eq_norm hw₂]
  ring
theorem add_realEmbeddingAt_otherPlace_eq_trace (F:RealQuadraticFieldData K) (β:K) :
    realEmbeddingAt K F.place β+realEmbeddingAt K F.otherPlace β =
      ((Algebra.trace ℚ K β:ℚ):ℝ) :=
  F.add_realEmbeddingAt_eq_trace F.otherPlace_ne_place
theorem mul_realEmbeddingAt_otherPlace_eq_norm (F:RealQuadraticFieldData K) (β:K) :
    realEmbeddingAt K F.place β*realEmbeddingAt K F.otherPlace β =
      ((Algebra.norm ℚ β:ℚ):ℝ) :=
  F.mul_realEmbeddingAt_eq_norm F.otherPlace_ne_place
theorem trace_sub_realEmbeddings (F:RealQuadraticFieldData K) (α:K) :
    realEmbeddingAt K F.place ((Algebra.trace ℚ K α:K) - α) =
        realEmbeddingAt K F.otherPlace α /\
      realEmbeddingAt K F.otherPlace ((Algebra.trace ℚ K α:K) - α) =
        realEmbeddingAt K F.place α:=by
  have h:=F.add_realEmbeddingAt_otherPlace_eq_trace α
  constructor <;> simp only [map_sub,map_ratCast] <;> linarith
theorem sub_sq_realEmbeddingAt_otherPlace_eq (F:RealQuadraticFieldData K) (β:K) :
    (realEmbeddingAt K F.place β - realEmbeddingAt K F.otherPlace β) ^ 2 =
      ((Algebra.trace ℚ K β:ℚ):ℝ) ^ 2 - 4*((Algebra.norm ℚ β:ℚ):ℝ) :=
  F.sub_sq_realEmbeddingAt_eq F.otherPlace_ne_place
public def IsTotallyPositive (F:RealQuadraticFieldData K) (c:K):Prop :=
  0 < realEmbeddingAt K F.place c /\ 0 < realEmbeddingAt K F.otherPlace c
theorem IsTotallyPositive.mk {F:RealQuadraticFieldData K} {c:K}
    (hplace:0 < realEmbeddingAt K F.place c)
    (hother:0 < realEmbeddingAt K F.otherPlace c):F.IsTotallyPositive c :=
  ⟨hplace,hother⟩
theorem IsTotallyPositive.place_pos {F:RealQuadraticFieldData K} {c:K}
    (hc:F.IsTotallyPositive c):0 < realEmbeddingAt K F.place c :=
  hc.1
theorem IsTotallyPositive.otherPlace_pos {F:RealQuadraticFieldData K} {c:K}
    (hc:F.IsTotallyPositive c):0 < realEmbeddingAt K F.otherPlace c :=
  hc.2
theorem IsTotallyPositive.ne_zero {F:RealQuadraticFieldData K} {c:K}
    (hc:F.IsTotallyPositive c):c ≠ 0:=by
  intro h
  have hc':=hc.place_pos
  rw [h,map_zero] at hc'
  exact (lt_irrefl 0 hc')
theorem IsTotallyPositive.mul {F:RealQuadraticFieldData K} {a b:K}
    (ha:F.IsTotallyPositive a) (hb:F.IsTotallyPositive b) :
    F.IsTotallyPositive (a*b):=by
  apply IsTotallyPositive.mk
  · rw [map_mul];exact mul_pos ha.place_pos hb.place_pos
  · rw [map_mul];exact mul_pos ha.otherPlace_pos hb.otherPlace_pos
theorem IsTotallyPositive.inv {F:RealQuadraticFieldData K} {c:K}
    (hc:F.IsTotallyPositive c):F.IsTotallyPositive c⁻¹:=by
  exact ⟨by simpa only [map_inv₀] using inv_pos.mpr hc.place_pos,
    by simpa only [map_inv₀] using inv_pos.mpr hc.otherPlace_pos⟩
theorem IsTotallyPositive.trace_sub {F:RealQuadraticFieldData K} {c:K}
    (hc:F.IsTotallyPositive c) :
    F.IsTotallyPositive ((Algebra.trace ℚ K c:K) - c):=by
  exact ⟨(F.trace_sub_realEmbeddings c).1 ▸ hc.otherPlace_pos,
    (F.trace_sub_realEmbeddings c).2 ▸ hc.place_pos⟩
theorem norm_trace_sub (F:RealQuadraticFieldData K) (α:K) :
    Algebra.norm ℚ ((Algebra.trace ℚ K α:K) - α)=Algebra.norm ℚ α:=by
  let δ:K:=(Algebra.trace ℚ K α:K) - α
  obtain ⟨hplace,hother⟩:=F.trace_sub_realEmbeddings α
  have hn:=F.mul_realEmbeddingAt_otherPlace_eq_norm δ
  rw [hplace,hother,mul_comm,F.mul_realEmbeddingAt_otherPlace_eq_norm α] at hn
  exact_mod_cast hn.symm
end RealQuadraticFieldData
theorem liesOver_realEmbeddingAt {K H:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field H] [Algebra K H]
    (ψ:H →+* ℂ) (w:InfinitePlace K)
    (hψ:∀ a:K,ψ (algebraMap K H a)=(realEmbeddingAt K w a:ℂ)) :
    (InfinitePlace.mk ψ).LiesOver w:=by
  have hcomp:ψ.comp (algebraMap K H) =
      Complex.ofRealHom.comp (realEmbeddingAt K w):=RingHom.ext hψ
  have hcomap:(InfinitePlace.mk ψ).comap (algebraMap K H)=w:=by
    rw [InfinitePlace.comap_mk,hcomp,mk_realEmbeddingAt]
  exact ⟨congrArg Subtype.val hcomap⟩
theorem mapped_liesOver_otherPlace {K H:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field H] [Algebra K H]
    (F:RealQuadraticFieldData K) (τ:ℂ ≃ₐ[ℚ] ℂ)
    (hτ:∃ a:K,τ (realEmbeddingAt K F.place a:ℂ) ≠
      (realEmbeddingAt K F.place a:ℂ))
    (ψ:H →+* ℂ)
    (hψ:∀ a:K,ψ (algebraMap K H a)=(realEmbeddingAt K F.place a:ℂ)) :
    (InfinitePlace.mk (τ.toRingEquiv.toRingHom.comp ψ)).LiesOver F.otherPlace:=by
  have hmove:∃ a:K,
      (τ.toRingEquiv.toRingHom.comp
        (Complex.ofRealHom.comp (realEmbeddingAt K F.place))) a ≠
          (realEmbeddingAt K F.place a:ℂ):=by
    obtain ⟨a,ha⟩:=hτ
    refine ⟨a,?_⟩
    change τ (realEmbeddingAt K F.place a:ℂ) ≠ _
    exact ha
  apply liesOver_realEmbeddingAt _ F.otherPlace
  intro a
  change τ (ψ (algebraMap K H a))=_
  rw [hψ]
  exact F.apply_eq_realEmbeddingAt_otherPlace hmove a
end SIC
end
end
section -- SICs.Quadratic.Towers
noncomputable section
namespace SIC
open NumberField NumberField.InfinitePlace
public def IsFundamentalPositiveNormUnit
    {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (w:InfinitePlace K) (epsilon:(NumberField.RingOfIntegers K)ˣ):Prop :=
  Algebra.norm ℚ (epsilon:K)=1 /\
    1 < realEmbeddingAt K w (epsilon:K) /\
    ∀ u:(NumberField.RingOfIntegers K)ˣ,
      Algebra.norm ℚ (u:K)=1 ->
      1 < realEmbeddingAt K w (u:K) ->
      realEmbeddingAt K w (epsilon:K) <= realEmbeddingAt K w (u:K)
lemma IsFundamentalPositiveNormUnit.norm_eq_one
    {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {w:InfinitePlace K} {epsilon:(NumberField.RingOfIntegers K)ˣ}
    (h:IsFundamentalPositiveNormUnit w epsilon) :
    Algebra.norm ℚ (epsilon:K)=1 :=
  h.1
lemma IsFundamentalPositiveNormUnit.one_lt
    {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {w:InfinitePlace K} {epsilon:(NumberField.RingOfIntegers K)ˣ}
    (h:IsFundamentalPositiveNormUnit w epsilon) :
    1 < realEmbeddingAt K w (epsilon:K) :=
  h.2.1
lemma IsFundamentalPositiveNormUnit.minimal
    {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {w:InfinitePlace K} {epsilon:(NumberField.RingOfIntegers K)ˣ}
    (h:IsFundamentalPositiveNormUnit w epsilon)
    (u:(NumberField.RingOfIntegers K)ˣ) (hnorm:Algebra.norm ℚ (u:K)=1)
    (hone:1 < realEmbeddingAt K w (u:K)) :
    realEmbeddingAt K w (epsilon:K) <= realEmbeddingAt K w (u:K) :=
  h.2.2 u hnorm hone
public structure RealQuadraticUnitData (K:Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] extends RealQuadraticFieldData K where
  epsilon:(NumberField.RingOfIntegers K)ˣ
  epsilon_isFundamental:IsFundamentalPositiveNormUnit place epsilon
lemma RealQuadraticUnitData.discr_fundamental
    {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (T:RealQuadraticUnitData K):IsFundamentalDiscriminant (NumberField.discr K) :=
  T.toRealQuadraticFieldData.discr_fundamental
namespace RealQuadraticFieldData
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
lemma unitRank_eq_one (F:RealQuadraticFieldData K):NumberField.Units.rank K=1:=by
  rw [NumberField.Units.rank,F.card_infinitePlace_eq_two]
public noncomputable def fundIndex (F:RealQuadraticFieldData K) :
    Fin (NumberField.Units.rank K) :=
  ⟨0,by rw [F.unitRank_eq_one];omega⟩
public noncomputable def rawFundamentalUnit (F:RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  NumberField.Units.fundSystem K F.fundIndex
lemma rawFundamentalUnit_not_mem_torsion (F:RealQuadraticFieldData K) :
    F.rawFundamentalUnit ∉ NumberField.Units.torsion K:=by
  intro htor
  have hzero:Additive.ofMul
      (QuotientGroup.mk F.rawFundamentalUnit :
        (NumberField.RingOfIntegers K)ˣ ⧸ NumberField.Units.torsion K)=0:=by
    rw [ofMul_eq_zero,QuotientGroup.eq_one_iff]
    exact htor
  change Additive.ofMul
      (QuotientGroup.mk (NumberField.Units.fundSystem K F.fundIndex))=0 at hzero
  rw [NumberField.Units.fundSystem_mk] at hzero
  let _:Module ℤ
      (Additive ((NumberField.RingOfIntegers K)ˣ ⧸ NumberField.Units.torsion K)) :=
    AddCommGroup.toIntModule
      (Additive ((NumberField.RingOfIntegers K)ˣ ⧸ NumberField.Units.torsion K))
  have hrepr:=congrArg
    (fun v => (NumberField.Units.basisModTorsion K).repr v F.fundIndex) hzero
  simp at hrepr
lemma unit_eq_one_or_neg_one_of_mem_torsion (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ) (hu:u ∈ NumberField.Units.torsion K) :
    u=1 \/ u=-1:=by
  have hw:=NumberField.IsTotallyReal.isReal F.place
  have hplace:F.place (u:K)=1:=(NumberField.Units.mem_torsion K).mp hu F.place
  have hnorm:=norm_embedding_of_isReal hw (u:K)
  rw [hplace] at hnorm
  have habs:|realEmbeddingAt K F.place (u:K)|=1:=by
    simpa [realEmbeddingAt,Real.norm_eq_abs] using hnorm
  rcases (abs_eq (zero_le_one:(0:ℝ) <= 1)).mp habs with hvalue | hvalue
  · left
    apply NumberField.Units.coe_injective K
    apply (realEmbeddingAt K F.place).injective
    simpa using hvalue
  · right
    apply NumberField.Units.coe_injective K
    apply (realEmbeddingAt K F.place).injective
    simpa using hvalue
lemma exists_eq_torsion_mul_rawFundamentalUnit_zpow (F:RealQuadraticFieldData K)
    (x:(NumberField.RingOfIntegers K)ˣ) :
    ∃ (ζ:(NumberField.RingOfIntegers K)ˣ) (k:ℤ),
      ζ ∈ NumberField.Units.torsion K /\ x=ζ*F.rawFundamentalUnit ^ k:=by
  classical
  obtain ⟨⟨ζ,exponent⟩,hx,_⟩:=NumberField.Units.exist_unique_eq_mul_prod K x
  refine ⟨ζ,exponent F.fundIndex,ζ.property,?_⟩
  rw [hx]
  congr 1
  rw [Finset.prod_eq_single F.fundIndex]
  · rfl
  · intro i _ hi
    exfalso
    apply hi
    apply Fin.ext
    change i.val=0
    have hilower:0 <= i.val:=Nat.zero_le _
    have hiupper:i.val < 1:=by simpa [F.unitRank_eq_one] using i.isLt
    omega
  · simp
lemma exists_eq_rawFundamentalUnit_zpow_or_neg (F:RealQuadraticFieldData K)
    (x:(NumberField.RingOfIntegers K)ˣ) :
    ∃ k:ℤ,x=F.rawFundamentalUnit ^ k \/ x=-(F.rawFundamentalUnit ^ k):=by
  obtain ⟨ζ,k,hζ,hx⟩:=F.exists_eq_torsion_mul_rawFundamentalUnit_zpow x
  rcases F.unit_eq_one_or_neg_one_of_mem_torsion ζ hζ with rfl | rfl
  · exact ⟨k,Or.inl (by simpa using hx)⟩
  · exact ⟨k,Or.inr (by simpa using hx)⟩
end RealQuadraticFieldData
namespace RealQuadraticUnitData
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
lemma discr_pos (T:RealQuadraticUnitData K):0 < NumberField.discr K :=
  T.toRealQuadraticFieldData.discr_pos
public noncomputable def epsilonReal (T:RealQuadraticUnitData K):ℝ :=
  realEmbeddingAt K T.place (T.epsilon:K)
lemma epsilon_norm_eq_one (T:RealQuadraticUnitData K) :
    Algebra.norm ℚ (T.epsilon:K)=1 :=
  T.epsilon_isFundamental.norm_eq_one
lemma one_lt_epsilonReal (T:RealQuadraticUnitData K):1 < T.epsilonReal :=
  T.epsilon_isFundamental.one_lt
lemma epsilonReal_pos (T:RealQuadraticUnitData K):0 < T.epsilonReal :=
  lt_trans Real.zero_lt_one T.one_lt_epsilonReal
lemma one_lt_epsilonReal_pow (T:RealQuadraticUnitData K) (j:ℕ+) :
    1 < T.epsilonReal ^ (j:ℕ) :=
  one_lt_pow₀ T.one_lt_epsilonReal (ne_of_gt j.property)
lemma epsilonReal_pow_pos (T:RealQuadraticUnitData K) (j:ℕ+) :
    0 < T.epsilonReal ^ (j:ℕ) :=
  lt_trans Real.zero_lt_one (T.one_lt_epsilonReal_pow j)
lemma exists_eq_epsilon_pow (T:RealQuadraticUnitData K)
    (u:(NumberField.RingOfIntegers K)ˣ)
    (hu_norm:Algebra.norm ℚ (u:K)=1)
    (hu_one:1 < realEmbeddingAt K T.place (u:K)) :
    ∃ j:ℕ+,u=T.epsilon ^ (j:ℕ):=by
  obtain ⟨n,hn_lower,hn_upper⟩ :=
    exists_nat_pow_near (le_of_lt hu_one) T.one_lt_epsilonReal
  let v:(NumberField.RingOfIntegers K)ˣ:=u*T.epsilon ^ (-(n:ℤ))
  have hv_coe:(v:K)=(u:K)*(T.epsilon:K) ^ (-(n:ℤ)):=by
    dsimp [v]
    rw [map_mul,NumberField.Units.coe_zpow]
  have hv_real:realEmbeddingAt K T.place (v:K) =
      realEmbeddingAt K T.place (u:K)*T.epsilonReal ^ (-(n:ℤ)):=by
    rw [hv_coe,map_mul,map_zpow₀]
    rfl
  have hepsilon_pow_pos:0 < T.epsilonReal ^ n:=pow_pos T.epsilonReal_pos n
  have hv_lower:1 <= realEmbeddingAt K T.place (v:K):=by
    rw [hv_real,zpow_neg,zpow_natCast]
    apply (le_div_iff₀ hepsilon_pow_pos).2
    simpa using hn_lower
  have hv_upper:realEmbeddingAt K T.place (v:K) < T.epsilonReal:=by
    rw [hv_real,zpow_neg,zpow_natCast]
    apply (div_lt_iff₀ hepsilon_pow_pos).2
    simpa [pow_succ,mul_comm] using hn_upper
  have hv_norm:Algebra.norm ℚ (v:K)=1:=by
    rw [hv_coe,map_mul,Algebra.norm_zpow,hu_norm,T.epsilon_norm_eq_one]
    simp
  have hv_not_one_lt:¬1 < realEmbeddingAt K T.place (v:K):=by
    intro hv_one
    exact (not_le_of_gt hv_upper)
      (T.epsilon_isFundamental.minimal v hv_norm hv_one)
  have hv_eq_one:realEmbeddingAt K T.place (v:K)=1 :=
    le_antisymm (le_of_not_gt hv_not_one_lt) hv_lower
  have hu_real:realEmbeddingAt K T.place (u:K)=T.epsilonReal ^ n:=by
    rw [hv_real,zpow_neg,zpow_natCast] at hv_eq_one
    exact (mul_inv_eq_one₀ (ne_of_gt hepsilon_pow_pos)).mp hv_eq_one
  have hu_eq:u=T.epsilon ^ n:=by
    apply NumberField.Units.coe_injective K
    apply (realEmbeddingAt K T.place).injective
    calc
      realEmbeddingAt K T.place (u:K)=T.epsilonReal ^ n:=hu_real
      _=realEmbeddingAt K T.place ((T.epsilon:K) ^ n):=by
        rw [map_pow]
        rfl
      _=realEmbeddingAt K T.place
          ((T.epsilon ^ n:(NumberField.RingOfIntegers K)ˣ):K):=by
        rw [NumberField.Units.coe_pow]
  have hn_pos:0 < n:=by
    by_contra hn
    have hn_zero:n=0:=Nat.eq_zero_of_not_pos hn
    subst n
    simp at hu_real
    linarith
  exact ⟨⟨n,hn_pos⟩,hu_eq⟩
public noncomputable def dimensionValue (T:RealQuadraticUnitData K) (j:ℕ+):ℝ :=
  T.epsilonReal ^ (j:ℕ)+(T.epsilonReal ^ (j:ℕ))⁻¹+1
lemma three_lt_dimensionValue (T:RealQuadraticUnitData K) (j:ℕ+) :
    3 < T.dimensionValue j:=by
  let x:=T.epsilonReal ^ (j:ℕ)
  have hx:1 < x:=T.one_lt_epsilonReal_pow j
  have hxne:x ≠ 0:=ne_of_gt (lt_trans Real.zero_lt_one hx)
  have hmul:x*x⁻¹=1:=mul_inv_cancel₀ hxne
  have hsquare:0 < (x - 1) ^ 2:=sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hx))
  rw [dimensionValue]
  change 3 < x+x⁻¹+1
  nlinarith
public def IsConductorSequenceValue (T:RealQuadraticUnitData K) (j f:ℕ+):Prop :=
  ((f:ℕ):ℝ)*Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹
public def IsDimensionTowerValue (T:RealQuadraticUnitData K) (j:ℕ+) (d:ℕ):Prop :=
  (d:ℝ)=T.dimensionValue j
lemma IsConductorSequenceValue.unique {T:RealQuadraticUnitData K} {j f g:ℕ+}
    (hf:T.IsConductorSequenceValue j f) (hg:T.IsConductorSequenceValue j g):f=g:=by
  have hsqrt:0 < Real.sqrt (NumberField.discr K):=by
    exact Real.sqrt_pos.2 (by exact_mod_cast T.discr_pos)
  change ((f:ℕ):ℝ)*Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹ at hf
  change ((g:ℕ):ℝ)*Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹ at hg
  have hreal:(((f:ℕ):ℝ))=(g:ℕ):=by nlinarith [hf,hg]
  have hnat:(f:ℕ)=(g:ℕ):=by exact_mod_cast hreal
  exact Subtype.ext hnat
lemma IsDimensionTowerValue.unique {T:RealQuadraticUnitData K} {j:ℕ+} {d e:ℕ}
    (hd:T.IsDimensionTowerValue j d) (he:T.IsDimensionTowerValue j e):d=e:=by
  change (d:ℝ)=T.dimensionValue j at hd
  change (e:ℝ)=T.dimensionValue j at he
  exact_mod_cast hd.trans he.symm
lemma IsDimensionTowerValue.three_lt {T:RealQuadraticUnitData K} {j:ℕ+} {d:ℕ}
    (hd:T.IsDimensionTowerValue j d):3 < d:=by
  have hreal:(3:ℝ) < d:=by
    rw [hd]
    exact T.three_lt_dimensionValue j
  exact_mod_cast hreal
public structure RankOneLevel (T:RealQuadraticUnitData K) (d:ℕ) where
  j:ℕ+
  f:ℕ+
  conductor_spec:T.IsConductorSequenceValue j f
  dimension_spec:T.IsDimensionTowerValue j d
lemma RankOneLevel.three_lt {T:RealQuadraticUnitData K} {d:ℕ} (L:T.RankOneLevel d) :
    3 < d :=
  L.dimension_spec.three_lt
end RealQuadraticUnitData
end SIC
end
end
section -- SICs.Quadratic.TowerValues
noncomputable section
open scoped NumberField Matrix
open scoped MatrixGroups
namespace SIC
namespace RealQuadraticUnitData
open Module NumberField
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
public noncomputable def integralBasisFinTwo (T:RealQuadraticUnitData K) :
    Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers K) :=
  DegreeTwoAlgebra.basisFinTwo ℤ (NumberField.RingOfIntegers K) (by
    rw [NumberField.RingOfIntegers.rank,T.finrank_eq_two])
public def powerPair (T:RealQuadraticUnitData K) (j:ℕ) :
    Fin 2 -> NumberField.RingOfIntegers K :=
  ![1,(T.epsilon ^ j:(NumberField.RingOfIntegers K)ˣ)]
public noncomputable def powerPairMatrix (T:RealQuadraticUnitData K) (j:ℕ) :
    Matrix (Fin (2)) (Fin (2)) (ℤ) :=
  T.integralBasisFinTwo.toMatrix (T.powerPair j)
public noncomputable def conductorNat (T:RealQuadraticUnitData K) (j:ℕ):ℕ :=
  Int.natAbs (T.powerPairMatrix j).det
lemma powerPair_discr (T:RealQuadraticUnitData K) (j:ℕ) :
    Algebra.discr ℤ (T.powerPair j) =
      (T.conductorNat j:ℤ) ^ 2*NumberField.discr K:=by
  let b:=T.integralBasisFinTwo
  calc
    Algebra.discr ℤ (T.powerPair j)=Algebra.discr ℤ
        (b ᵥ* (b.toMatrix (T.powerPair j)).map
          (algebraMap ℤ (NumberField.RingOfIntegers K))):=by
      rw [Basis.toMatrix_map_vecMul]
    _=(b.toMatrix (T.powerPair j)).det ^ 2*Algebra.discr ℤ b :=
      Algebra.discr_of_matrix_vecMul b (b.toMatrix (T.powerPair j))
    _=(T.conductorNat j:ℤ) ^ 2*NumberField.discr K:=by
      rw [NumberField.discr_eq_discr K b]
      simp only [conductorNat,powerPairMatrix,Int.natCast_natAbs,sq_abs]
      rfl
lemma powerPair_discr_cast (T:RealQuadraticUnitData K) (j:ℕ) :
    (Algebra.discr ℤ (T.powerPair j):ℚ) =
      Algebra.discr ℚ ![(1:K),(T.epsilon:K) ^ j]:=by
  have hmatrix:(Algebra.traceMatrix ℤ (T.powerPair j)).map (algebraMap ℤ ℚ) =
      Algebra.traceMatrix ℚ ![(1:K),(T.epsilon:K) ^ j]:=by
    ext i k
    simp only [Matrix.map_apply,Algebra.traceMatrix_apply,Algebra.traceForm_apply]
    change ((Algebra.trace ℤ (NumberField.RingOfIntegers K)
      (T.powerPair j i*T.powerPair j k):ℤ):ℚ)=_
    rw [Algebra.coe_trace_int]
    fin_cases i <;> fin_cases k <;> simp [powerPair]
  rw [Algebra.discr_def,Algebra.discr_def,<- hmatrix]
  change algebraMap ℤ ℚ (Matrix.det (Algebra.traceMatrix ℤ (T.powerPair j)))=_
  rw [RingHom.map_det]
  congr 1
lemma sq_eq_trace_mul_sub_norm (T:RealQuadraticUnitData K) (x:K) :
    x ^ 2=algebraMap ℚ K (Algebra.trace ℚ K x)*x -
      algebraMap ℚ K (Algebra.norm ℚ x):=by
  exact DegreeTwoAlgebra.sq_eq_trace_mul_sub_norm_of_basis ℚ K
    (DegreeTwoAlgebra.basisFinTwo ℚ K T.finrank_eq_two) x
lemma trace_eq_embedding_add_inv (T:RealQuadraticUnitData K) (x:K)
    (hnorm:Algebra.norm ℚ x=1) :
    (Algebra.trace ℚ K x:ℝ) =
      realEmbeddingAt K T.place x+(realEmbeddingAt K T.place x)⁻¹:=by
  have hx:x ≠ 0:=Algebra.norm_ne_zero_iff.mp (by rw [hnorm];exact one_ne_zero)
  have h:=congrArg (realEmbeddingAt K T.place) (T.sq_eq_trace_mul_sub_norm x)
  simp only [map_sub,map_mul,map_pow] at h
  have hcast (q:ℚ):realEmbeddingAt K T.place (algebraMap ℚ K q)=(q:ℝ):=by
    change realEmbeddingAt K T.place (q:K)=(q:ℝ)
    exact map_ratCast (realEmbeddingAt K T.place) q
  simp_rw [hcast] at h
  rw [hnorm] at h
  norm_num at h
  have hxreal:realEmbeddingAt K T.place x ≠ 0:=by
    intro hzero
    apply hx
    exact (realEmbeddingAt K T.place).injective (by simpa using hzero)
  have htx:(Algebra.trace ℚ K x:ℝ)*realEmbeddingAt K T.place x =
      (realEmbeddingAt K T.place x) ^ 2+1:=by
    nlinarith [h]
  calc
    (Algebra.trace ℚ K x:ℝ) =
        ((Algebra.trace ℚ K x:ℝ)*realEmbeddingAt K T.place x) *
          (realEmbeddingAt K T.place x)⁻¹:=by
      rw [mul_assoc,mul_inv_cancel₀ hxreal,mul_one]
    _=((realEmbeddingAt K T.place x) ^ 2+1) *
          (realEmbeddingAt K T.place x)⁻¹:=by rw [htx]
    _=realEmbeddingAt K T.place x+(realEmbeddingAt K T.place x)⁻¹:=by
      field_simp
lemma pair_discr_eq_embedding_sub_inv_sq (T:RealQuadraticUnitData K) (x:K)
    (hnorm:Algebra.norm ℚ x=1) :
    ((Algebra.discr ℚ ![(1:K),x]:ℚ):ℝ) =
      (realEmbeddingAt K T.place x - (realEmbeddingAt K T.place x)⁻¹) ^ 2:=by
  have hx:x ≠ 0:=Algebra.norm_ne_zero_iff.mp (by rw [hnorm];exact one_ne_zero)
  have htrace:=T.trace_eq_embedding_add_inv x hnorm
  have hone:Algebra.trace ℚ K 1=2:=by
    simpa only [map_one,T.finrank_eq_two,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using
      (Algebra.trace_algebraMap (R:=ℚ) (S:=K) 1)
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply]
  change (((Algebra.trace ℚ K ((1:K)*1)*Algebra.trace ℚ K (x*x) -
    Algebra.trace ℚ K ((1:K)*x)*Algebra.trace ℚ K (x*1)):ℚ):ℝ)=_
  have hsquare:=congrArg (Algebra.trace ℚ K) (T.sq_eq_trace_mul_sub_norm x)
  simp only [map_sub] at hsquare
  rw [<- Algebra.smul_def] at hsquare
  simp only [map_smul,Algebra.trace_algebraMap,T.finrank_eq_two,nsmul_eq_mul,
    Nat.cast_ofNat,smul_eq_mul,hnorm] at hsquare
  rw [one_mul,mul_one,<- pow_two,hsquare,hone]
  norm_num
  rw [htrace]
  have hxreal:realEmbeddingAt K T.place x ≠ 0:=by
    intro hzero
    apply hx
    exact (realEmbeddingAt K T.place).injective (by simpa using hzero)
  field_simp
  ring
lemma epsilon_pow_norm_eq_one (T:RealQuadraticUnitData K) (j:ℕ) :
    Algebra.norm ℚ ((T.epsilon:K) ^ j)=1:=by
  rw [map_pow,T.epsilon_norm_eq_one,one_pow]
lemma conductorNat_sq_mul_discr_eq (T:RealQuadraticUnitData K) (j:ℕ) :
    (T.conductorNat j:ℝ) ^ 2*(NumberField.discr K:ℝ) =
      (T.epsilonReal ^ j - (T.epsilonReal ^ j)⁻¹) ^ 2:=by
  let x:K:=(T.epsilon:K) ^ j
  have hz:=congrArg (fun z:ℤ ↦ (z:ℝ)) (T.powerPair_discr j)
  norm_num at hz
  have hcast:(Algebra.discr ℤ (T.powerPair j):ℝ) =
      ((Algebra.discr ℚ ![(1:K),x]:ℚ):ℝ):=by
    change (Algebra.discr ℤ (T.powerPair j):ℝ) =
      ((Algebra.discr ℚ ![(1:K),(T.epsilon:K) ^ j]:ℚ):ℝ)
    exact_mod_cast T.powerPair_discr_cast j
  calc
    (T.conductorNat j:ℝ) ^ 2*(NumberField.discr K:ℝ) =
        (Algebra.discr ℤ (T.powerPair j):ℝ):=hz.symm
    _=((Algebra.discr ℚ ![(1:K),x]:ℚ):ℝ):=hcast
    _=(realEmbeddingAt K T.place x - (realEmbeddingAt K T.place x)⁻¹) ^ 2 :=
      T.pair_discr_eq_embedding_sub_inv_sq x (T.epsilon_pow_norm_eq_one j)
    _=(T.epsilonReal ^ j - (T.epsilonReal ^ j)⁻¹) ^ 2:=by
      simp [x,epsilonReal,map_pow]
lemma conductorNat_pos (T:RealQuadraticUnitData K) (j:ℕ+) :
    0 < T.conductorNat (j:ℕ):=by
  have hx:1 < T.epsilonReal ^ (j:ℕ):=T.one_lt_epsilonReal_pow j
  have hinv:(T.epsilonReal ^ (j:ℕ))⁻¹ < 1:=inv_lt_one_of_one_lt₀ hx
  have hdiff:0 < T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹:=by
    linarith
  have hsquare:=T.conductorNat_sq_mul_discr_eq (j:ℕ)
  by_contra hpos
  have hzero:T.conductorNat (j:ℕ)=0:=Nat.eq_zero_of_not_pos hpos
  rw [hzero] at hsquare
  norm_num at hsquare
  nlinarith [sq_pos_of_pos hdiff]
public noncomputable def canonicalConductor (T:RealQuadraticUnitData K) (j:ℕ+):ℕ+ :=
  ⟨T.conductorNat (j:ℕ),T.conductorNat_pos j⟩
lemma canonicalConductor_spec (T:RealQuadraticUnitData K) (j:ℕ+) :
    T.IsConductorSequenceValue j (T.canonicalConductor j):=by
  have hΔnonneg:(0:ℝ) <= NumberField.discr K:=by
    exact_mod_cast (le_of_lt T.discr_pos)
  have hsqrt_sq:Real.sqrt (NumberField.discr K) ^ 2 =
      (NumberField.discr K:ℝ):=Real.sq_sqrt hΔnonneg
  have hsquares :
      (((T.canonicalConductor j:ℕ):ℝ)*Real.sqrt (NumberField.discr K)) ^ 2 =
        (T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹) ^ 2:=by
    rw [mul_pow,hsqrt_sq]
    exact T.conductorNat_sq_mul_discr_eq (j:ℕ)
  have hleft:0 <
      ((T.canonicalConductor j:ℕ):ℝ)*Real.sqrt (NumberField.discr K):=by
    apply mul_pos
    · exact_mod_cast (T.canonicalConductor j).property
    · exact Real.sqrt_pos.2 (by exact_mod_cast T.discr_pos)
  have hx:1 < T.epsilonReal ^ (j:ℕ):=T.one_lt_epsilonReal_pow j
  have hinv:(T.epsilonReal ^ (j:ℕ))⁻¹ < 1:=inv_lt_one_of_one_lt₀ hx
  have hright:0 <
      T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹:=by
    linarith
  change (((T.canonicalConductor j:ℕ):ℝ)*Real.sqrt (NumberField.discr K)=_)
  nlinarith
public noncomputable def dimensionInt (T:RealQuadraticUnitData K) (j:ℕ):ℤ :=
  Algebra.trace ℤ (NumberField.RingOfIntegers K)
      ((T.epsilon ^ j:(NumberField.RingOfIntegers K)ˣ) :
        NumberField.RingOfIntegers K)+1
lemma dimensionInt_cast_eq_dimensionValue (T:RealQuadraticUnitData K) (j:ℕ+) :
    (T.dimensionInt (j:ℕ):ℝ)=T.dimensionValue j:=by
  let u:NumberField.RingOfIntegers K :=
    ((T.epsilon ^ (j:ℕ):(NumberField.RingOfIntegers K)ˣ) :
      NumberField.RingOfIntegers K)
  let x:K:=(T.epsilon:K) ^ (j:ℕ)
  have htrace:=T.trace_eq_embedding_add_inv x
    (T.epsilon_pow_norm_eq_one (j:ℕ))
  have hcoe:((Algebra.trace ℤ (NumberField.RingOfIntegers K) u:ℤ):ℚ) =
      Algebra.trace ℚ K x:=by
    simpa [u,x,NumberField.Units.coe_pow] using Algebra.coe_trace_int u
  have hcoeReal:=congrArg (fun q:ℚ ↦ (q:ℝ)) hcoe
  norm_num at hcoeReal
  calc
    (T.dimensionInt (j:ℕ):ℝ) =
        (Algebra.trace ℤ (NumberField.RingOfIntegers K) u:ℝ)+1:=by
      simp [dimensionInt,u]
    _=(Algebra.trace ℚ K x:ℝ)+1:=by rw [hcoeReal]
    _=realEmbeddingAt K T.place x+(realEmbeddingAt K T.place x)⁻¹+1:=by
      rw [htrace]
    _=T.dimensionValue j:=by
      simp [dimensionValue,x,epsilonReal,map_pow]
lemma dimensionInt_gt_three (T:RealQuadraticUnitData K) (j:ℕ+) :
    3 < T.dimensionInt (j:ℕ):=by
  have hreal:(3:ℝ) < T.dimensionInt (j:ℕ):=by
    rw [T.dimensionInt_cast_eq_dimensionValue j]
    exact T.three_lt_dimensionValue j
  exact_mod_cast hreal
public noncomputable def canonicalDimension (T:RealQuadraticUnitData K) (j:ℕ+):ℕ :=
  (T.dimensionInt (j:ℕ)).toNat
lemma canonicalDimension_coe_int (T:RealQuadraticUnitData K) (j:ℕ+) :
    (T.canonicalDimension j:ℤ)=T.dimensionInt (j:ℕ) :=
  Int.toNat_of_nonneg
    (le_of_lt (lt_trans (by norm_num) (T.dimensionInt_gt_three j)))
lemma canonicalDimension_spec (T:RealQuadraticUnitData K) (j:ℕ+) :
    T.IsDimensionTowerValue j (T.canonicalDimension j):=by
  have hcastReal:=congrArg (fun z:ℤ ↦ (z:ℝ)) (T.canonicalDimension_coe_int j)
  change ((T.canonicalDimension j:ℕ):ℝ)=T.dimensionValue j
  rw [<- T.dimensionInt_cast_eq_dimensionValue j]
  norm_num at hcastReal ⊢
  exact hcastReal
public noncomputable def canonicalRankOneLevel (T:RealQuadraticUnitData K) (j:ℕ+) :
    T.RankOneLevel (T.canonicalDimension j) where
  j:=j
  f:=T.canonicalConductor j
  conductor_spec:=T.canonicalConductor_spec j
  dimension_spec:=T.canonicalDimension_spec j
private lemma rankOneRadicand_eq_of_towerEquations (d f:ℕ) (Δ₀:ℤ) (u:ℝ)
    (hΔ₀:0 <= Δ₀) (hu:0 < u) (hdim:(d:ℝ)=u+u⁻¹+1)
    (hconductor:(f:ℝ)*Real.sqrt Δ₀=u - u⁻¹) :
    ((d:ℤ)+1)*((d:ℤ) - 3)=(f:ℤ) ^ 2*Δ₀:=by
  have humul:u*u⁻¹=1:=mul_inv_cancel₀ (ne_of_gt hu)
  have hsum:(d:ℝ) - 1=u+u⁻¹:=by linarith
  have hsqrt:Real.sqrt Δ₀ ^ 2=(Δ₀:ℝ):=Real.sq_sqrt (by exact_mod_cast hΔ₀)
  have hreal:(((d:ℤ)+1)*((d:ℤ) - 3):ℝ)=(f:ℝ) ^ 2*(Δ₀:ℝ):=by
    calc
      (((d:ℤ)+1)*((d:ℤ) - 3):ℝ)=((d:ℝ) - 1) ^ 2 - 4:=by push_cast;ring
      _=(u+u⁻¹) ^ 2 - 4:=by rw [hsum]
      _=(u - u⁻¹) ^ 2:=by nlinarith [humul]
      _=((f:ℝ)*Real.sqrt Δ₀) ^ 2:=by rw [hconductor]
      _=(f:ℝ) ^ 2*(Δ₀:ℝ):=by rw [mul_pow,hsqrt]
  exact_mod_cast hreal
lemma RankOneLevel.radicand_eq {d:ℕ} {T:RealQuadraticUnitData K} (L:T.RankOneLevel d) :
    ((d:ℤ)+1)*((d:ℤ) - 3)=((L.f:ℕ):ℤ) ^ 2*NumberField.discr K :=
  rankOneRadicand_eq_of_towerEquations d (L.f:ℕ) (NumberField.discr K)
    (T.epsilonReal ^ (L.j:ℕ)) (le_of_lt T.discr_pos) (T.epsilonReal_pow_pos L.j)
    L.dimension_spec L.conductor_spec
theorem canonicalConductor_sq_mul_discr (T:RealQuadraticUnitData K) (j:ℕ+) :
    ((T.canonicalConductor j:ℕ):ℤ) ^ 2*NumberField.discr K =
      ((T.canonicalDimension j:ℤ) - 3)*((T.canonicalDimension j:ℤ)+1):=by
  have h:=(T.canonicalRankOneLevel j).radicand_eq
  simp only [canonicalRankOneLevel] at h
  linarith [h]
end RealQuadraticUnitData
end SIC
end
end
section -- SICs.Quadratic.RankOne
noncomputable section
namespace SIC
public abbrev RankOneDimension:={d:ℕ // 3 < d}
public instance RankOneDimension.instNeZero (d:RankOneDimension):NeZero (d:ℕ) :=
  ⟨(lt_trans (by decide:0 < 3) d.property).ne'⟩
public def rankOneRadicand (d:ℕ):ℤ :=
  ((d:ℤ)+1)*((d:ℤ) - 3)
lemma rankOneRadicand_pos (d:ℕ) (hd:3 < d):0 < rankOneRadicand d:=by
  have h1:(0:ℤ) < (d:ℤ)+1:=by omega
  have h2:(0:ℤ) < (d:ℤ) - 3:=by omega
  exact mul_pos h1 h2
lemma rankOneRadicand_not_square (d:ℕ) (hd:3 < d) :
    ¬ IsSquare (rankOneRadicand d):=by
  intro ⟨r,hr⟩
  have hrr:r*r=(d:ℤ) ^ 2 - 2*(d:ℤ) - 3:=by
    rw [rankOneRadicand] at hr
    nlinarith
  have hlo:((d:ℤ) - 2) ^ 2 < r*r:=by nlinarith
  have hhi:r*r < ((d:ℤ) - 1) ^ 2:=by nlinarith
  have hab1:(d:ℤ) - 2 >= 0:=by omega
  have hab2:|r| >= 0:=abs_nonneg r
  have h1:(d:ℤ) - 2 < |r|:=by
    nlinarith [sq_abs r]
  have h2:|r| < (d:ℤ) - 1:=by
    nlinarith [sq_abs r,sq_abs ((d:ℤ) - 1)]
  omega
public def rankOneRoot (d:ℕ):ℝ :=
  ((d:ℝ) - 1+Real.sqrt (rankOneRadicand d)) / 2
public def rankOneConjugateRoot (d:ℕ):ℝ :=
  ((d:ℝ) - 1 - Real.sqrt (rankOneRadicand d)) / 2
lemma rankOneRoot_satisfies_quadratic (d:ℕ) (hd:3 < d) :
    rankOneRoot d ^ 2 - ((d:ℝ) - 1)*rankOneRoot d+1=0:=by
  have hdisc:(0:ℝ) <= rankOneRadicand d:=by
    exact_mod_cast (le_of_lt (rankOneRadicand_pos d hd))
  have hsqrt:=Real.sq_sqrt hdisc
  rw [rankOneRoot]
  have hcast:(rankOneRadicand d:ℝ)=((d:ℝ)+1)*((d:ℝ) - 3):=by
    simp [rankOneRadicand]
  rw [hcast] at hsqrt
  rw [hcast]
  nlinarith
lemma one_lt_rankOneRoot (d:ℕ) (hd:3 < d):1 < rankOneRoot d:=by
  have hdreal:(4:ℝ) <= d:=by exact_mod_cast hd
  have hsqrt:0 <= Real.sqrt (rankOneRadicand d):=Real.sqrt_nonneg _
  rw [rankOneRoot]
  nlinarith
lemma rankOneRoot_add_conjugate (d:ℕ) :
    rankOneRoot d+rankOneConjugateRoot d=(d:ℝ) - 1:=by
  simp [rankOneRoot,rankOneConjugateRoot]
  ring
lemma rankOneRoot_mul_conjugate (d:ℕ) (hd:3 < d) :
    rankOneRoot d*rankOneConjugateRoot d=1:=by
  have hquad:=rankOneRoot_satisfies_quadratic d hd
  have hsum:=rankOneRoot_add_conjugate d
  linear_combination -hquad+rankOneRoot d*hsum
lemma rankOneConjugateRoot_eq_inv (d:ℕ) (hd:3 < d) :
    rankOneConjugateRoot d=(rankOneRoot d)⁻¹:=by
  have hroot:rankOneRoot d ≠ 0 :=
    ne_of_gt (lt_trans Real.zero_lt_one (one_lt_rankOneRoot d hd))
  rw [inv_eq_one_div]
  apply (eq_div_iff hroot).2
  simpa [mul_comm] using rankOneRoot_mul_conjugate d hd
lemma inv_rankOneRoot (d:ℕ) (hd:3 < d) :
    (rankOneRoot d)⁻¹=(d:ℝ) - 1 - rankOneRoot d:=by
  rw [<- rankOneConjugateRoot_eq_inv d hd]
  simp [rankOneRoot,rankOneConjugateRoot]
  ring
lemma rankOneRoot_add_inv (d:ℕ) (hd:3 < d) :
    rankOneRoot d+(rankOneRoot d)⁻¹=(d:ℝ) - 1:=by
  rw [inv_rankOneRoot d hd]
  ring
namespace RealQuadraticUnitData
lemma exists_canonicalDimension_eq_of_rankOneUnit
    {d:ℕ} (hd:3 < d) {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (T:RealQuadraticUnitData K)
    (u:(NumberField.RingOfIntegers K)ˣ)
    (hu_norm:Algebra.norm ℚ (u:K)=1)
    (hu_root:realEmbeddingAt K T.place (u:K)=rankOneRoot d) :
    ∃ j:ℕ+,T.canonicalDimension j=d /\ u=T.epsilon ^ (j:ℕ):=by
  have hu_one:1 < realEmbeddingAt K T.place (u:K):=by
    rw [hu_root]
    exact one_lt_rankOneRoot d hd
  obtain ⟨j,hu⟩:=T.exists_eq_epsilon_pow u hu_norm hu_one
  have hroot:rankOneRoot d=T.epsilonReal ^ (j:ℕ):=by
    rw [<- hu_root,hu,NumberField.Units.coe_pow,map_pow]
    rfl
  have hdim:T.IsDimensionTowerValue j d:=by
    change (d:ℝ)=T.epsilonReal ^ (j:ℕ) +
      (T.epsilonReal ^ (j:ℕ))⁻¹+1
    rw [<- hroot]
    linarith [rankOneRoot_add_inv d hd]
  exact ⟨j,(T.canonicalDimension_spec j).unique hdim,hu⟩
lemma exists_rankOneLevel_of_rankOneUnit
    {d:ℕ} (hd:3 < d) {K:Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (T:RealQuadraticUnitData K)
    (u:(NumberField.RingOfIntegers K)ˣ)
    (hu_norm:Algebra.norm ℚ (u:K)=1)
    (hu_root:realEmbeddingAt K T.place (u:K)=rankOneRoot d) :
    ∃ L:T.RankOneLevel d,u=T.epsilon ^ (L.j:ℕ):=by
  obtain ⟨j,hj,hu⟩ :=
    T.exists_canonicalDimension_eq_of_rankOneUnit hd u hu_norm hu_root
  subst d
  exact ⟨T.canonicalRankOneLevel j,hu⟩
end RealQuadraticUnitData
end SIC
end
end
section -- SICs.Principal.Quadratic.Forms
noncomputable section
namespace SIC
open BinaryQF
public def principalOneSICDiscriminant (d:ℕ):ℤ :=
  ((d:ℤ)+1)*((d:ℤ) - 3)
@[simp]
lemma principalOneSICDiscriminant_eq_rankOneRadicand (d:ℕ) :
    principalOneSICDiscriminant d=rankOneRadicand d :=
  rfl
public def principalOneSICForm (d:ℕ):BinaryQF :=
  ⟨1,1 - (d:ℤ),1⟩
@[simp]
lemma disc_principalOneSICForm (d:ℕ) :
    (principalOneSICForm d).disc=principalOneSICDiscriminant d:=by
  simp [principalOneSICForm,principalOneSICDiscriminant,BinaryQF.disc,discrim]
  ring
lemma isAdmissible_principalOneSICForm (d:ℕ) (hd:d > 3) :
    (principalOneSICForm d).IsAdmissible :=
  isAdmissible_of_disc (by simp [principalOneSICForm,BinaryQF.IsPrimitive])
    (by
      rw [disc_principalOneSICForm,principalOneSICDiscriminant_eq_rankOneRadicand]
      exact rankOneRadicand_pos d hd)
    (by
      rw [disc_principalOneSICForm,principalOneSICDiscriminant_eq_rankOneRadicand]
      exact rankOneRadicand_not_square d hd)
lemma isConductor_principalOneSICForm_of_tower (d:ℕ) {Δ₀:ℤ} {f_j:ℕ}
    (hfund:IsFundamentalDiscriminant Δ₀) (hΔ₀:0 < Δ₀) (hfj:0 < f_j)
    (htower:principalOneSICDiscriminant d=(f_j:ℤ) ^ 2*Δ₀) :
    (principalOneSICForm d).IsConductor Δ₀ f_j:=by
  exact ⟨hfund,hΔ₀,hfj,by simpa using htower⟩
public def principalRoot (d:ℕ):ℝ :=
  rankOneRoot d
@[simp]
lemma rootPlus_principalOneSICForm (d:ℕ) :
    (principalOneSICForm d).rootPlus=principalRoot d:=by
  simp only [BinaryQF.rootPlus]
  rw [disc_principalOneSICForm]
  simp [principalOneSICForm,principalRoot,rankOneRoot,principalOneSICDiscriminant,
    rankOneRadicand]
lemma principalRoot_irrational (d:ℕ) (hd:d > 3):Irrational (principalRoot d):=by
  rw [<- rootPlus_principalOneSICForm]
  exact BinaryQF.IsAdmissible.rootPlus_irrational (isAdmissible_principalOneSICForm d hd)
lemma principalRoot_satisfies_quadratic (d:ℕ) (hd:d > 3) :
    principalRoot d ^ 2 - ((d:ℝ) - 1)*principalRoot d+1=0:=by
  simpa [principalRoot] using rankOneRoot_satisfies_quadratic d hd
lemma ofReal_principalRoot_quadratic (d:ℕ) (hd:d > 3) :
    (principalRoot d:ℂ) ^ 2 - ((d:ℂ) - 1)*principalRoot d+1=0:=by
  exact_mod_cast principalRoot_satisfies_quadratic d hd
lemma one_lt_principalRoot (d:ℕ) (hd:d > 3):1 < principalRoot d:=by
  simpa [principalRoot] using one_lt_rankOneRoot d hd
lemma principalRoot_pos (d:ℕ) (hd:3 < d):0 < principalRoot d :=
  lt_trans zero_lt_one (one_lt_principalRoot d hd)
lemma ofReal_principalRoot_ne_zero (d:ℕ) (hd:3 < d) :
    (principalRoot d:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (principalRoot_pos d hd))
lemma ofReal_principalRoot_mem_slitPlane (d:ℕ) (hd:3 < d) :
    (principalRoot d:ℂ) ∈ Complex.slitPlane :=
  Complex.ofReal_mem_slitPlane.mpr (principalRoot_pos d hd)
lemma inv_principalRoot (d:ℕ) (hd:d > 3) :
    (principalRoot d)⁻¹=(d:ℝ) - 1 - principalRoot d:=by
  simpa [principalRoot] using inv_rankOneRoot d hd
lemma ofReal_principalRoot_inv (d:ℕ) (hd:d > 3) :
    (principalRoot d:ℂ)⁻¹=(d:ℂ) - 1 - principalRoot d:=by
  exact_mod_cast inv_principalRoot d hd
lemma principalRoot_add_inv (d:ℕ) (hd:d > 3) :
    principalRoot d+(principalRoot d)⁻¹=(d:ℝ) - 1:=by
  simpa [principalRoot] using rankOneRoot_add_inv d hd
lemma ofReal_principalRoot_add_inv (d:ℕ) (hd:d > 3) :
    (principalRoot d:ℂ)+(principalRoot d:ℂ)⁻¹=(d:ℂ) - 1:=by
  exact_mod_cast principalRoot_add_inv d hd
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.RealIntegral
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
namespace SIC
public def doubleSineKernel (z ω₁ ω₂ t:ℝ):ℝ :=
  (sinh ((ω₁+ω₂ - 2*z)*t) / (sinh (ω₁*t)*sinh (ω₂*t))
    - (ω₁+ω₂ - 2*z) / (ω₁*ω₂*t)) / t
private lemma sinh_sub_sub_sinh_add (x y:ℝ) :
    sinh (x - y) - sinh (x+y)=-2*cosh x*sinh y:=by
  simp [sinh_add,sinh_sub];ring
lemma doubleSineKernel_shift_sub (z ω₁ ω₂ t:ℝ)
    (hω₁:0 < ω₁) (hω₂:0 < ω₂) (ht:0 < t) :
    doubleSineKernel (z+ω₁) ω₁ ω₂ t - doubleSineKernel z ω₁ ω₂ t =
    (2 / (ω₂*t) - 2*cosh ((ω₂ - 2*z)*t) / sinh (ω₂*t)) / t:=by
  unfold doubleSineKernel
  have hs₁:sinh (ω₁*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₁ ht))
  have hs₂:sinh (ω₂*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht))
  rw [show (sinh ((ω₁+ω₂ - 2*(z+ω₁))*t) / (sinh (ω₁*t)*sinh (ω₂*t)) -
          (ω₁+ω₂ - 2*(z+ω₁)) / (ω₁*ω₂*t)) / t -
        (sinh ((ω₁+ω₂ - 2*z)*t) / (sinh (ω₁*t)*sinh (ω₂*t)) -
          (ω₁+ω₂ - 2*z) / (ω₁*ω₂*t)) / t
      = (sinh ((ω₁+ω₂ - 2*(z+ω₁))*t) / (sinh (ω₁*t)*sinh (ω₂*t))
          - sinh ((ω₁+ω₂ - 2*z)*t) / (sinh (ω₁*t)*sinh (ω₂*t))
          - ((ω₁+ω₂ - 2*(z+ω₁)) / (ω₁*ω₂*t) -
             (ω₁+ω₂ - 2*z) / (ω₁*ω₂*t))) / t
      from by ring]
  rw [div_sub_div_same (sinh _) (sinh _),
      show (ω₁+ω₂ - 2*(z+ω₁))*t=(ω₂ - 2*z)*t - ω₁*t from by ring,
      show (ω₁+ω₂ - 2*z)*t=(ω₂ - 2*z)*t+ω₁*t from by ring,
      sinh_sub_sub_sinh_add]
  rw [show (ω₁+ω₂ - 2*(z+ω₁)) / (ω₁*ω₂*t) - (ω₁+ω₂ - 2*z) / (ω₁*ω₂*t)
      = -2 / (ω₂*t) from by field_simp;ring]
  field_simp;ring
public def doubleSineLogIntegral (z ω₁ ω₂:ℝ):ℝ :=
  ∫ t in Ioi (0:ℝ),doubleSineKernel z ω₁ ω₂ t
public def doubleSine (z ω₁ ω₂:ℝ):ℝ :=
  exp (-doubleSineLogIntegral z ω₁ ω₂ / 2)
public abbrev doubleSine' (z τ:ℝ):ℝ:=doubleSine z τ 1
lemma abs_sinh_le_exp_half (x:ℝ):|sinh x| <= exp (|x|) / 2:=by
  rw [abs_sinh,sinh_eq];linarith [exp_nonneg (-|x|)]
lemma sinh_sub_id_isBigO :
    (fun x:ℝ => sinh x - x) =O[nhds 0] (fun x => x ^ 3):=by
  rw [show (fun x:ℝ => sinh x - x)=fun x =>
      ((exp x - (1+x+x ^ 2 / 2)) -
       (exp (-x) - (1 - x+x ^ 2 / 2))) / 2 from by
    ext x;rw [sinh_eq];ring]
  have h1:=exp_sub_sum_range_isBigO_pow (n:=3)
  simp [Finset.sum_range_succ,Nat.factorial] at h1
  have hneg:Tendsto (fun x:ℝ => -x) (nhds 0) (nhds (0:ℝ)) :=
    (continuous_neg.tendsto 0).congr (fun _ => rfl)
      |>.mono_right (by rw [neg_zero])
  have h2:(fun x:ℝ => exp (-x) - (1 - x+x ^ 2 / 2))
      =O[nhds 0] (fun x => x ^ 3) :=
    ((h1.comp_tendsto hneg).congr_left
      (fun x => by simp [Function.comp];ring)).trans
    ((isBigO_refl _ _).neg_left.congr_left
      (fun x => by simp [Function.comp];ring))
  exact (h1.sub h2).const_mul_left (1 / 2)
    |>.congr_left (fun x => by ring)
lemma doubleSineKernel_continuousOn {ω₁ ω₂:ℝ} (hω₁:0 < ω₁) (hω₂:0 < ω₂) (z:ℝ) :
    ContinuousOn (doubleSineKernel z ω₁ ω₂) (Ioi 0):=by
  unfold doubleSineKernel
  apply ContinuousOn.div
  · apply ContinuousOn.sub
    · apply ContinuousOn.div
      · exact (continuous_sinh.comp
          (continuous_const.mul continuous_id')).continuousOn
      · exact (ContinuousOn.mul
          (continuous_sinh.comp
            (continuous_const.mul continuous_id')).continuousOn
          (continuous_sinh.comp
            (continuous_const.mul continuous_id')).continuousOn)
      · intro t ht;simp only [mem_Ioi] at ht
        exact ne_of_gt (mul_pos (sinh_pos_iff.mpr (mul_pos hω₁ ht))
                                (sinh_pos_iff.mpr (mul_pos hω₂ ht)))
    · apply ContinuousOn.div
      · exact continuousOn_const
      · exact (continuous_const.mul continuous_id').continuousOn
      · intro t ht;simp only [mem_Ioi] at ht
        exact ne_of_gt (mul_pos (mul_pos hω₁ hω₂) ht)
  · exact continuous_id'.continuousOn
  · intro t ht;simp only [mem_Ioi] at ht;exact ne_of_gt ht
private lemma sinh_mul_isEquivalent_exp_atTop (ω:ℝ) (hω:0 < ω) :
    (fun t:ℝ => sinh (ω*t)) ~[atTop] (fun t => exp (ω*t) / 2):=by
  apply isEquivalent_of_tendsto_one
  have he:Tendsto (fun t:ℝ => exp (-2*ω*t)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith:-2*ω < 0))
  convert (postTransparency:=.default) (tendsto_const_nhds (x:=(1:ℝ))).sub he using 1
  · funext t
    change sinh (ω*t) / (exp (ω*t) / 2)=1 - exp (-2*ω*t)
    rw [sinh_eq]
    field_simp [exp_ne_zero]
    rw [mul_sub,mul_one,<- exp_add]
    congr 1
    ring_nf
  · norm_num
private lemma sinh_ratio_isBigO_exp_neg (a ω₁ ω₂:ℝ)
    (hω₁:0 < ω₁) (hω₂:0 < ω₂) :
    (fun t:ℝ => sinh (a*t) / (sinh (ω₁*t)*sinh (ω₂*t)*t))
      =O[atTop] (fun t => exp (- (ω₁+ω₂ - |a|)*t)):=by
  have hnum:(fun t:ℝ => sinh (a*t)) =O[atTop] (fun t => exp (|a| * t)):=by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (exp_pos _).le]
    calc
      |sinh (a*t)| <= exp (|a| * t) / 2:=by
        simpa [abs_mul,abs_of_nonneg ht] using abs_sinh_le_exp_half (a*t)
      _ <= 1*exp (|a| * t):=by rw [one_mul];linarith [exp_pos (|a| * t)]
  have h₁:=(sinh_mul_isEquivalent_exp_atTop ω₁ hω₁).inv.isBigO
  have h₂:=(sinh_mul_isEquivalent_exp_atTop ω₂ hω₂).inv.isBigO
  have ht:(fun t:ℝ => t⁻¹) =O[atTop] (fun _ => (1:ℝ)):=by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [Real.norm_eq_abs,abs_inv,abs_of_nonneg (by linarith:0 <= t),norm_one,
      one_mul,inv_le_one₀ (by linarith:0 < t)]
    exact ht
  have h:=((hnum.mul h₁).mul h₂).mul ht
  have h':(fun t:ℝ => sinh (a*t) / (sinh (ω₁*t)*sinh (ω₂*t)*t))
      =O[atTop] (fun t => 4*exp (- (ω₁+ω₂ - |a|)*t)):=by
    apply h.congr'
    · filter_upwards with t
      simp only [Pi.inv_apply]
      simp [div_eq_mul_inv]
      ring
    · filter_upwards with t
      simp only [Pi.inv_apply]
      rw [show (exp (ω₁*t) / 2)⁻¹=2*exp (- (ω₁*t)) by
        rw [exp_neg];field_simp,
        show (exp (ω₂*t) / 2)⁻¹=2*exp (- (ω₂*t)) by
        rw [exp_neg];field_simp]
      calc
        exp (|a| * t)*(2*exp (- (ω₁*t)))*(2*exp (- (ω₂*t)))*1 =
            4*(exp (|a| * t)*exp (- (ω₁*t))*exp (- (ω₂*t))):=by ring
        _=4*exp (|a| * t+-(ω₁*t)+-(ω₂*t)):=by rw [exp_add,exp_add]
        _=4*exp (- (ω₁+ω₂ - |a|)*t):=by congr 2;ring
  exact h'.trans ((isBigO_refl _ _).const_mul_left 4)
private lemma sinh_ratio_integrableOn_Ioi_one (a ω₁ ω₂:ℝ)
    (hω₁:0 < ω₁) (hω₂:0 < ω₂) (ha:|a| < ω₁+ω₂) :
    IntegrableOn (fun t:ℝ => sinh (a*t) /
      (sinh (ω₁*t)*sinh (ω₂*t)*t)) (Ioi 1):=by
  apply integrable_of_isBigO_exp_neg (by linarith:0 < ω₁+ω₂ - |a|)
  · apply ContinuousOn.div
    · exact (continuous_sinh.comp (continuous_const.mul continuous_id')).continuousOn
    · exact ((continuous_sinh.comp (continuous_const.mul continuous_id')).mul
        (continuous_sinh.comp (continuous_const.mul continuous_id')) |>.mul
        continuous_id').continuousOn
    · intro t ht
      simp only [mem_Ici] at ht
      have ht0:0 < t:=zero_lt_one.trans_le ht
      exact ne_of_gt (by positivity)
  · exact sinh_ratio_isBigO_exp_neg a ω₁ ω₂ hω₁ hω₂
private lemma const_div_mul_sq_integrableOn_Ioi_one (a ω₁ ω₂:ℝ) :
    IntegrableOn (fun t:ℝ => a / (ω₁*ω₂*(t*t))) (Ioi 1):=by
  have h:=integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ) < -1) one_pos
  apply (h.const_mul (a / (ω₁*ω₂))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [mem_Ioi] at ht
  rw [rpow_neg (by positivity:0 <= t),rpow_two]
  field_simp
theorem doubleSineKernel_integrableOn_Ioi_one
    (z ω₁ ω₂:ℝ) (hω₁:0 < ω₁) (hω₂:0 < ω₂)
    (hz:0 < z) (hzu:z < ω₁+ω₂) :
    IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioi (1:ℝ)):=by
  let a:=ω₁+ω₂ - 2*z
  have ha:|a| < ω₁+ω₂:=by
    simp only [a]
    rw [abs_lt]
    constructor <;> linarith
  apply (sinh_ratio_integrableOn_Ioi_one a ω₁ ω₂ hω₁ hω₂ ha).sub
      (const_div_mul_sq_integrableOn_Ioi_one a ω₁ ω₂) |>.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [mem_Ioi] at ht
  have ht0:0 < t:=by linarith
  have hs₁:sinh (ω₁*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₁ ht0))
  have hs₂:sinh (ω₂*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht0))
  change sinh (a*t) / (sinh (ω₁*t)*sinh (ω₂*t)*t) -
      a / (ω₁*ω₂*(t*t))=doubleSineKernel z ω₁ ω₂ t
  simp only [doubleSineKernel,a]
  field_simp [hω₁.ne',hω₂.ne',hs₁,hs₂]
private lemma sinh_mul_sub_isBigO (c:ℝ) :
    (fun t:ℝ => sinh (c*t) - c*t) =O[nhds 0] (fun t => t ^ 3):=by
  have hc:Tendsto (fun t:ℝ => c*t) (nhds 0) (nhds 0):=by
    have h:Continuous (fun t:ℝ => c*t):=continuous_const.mul continuous_id
    simpa using h.tendsto 0
  have h:=sinh_sub_id_isBigO.comp_tendsto hc
  exact h.trans (((isBigO_refl (fun t:ℝ => t ^ 3) (nhds 0)).const_mul_left (c ^ 3)).congr_left
    (fun t => by simp;ring))
private lemma doubleSineKernel_isBigO_one_nhdsWithin
    (z ω₁ ω₂:ℝ) (hω₁:0 < ω₁) (hω₂:0 < ω₂) :
    (doubleSineKernel z ω₁ ω₂) =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1:ℝ)):=by
  let a:=ω₁+ω₂ - 2*z
  let r:=fun c t:ℝ => sinh (c*t) - c*t
  let N:=fun t:ℝ => ω₁*ω₂*t*r a t - a*ω₁*t*r ω₂ t -
    a*ω₂*t*r ω₁ t - a*r ω₁ t*r ω₂ t
  let D:=fun t:ℝ => ω₁*ω₂*t ^ 2*sinh (ω₁*t)*sinh (ω₂*t)
  have hr (c:ℝ):r c =O[nhds 0] (fun t:ℝ => t ^ 3):=sinh_mul_sub_isBigO c
  have ht:(fun t:ℝ => t) =O[nhds 0] (fun t => t):=isBigO_refl _ _
  have hfour:(fun t:ℝ => t*t ^ 3) =O[nhds 0] (fun t => t ^ 4) :=
    (isBigO_refl (fun t:ℝ => t ^ 4) (nhds 0)).congr_left (fun t => by ring)
  have hsix_four:(fun t:ℝ => t ^ 6) =O[nhds 0] (fun t => t ^ 4) :=
    (isLittleO_pow_pow (by omega:4 < 6)).isBigO
  have hN:N =O[nhds 0] (fun t:ℝ => t ^ 4):=by
    have h1:=((ht.mul (hr a)).trans hfour).const_mul_left (ω₁*ω₂)
    have h2:=((ht.mul (hr ω₂)).trans hfour).const_mul_left (a*ω₁)
    have h3:=((ht.mul (hr ω₁)).trans hfour).const_mul_left (a*ω₂)
    have h4:=(((hr ω₁).mul (hr ω₂)).congr_right (fun t => by ring)).trans hsix_four
      |>.const_mul_left a
    exact (((h1.sub h2).sub h3).sub h4).congr_left (fun t => by simp only [N];ring)
  have hmul (ω:ℝ):(fun t:ℝ => sinh (ω*t)) ~[nhds 0] (fun t => ω*t):=by
    have hc:Tendsto (fun t:ℝ => ω*t) (nhds 0) (nhds 0):=by
      have h:Continuous (fun t:ℝ => ω*t):=continuous_const.mul continuous_id
      simpa using h.tendsto 0
    exact Real.isEquivalent_sinh.comp_tendsto hc
  have hD:D ~[nhds 0]
      (fun t:ℝ => ω₁*ω₂*t ^ 2*(ω₁*t)*(ω₂*t)):=by
    have h:=((IsEquivalent.refl (l:=nhds 0) (u:=fun t:ℝ => ω₁*ω₂*t ^ 2)).mul
      (hmul ω₁)).mul (hmul ω₂)
    change (fun t:ℝ => ω₁*ω₂*t ^ 2*sinh (ω₁*t)*sinh (ω₂*t)) ~[nhds 0]
      (fun t => ω₁*ω₂*t ^ 2*(ω₁*t)*(ω₂*t)) at h
    exact h
  have hquot:(fun t => N t*(D t)⁻¹) =O[nhdsWithin 0 (Ioi 0)]
      (fun t:ℝ => t ^ 4*(ω₁*ω₂*t ^ 2*(ω₁*t)*(ω₂*t))⁻¹) :=
    (hN.mul hD.inv.isBigO).mono nhdsWithin_le_nhds
  have hright:(fun t:ℝ => t ^ 4 *
      (ω₁*ω₂*t ^ 2*(ω₁*t)*(ω₂*t))⁻¹)
      =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1:ℝ)):=by
    apply IsBigO.of_bound ((ω₁*ω₂)⁻¹ ^ 2)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_Ioi] at ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_one,mul_one]
    field_simp
    norm_num
  have hratio:(fun t => N t / D t) =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1:ℝ)) :=
    (hquot.trans hright).congr_left (fun t => by simp [div_eq_mul_inv])
  refine hratio.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [mem_Ioi] at ht
  have hs₁:sinh (ω₁*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₁ ht))
  have hs₂:sinh (ω₂*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht))
  simp only [N,D,r,a,doubleSineKernel]
  field_simp
  ring
private lemma integrableOn_Ioc_zero_one_of_isBigO_one {f:ℝ -> ℝ}
    (hcont:ContinuousOn f (Ioi 0))
    (hO:f =O[nhdsWithin 0 (Ioi 0)] (fun _ => (1:ℝ))) :
    IntegrableOn f (Ioc 0 1):=by
  obtain ⟨C,hC⟩:=hO.bound
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hC
  obtain ⟨ε,hε,hC⟩:=hC
  let δ:=min (ε / 2) 1
  have hδ:0 < δ:=lt_min (div_pos hε two_pos) one_pos
  have hδ1:δ <= 1:=min_le_right _ _
  have hδε:δ < ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hsmall:IntegrableOn f (Ioc 0 δ):=by
    apply IntegrableOn.of_bound measure_Ioc_lt_top
    · exact (hcont.mono fun _ ht => ht.1).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [mem_Ioc] at ht
      simpa using hC (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
                         exact lt_of_le_of_lt ht.2 hδε) ht.1
  have hlarge:IntegrableOn f (Ioc δ 1):=by
    apply IntegrableOn.mono_set
      ((hcont.mono fun _ ht => hδ.trans_le ht.1).integrableOn_Icc)
    exact Ioc_subset_Icc_self
  rw [<- Ioc_union_Ioc_eq_Ioc hδ.le hδ1]
  exact hsmall.union hlarge
theorem doubleSineKernel_integrableOn_Ioc_zero_one
    (z ω₁ ω₂:ℝ) (hω₁:0 < ω₁) (hω₂:0 < ω₂) :
    IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioc (0:ℝ) 1):=by
  exact integrableOn_Ioc_zero_one_of_isBigO_one
    (doubleSineKernel_continuousOn hω₁ hω₂ z)
    (doubleSineKernel_isBigO_one_nhdsWithin z ω₁ ω₂ hω₁ hω₂)
theorem doubleSineKernel_integrableOn_Ioi
    (z ω₁ ω₂:ℝ) (hω₁:0 < ω₁) (hω₂:0 < ω₂)
    (hz:0 < z) (hzu:z < ω₁+ω₂) :
    IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioi (0:ℝ)):=by
  rw [show Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi (by linarith:(0:ℝ) <= 1)).symm]
  exact IntegrableOn.union
    (doubleSineKernel_integrableOn_Ioc_zero_one z ω₁ ω₂ hω₁ hω₂)
    (doubleSineKernel_integrableOn_Ioi_one z ω₁ ω₂ hω₁ hω₂ hz hzu)
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.IntegralIdentities
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
namespace SIC
lemma hasSum_exp_inv_sinh {s:ℝ} (hs:0 < s) :
    HasSum (fun n:ℕ => 2*rexp (-(2*↑n+1)*s)) (1 / sinh s):=by
  have hr:‖rexp (-2*s)‖ < 1:=by
    rw [Real.norm_of_nonneg (le_of_lt (exp_pos _)),exp_lt_one_iff];linarith
  have hgeo:=hasSum_geometric_of_norm_lt_one hr
  have h2:=hgeo.mul_left (2*rexp (-s))
  have hfun:∀ n:ℕ,2*rexp (-s)*rexp (-2*s) ^ n =
      2*rexp (-(2*↑n+1)*s):=by
    intro n;rw [<- Real.exp_nat_mul];simp only [mul_comm,mul_assoc,mul_left_comm]
    congr 1;rw [<- exp_add];congr 1;ring
  simp_rw [hfun] at h2
  suffices h:2*rexp (-s)*(1 - rexp (-2*s))⁻¹=1 / sinh s from h ▸ h2
  have hsh:sinh s ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hs)
  have h1:(1:ℝ) - rexp (-2*s) ≠ 0:=by
    have:=(exp_lt_one_iff (x:=-2*s)).mpr (by linarith);linarith
  have key:2*rexp (-s)*sinh s=1 - rexp (-2*s):=by
    rw [sinh_eq]
    have h_prod1:rexp (-s)*rexp s=1:=by rw [<- exp_add];simp
    have h_prod2:rexp (-s)*rexp (-s)=rexp (-2*s):=by rw [<- exp_add];congr 1;ring
    nlinarith
  have h1':(1:ℝ) - rexp (-(2*s)) ≠ 0:=by rwa [show -(2*s)=-2*s from by ring]
  field_simp
  rw [show -(2*s)=-2*s from by ring]
  linarith
lemma integrableOn_inv_sq_sub_inv_s_sinh :
    IntegrableOn (fun s => 1 / s ^ 2 - 1 / (s*sinh s)) (Ioi (0:ℝ)):=by
  have hint:IntegrableOn (doubleSineKernel (1/2) 1 1) (Ioi (0:ℝ)) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ one_pos one_pos (by norm_num) (by norm_num)
  exact hint.neg.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => by
    simp only [mem_Ioi] at hs;unfold doubleSineKernel;simp only [Pi.neg_apply,one_mul,mul_one]
    have hs0:s ≠ 0:=ne_of_gt hs
    have hsh:sinh s ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hs)
    norm_num;field_simp;ring))
lemma integrableOn_one_sub_cosh_div_s_sinh (α:ℝ) (hα:|α| < 1) :
    IntegrableOn (fun s => (1 - cosh (α*s)) / (s*sinh s)) (Ioi (0:ℝ)):=by
  obtain ⟨hα_neg,hα_pos⟩:=abs_lt.mp hα
  set z:=(1 - α) / 2 with hz_def
  have hz:0 < z:=by linarith
  have hzu:z < 2:=by linarith
  have hint1:IntegrableOn (doubleSineKernel (z+1) 1 1) (Ioi (0:ℝ)) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ one_pos one_pos (by linarith) (by linarith)
  have hint2:IntegrableOn (doubleSineKernel z 1 1) (Ioi (0:ℝ)) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ one_pos one_pos hz (by linarith)
  have h_diff:IntegrableOn
      (fun s => 2*(1 / s ^ 2 - cosh (α*s) / (s*sinh s))) (Ioi (0:ℝ)):=by
    exact (hint1.sub hint2).congr ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => by
      simp only [mem_Ioi] at hs
      simp only [Pi.sub_apply]
      rw [doubleSineKernel_shift_sub z 1 1 s one_pos one_pos hs]
      have hs0:s ≠ 0:=ne_of_gt hs
      have hsh:sinh s ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hs)
      have hsimp:(1:ℝ) - 2*((1 - α) / 2)=α:=by ring
      rw [hsimp,one_mul,mul_comm α s];field_simp))
  have h_full:IntegrableOn
      (fun s => 1 / s ^ 2 - cosh (α*s) / (s*sinh s)) (Ioi (0:ℝ)):=by
    have h2:IntegrableOn (fun s => (2:ℝ)⁻¹ • (2*(1 / s ^ 2 -
        cosh (α*s) / (s*sinh s)))) (Ioi (0:ℝ)):=h_diff.smul (2:ℝ)⁻¹
    exact h2.congr (ae_of_all _ (fun s => by simp))
  exact (h_full.sub integrableOn_inv_sq_sub_inv_s_sinh).congr
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => by
      simp only [mem_Ioi,Pi.sub_apply] at hs ⊢
      have hs0:s ≠ 0:=ne_of_gt hs
      have hsh:sinh s ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hs)
      field_simp
      ring))
lemma one_sub_exp_neg_le (x:ℝ):1 - rexp (-x) <= x:=by
  linarith [one_sub_le_exp_neg x]
lemma frullani_exp_bound (a b s:ℝ) (hs:0 < s) :
    s⁻¹ * |rexp (-(a*s)) - rexp (-(b*s))| <=
    |a - b| * rexp (-(min a b*s)):=by
  rcases le_total a b with hab | hab
  · have h1:0 <= rexp (-(a*s)) - rexp (-(b*s)) :=
      sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonneg h1,min_eq_left hab,
        show |a - b|=b - a from by rw [abs_sub_comm,abs_of_nonneg (by linarith)]]
    rw [show rexp (-(a*s)) - rexp (-(b*s)) =
        rexp (-(a*s))*(1 - rexp (-((b - a)*s))) from by
      rw [mul_sub,mul_one,<- exp_add];congr 1;ring_nf]
    calc s⁻¹*(rexp (-(a*s))*(1 - rexp (-((b - a)*s))))
        <= s⁻¹*(rexp (-(a*s))*((b - a)*s)):=by
          gcongr;exact one_sub_exp_neg_le _
      _=(b - a)*rexp (-(a*s)):=by field_simp
  · have h1:rexp (-(a*s)) - rexp (-(b*s)) <= 0 :=
      sub_nonpos.mpr (exp_le_exp.mpr (by nlinarith))
    rw [abs_of_nonpos h1,min_eq_right hab,abs_of_nonneg (by linarith:a - b >= 0)]
    rw [show -(rexp (-(a*s)) - rexp (-(b*s))) =
        rexp (-(b*s))*(1 - rexp (-((a - b)*s))) from by
      rw [neg_sub,mul_sub,mul_one,<- exp_add];congr 1;ring_nf]
    calc s⁻¹*(rexp (-(b*s))*(1 - rexp (-((a - b)*s))))
        <= s⁻¹*(rexp (-(b*s))*((a - b)*s)):=by
          gcongr;exact one_sub_exp_neg_le _
      _=(a - b)*rexp (-(b*s)):=by field_simp
lemma integrableOn_frullani_exp (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    IntegrableOn (fun s => s⁻¹*(rexp (-(a*s)) - rexp (-(b*s))))
      (Ioi 0) volume:=by
  have hmin:0 < min a b:=lt_min ha hb
  apply Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hmin).const_mul |a - b|)
  · apply AEStronglyMeasurable.restrict
    exact (measurable_inv.mul (measurable_exp.comp
      (measurable_const.mul measurable_id).neg |>.sub
      (measurable_exp.comp (measurable_const.mul measurable_id).neg))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [mem_Ioi] at hs
    calc ‖s⁻¹*(rexp (-(a*s)) - rexp (-(b*s)))‖
        = s⁻¹ * |rexp (-(a*s)) - rexp (-(b*s))|:=by
          rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hs)]
      _ <= |a - b| * rexp (-(min a b*s)):=frullani_exp_bound a b s hs
      _=|a - b| * rexp (-min a b*s):=by ring_nf
lemma frullani_exp (a b:ℝ) (ha:0 < a) (hb:0 < b) :
    ∫ s in Ioi (0:ℝ),s⁻¹*(rexp (-(a*s)) - rexp (-(b*s))) =
    Real.log (b / a):=by
  have h:=@Frullani.integral_Ioi_eq ℝ _ _ (fun s => rexp (-s)) a b 1 0 _
    ?_ ha hb ?_ ?_ ?_
  · simp only [smul_eq_mul,sub_zero,mul_one] at h;exact h
  · exact (continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  · rw [show (1:ℝ)=rexp (-0) from by simp]
    exact (continuous_exp.comp continuous_neg).continuousWithinAt
  · exact tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  · exact integrableOn_frullani_exp a b ha hb
lemma integral_summand_J (α:ℝ) (hα:|α| < 1) (n:ℕ) :
    ∫ s in Ioi (0:ℝ),s⁻¹*(2*rexp (-((2*↑n+1)*s)) -
      rexp (-((2*↑n+1 - α)*s)) - rexp (-((2*↑n+1+α)*s))) =
    Real.log (1 - α ^ 2 / (2*↑n+1) ^ 2):=by
  have hn:(0:ℝ) < 2*↑n+1:=by positivity
  have hα_abs:=abs_lt.mp hα
  have hna:0 < 2*(↑n:ℝ)+1 - α:=by linarith
  have hnb:0 < 2*(↑n:ℝ)+1+α:=by linarith
  have intA:IntegrableOn
      (fun s => s⁻¹*(rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1+α)*s))))
      (Ioi 0):=integrableOn_frullani_exp _ _ hn hnb
  have intB:IntegrableOn
      (fun s => s⁻¹*(rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1 - α)*s))))
      (Ioi 0):=integrableOn_frullani_exp _ _ hn hna
  have hsplit:∀ s ∈ Ioi (0:ℝ),
      s⁻¹*(2*rexp (-((2*↑n+1)*s)) -
        rexp (-((2*↑n+1 - α)*s)) - rexp (-((2*↑n+1+α)*s))) =
      s⁻¹*(rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1+α)*s))) +
      s⁻¹*(rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1 - α)*s))):=by
    intro s _;ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add intA intB,
      frullani_exp _ _ hn hnb,frullani_exp _ _ hn hna,
      <- Real.log_mul (by positivity) (by positivity)]
  congr 1;field_simp;ring
lemma tendsto_weierstrass_cos_prod (α:ℝ) (hα:α ≠ 0) (hα1:|α| < 1) :
    Tendsto (fun N => ∏ m ∈ Finset.range N,
      (1 - α ^ 2 / (2*(↑m:ℝ)+1) ^ 2))
      atTop (nhds (cos (π*α / 2))):=by
  have hsin_ne:sin (π*α / 2) ≠ 0:=by
    rw [sin_ne_zero_iff];intro n hn
    have hpi:(0:ℝ) < π:=pi_pos
    have hnd:α=2*(n:ℝ):=by nlinarith [mul_comm (n:ℝ) π]
    have h_abs_n:|(n:ℝ)| < 1:=by
      have:|2*(n:ℝ)| < 1:=hnd ▸ hα1
      rw [abs_mul,show |(2:ℝ)|=2 from by norm_num] at this;linarith
    have:(n:ℤ)=0:=by
      have:(n:ℤ) < 1:=by exact_mod_cast (abs_lt.mp h_abs_n).2
      have:-(1:ℤ) < n:=by exact_mod_cast (abs_lt.mp h_abs_n).1
      omega
    rw [this] at hnd;simp only [Int.cast_zero,mul_zero] at hnd;exact hα hnd
  have h2sin_ne:2*sin (π*α / 2) ≠ 0:=mul_ne_zero two_ne_zero hsin_ne
  set f:ℕ -> ℝ:=fun N =>
    ∏ m ∈ Finset.range N,(1 - α ^ 2 / (2*(↑m:ℝ)+1) ^ 2)
  set g:ℕ -> ℝ:=fun N =>
    2*(π*(α / 2)*∏ m ∈ Finset.range N,
      (1 - (α / 2) ^ 2 / ((↑m:ℝ)+1) ^ 2))
  have hg:Tendsto g atTop (nhds (2*sin (π*α / 2))):=by
    change Tendsto (fun N => 2*(π*(α / 2) *
        ∏ m ∈ Finset.range N,
          (1 - (α / 2) ^ 2 / ((↑m:ℝ)+1) ^ 2))) atTop
      (nhds (2*sin (π*α / 2)))
    have euler_half:=tendsto_euler_sin_prod (α / 2)
    rw [show sin (π*(α / 2))=sin (π*α / 2) from by ring_nf] at euler_half
    exact Tendsto.const_mul 2 euler_half
  have fg_eq:∀ N,f N*g N =
      π*α*∏ j ∈ Finset.range (2*N),
        (1 - α ^ 2 / ((↑j:ℝ)+1) ^ 2):=by
    intro N
    change (∏ m ∈ Finset.range N,
        (1 - α ^ 2 / (2*(↑m:ℝ)+1) ^ 2)) *
      (2*(π*(α / 2) *
        ∏ m ∈ Finset.range N,
          (1 - (α / 2) ^ 2 / ((↑m:ℝ)+1) ^ 2))) =
      π*α*∏ j ∈ Finset.range (2*N),
        (1 - α ^ 2 / ((↑j:ℝ)+1) ^ 2)
    have split0:∀ (h:ℕ -> ℝ),∏ j ∈ Finset.range (2*N),h j =
        (∏ m ∈ Finset.range N,h (2*m)) *
        (∏ m ∈ Finset.range N,h (2*m+1)):=by
      intro h;induction N with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n+1)=(2*n+1)+1 from by omega]
        rw [Finset.prod_range_succ,Finset.prod_range_succ,
            Finset.prod_range_succ,Finset.prod_range_succ,ih];ring
    rw [split0]
    simp_rw [show ∀ m:ℕ,
        (1 - α ^ 2 / (((2*m:ℕ):ℝ)+1) ^ 2) =
        (1 - α ^ 2 / (2*(↑m:ℝ)+1) ^ 2) from
      fun m => by congr 1;congr 1;push_cast;ring]
    simp_rw [show ∀ m:ℕ,
        (1 - α ^ 2 / (((2*m+1:ℕ):ℝ)+1) ^ 2) =
        (1 - (α / 2) ^ 2 / ((↑m:ℝ)+1) ^ 2) from fun m => by
      have:(↑m:ℝ)+1 ≠ 0:=by positivity
      have:((2*m+1:ℕ):ℝ)+1 ≠ 0:=by positivity
      field_simp;push_cast;ring]
    ring
  have hfg:Tendsto (fun N => f N*g N) atTop (nhds (sin (π*α))):=by
    simp_rw [fg_eq]
    exact (tendsto_euler_sin_prod α).comp
      (tendsto_atTop_atTop_of_monotone
        (fun a b h => by omega) (fun b => ⟨b,by omega⟩))
  have hdouble:sin (π*α) =
      cos (π*α / 2)*(2*sin (π*α / 2)):=by
    have h:=sin_two_mul (π*α / 2)
    have h2:2*(π*α / 2)=π*α:=by ring
    rw [h2] at h;linarith
  rw [hdouble] at hfg
  exact (tendsto_mul_iff_of_ne_zero hg h2sin_ne).mp hfg
private def boundaryFrullaniAux (x:ℝ):ℝ :=
  2 / x - cosh (x / 2) / sinh (x / 2)
private lemma boundaryFrullaniAux_tendsto_zero :
    Tendsto boundaryFrullaniAux (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
  have hhalf:Tendsto (fun x:ℝ => x / 2) (nhds 0) (nhds 0):=by
    have h:ContinuousAt (fun x:ℝ => x / 2) 0:=continuousAt_id.div_const 2
    simpa using h.tendsto
  have hsinh:(fun x:ℝ => sinh (x / 2)) ~[nhds 0] (fun x => x / 2) :=
    Real.isEquivalent_sinh.comp_tendsto hhalf
  have hsinh_rem:(fun x:ℝ => 2*(sinh (x / 2) - x / 2)) =o[nhds 0]
      (fun x => x ^ 2):=by
    have hO:=sinh_sub_id_isBigO.comp_tendsto hhalf
    have ho:(fun x:ℝ => (x / 2) ^ 3) =o[nhds 0] (fun x => x ^ 2):=by
      refine ((isLittleO_pow_pow (by omega:2 < 3) :
        (fun x:ℝ => x ^ 3) =o[nhds 0] (fun x => x ^ 2)).const_mul_left (1 / 8)).congr'
        (Eventually.of_forall fun x => by ring) (Eventually.of_forall fun _ => rfl)
    exact (hO.trans_isLittleO ho).const_mul_left 2
  have hcosh_rem:(fun x:ℝ => x*(cosh (x / 2) - 1)) =o[nhds 0]
      (fun x => x ^ 2):=by
    have hcosh:(fun x:ℝ => cosh (x / 2) - 1) =o[nhds 0] (fun x => x / 2):=by
      refine ((Real.hasDerivAt_cosh 0).isLittleO.comp_tendsto hhalf).congr'
        (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => by simp)
      simp only [Function.comp_apply,cosh_zero,sinh_zero,smul_eq_mul]
      ring
    have hmul:=(isBigO_refl (fun x:ℝ => x) (nhds 0)).mul_isLittleO hcosh
    exact (hmul.const_mul_right (by norm_num:(2:ℝ) ≠ 0)).congr'
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun x => by ring)
  have hnum:(fun x:ℝ => 2*sinh (x / 2) - x*cosh (x / 2)) =o[nhds 0]
      (fun x => x ^ 2):=by
    exact (hsinh_rem.sub hcosh_rem).congr' (Eventually.of_forall fun x => by ring)
      (Eventually.of_forall fun _ => rfl)
  have hden:(fun x:ℝ => x*sinh (x / 2)) ~[nhds 0] (fun x => x ^ 2 / 2):=by
    have h:=(IsEquivalent.refl (l:=nhds 0) (u:=fun x:ℝ => x)).mul hsinh
    exact h.congr' (Eventually.of_forall fun x => by simp only [Pi.mul_apply,Pi.sub_apply];ring)
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply];ring)
  have hratio:Tendsto
      (fun x:ℝ => (2*sinh (x / 2) - x*cosh (x / 2)) /
        (x*sinh (x / 2))) (nhds 0) (nhds 0):=by
    apply IsLittleO.tendsto_div_nhds_zero
    have hn:=hnum.const_mul_right (by norm_num:(1 / 2:ℝ) ≠ 0)
    exact (hn.congr' (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun x => by ring)).trans_isEquivalent hden.symm
  apply (hratio.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0:x ≠ 0:=ne_of_gt hx
  have hsh:sinh (x / 2) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
  simp only [boundaryFrullaniAux]
  field_simp
private lemma boundaryFrullaniAux_tendsto_atTop :
    Tendsto boundaryFrullaniAux atTop (nhds (-1)):=by
  have hexp:Tendsto (fun x:ℝ => exp (-x)) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hcoth:Tendsto (fun x:ℝ => cosh (x / 2) / sinh (x / 2)) atTop (nhds 1):=by
    have hquot:Tendsto (fun x:ℝ => (1+exp (-x)) / (1 - exp (-x))) atTop
        (nhds ((1+0) / (1 - 0))) :=
      (tendsto_const_nhds.add hexp).div (tendsto_const_nhds.sub hexp) (by norm_num)
    have heq:Filter.EventuallyEq atTop
        (fun x:ℝ => (1+exp (-x)) / (1 - exp (-x)))
        (fun x => cosh (x / 2) / sinh (x / 2)):=by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      have hsh:sinh (x / 2) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
      change (1+exp (-x)) / (1 - exp (-x))=cosh (x / 2) / sinh (x / 2)
      rw [cosh_eq,sinh_eq,exp_neg]
      rw [show exp x=exp (x / 2)*exp (x / 2) by rw [<- exp_add];congr 1;ring,
        exp_neg]
      field_simp [exp_ne_zero]
    simpa using hquot.congr' heq
  have hinv:Tendsto (fun x:ℝ => 2 / x) atTop (nhds 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2:ℝ))
  change Tendsto (fun x:ℝ => 2 / x - cosh (x / 2) / sinh (x / 2)) atTop (nhds (-1))
  simpa using hinv.sub hcoth
private lemma boundaryFrullaniAux_continuousOn:ContinuousOn boundaryFrullaniAux (Ioi 0):=by
  intro x hx
  have hx0:x ≠ 0:=ne_of_gt hx
  have hsh:sinh (x / 2) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
  exact ((continuousAt_const.div continuousAt_id hx0).sub
    ((Real.continuous_cosh.comp (continuous_id.div_const 2)).continuousAt.div
      (Real.continuous_sinh.comp (continuous_id.div_const 2)).continuousAt hsh)).continuousWithinAt
private lemma boundaryFrullaniAux_sub_two_mul (x:ℝ) (hx:0 < x) :
    boundaryFrullaniAux x - boundaryFrullaniAux (2*x)=1 / x - 1 / sinh x:=by
  have hx0:x ≠ 0:=ne_of_gt hx
  have hsh:sinh x ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hx)
  have hsh2:sinh (x / 2) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (div_pos hx two_pos))
  have hsinh:sinh x=2*sinh (x / 2)*cosh (x / 2):=by
    rw [show x=x / 2+x / 2 by ring,sinh_add]
    ring_nf
  have hcosh:cosh x=cosh (x / 2) ^ 2+sinh (x / 2) ^ 2:=by
    rw [show x=x / 2+x / 2 by ring,cosh_add]
    ring_nf
  simp only [boundaryFrullaniAux,mul_div_cancel_left₀ x two_ne_zero]
  rw [hsinh,hcosh]
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
private lemma boundaryFrullaniAux_integrand (x:ℝ) (hx:0 < x) :
    1 / x ^ 2 - 1 / (x*sinh x) =
      x⁻¹ • (boundaryFrullaniAux (1*x) - boundaryFrullaniAux (2*x)):=by
  simp only [one_mul]
  rw [boundaryFrullaniAux_sub_two_mul x hx]
  simp only [smul_eq_mul]
  have hx0:x ≠ 0:=ne_of_gt hx
  have hsh:sinh x ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hx)
  field_simp
lemma integral_inv_sq_sub_inv_s_sinh :
    ∫ s in Ioi (0:ℝ),(1 / s ^ 2 - 1 / (s*sinh s))=Real.log 2:=by
  have hloc:LocallyIntegrableOn boundaryFrullaniAux (Ioi 0) :=
    boundaryFrullaniAux_continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hint:IntegrableOn
      (fun x:ℝ => x⁻¹ • (boundaryFrullaniAux (1*x) - boundaryFrullaniAux (2*x)))
      (Ioi 0) :=
    integrableOn_inv_sq_sub_inv_s_sinh.congr
      ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
        boundaryFrullaniAux_integrand x hx))
  have h:=Frullani.integral_Ioi_eq hloc one_pos two_pos
    boundaryFrullaniAux_tendsto_zero boundaryFrullaniAux_tendsto_atTop hint
  calc
    ∫ s in Ioi (0:ℝ),(1 / s ^ 2 - 1 / (s*sinh s)) =
        ∫ x in Ioi (0:ℝ),
          x⁻¹ • (boundaryFrullaniAux (1*x) - boundaryFrullaniAux (2*x)):=by
      exact setIntegral_congr_fun measurableSet_Ioi boundaryFrullaniAux_integrand
    _=Real.log 2:=by simpa [smul_eq_mul] using h
private lemma doubleSineKernel_one_eq_boundaryFrullaniAux (tau:ℝ) (htau:0 < tau)
    {t:ℝ} (ht:0 < t) :
    doubleSineKernel 1 tau 1 t =
      t⁻¹ • (boundaryFrullaniAux ((2*tau)*t) - boundaryFrullaniAux (2*t)):=by
  have ht0:t ≠ 0:=ne_of_gt ht
  have hsinh_t:sinh t ≠ 0:=ne_of_gt (sinh_pos_iff.mpr ht)
  unfold doubleSineKernel boundaryFrullaniAux
  simp only [smul_eq_mul,one_mul,mul_one]
  rw [show (2*tau*t) / 2=tau*t by ring,
    show (2*t) / 2=t by ring]
  have htaut:tau*t ≠ 0:=mul_ne_zero (ne_of_gt htau) ht0
  have hsinh_taut:sinh (tau*t) ≠ 0:=by
    rw [sinh_ne_zero]
    exact htaut
  rw [show (tau+1 - 2)*t=(tau - 1)*t by ring]
  have hhyperbolic :
      sinh ((tau - 1)*t)=sinh (tau*t)*cosh t - cosh (tau*t)*sinh t:=by
    rw [show (tau - 1)*t=tau*t - t by ring,sinh_sub]
  rw [hhyperbolic]
  field_simp
  ring
theorem doubleSineLogIntegral_one (tau:ℝ) (htau:0 < tau) :
    doubleSineLogIntegral 1 tau 1=Real.log (1 / tau):=by
  have hloc:LocallyIntegrableOn boundaryFrullaniAux (Ioi 0) :=
    boundaryFrullaniAux_continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hkernel:IntegrableOn (doubleSineKernel 1 tau 1) (Ioi (0:ℝ)) :=
    doubleSineKernel_integrableOn_Ioi 1 tau 1 htau one_pos one_pos (by linarith)
  have hint:IntegrableOn
      (fun t:ℝ => t⁻¹ •
        (boundaryFrullaniAux ((2*tau)*t) - boundaryFrullaniAux (2*t)))
      (Ioi 0) :=
    hkernel.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      doubleSineKernel_one_eq_boundaryFrullaniAux tau htau ht)
  have hfrullani:=Frullani.integral_Ioi_eq hloc (mul_pos two_pos htau) two_pos
    boundaryFrullaniAux_tendsto_zero boundaryFrullaniAux_tendsto_atTop hint
  unfold doubleSineLogIntegral
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => doubleSineKernel_one_eq_boundaryFrullaniAux tau htau ht)]
  have hratio:2 / (2*tau)=1 / tau:=by field_simp
  simpa [smul_eq_mul,hratio] using hfrullani
theorem doubleSine_one (tau:ℝ) (htau:0 < tau) :
    doubleSine 1 tau 1=Real.sqrt tau:=by
  unfold doubleSine
  rw [doubleSineLogIntegral_one tau htau,one_div,Real.log_inv]
  rw [show - -Real.log tau / 2=Real.log tau / 2 by ring,Real.exp_half,
    Real.exp_log htau]
private def shiftedKernelSeriesSummand (α:ℝ) (n:ℕ) (s:ℝ):ℝ :=
  s⁻¹*(2*rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1 - α)*s)) -
    rexp (-((2*↑n+1+α)*s)))
private lemma shiftedKernelSeriesSummand_factor (α:ℝ) (n:ℕ) (s:ℝ) :
    shiftedKernelSeriesSummand α n s =
      (1 - cosh (α*s))*(s⁻¹*(2*rexp (-((2*↑n+1)*s)))):=by
  unfold shiftedKernelSeriesSummand
  rw [cosh_eq,
    show -((2*↑n+1 - α)*s)=-((2*↑n+1)*s)+α*s by ring,
    show -((2*↑n+1+α)*s)=-((2*↑n+1)*s)+-(α*s) by ring,
    exp_add,exp_add]
  ring
private lemma hasSum_shiftedKernelSeriesSummand (α:ℝ) {s:ℝ} (hs:0 < s) :
    HasSum (fun n => shiftedKernelSeriesSummand α n s)
      ((1 - cosh (α*s)) / (s*sinh s)):=by
  have h:=(hasSum_exp_inv_sinh hs).mul_left ((1 - cosh (α*s))*s⁻¹)
  have heq:(fun n => shiftedKernelSeriesSummand α n s)=fun (n:ℕ) =>
      (1 - cosh (α*s))*s⁻¹*(2*rexp (-(2*(n:ℝ)+1)*s)):=by
    funext n
    rw [shiftedKernelSeriesSummand_factor,
      show -(2*(n:ℝ)+1)*s=-((2*n+1)*s) by ring]
    ring
  rw [heq,show (1 - cosh (α*s)) / (s*sinh s) =
    (1 - cosh (α*s))*s⁻¹*(1 / sinh s) by ring]
  exact h
private lemma shiftedKernelSeriesSummand_integrableOn (α:ℝ) (hα:|α| < 1) (n:ℕ) :
    IntegrableOn (shiftedKernelSeriesSummand α n) (Ioi (0:ℝ)):=by
  obtain ⟨hα_neg,hα_pos⟩:=abs_lt.mp hα
  have hn:(0:ℝ) < 2*↑n+1:=by positivity
  have hna:0 < 2*(↑n:ℝ)+1 - α:=by linarith
  have hnb:0 < 2*(↑n:ℝ)+1+α:=by linarith
  have hsplit:∀ s ∈ Ioi (0:ℝ),shiftedKernelSeriesSummand α n s =
      s⁻¹*(rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1+α)*s))) +
      s⁻¹*(rexp (-((2*↑n+1)*s)) - rexp (-((2*↑n+1 - α)*s))):=by
    intro s _
    unfold shiftedKernelSeriesSummand
    ring
  exact ((integrableOn_frullani_exp _ _ hn hnb).add
    (integrableOn_frullani_exp _ _ hn hna)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => (hsplit s hs).symm)
private lemma shiftedKernelSeriesSummand_nonpos (α:ℝ) (n:ℕ) {s:ℝ} (hs:0 < s) :
    shiftedKernelSeriesSummand α n s <= 0:=by
  rw [shiftedKernelSeriesSummand_factor]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Real.one_le_cosh (α*s))) (by positivity)
private lemma integral_norm_shiftedKernelSeriesSummand (α:ℝ) (hα:|α| < 1) (n:ℕ) :
    ∫ s in Ioi (0:ℝ),‖shiftedKernelSeriesSummand α n s‖ =
      -Real.log (1 - α ^ 2 / (2*↑n+1) ^ 2):=by
  rw [show (∫ s in Ioi (0:ℝ),‖shiftedKernelSeriesSummand α n s‖) =
      ∫ s in Ioi (0:ℝ),-shiftedKernelSeriesSummand α n s by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change ‖shiftedKernelSeriesSummand α n s‖=-shiftedKernelSeriesSummand α n s
    rw [Real.norm_eq_abs,abs_of_nonpos (shiftedKernelSeriesSummand_nonpos α n hs)]]
  rw [integral_neg]
  exact congrArg Neg.neg (integral_summand_J α hα n)
private lemma hasSum_neg_log_oddFactors (α:ℝ) (hα0:α ≠ 0) (hα:|α| < 1) :
    HasSum (fun n:ℕ => -Real.log (1 - α ^ 2 / (2*↑n+1) ^ 2))
      (-Real.log (cos (π*α / 2))):=by
  have hcos:0 < cos (π*α / 2) :=
    Real.cos_pos_of_mem_Ioo (by
      obtain ⟨h1,h2⟩:=abs_lt.mp hα
      exact ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩)
  have hterm_pos (n:ℕ):(0:ℝ) < 1 - α ^ 2 / (2*↑n+1) ^ 2:=by
    have hα2:α ^ 2 < 1:=by
      nlinarith [sq_abs α,abs_nonneg α,sq_nonneg (1 - |α|)]
    have:α ^ 2 / (2*↑n+1) ^ 2 < 1:=by
      rw [div_lt_one (by positivity)]
      exact lt_of_lt_of_le hα2 (by nlinarith [show 0 <= (n:ℝ) by positivity])
    linarith
  have hneg_nonneg (n:ℕ) :
      0 <= -Real.log (1 - α ^ 2 / (2*↑n+1) ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos (hterm_pos n).le
      (sub_le_self _ (div_nonneg (sq_nonneg α) (sq_nonneg _))))
  rw [hasSum_iff_tendsto_nat_of_nonneg hneg_nonneg]
  have hlog_tendsto:Tendsto
      (fun N => Real.log (∏ n ∈ Finset.range N,(1 - α ^ 2 / (2*↑n+1) ^ 2)))
      atTop (nhds (Real.log (cos (π*α / 2)))) :=
    (Real.continuousAt_log (ne_of_gt hcos)).tendsto.comp
      (tendsto_weierstrass_cos_prod α hα0 hα)
  convert (postTransparency:=.default) hlog_tendsto.neg using 1
  ext N
  rw [Finset.sum_neg_distrib,Real.log_prod (fun n _ => (hterm_pos n).ne')]
lemma integral_one_sub_cosh_div_s_sinh (α:ℝ) (hα:|α| < 1) :
    ∫ s in Ioi (0:ℝ),(1 - cosh (α*s)) / (s*sinh s) =
    Real.log (cos (π*α / 2)):=by
  by_cases hα0:α=0
  · subst α
    simp
  have hlogs:=hasSum_neg_log_oddFactors α hα0 hα
  calc
    ∫ s in Ioi (0:ℝ),(1 - cosh (α*s)) / (s*sinh s) =
        ∫ s in Ioi (0:ℝ),∑' n,shiftedKernelSeriesSummand α n s:=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact (hasSum_shiftedKernelSeriesSummand α hs).tsum_eq.symm
    _=∑' n,∫ s in Ioi (0:ℝ),shiftedKernelSeriesSummand α n s :=
      (integral_tsum_of_summable_integral_norm
        (shiftedKernelSeriesSummand_integrableOn α hα) (by
          simpa only [integral_norm_shiftedKernelSeriesSummand α hα] using
            hlogs.summable)).symm
    _=∑' n:ℕ,Real.log (1 - α ^ 2 / (2*↑n+1) ^ 2) :=
      tsum_congr (integral_summand_J α hα)
    _=Real.log (cos (π*α / 2)):=by
      simpa only [neg_neg] using hlogs.neg.tsum_eq
lemma integral_inv_sq_sub_cosh_div_sinh (α:ℝ) (hα:|α| < 1) :
    ∫ s in Ioi (0:ℝ),(1 / s ^ 2 - cosh (α*s) / (s*sinh s)) =
    Real.log (2*cos (π*α / 2)):=by
  have hcos:0 < cos (π*α / 2):=by
    apply Real.cos_pos_of_mem_Ioo
    obtain ⟨h1,h2⟩:=abs_lt.mp hα
    exact ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
  have hsplit:∀ s ∈ Ioi (0:ℝ),
      1 / s ^ 2 - cosh (α*s) / (s*sinh s) =
      (1 / s ^ 2 - 1 / (s*sinh s))+(1 - cosh (α*s)) / (s*sinh s):=by
    intro s hs;simp only [mem_Ioi] at hs
    have hs0:s ≠ 0:=ne_of_gt hs
    have hsh:sinh s ≠ 0:=ne_of_gt (sinh_pos_iff.mpr hs)
    field_simp;ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add integrableOn_inv_sq_sub_inv_s_sinh
        (integrableOn_one_sub_cosh_div_s_sinh α hα),
      integral_inv_sq_sub_inv_s_sinh,
      integral_one_sub_cosh_div_s_sinh α hα,
      <- Real.log_mul (by positivity:(2:ℝ) ≠ 0) (ne_of_gt hcos)]
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.Identities
noncomputable section
open Real MeasureTheory Set Asymptotics Filter
namespace SIC
lemma doubleSineKernel_comm (z ω₁ ω₂ t:ℝ) :
    doubleSineKernel z ω₁ ω₂ t=doubleSineKernel z ω₂ ω₁ t:=by
  unfold doubleSineKernel;ring_nf
lemma doubleSineKernel_reflect (z ω₁ ω₂ t:ℝ) :
    doubleSineKernel (ω₁+ω₂ - z) ω₁ ω₂ t=-doubleSineKernel z ω₁ ω₂ t:=by
  unfold doubleSineKernel
  rw [show ω₁+ω₂ - 2*(ω₁+ω₂ - z)=-(ω₁+ω₂ - 2*z) from by ring,
      show -(ω₁+ω₂ - 2*z)*t=-((ω₁+ω₂ - 2*z)*t) from by ring,sinh_neg]
  ring
lemma doubleSineLogIntegral_comm (z ω₁ ω₂:ℝ) :
    doubleSineLogIntegral z ω₁ ω₂=doubleSineLogIntegral z ω₂ ω₁:=by
  unfold doubleSineLogIntegral;congr 1;ext t;exact doubleSineKernel_comm z ω₁ ω₂ t
lemma doubleSineLogIntegral_reflect (z ω₁ ω₂:ℝ) :
    doubleSineLogIntegral (ω₁+ω₂ - z) ω₁ ω₂=-doubleSineLogIntegral z ω₁ ω₂:=by
  unfold doubleSineLogIntegral;simp_rw [doubleSineKernel_reflect];rw [integral_neg]
theorem doubleSine_comm (z ω₁ ω₂:ℝ) :
    doubleSine z ω₁ ω₂=doubleSine z ω₂ ω₁:=by
  unfold doubleSine;rw [doubleSineLogIntegral_comm]
theorem doubleSine_mul_reflect (z ω₁ ω₂:ℝ) :
    doubleSine (ω₁+ω₂ - z) ω₁ ω₂*doubleSine z ω₁ ω₂=1:=by
  unfold doubleSine
  rw [doubleSineLogIntegral_reflect,<- exp_add]
  simp;ring
theorem doubleSine_pos (z ω₁ ω₂:ℝ):0 < doubleSine z ω₁ ω₂ :=
  exp_pos _
theorem doubleSine_ne_zero (z ω₁ ω₂:ℝ):doubleSine z ω₁ ω₂ ≠ 0 :=
  ne_of_gt (doubleSine_pos z ω₁ ω₂)
theorem doubleSine_quasiperiod_fst (z ω₁ ω₂:ℝ)
    (hω₁:0 < ω₁) (hω₂:0 < ω₂) (hz:0 < z) (hzu:z < ω₂) :
    doubleSine (z+ω₁) ω₁ ω₂=doubleSine z ω₁ ω₂ / (2*sin (π*z / ω₂)):=by
  have hsin:0 < sin (π*z / ω₂) :=
    sin_pos_of_mem_Ioo ⟨by positivity,by rw [div_lt_iff₀ hω₂];nlinarith [pi_pos]⟩
  have h2sin:(0:ℝ) < 2*sin (π*z / ω₂):=by positivity
  suffices hlog:doubleSineLogIntegral (z+ω₁) ω₁ ω₂ - doubleSineLogIntegral z ω₁ ω₂ =
      2*Real.log (2*sin (π*z / ω₂)) by
    unfold doubleSine
    rw [show -doubleSineLogIntegral (z+ω₁) ω₁ ω₂ / 2 =
        -doubleSineLogIntegral z ω₁ ω₂ / 2 - Real.log (2*sin (π*z / ω₂)) from by linarith]
    rw [exp_sub,exp_log h2sin]
  have hint1:IntegrableOn (doubleSineKernel (z+ω₁) ω₁ ω₂) (Ioi 0) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ hω₁ hω₂ (by linarith) (by linarith)
  have hint2:IntegrableOn (doubleSineKernel z ω₁ ω₂) (Ioi 0) :=
    doubleSineKernel_integrableOn_Ioi _ _ _ hω₁ hω₂ hz (by linarith)
  unfold doubleSineLogIntegral
  rw [<- integral_sub hint1 hint2]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
    simp only [mem_Ioi] at ht
    exact doubleSineKernel_shift_sub z ω₁ ω₂ t hω₁ hω₂ ht)]
  set α:=1 - 2*z / ω₂ with hα_def
  have hα:|α| < 1:=by
    rw [abs_lt];constructor
    · have:2*z / ω₂ < 2:=by rw [div_lt_iff₀ hω₂];linarith
      linarith
    · linarith [div_pos (show (0:ℝ) < 2*z by linarith) hω₂]
  set h:ℝ -> ℝ:=fun s => 1 / s ^ 2 - cosh (α*s) / (s*sinh s) with hh_def
  have hpw:∀ t ∈ Ioi (0:ℝ),
      (2 / (ω₂*t) - 2*cosh ((ω₂ - 2*z)*t) / sinh (ω₂*t)) / t =
      2*ω₂*h (ω₂*t):=by
    intro t ht;simp only [mem_Ioi,h] at ht ⊢
    have hωne:ω₂ ≠ 0:=ne_of_gt hω₂
    have hωt:ω₂*t ≠ 0:=ne_of_gt (mul_pos hω₂ ht)
    have hst:sinh (ω₂*t) ≠ 0:=ne_of_gt (sinh_pos_iff.mpr (mul_pos hω₂ ht))
    have ht0:t ≠ 0:=ne_of_gt ht
    rw [show (ω₂ - 2*z)*t=α*(ω₂*t) from by
      simp only [α];field_simp]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpw]
  rw [integral_const_mul]
  have hcov:=integral_comp_mul_left_Ioi h 0 hω₂
  rw [mul_zero] at hcov
  rw [hcov,smul_eq_mul]
  rw [show 2*ω₂*(ω₂⁻¹*∫ s in Ioi (0:ℝ),h s) =
      2*∫ s in Ioi (0:ℝ),h s from by
    rw [mul_assoc 2 ω₂,<- mul_assoc ω₂ ω₂⁻¹,mul_inv_cancel₀ (ne_of_gt hω₂),one_mul]]
  rw [show h=fun s => 1 / s ^ 2 - cosh (α*s) / (s*sinh s) from rfl,
      integral_inv_sq_sub_cosh_div_sinh α hα]
  congr 1;congr 1;congr 1
  rw [show π*α / 2=π / 2 - π*z / ω₂ from by
    simp only [α];field_simp]
  exact Real.cos_pi_div_two_sub _
theorem doubleSine_quasiperiod_snd (z ω₁ ω₂:ℝ)
    (hω₁:0 < ω₁) (hω₂:0 < ω₂) (hz:0 < z) (hzu:z < ω₁) :
    doubleSine (z+ω₂) ω₁ ω₂=doubleSine z ω₁ ω₂ / (2*sin (π*z / ω₁)):=by
  rw [doubleSine_comm (z+ω₂),doubleSine_quasiperiod_fst z ω₂ ω₁ hω₂ hω₁ hz hzu,
      doubleSine_comm z]
lemma doubleSine'_quasiperiod_one (z τ:ℝ) (hτ:0 < τ) (hz:0 < z) (hzu:z < τ) :
    doubleSine' (z+1) τ=doubleSine' z τ / (2*sin (π*z / τ)) :=
  doubleSine_quasiperiod_snd z τ 1 hτ one_pos hz hzu
lemma doubleSine'_quasiperiod_tau (z τ:ℝ) (hτ:0 < τ) (hz:0 < z) (hzu:z < 1) :
    doubleSine' (z+τ) τ=doubleSine' z τ / (2*sin (π*z)):=by
  have:=doubleSine_quasiperiod_fst z τ 1 hτ one_pos hz hzu
  simp only [div_one] at this
  exact this
end SIC
end
end
section -- SICs.Principal.Ghost.DoubleSineProduct
noncomputable section
open Real
namespace SIC
public def principalDoubleSineArg (d:ℕ) (u v:ℤ):ℝ :=
  1+((u:ℝ)*principalRoot d - (v:ℝ)) / (d:ℝ)
private lemma cast_dim_pos {d:ℕ} (hd:3 < d):(0:ℝ) < (d:ℝ):=by
  have:0 < d:=by omega
  exact_mod_cast this
lemma principalDoubleSineArg_eq_div (d:ℕ) (hd:3 < d) (u v:ℤ) :
    principalDoubleSineArg d u v =
      ((d:ℝ)+(u:ℝ)*principalRoot d - (v:ℝ)) / (d:ℝ):=by
  have hd0:((d:ℝ)) ≠ 0:=ne_of_gt (cast_dim_pos hd)
  rw [principalDoubleSineArg]
  field_simp
  ring
lemma principalDoubleSineArg_pos (d:ℕ) (hd:3 < d) (u v:ℤ)
    (hu:0 <= u) (hv:v < (d:ℤ)):0 < principalDoubleSineArg d u v:=by
  have hdpos:=cast_dim_pos hd
  have hρ:=principalRoot_pos d hd
  have huR:(0:ℝ) <= (u:ℝ):=by exact_mod_cast hu
  have hvR:(v:ℝ) < (d:ℝ):=by exact_mod_cast hv
  rw [principalDoubleSineArg_eq_div d hd]
  exact div_pos (by nlinarith [mul_nonneg huR hρ.le]) hdpos
lemma principalDoubleSineArg_lt_root_add_one (d:ℕ) (hd:3 < d) (u v:ℤ)
    (hu:u < (d:ℤ)) (hv:0 <= v) :
    principalDoubleSineArg d u v < principalRoot d+1:=by
  have hdpos:=cast_dim_pos hd
  have hρ:=principalRoot_pos d hd
  have huR:(u:ℝ) < (d:ℝ):=by exact_mod_cast hu
  have hvR:(0:ℝ) <= (v:ℝ):=by exact_mod_cast hv
  have key:((u:ℝ)*principalRoot d - (v:ℝ)) / (d:ℝ) < principalRoot d:=by
    rw [div_lt_iff₀ hdpos]
    nlinarith [mul_pos (sub_pos.mpr huR) hρ]
  rw [principalDoubleSineArg]
  linarith
lemma principalDoubleSineArg_mem_Ioo (d:ℕ) (hd:3 < d) (u v:ℤ)
    (hu:0 <= u) (hu':u < (d:ℤ)) (hv:0 <= v) (hv':v < (d:ℤ)) :
    principalDoubleSineArg d u v ∈ Set.Ioo 0 (principalRoot d+1) :=
  ⟨principalDoubleSineArg_pos d hd u v hu hv',
    principalDoubleSineArg_lt_root_add_one d hd u v hu' hv⟩
lemma principalDoubleSineArg_reflect (d:ℕ) (hd:3 < d) (u v:ℤ) :
    principalDoubleSineArg d ((d:ℤ) - u) ((d:ℤ) - v) =
      principalRoot d+1 - principalDoubleSineArg d u v:=by
  have hd0:((d:ℝ)) ≠ 0:=ne_of_gt (cast_dim_pos hd)
  rw [principalDoubleSineArg,principalDoubleSineArg]
  push_cast
  field_simp
  ring
lemma doubleSine_principalDoubleSineArg_mul_reflect (d:ℕ) (hd:3 < d) (u v:ℤ) :
    doubleSine' (principalDoubleSineArg d ((d:ℤ) - u) ((d:ℤ) - v)) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d u v) (principalRoot d)=1:=by
  rw [principalDoubleSineArg_reflect d hd]
  exact doubleSine_mul_reflect _ (principalRoot d) 1
lemma doubleSine_principalDoubleSineArg_pos (d:ℕ) (u v:ℤ) :
    0 < doubleSine' (principalDoubleSineArg d u v) (principalRoot d) :=
  doubleSine_pos _ _ _
public def principalSignExp (d:ℕ) (p q:ℤ):ℤ :=
  (d:ℤ)*(p+q)+p*q+min (d:ℤ) (p+q)
public def principalThirdIndex (d:ℕ) (p q:ℤ):ℤ :=
  (-p - q) % (d:ℤ)
public def principalTripleDoubleSine (d:ℕ) (p q:ℤ):ℝ :=
  (-1:ℝ) ^ principalSignExp d p q *
    (doubleSine' (principalDoubleSineArg d q p) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d p (principalThirdIndex d p q)) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (principalThirdIndex d p q) q)
        (principalRoot d))⁻¹
lemma principalTripleDoubleSine_ne_zero (d:ℕ) (p q:ℤ) :
    principalTripleDoubleSine d p q ≠ 0:=by
  rw [principalTripleDoubleSine]
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (inv_ne_zero ?_)
  exact ne_of_gt (mul_pos (mul_pos (doubleSine_principalDoubleSineArg_pos d q p)
    (doubleSine_principalDoubleSineArg_pos d p _))
    (doubleSine_principalDoubleSineArg_pos d _ q))
lemma principalDoubleSineArg_fst_add_mul (d:ℕ) (hd:d ≠ 0) (u v k:ℤ) :
    principalDoubleSineArg d (u+(d:ℤ)*k) v =
      principalDoubleSineArg d u v+(k:ℝ)*principalRoot d:=by
  have hd0:(d:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hd
  rw [principalDoubleSineArg,principalDoubleSineArg]
  push_cast
  field_simp
  ring
lemma principalDoubleSineArg_snd_add_mul (d:ℕ) (hd:d ≠ 0) (u v k:ℤ) :
    principalDoubleSineArg d u (v+(d:ℤ)*k) =
      principalDoubleSineArg d u v - (k:ℝ):=by
  have hd0:(d:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hd
  rw [principalDoubleSineArg,principalDoubleSineArg]
  push_cast
  field_simp
  ring
private lemma principalDoubleSineArg_fst_shift_d (d:ℕ) (hd:3 < d) (v:ℤ) :
    principalDoubleSineArg d (d:ℤ) v=principalDoubleSineArg d 0 v+principalRoot d:=by
  simpa using principalDoubleSineArg_fst_add_mul d (by omega) 0 v 1
private lemma principalDoubleSineArg_snd_shift_d (d:ℕ) (hd:3 < d) (u:ℤ) :
    principalDoubleSineArg d u (d:ℤ)+1=principalDoubleSineArg d u 0:=by
  have h:=principalDoubleSineArg_snd_add_mul d (by omega) u 0 1
  simpa using (eq_sub_iff_add_eq.mp h)
lemma doubleSine_zero_boundary_cancel (d:ℕ) (hd:3 < d) (x:ℤ) (hx0:0 < x)
    (hxd:x < (d:ℤ)) :
    doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d 0 ((d:ℤ) - x)) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d ((d:ℤ) - x) 0) (principalRoot d)=1:=by
  have hdpos:=cast_dim_pos hd
  have hd0:(d:ℝ) ≠ 0:=ne_of_gt hdpos
  have hρ:=principalRoot_pos d hd
  have hρ0:principalRoot d ≠ 0:=ne_of_gt hρ
  have hxR:(0:ℝ) < (x:ℝ):=by exact_mod_cast hx0
  have hxdR:(x:ℝ) < (d:ℝ):=by exact_mod_cast hxd
  have hz1':principalDoubleSineArg d 0 ((d:ℤ) - x)=(x:ℝ) / d:=by
    rw [principalDoubleSineArg_eq_div d hd];push_cast;ring
  have hz2':principalDoubleSineArg d ((d:ℤ) - x) (d:ℤ) =
      ((d:ℝ) - x)*principalRoot d / d:=by
    rw [principalDoubleSineArg_eq_div d hd];push_cast;ring
  have hz1pos:0 < principalDoubleSineArg d 0 ((d:ℤ) - x):=by rw [hz1'];positivity
  have hz1lt:principalDoubleSineArg d 0 ((d:ℤ) - x) < 1:=by
    rw [hz1',div_lt_one hdpos];exact hxdR
  have hz2pos:0 < principalDoubleSineArg d ((d:ℤ) - x) (d:ℤ):=by
    rw [hz2'];exact div_pos (mul_pos (by linarith) hρ) hdpos
  have hz2lt:principalDoubleSineArg d ((d:ℤ) - x) (d:ℤ) < principalRoot d:=by
    rw [hz2',div_lt_iff₀ hdpos];nlinarith
  have hspos:0 < sin (π*(x:ℝ) / d):=by
    apply sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hdpos];exact mul_lt_mul_of_pos_left hxdR pi_pos
  have hs0:sin (π*(x:ℝ) / d) ≠ 0:=ne_of_gt hspos
  have h2s0:(2:ℝ)*sin (π*(x:ℝ) / d) ≠ 0:=by positivity
  have hsin1:sin (π*principalDoubleSineArg d 0 ((d:ℤ) - x))=sin (π*(x:ℝ) / d):=by
    rw [hz1'];congr 1;ring
  have hsin2:sin (π*principalDoubleSineArg d ((d:ℤ) - x) (d:ℤ) / principalRoot d) =
      sin (π*(x:ℝ) / d):=by
    rw [hz2',show π*(((d:ℝ) - x)*principalRoot d / d) / principalRoot d =
        π - π*(x:ℝ) / d from by field_simp,sin_pi_sub]
  have hrefl1:=doubleSine_principalDoubleSineArg_mul_reflect d hd 0 x
  have hrefl2:=doubleSine_principalDoubleSineArg_mul_reflect d hd x 0
  simp only [sub_zero] at hrefl1 hrefl2
  have hq1:=doubleSine'_quasiperiod_tau (principalDoubleSineArg d 0 ((d:ℤ) - x))
    (principalRoot d) hρ hz1pos hz1lt
  rw [<- principalDoubleSineArg_fst_shift_d d hd,hsin1] at hq1
  have hq2:=doubleSine'_quasiperiod_one (principalDoubleSineArg d ((d:ℤ) - x) (d:ℤ))
    (principalRoot d) hρ hz2pos hz2lt
  rw [principalDoubleSineArg_snd_shift_d d hd,hsin2] at hq2
  have hq2':doubleSine' (principalDoubleSineArg d ((d:ℤ) - x) 0) (principalRoot d) *
      (2*sin (π*(x:ℝ) / d)) =
      doubleSine' (principalDoubleSineArg d ((d:ℤ) - x) (d:ℤ)) (principalRoot d) :=
    (eq_div_iff h2s0).mp hq2
  rw [hq1] at hrefl1
  rw [<- hq2'] at hrefl2
  have hab:doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d 0 ((d:ℤ) - x)) (principalRoot d) =
      2*sin (π*(x:ℝ) / d):=by
    field_simp at hrefl1
    linear_combination hrefl1
  have hce:doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d ((d:ℤ) - x) 0) (principalRoot d) =
      (2*sin (π*(x:ℝ) / d))⁻¹:=by
    rw [eq_comm,inv_eq_one_div,div_eq_iff h2s0]
    linear_combination -hrefl2
  calc doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d 0 ((d:ℤ) - x)) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d ((d:ℤ) - x) 0) (principalRoot d)
      = (doubleSine' (principalDoubleSineArg d 0 x) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d 0 ((d:ℤ) - x)) (principalRoot d)) *
        (doubleSine' (principalDoubleSineArg d x 0) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d ((d:ℤ) - x) 0) (principalRoot d)):=by ring
    _=2*sin (π*(x:ℝ) / d)*(2*sin (π*(x:ℝ) / d))⁻¹:=by rw [hab,hce]
    _=1:=by field_simp
private lemma modEq_emod_self (d:ℕ) (y:ℤ):Int.ModEq (d:ℤ) (y % (d:ℤ)) y :=
  Int.emod_emod_of_dvd _ dvd_rfl
private lemma principalThirdIndex_negRes (d:ℕ) (c0 c1:ℤ) :
    principalThirdIndex d (negRes d c0) (negRes d c1) =
      negRes d (principalThirdIndex d c0 c1):=by
  change Int.ModEq (d:ℤ) (-(negRes d c0) - negRes d c1) (-(principalThirdIndex d c0 c1))
  unfold principalThirdIndex negRes
  have h0:=modEq_emod_self d (-c0)
  have h1:=modEq_emod_self d (-c1)
  have h2:=modEq_emod_self d (-c0 - c1)
  have step1:=(h0.neg).sub h1
  have step2:=h2.neg
  have e1:(-(-c0) - -c1:ℤ)=c0+c1:=by ring
  have e2:(-(-c0 - c1):ℤ)=c0+c1:=by ring
  rw [e1] at step1
  rw [e2] at step2
  exact step1.trans step2.symm
private lemma sixFactor_eq_one (d:ℕ) (hd:3 < d) (c0 c1:ℤ)
    (hc0:0 <= c0) (hc0':c0 < (d:ℤ)) (hc1:0 <= c1) (hc1':c1 < (d:ℤ))
    (hne:¬ (c0=0 /\ c1=0)) :
    doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d c0 (principalThirdIndex d c0 c1))
          (principalRoot d) *
        doubleSine' (principalDoubleSineArg d (principalThirdIndex d c0 c1) c1)
          (principalRoot d) *
      (doubleSine' (principalDoubleSineArg d (negRes d c1) (negRes d c0)) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d (negRes d c0)
            (negRes d (principalThirdIndex d c0 c1))) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d (negRes d (principalThirdIndex d c0 c1))
            (negRes d c1)) (principalRoot d))=1:=by
  set r0:=principalThirdIndex d c0 c1 with hr0_def
  have hr0nn:0 <= r0:=Int.emod_nonneg _ (by exact_mod_cast (by omega:d ≠ 0))
  have hr0lt:r0 < (d:ℤ):=Int.emod_lt_of_pos _ (by exact_mod_cast (by omega:0 < d))
  rcases eq_or_ne c0 0 with hc0z | hc0nz
  ·
    have hc1nz:c1 ≠ 0:=fun h ↦ hne ⟨hc0z,h⟩
    have hc1pos:0 < c1:=lt_of_le_of_ne hc1 (Ne.symm hc1nz)
    have hr0eq:r0=(d:ℤ) - c1:=by
      rw [hr0_def,hc0z]
      unfold principalThirdIndex
      rw [show -(0:ℤ) - c1=-c1 from by ring]
      exact negRes_eq_sub c1 hc1pos hc1'
    have hnc0:negRes d c0=0:=by rw [hc0z,negRes_zero]
    have hnc1:negRes d c1=r0:=by rw [hr0eq];exact negRes_eq_sub c1 hc1pos hc1'
    have hnr0:negRes d r0=c1:=by
      rw [hr0eq,negRes_eq_sub ((d:ℤ) - c1) (by linarith) (by linarith)];ring
    rw [hnc0,hnc1,hnr0,hc0z]
    have hpair:doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d c1 r0) (principalRoot d)=1:=by
      have:=doubleSine_principalDoubleSineArg_mul_reflect d hd c1 r0
      rwa [show (d:ℤ) - c1=r0 from hr0eq.symm,
        show (d:ℤ) - r0=c1 from by rw [hr0eq];ring] at this
    have hbc:=doubleSine_zero_boundary_cancel d hd c1 hc1pos hc1'
    rw [<- hr0eq] at hbc
    linear_combination (doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
        doubleSine' (principalDoubleSineArg d c1 r0) (principalRoot d))*hbc+hpair
  · rcases eq_or_ne c1 0 with hc1z | hc1nz
    ·
      have hc0pos:0 < c0:=lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hr0eq:r0=(d:ℤ) - c0:=by
        rw [hr0_def,hc1z]
        unfold principalThirdIndex
        rw [show -c0 - (0:ℤ)=-c0 from by ring]
        exact negRes_eq_sub c0 hc0pos hc0'
      have hnc1:negRes d c1=0:=by rw [hc1z,negRes_zero]
      have hnc0:negRes d c0=r0:=by rw [hr0eq];exact negRes_eq_sub c0 hc0pos hc0'
      have hnr0:negRes d r0=c0:=by
        rw [hr0eq,negRes_eq_sub ((d:ℤ) - c0) (by linarith) (by linarith)];ring
      rw [hnc1,hnc0,hnr0,hc1z]
      have hpair:doubleSine' (principalDoubleSineArg d c0 r0) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d r0 c0) (principalRoot d)=1:=by
        have h:=doubleSine_principalDoubleSineArg_mul_reflect d hd c0 r0
        rw [show (d:ℤ) - c0=r0 from hr0eq.symm,
          show (d:ℤ) - r0=c0 from by rw [hr0eq];ring] at h
        linear_combination h
      have hbc:=doubleSine_zero_boundary_cancel d hd c0 hc0pos hc0'
      rw [<- hr0eq] at hbc
      linear_combination (doubleSine' (principalDoubleSineArg d c0 r0) (principalRoot d) *
          doubleSine' (principalDoubleSineArg d r0 c0) (principalRoot d))*hbc+hpair
    ·
      have hc0pos:0 < c0:=lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hc1pos:0 < c1:=lt_of_le_of_ne hc1 (Ne.symm hc1nz)
      rcases eq_or_ne r0 0 with hr0z | hr0nz
      ·
        have hsum:c0+c1=(d:ℤ):=by
          have h0:(d:ℤ) ∣ (-c0 - c1):=Int.dvd_of_emod_eq_zero hr0z
          rw [show (-c0 - c1:ℤ)=-(c0+c1) from by ring] at h0
          have hdvd:(d:ℤ) ∣ (c0+c1):=dvd_neg.mp h0
          rcases hdvd with ⟨k,hk⟩
          have hk1:k=1:=by nlinarith
          rw [hk1,mul_one] at hk;linarith
        have hnc0:negRes d c0=c1:=by
          rw [negRes_eq_sub c0 hc0pos hc0'];linarith
        have hnc1:negRes d c1=c0:=by
          rw [negRes_eq_sub c1 hc1pos hc1'];linarith
        have hnr0:negRes d r0=0:=by rw [hr0z,negRes_zero]
        rw [hnc0,hnc1,hnr0,hr0z]
        have hpair:doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
            doubleSine' (principalDoubleSineArg d c0 c1) (principalRoot d)=1:=by
          have h:=doubleSine_principalDoubleSineArg_mul_reflect d hd c1 c0
          rw [show (d:ℤ) - c1=c0 from by linarith,
            show (d:ℤ) - c0=c1 from by linarith] at h
          linear_combination h
        have hbc:=doubleSine_zero_boundary_cancel d hd c0 hc0pos hc0'
        rw [show (d:ℤ) - c0=c1 from by linarith] at hbc
        linear_combination (doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
            doubleSine' (principalDoubleSineArg d c0 c1) (principalRoot d))*hbc+hpair
      ·
        have hr0pos:0 < r0:=lt_of_le_of_ne hr0nn (Ne.symm hr0nz)
        have hnc0:negRes d c0=(d:ℤ) - c0:=negRes_eq_sub c0 hc0pos hc0'
        have hnc1:negRes d c1=(d:ℤ) - c1:=negRes_eq_sub c1 hc1pos hc1'
        have hnr0:negRes d r0=(d:ℤ) - r0:=negRes_eq_sub r0 hr0pos hr0lt
        rw [hnc0,hnc1,hnr0]
        have h1:=doubleSine_principalDoubleSineArg_mul_reflect d hd c1 c0
        have h2:=doubleSine_principalDoubleSineArg_mul_reflect d hd c0 r0
        have h3:=doubleSine_principalDoubleSineArg_mul_reflect d hd r0 c1
        linear_combination
          (doubleSine' (principalDoubleSineArg d c0 r0) (principalRoot d) *
              doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
              doubleSine' (principalDoubleSineArg d ((d:ℤ) - c0) ((d:ℤ) - r0))
                (principalRoot d) *
              doubleSine' (principalDoubleSineArg d ((d:ℤ) - r0) ((d:ℤ) - c1))
                (principalRoot d))*h1 +
            (doubleSine' (principalDoubleSineArg d r0 c1) (principalRoot d) *
              doubleSine' (principalDoubleSineArg d ((d:ℤ) - r0) ((d:ℤ) - c1))
                (principalRoot d))*h2 +
            h3
lemma principalTripleDoubleSine_mul_negRes (d:ℕ) (hd:3 < d) (c0 c1:ℤ)
    (hc0:0 <= c0) (hc0':c0 < (d:ℤ)) (hc1:0 <= c1) (hc1':c1 < (d:ℤ))
    (hne:¬ (c0=0 /\ c1=0)) :
    principalTripleDoubleSine d c0 c1*principalTripleDoubleSine d (negRes d c0) (negRes d c1) =
      (-1:ℝ) ^ (principalSignExp d c0 c1+principalSignExp d (negRes d c0) (negRes d c1)):=by
  have hsix:=sixFactor_eq_one d hd c0 c1 hc0 hc0' hc1 hc1' hne
  rw [principalTripleDoubleSine,principalTripleDoubleSine,principalThirdIndex_negRes d c0 c1]
  set A:=doubleSine' (principalDoubleSineArg d c1 c0) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d c0 (principalThirdIndex d c0 c1)) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (principalThirdIndex d c0 c1) c1)
        (principalRoot d) with hA
  set B:=doubleSine' (principalDoubleSineArg d (negRes d c1) (negRes d c0)) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (negRes d c0)
        (negRes d (principalThirdIndex d c0 c1))) (principalRoot d) *
      doubleSine' (principalDoubleSineArg d (negRes d (principalThirdIndex d c0 c1))
        (negRes d c1)) (principalRoot d) with hB
  have hinv:A⁻¹*B⁻¹=1:=by rw [<- mul_inv,hsix,inv_one]
  rw [zpow_add₀ (show (-1:ℝ) ≠ 0 by norm_num)]
  linear_combination ((-1:ℝ) ^ principalSignExp d c0 c1 *
    (-1:ℝ) ^ principalSignExp d (negRes d c0) (negRes d c1))*hinv
lemma principalSignExp_comm (d:ℕ) (p q:ℤ) :
    principalSignExp d p q=principalSignExp d q p:=by
  unfold principalSignExp
  rw [add_comm p q,mul_comm p q]
private lemma even_three_d_sq_add_d (d:ℤ):Even (3*d ^ 2+d):=by
  rcases Int.even_or_odd d with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨6*k ^ 2+k,by rw [hk];ring⟩
  · exact ⟨6*k ^ 2+7*k+2,by rw [hk];ring⟩
lemma reciprocal_sign_even_zero_fst (d:ℕ) (c1:ℤ) (hc1:0 < c1)
    (hc1':c1 < (d:ℤ)) :
    Even (principalSignExp d 0 c1+principalSignExp d 0 ((d:ℤ) - c1)):=by
  have h1:min (d:ℤ) (0+c1)=c1:=by rw [zero_add];exact min_eq_right hc1'.le
  have h2:min (d:ℤ) (0+((d:ℤ) - c1))=(d:ℤ) - c1:=by
    rw [zero_add];exact min_eq_right (by linarith)
  have heq:principalSignExp d 0 c1+principalSignExp d 0 ((d:ℤ) - c1) =
      (d:ℤ)*((d:ℤ)+1):=by
    unfold principalSignExp;rw [h1,h2];ring
  rw [heq];exact Int.even_mul_succ_self d
lemma reciprocal_sign_even_generic (d:ℕ) (c0 c1:ℤ) :
    Even (((d:ℤ)+1)*(c0 - c1) +
      (principalSignExp d c0 c1+principalSignExp d ((d:ℤ) - c0) ((d:ℤ) - c1))):=by
  obtain ⟨v,hv⟩:=even_three_d_sq_add_d (d:ℤ)
  rcases le_total (c0+c1) (d:ℤ) with hs | hs
  · have h1:min (d:ℤ) (c0+c1)=c0+c1:=min_eq_right hs
    have h2:min (d:ℤ) (((d:ℤ) - c0)+((d:ℤ) - c1))=(d:ℤ) :=
      min_eq_left (by linarith)
    unfold principalSignExp
    rw [h1,h2]
    exact ⟨v+c0 - (d:ℤ)*c1+c0*c1,by linear_combination hv⟩
  · have h1:min (d:ℤ) (c0+c1)=(d:ℤ):=min_eq_left hs
    have h2:min (d:ℤ) (((d:ℤ) - c0)+((d:ℤ) - c1))=((d:ℤ) - c0)+((d:ℤ) - c1) :=
      min_eq_right (by linarith)
    unfold principalSignExp
    rw [h1,h2]
    exact ⟨v+c0 - (d:ℤ)*c1+c0*c1 - (c0+c1 - (d:ℤ)),by linear_combination hv⟩
end SIC
end
end
section -- SICs.Principal.Ghost.Overlaps
noncomputable section
namespace SIC
public noncomputable def principalNormGhostOverlap (d:ℕ) [NeZero d] (p:IntPhaseSpace):ℂ :=
  (if intPhaseSpaceMod d p=0 then -1 else 1) *
    (displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
      (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
        (canonicalIntPhaseSpaceRep d p 1):ℂ))
lemma principalNormGhostOverlap_of_mod_ne_zero (d:ℕ) [NeZero d] {p:IntPhaseSpace}
    (hp:intPhaseSpaceMod d p ≠ 0) :
    principalNormGhostOverlap d p =
      displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
        (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
          (canonicalIntPhaseSpaceRep d p 1):ℂ):=by
  rw [principalNormGhostOverlap,if_neg hp,one_mul]
lemma principalNormGhostOverlap_of_mod_eq_zero (d:ℕ) [NeZero d] {p:IntPhaseSpace}
    (hp:intPhaseSpaceMod d p=0) :
    principalNormGhostOverlap d p =
      -(displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
        (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
          (canonicalIntPhaseSpaceRep d p 1):ℂ)):=by
  rw [principalNormGhostOverlap,if_pos hp]
  ring
lemma principalNormGhostOverlap_ne_zero (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    principalNormGhostOverlap d p ≠ 0:=by
  rw [principalNormGhostOverlap]
  refine mul_ne_zero (by split_ifs <;> norm_num)
    (mul_ne_zero (zpow_ne_zero _ (displacementPhase_ne_zero d)) ?_)
  exact Complex.ofReal_ne_zero.mpr (principalTripleDoubleSine_ne_zero d _ _)
lemma principalNormGhostOverlap_canonRep (d:ℕ) [NeZero d] (p:IntPhaseSpace)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    principalNormGhostOverlap d (canonicalIntPhaseSpaceRep d p) =
      (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
        (canonicalIntPhaseSpaceRep d p 1):ℂ):=by
  have hidem:=canonicalIntPhaseSpaceRep_idem d p
  have hmod:=intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
  rw [principalNormGhostOverlap_of_mod_ne_zero d (hmod ▸ hp),hidem,intSymplecticForm]
  ring_nf
  simp
private lemma symplectic_canonRep_eq_d_mul (d:ℕ) (p:IntPhaseSpace) :
    ∃ k:ℤ,intSymplecticForm p (canonicalIntPhaseSpaceRep d p)=(d:ℤ)*k:=by
  have hdvd:∀ i,∃ k:ℤ,p i=canonicalIntPhaseSpaceRep d p i+(d:ℤ)*k:=by
    intro i
    have h:Int.ModEq (d:ℤ) (canonicalIntPhaseSpaceRep d p i) (p i) :=
      canonicalIntPhaseSpaceRep_emod d p i
    obtain ⟨k,hk⟩:=Int.ModEq.dvd h
    exact ⟨k,by linarith⟩
  obtain ⟨m0,hm0⟩:=hdvd 0
  obtain ⟨m1,hm1⟩:=hdvd 1
  refine ⟨m1*canonicalIntPhaseSpaceRep d p 0 - m0*canonicalIntPhaseSpaceRep d p 1,?_⟩
  simp only [intSymplecticForm,hm0,hm1]
  ring
theorem principalNormGhostOverlap_isReal (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    ∃ x:ℝ,principalNormGhostOverlap d p=(x:ℂ):=by
  obtain ⟨k,hk⟩:=symplectic_canonRep_eq_d_mul d p
  set y:ℝ:=(-1:ℝ) ^ ((((d:ℕ)+1:ℕ):ℤ)*k) *
    principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
      (canonicalIntPhaseSpaceRep d p 1) with hy
  have hval:displacementPhase d ^ intSymplecticForm p (canonicalIntPhaseSpaceRep d p) *
      (principalTripleDoubleSine d (canonicalIntPhaseSpaceRep d p 0)
        (canonicalIntPhaseSpaceRep d p 1):ℂ)=(y:ℂ):=by
    rw [hk,displacementPhase_zpow_d_mul,hy]
    push_cast
    ring
  by_cases hp:intPhaseSpaceMod d p=0
  · refine ⟨-y,?_⟩
    rw [principalNormGhostOverlap_of_mod_eq_zero d hp,hval]
    push_cast
    ring
  · exact ⟨y,by rw [principalNormGhostOverlap_of_mod_ne_zero d hp,hval]⟩
theorem principalNormGhostOverlap_transport (d:ℕ) [NeZero d] (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod d p'=intPhaseSpaceMod d p) :
    principalNormGhostOverlap d p' =
      displacementPhase d ^ intSymplecticForm p' p*principalNormGhostOverlap d p:=by
  have hcan:=canonicalIntPhaseSpaceRep_eq_of_mod_eq d hmod
  have hshift:∀ i,∃ k:ℤ,p' i=p i+(d:ℤ)*k:=by
    intro i
    obtain ⟨k,hk⟩:=((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hmod i)).dvd
    exact ⟨-k,by linarith⟩
  have hcshift:∀ i,∃ k:ℤ,canonicalIntPhaseSpaceRep d p i=p i+(d:ℤ)*k:=by
    intro i
    have h:Int.ModEq (d:ℤ) (canonicalIntPhaseSpaceRep d p i) (p i) :=
      canonicalIntPhaseSpaceRep_emod d p i
    obtain ⟨k,hk⟩:=Int.ModEq.dvd h
    exact ⟨-k,by linarith⟩
  obtain ⟨q0,hq0⟩:=hshift 0
  obtain ⟨q1,hq1⟩:=hshift 1
  obtain ⟨m0,hm0⟩:=hcshift 0
  obtain ⟨m1,hm1⟩:=hcshift 1
  have hexp:intSymplecticForm p' (canonicalIntPhaseSpaceRep d p) =
      intSymplecticForm p' p+intSymplecticForm p (canonicalIntPhaseSpaceRep d p) +
        (d:ℤ)*((d:ℤ)*(q1*m0 - q0*m1)):=by
    simp only [intSymplecticForm,hq0,hq1,hm0,hm1]
    ring
  rw [principalNormGhostOverlap,principalNormGhostOverlap,hmod,hcan,hexp,
    zpow_add₀ (displacementPhase_ne_zero d),zpow_add₀ (displacementPhase_ne_zero d),
    displacementPhase_zpow_d_sq_mul]
  ring
theorem principalNormGhostOverlap_quasiperiodic (d:ℕ) [NeZero d] :
    IsGhostOverlapQuasiperiodic d (principalNormGhostOverlap d) :=
  fun p p' hmod _ ↦ principalNormGhostOverlap_transport d p p' hmod
theorem principalNormGhostOverlap_dbar_periodic (d:ℕ) [NeZero d] (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod (dbar d) p'=intPhaseSpaceMod (dbar d) p) :
    principalNormGhostOverlap d p'=principalNormGhostOverlap d p:=by
  have hmodEq:∀ i,Int.ModEq (dbar d:ℤ) (p' i) (p i):=fun i ↦
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun hmod i)
  have hd:∀ i,Int.ModEq (d:ℤ) (p' i) (p i):=fun i ↦
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_dbar d)) (hmodEq i)
  have hmodd:intPhaseSpaceMod d p'=intPhaseSpaceMod d p:=by
    funext i
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hd i)
  have hshift:∀ i,∃ k:ℤ,p' i=p i+(dbar d:ℤ)*k:=by
    intro i
    obtain ⟨k,hk⟩:=(hmodEq i).dvd
    exact ⟨-k,by linarith⟩
  obtain ⟨q0,hq0⟩:=hshift 0
  obtain ⟨q1,hq1⟩:=hshift 1
  have hexp:intSymplecticForm p' p=(dbar d:ℤ)*(q1*p 0 - q0*p 1):=by
    simp only [intSymplecticForm,hq0,hq1]
    ring
  have hxi:displacementPhase d ^ ((dbar d:ℤ)*(q1*p 0 - q0*p 1))=1 :=
    displacementPhase_zpow_eq_one_of_dbar_dvd (dvd_mul_right _ _)
  rw [principalNormGhostOverlap_transport d p p' hmodd,hexp,hxi,one_mul]
public noncomputable def principalNormGhostOverlapReal (d:ℕ) [NeZero d] (p:IntPhaseSpace):ℝ :=
  (principalNormGhostOverlap d p).re
@[simp]
lemma ofReal_principalNormGhostOverlapReal (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    ((principalNormGhostOverlapReal d p:ℝ):ℂ)=principalNormGhostOverlap d p:=by
  obtain ⟨x,hx⟩:=principalNormGhostOverlap_isReal d p
  rw [principalNormGhostOverlapReal,hx]
  simp
theorem principalNormGhostOverlapReal_dbar_periodic (d:ℕ) [NeZero d] (p p':IntPhaseSpace)
    (hmod:intPhaseSpaceMod (dbar d) p'=intPhaseSpaceMod (dbar d) p) :
    principalNormGhostOverlapReal d p'=principalNormGhostOverlapReal d p:=by
  rw [principalNormGhostOverlapReal,principalNormGhostOverlapReal,
    principalNormGhostOverlap_dbar_periodic d p p' hmod]
private lemma eq_zero_of_canon_intCast_eq_zero {d:ℕ} {c:ℤ} (hc:0 <= c) (hc':c < (d:ℤ))
    (h:((c:ZMod d)=0)):c=0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    (by rw [abs_of_nonneg hc];exact hc')
theorem principalNormGhostOverlap_reciprocal_canon (d:RankOneDimension) (c0 c1:ℤ)
    (hc0:0 <= c0) (hc0':c0 < (d:ℤ)) (hc1:0 <= c1) (hc1':c1 < (d:ℤ))
    (hne:¬ (c0=0 /\ c1=0)) :
    principalNormGhostOverlap d ![c0,c1]*principalNormGhostOverlap d ![-c0,-c1]=1:=by
  have htriple:=principalTripleDoubleSine_mul_negRes d d.property c0 c1 hc0 hc0' hc1 hc1' hne
  have htripleC:(principalTripleDoubleSine d c0 c1:ℂ) *
      (principalTripleDoubleSine d (negRes d c0) (negRes d c1):ℂ) =
      (-1:ℂ) ^ (principalSignExp d c0 c1 +
        principalSignExp d (negRes d c0) (negRes d c1)):=by
    have:=congrArg (Complex.ofReal) htriple
    push_cast at this
    exact this
  have hcan0:canonicalIntPhaseSpaceRep d ![c0,c1]=![c0,c1]:=by
    funext i
    fin_cases i <;> simp [canonicalIntPhaseSpaceRep,Int.emod_eq_of_lt,hc0,hc0',hc1,hc1']
  have hcan1:canonicalIntPhaseSpaceRep d ![-c0,-c1]=![negRes d c0,negRes d c1]:=by
    funext i
    fin_cases i <;> simp [canonicalIntPhaseSpaceRep,negRes]
  have hmodne:intPhaseSpaceMod d (![c0,c1]:IntPhaseSpace) ≠ 0:=by
    intro h
    exact hne ⟨eq_zero_of_canon_intCast_eq_zero hc0 hc0'
        (by simpa [intPhaseSpaceMod] using congrFun h 0),
      eq_zero_of_canon_intCast_eq_zero hc1 hc1'
        (by simpa [intPhaseSpaceMod] using congrFun h 1)⟩
  have hmodne':intPhaseSpaceMod d (![-c0,-c1]:IntPhaseSpace) ≠ 0:=by
    intro h
    refine hmodne ?_
    funext i
    have hi:=congrFun h i
    fin_cases i <;> simpa [intPhaseSpaceMod,neg_eq_zero] using hi
  rw [principalNormGhostOverlap_of_mod_ne_zero d hmodne,
    principalNormGhostOverlap_of_mod_ne_zero d hmodne',hcan0,hcan1]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hself:intSymplecticForm (![c0,c1]:IntPhaseSpace) (![c0,c1]:IntPhaseSpace)=0:=by
    simp [intSymplecticForm];ring
  rw [hself,zpow_zero,one_mul]
  rcases eq_or_ne c0 0 with hc0z | hc0nz
  · have hc1nz:c1 ≠ 0:=fun h ↦ hne ⟨hc0z,h⟩
    have hc1pos:0 < c1:=lt_of_le_of_ne hc1 (Ne.symm hc1nz)
    have hσ':intSymplecticForm (![-c0,-c1]:IntPhaseSpace)
        (![negRes d c0,negRes d c1]:IntPhaseSpace)=0:=by
      simp [intSymplecticForm,hc0z,negRes_zero]
    rw [hσ',zpow_zero,one_mul,htripleC]
    refine Even.neg_one_zpow ?_
    rw [hc0z,negRes_zero,negRes_eq_sub c1 hc1pos hc1']
    exact reciprocal_sign_even_zero_fst d c1 hc1pos hc1'
  · rcases eq_or_ne c1 0 with hc1z | hc1nz
    · have hc0pos:0 < c0:=lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hσ':intSymplecticForm (![-c0,-c1]:IntPhaseSpace)
          (![negRes d c0,negRes d c1]:IntPhaseSpace)=0:=by
        simp [intSymplecticForm,hc1z,negRes_zero]
      rw [hσ',zpow_zero,one_mul,htripleC]
      refine Even.neg_one_zpow ?_
      rw [hc1z,negRes_zero,principalSignExp_comm d c0 0,principalSignExp_comm d (negRes d c0) 0,
        negRes_eq_sub c0 hc0pos hc0']
      exact reciprocal_sign_even_zero_fst d c0 hc0pos hc0'
    · have hc0pos:0 < c0:=lt_of_le_of_ne hc0 (Ne.symm hc0nz)
      have hc1pos:0 < c1:=lt_of_le_of_ne hc1 (Ne.symm hc1nz)
      have hnc0:negRes d c0=(d:ℤ) - c0:=negRes_eq_sub c0 hc0pos hc0'
      have hnc1:negRes d c1=(d:ℤ) - c1:=negRes_eq_sub c1 hc1pos hc1'
      have hσ':intSymplecticForm (![-c0,-c1]:IntPhaseSpace)
          (![negRes d c0,negRes d c1]:IntPhaseSpace)=(d:ℤ)*(c0 - c1):=by
        simp only [intSymplecticForm,Matrix.cons_val_zero,Matrix.cons_val_one,hnc0,hnc1]
        ring
      rw [hσ',displacementPhase_zpow_d_mul,
        show (principalTripleDoubleSine d c0 c1:ℂ) *
            ((-1:ℂ) ^ (((d+1:ℕ):ℤ)*(c0 - c1)) *
              (principalTripleDoubleSine d (negRes d c0) (negRes d c1):ℂ)) =
            ((principalTripleDoubleSine d c0 c1:ℂ) *
              (principalTripleDoubleSine d (negRes d c0) (negRes d c1):ℂ)) *
            (-1:ℂ) ^ (((d+1:ℕ):ℤ)*(c0 - c1)) from by ring,
        htripleC,<- zpow_add₀ (show (-1:ℂ) ≠ 0 by norm_num)]
      refine Even.neg_one_zpow ?_
      rw [hnc0,hnc1,add_comm]
      exact_mod_cast reciprocal_sign_even_generic d c0 c1
theorem principalNormGhostOverlap_reciprocal (d:RankOneDimension) (p:IntPhaseSpace)
    (hp:intPhaseSpaceMod d p ≠ 0) :
    principalNormGhostOverlap d p*principalNormGhostOverlap d (-p)=1:=by
  set c0:=canonicalIntPhaseSpaceRep d p 0 with hc0def
  set c1:=canonicalIntPhaseSpaceRep d p 1 with hc1def
  have hc0:0 <= c0:=canonicalIntPhaseSpaceRep_nonneg (by omega) p 0
  have hc0':c0 < (d:ℤ):=canonicalIntPhaseSpaceRep_lt (by omega) p 0
  have hc1:0 <= c1:=canonicalIntPhaseSpaceRep_nonneg (by omega) p 1
  have hc1':c1 < (d:ℤ):=canonicalIntPhaseSpaceRep_lt (by omega) p 1
  have hne:¬ (c0=0 /\ c1=0):=by
    rintro ⟨h0,h1⟩
    apply hp
    funext i
    fin_cases i
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h0)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero h1)
  have hceq:canonicalIntPhaseSpaceRep d p=![c0,c1]:=by
    funext i;fin_cases i <;> rfl
  have hmod_pc:=intPhaseSpaceMod_canonicalIntPhaseSpaceRep d p
  have hmod_nc:intPhaseSpaceMod d (-(canonicalIntPhaseSpaceRep d p)) =
      intPhaseSpaceMod d (-p):=by
    funext i
    simp only [intPhaseSpaceMod,Pi.neg_apply,Int.cast_neg]
    exact congrArg Neg.neg (congrFun hmod_pc i)
  have hstep1 :=
    principalNormGhostOverlap_transport d (canonicalIntPhaseSpaceRep d p) p hmod_pc.symm
  have hstep2:=principalNormGhostOverlap_transport d (-(canonicalIntPhaseSpaceRep d p)) (-p)
    hmod_nc.symm
  have hrecip:=principalNormGhostOverlap_reciprocal_canon d c0 c1 hc0 hc0' hc1 hc1' hne
  have hnegeq:-(![c0,c1]:IntPhaseSpace)=(![-c0,-c1]:IntPhaseSpace):=by
    funext i;fin_cases i <;> simp
  rw [hstep1,hstep2,hceq,hnegeq,mul_mul_mul_comm,hrecip,mul_one]
  have hexp:intSymplecticForm p (![c0,c1]:IntPhaseSpace) +
      intSymplecticForm (-p) (![-c0,-c1]:IntPhaseSpace)
      = 2*intSymplecticForm p (![c0,c1]:IntPhaseSpace):=by
    simp only [intSymplecticForm,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.neg_apply]
    ring
  rw [<- zpow_add₀ (displacementPhase_ne_zero d),hexp]
  obtain ⟨k,hk⟩:=symplectic_canonRep_eq_d_mul d p
  rw [hceq] at hk
  rw [hk]
  have h2dk:(2:ℤ)*((d:ℤ)*k)=(((2*d:ℕ):ℤ))*k:=by push_cast;ring
  rw [h2dk,zpow_mul,zpow_natCast,displacementPhase_pow_two_d,one_zpow]
public noncomputable def principalNormGhostOverlapQuotient (d:ℕ) [NeZero d]
    (q:PhaseSpaceMod (dbar d)):ℝ :=
  principalNormGhostOverlapReal d (fun i => ((q i).val:ℤ))
lemma principalNormGhostOverlapQuotient_eq (d:ℕ) [NeZero d] (p:IntPhaseSpace) :
    principalNormGhostOverlapQuotient d (intPhaseSpaceMod (dbar d) p) =
      principalNormGhostOverlapReal d p:=by
  unfold principalNormGhostOverlapQuotient
  have hd0:d ≠ 0:=NeZero.ne d
  apply principalNormGhostOverlapReal_dbar_periodic
  funext i
  simp [intPhaseSpaceMod]
public noncomputable def principalGhostOverlapData (d:RankOneDimension):GhostOverlapData d :=
  { normalized:=principalNormGhostOverlapQuotient d
    reciprocal:=fun p hp => by
      rw [principalNormGhostOverlapQuotient_eq,principalNormGhostOverlapQuotient_eq]
      have hcomplex:=principalNormGhostOverlap_reciprocal d p hp
      have h1:=ofReal_principalNormGhostOverlapReal d p
      have h2:=ofReal_principalNormGhostOverlapReal d (-p)
      have hcast:((principalNormGhostOverlapReal d p *
          principalNormGhostOverlapReal d (-p):ℝ):ℂ)=(1:ℂ):=by
        rw [Complex.ofReal_mul,h1,h2,hcomplex]
      exact_mod_cast hcast }
end SIC
end
end
section -- SICs.Principal.Ghost.Candidate
noncomputable section
open scoped MatrixGroups
namespace SIC
public noncomputable def principalGhostFiducialData (d:RankOneDimension):GhostFiducialData d :=
  { overlaps:=principalGhostOverlapData d
    twist:=1 }
lemma principalGhostFiducialData_integerPullback (d:RankOneDimension) :
    (principalGhostFiducialData d).overlaps.integerPullback =
      principalNormGhostOverlap d:=by
  funext p
  simp only [GhostOverlapData.integerPullback,principalGhostFiducialData,
    principalGhostOverlapData]
  rw [principalNormGhostOverlapQuotient_eq,ofReal_principalNormGhostOverlapReal]
theorem hasRepresentativeIndependentSummand_principal (d:RankOneDimension) :
    (principalGhostFiducialData d).HasRepresentativeIndependentSummand:=by
  apply GhostFiducialData.hasRepresentativeIndependentSummand_of_quasiperiodic
  rw [principalGhostFiducialData_integerPullback]
  exact principalNormGhostOverlap_quasiperiodic d
public noncomputable def principalGhostCandidate (d:RankOneDimension):Matrix (Fin (d)) (Fin (d)) (ℂ) :=
  ghostFiducialMatrix 1 (principalGhostFiducialData d) (canonicalPhaseSpaceTransversal d)
theorem principalGhostCandidate_isGhostFiducialWith (d:RankOneDimension)
    (hidem:principalGhostCandidate d ^ 2=principalGhostCandidate d) :
    IsGhostFiducialWith 1 (principalGhostCandidate d)
      (principalGhostFiducialData d):=by
  exact isGhostFiducialWith_of_idempotent _ _
    (hasRepresentativeIndependentSummand_principal d) rfl hidem
end SIC
end
end
section -- SICs.Admissible.Pairs
noncomputable section
namespace SIC
public structure AdmissiblePair where
  d:ℕ
  r:ℕ
  rank_pos:0 < r
  rank_lt:2*r < d - 1
  n_gt_four :
    let n:=(d ^ 2 - 1) / (r*(d - r))
    4 < n
  equation :
    let n:=(d ^ 2 - 1) / (r*(d - r))
    n*r*(d - r)=d ^ 2 - 1
namespace AdmissiblePair
public def n (p:AdmissiblePair):ℕ :=
  (p.d ^ 2 - 1) / (p.r*(p.d - p.r))
public def ofN (d r n:ℕ) (hr:0 < r) (hbound:2*r < d - 1)
    (hn4:4 < n) (hn:n*r*(d - r)=d ^ 2 - 1):AdmissiblePair:=by
  have hdr:0 < d - r:=by omega
  have hdenominator:0 < r*(d - r):=Nat.mul_pos hr hdr
  have hn_eq:(d ^ 2 - 1) / (r*(d - r))=n:=by
    apply Nat.div_eq_of_eq_mul_left hdenominator
    simpa only [Nat.mul_assoc] using hn.symm
  refine ⟨d,r,hr,hbound,?_,?_⟩
  · simpa only [hn_eq] using hn4
  · simpa only [hn_eq] using hn
lemma n_unique (p:AdmissiblePair) (m:ℕ)
    (hm:m*p.r*(p.d - p.r)=p.d ^ 2 - 1):m=p.n:=by
  have hbound:=p.rank_lt
  have hdr:0 < p.d - p.r:=by omega
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p.rank_pos hdr)
  simpa only [n,Nat.mul_assoc] using hm.trans p.equation.symm
lemma rank_lt_d (p:AdmissiblePair):p.r < p.d:=by
  have:=p.rank_pos
  have:=p.rank_lt
  omega
lemma three_lt_d (p:AdmissiblePair):3 < p.d:=by
  have:=p.rank_pos
  have:=p.rank_lt
  omega
public instance (p:AdmissiblePair):NeZero p.d :=
  ⟨by have:=p.three_lt_d;omega⟩
lemma four_lt_n (p:AdmissiblePair):4 < p.n :=
  p.n_gt_four
lemma equation_int (p:AdmissiblePair) :
    (p.n:ℤ)*(p.r:ℤ)*((p.d:ℤ) - (p.r:ℤ))=(p.d:ℤ) ^ 2 - 1:=by
  have h:p.n*p.r*(p.d - p.r)=p.d ^ 2 - 1:=p.equation
  have hrd:p.r <= p.d:=p.rank_lt_d.le
  have hd:1 <= p.d ^ 2:=Nat.one_le_pow _ _ (by have:=p.three_lt_d;omega)
  zify [hrd,hd] at h
  exact h
theorem coprime_r_d (p:AdmissiblePair):Nat.Coprime p.r p.d:=by
  have hr:(Nat.gcd p.r p.d:ℤ) ∣ (p.r:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd:(Nat.gcd p.r p.d:ℤ) ∣ (p.d:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h1:(Nat.gcd p.r p.d:ℤ) ∣ (p.d:ℤ) ^ 2 - 1 :=
    p.equation_int ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_left hr _) _
  have h2:(Nat.gcd p.r p.d:ℤ) ∣ (p.d:ℤ) ^ 2:=Dvd.dvd.pow hd two_ne_zero
  have h3:(Nat.gcd p.r p.d:ℤ) ∣ 1:=by simpa using dvd_sub h2 h1
  exact Nat.dvd_one.mp (by exact_mod_cast h3)
theorem coprime_n_d (p:AdmissiblePair):Nat.Coprime p.n p.d:=by
  have hn:(Nat.gcd p.n p.d:ℤ) ∣ (p.n:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hd:(Nat.gcd p.n p.d:ℤ) ∣ (p.d:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h1:(Nat.gcd p.n p.d:ℤ) ∣ (p.d:ℤ) ^ 2 - 1 :=
    p.equation_int ▸ Dvd.dvd.mul_right (Dvd.dvd.mul_right hn _) _
  have h2:(Nat.gcd p.n p.d:ℤ) ∣ (p.d:ℤ) ^ 2:=Dvd.dvd.pow hd two_ne_zero
  have h3:(Nat.gcd p.n p.d:ℤ) ∣ 1:=by simpa using dvd_sub h2 h1
  exact Nat.dvd_one.mp (by exact_mod_cast h3)
theorem odd_r_of_even_d (p:AdmissiblePair) (hd:Even p.d):Odd p.r:=by
  rcases Nat.even_or_odd p.r with hr | hr
  · exact absurd (p.coprime_r_d ▸ Nat.dvd_gcd hr.two_dvd hd.two_dvd) (by norm_num)
  · exact hr
theorem odd_n_of_even_d (p:AdmissiblePair) (hd:Even p.d):Odd p.n:=by
  rcases Nat.even_or_odd p.n with hn | hn
  · exact absurd (p.coprime_n_d ▸ Nat.dvd_gcd hn.two_dvd hd.two_dvd) (by norm_num)
  · exact hn
public def rankOne (d:ℕ) (hd:d > 3):AdmissiblePair:=by
  apply ofN d 1 (d+1) Nat.one_pos (by omega) (by omega)
  have h1:1 <= d:=by omega
  have h2:1 <= d ^ 2:=Nat.one_le_pow 2 d (by omega)
  zify [h1,h2]
  ring
end AdmissiblePair
end SIC
end
end
section -- SICs.Quadratic.FundamentalUnits
noncomputable section
open scoped NumberField
namespace SIC
open NumberField NumberField.InfinitePlace
namespace RealQuadraticFieldData
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
public noncomputable def selectedReal (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ):ℝ :=
  realEmbeddingAt K F.place (u:K)
lemma selectedReal_inv (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ) :
    F.selectedReal u⁻¹=(F.selectedReal u)⁻¹:=by
  unfold selectedReal
  rw [<- zpow_neg_one u,NumberField.Units.coe_zpow,zpow_neg_one,map_inv₀]
lemma selectedReal_neg (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ) :
    F.selectedReal (-u)=-F.selectedReal u:=by
  unfold selectedReal
  change (realEmbeddingAt K F.place) ((-(u:NumberField.RingOfIntegers K) :
    NumberField.RingOfIntegers K):K)=_
  simp
lemma selectedReal_zpow (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ) (k:ℤ) :
    F.selectedReal (u ^ k)=F.selectedReal u ^ k:=by
  unfold selectedReal
  rw [NumberField.Units.coe_zpow,map_zpow₀]
lemma selectedReal_pow (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ) (n:ℕ) :
    F.selectedReal (u ^ n)=F.selectedReal u ^ n:=by
  unfold selectedReal
  rw [NumberField.Units.coe_pow,map_pow]
lemma selectedReal_injective (F:RealQuadraticFieldData K) :
    Function.Injective F.selectedReal:=by
  intro u v huv
  apply NumberField.Units.coe_injective K
  apply (realEmbeddingAt K F.place).injective
  exact huv
public noncomputable def rawReal (F:RealQuadraticFieldData K):ℝ :=
  F.selectedReal F.rawFundamentalUnit
lemma rawReal_ne_zero (F:RealQuadraticFieldData K):F.rawReal ≠ 0:=by
  exact map_ne_zero (realEmbeddingAt K F.place) |>.mpr
    (NumberField.Units.coe_ne_zero F.rawFundamentalUnit)
lemma abs_rawReal_ne_one (F:RealQuadraticFieldData K):|F.rawReal| ≠ 1:=by
  intro h
  have hvalue:F.rawReal=1 \/ F.rawReal=-1 :=
    (abs_eq (zero_le_one:(0:ℝ) <= 1)).mp h
  apply F.rawFundamentalUnit_not_mem_torsion
  rw [NumberField.Units.mem_torsion K]
  intro w
  rcases hvalue with hvalue | hvalue
  · have hu:F.rawFundamentalUnit=1:=by
      apply F.selectedReal_injective
      simpa [rawReal,selectedReal] using hvalue
    simp [hu]
  · have hu:F.rawFundamentalUnit=-1:=by
      apply F.selectedReal_injective
      simpa [rawReal,selectedReal] using hvalue
    rw [hu]
    rw [<- norm_embedding_of_isReal
      (NumberField.IsTotallyReal.isReal w) ((-1:(NumberField.RingOfIntegers K)ˣ):K)]
    simp
lemma selectedReal_eq_abs_rawReal_zpow_of_pos (F:RealQuadraticFieldData K)
    (x:(NumberField.RingOfIntegers K)ˣ) (k:ℤ)
    (hx:x=F.rawFundamentalUnit ^ k \/ x=-(F.rawFundamentalUnit ^ k))
    (hpos:0 < F.selectedReal x) :
    F.selectedReal x=|F.rawReal| ^ k:=by
  rcases hx with rfl | rfl
  · have hpraw:F.selectedReal (F.rawFundamentalUnit ^ k)=F.rawReal ^ k:=by
      rw [F.selectedReal_zpow]
      rfl
    rw [hpraw] at hpos
    rw [F.selectedReal_zpow]
    change F.rawReal ^ k=|F.rawReal| ^ k
    rw [<- abs_of_pos hpos,abs_zpow]
  · have hpraw:F.selectedReal (-(F.rawFundamentalUnit ^ k))=-(F.rawReal ^ k):=by
      rw [F.selectedReal_neg,F.selectedReal_zpow]
      rfl
    rw [hpraw] at hpos
    rw [F.selectedReal_neg,F.selectedReal_zpow]
    change -(F.rawReal ^ k)=|F.rawReal| ^ k
    rw [<- abs_of_pos hpos,abs_neg,abs_zpow]
public noncomputable def expansiveRaw (F:RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  if 1 < |F.rawReal| then F.rawFundamentalUnit else F.rawFundamentalUnit⁻¹
public noncomputable def positiveRaw (F:RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  if 0 < F.selectedReal F.expansiveRaw then F.expansiveRaw else -F.expansiveRaw
lemma one_lt_abs_selectedReal_expansiveRaw (F:RealQuadraticFieldData K) :
    1 < |F.selectedReal F.expansiveRaw|:=by
  by_cases h:1 < |F.rawReal|
  · unfold expansiveRaw
    rw [if_pos h]
    change 1 < |F.rawReal|
    exact h
  · have hpos:0 < |F.rawReal|:=abs_pos.mpr F.rawReal_ne_zero
    have hlt:|F.rawReal| < 1 :=
      lt_of_le_of_ne (le_of_not_gt h) F.abs_rawReal_ne_one
    unfold expansiveRaw
    rw [if_neg h,F.selectedReal_inv,abs_inv]
    exact (one_lt_inv₀ hpos).mpr hlt
lemma selectedReal_positiveRaw_eq_abs (F:RealQuadraticFieldData K) :
    F.selectedReal F.positiveRaw=|F.selectedReal F.expansiveRaw|:=by
  by_cases h:0 < F.selectedReal F.expansiveRaw
  · unfold positiveRaw
    rw [if_pos h]
    exact (abs_of_pos h).symm
  · have hne:F.selectedReal F.expansiveRaw ≠ 0:=by
      unfold selectedReal
      exact map_ne_zero (realEmbeddingAt K F.place) |>.mpr
        (NumberField.Units.coe_ne_zero F.expansiveRaw)
    have hneg:F.selectedReal F.expansiveRaw < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) hne
    unfold positiveRaw
    rw [if_neg h,F.selectedReal_neg]
    exact (abs_of_neg hneg).symm
lemma one_lt_selectedReal_positiveRaw (F:RealQuadraticFieldData K) :
    1 < F.selectedReal F.positiveRaw:=by
  rw [F.selectedReal_positiveRaw_eq_abs]
  exact F.one_lt_abs_selectedReal_expansiveRaw
lemma selectedReal_positiveRaw_eq (F:RealQuadraticFieldData K) :
    F.selectedReal F.positiveRaw =
      if 1 < |F.rawReal| then |F.rawReal| else |F.rawReal|⁻¹:=by
  rw [F.selectedReal_positiveRaw_eq_abs]
  by_cases h:1 < |F.rawReal|
  · unfold expansiveRaw
    rw [if_pos h,if_pos h]
    rfl
  · unfold expansiveRaw
    rw [if_neg h,if_neg h,F.selectedReal_inv,abs_inv]
    rfl
lemma exists_eq_positiveRaw_pow (F:RealQuadraticFieldData K)
    (x:(NumberField.RingOfIntegers K)ˣ) (hx:1 < F.selectedReal x) :
    ∃ n:ℕ,0 < n /\ x=F.positiveRaw ^ n:=by
  obtain ⟨k,hk⟩:=F.exists_eq_rawFundamentalUnit_zpow_or_neg x
  have hxpos:0 < F.selectedReal x:=lt_trans Real.zero_lt_one hx
  have hxvalue:F.selectedReal x=|F.rawReal| ^ k :=
    F.selectedReal_eq_abs_rawReal_zpow_of_pos x k hk hxpos
  have hqpos:0 < |F.rawReal|:=abs_pos.mpr F.rawReal_ne_zero
  by_cases hq:1 < |F.rawReal|
  · have hkpos:0 < k:=(one_lt_zpow_iff_right₀ hq).mp (hxvalue ▸ hx)
    obtain ⟨n,hkn⟩:=Int.eq_ofNat_of_zero_le (le_of_lt hkpos)
    have hn:0 < n:=by omega
    refine ⟨n,hn,F.selectedReal_injective ?_⟩
    rw [F.selectedReal_pow,F.selectedReal_positiveRaw_eq,if_pos hq,hxvalue,
      hkn,zpow_natCast]
  · have hqne:|F.rawReal| ≠ 1:=F.abs_rawReal_ne_one
    have hqlt:|F.rawReal| < 1:=lt_of_le_of_ne (le_of_not_gt hq) hqne
    have hkneg:k < 0 :=
      (one_lt_zpow_iff_right_of_lt_one₀ hqpos hqlt).mp (hxvalue ▸ hx)
    obtain ⟨n,hnk⟩:=Int.eq_ofNat_of_zero_le (neg_nonneg.mpr (le_of_lt hkneg))
    have hn:0 < n:=by omega
    have hk_eq:k=-(n:ℤ):=by omega
    refine ⟨n,hn,F.selectedReal_injective ?_⟩
    rw [F.selectedReal_pow,F.selectedReal_positiveRaw_eq,if_neg hq,hxvalue,
      hk_eq,zpow_neg,zpow_natCast,inv_pow]
lemma norm_positiveRaw_eq_one_or_neg_one (F:RealQuadraticFieldData K) :
    Algebra.norm ℚ (F.positiveRaw:K)=1 \/
      Algebra.norm ℚ (F.positiveRaw:K)=-1 :=
  (abs_eq (zero_le_one:(0:ℚ) <= 1)).mp
    (NumberField.Units.norm K F.positiveRaw)
public noncomputable def epsilon (F:RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  if Algebra.norm ℚ (F.positiveRaw:K)=1 then F.positiveRaw else F.positiveRaw ^ 2
lemma epsilon_norm_eq_one (F:RealQuadraticFieldData K) :
    Algebra.norm ℚ (F.epsilon:K)=1:=by
  by_cases hnorm:Algebra.norm ℚ (F.positiveRaw:K)=1
  · simp [epsilon,hnorm]
  · have hnorm_neg:Algebra.norm ℚ (F.positiveRaw:K)=-1 :=
      F.norm_positiveRaw_eq_one_or_neg_one.resolve_left hnorm
    unfold epsilon
    rw [if_neg hnorm]
    rw [show ((F.positiveRaw ^ 2:(NumberField.RingOfIntegers K)ˣ):K) =
      (F.positiveRaw:K) ^ 2 from NumberField.Units.coe_pow F.positiveRaw 2,
      map_pow,hnorm_neg]
    norm_num
lemma one_lt_selectedReal_epsilon (F:RealQuadraticFieldData K) :
    1 < F.selectedReal F.epsilon:=by
  by_cases hnorm:Algebra.norm ℚ (F.positiveRaw:K)=1
  · simpa [epsilon,hnorm] using F.one_lt_selectedReal_positiveRaw
  · unfold epsilon
    rw [if_neg hnorm,F.selectedReal_pow]
    nlinarith [F.one_lt_selectedReal_positiveRaw]
lemma epsilon_minimal (F:RealQuadraticFieldData K)
    (u:(NumberField.RingOfIntegers K)ˣ)
    (hu_norm:Algebra.norm ℚ (u:K)=1)
    (hu_gt_one:1 < F.selectedReal u) :
    F.selectedReal F.epsilon <= F.selectedReal u:=by
  obtain ⟨n,hn,hu⟩:=F.exists_eq_positiveRaw_pow u hu_gt_one
  have hbase:1 <= F.selectedReal F.positiveRaw :=
    le_of_lt F.one_lt_selectedReal_positiveRaw
  by_cases hnorm:Algebra.norm ℚ (F.positiveRaw:K)=1
  · rw [epsilon,if_pos hnorm,hu,F.selectedReal_pow]
    simpa using pow_le_pow_right₀ hbase (show 1 <= n by omega)
  · have hn_ne_one:n ≠ 1:=by
      intro hn_one
      subst n
      simp only [pow_one] at hu
      subst u
      exact hnorm hu_norm
    have hn_two:2 <= n:=by omega
    rw [epsilon,if_neg hnorm,hu,F.selectedReal_pow,F.selectedReal_pow]
    exact pow_le_pow_right₀ hbase hn_two
lemma epsilon_isFundamental (F:RealQuadraticFieldData K) :
    IsFundamentalPositiveNormUnit F.place F.epsilon:=by
  refine ⟨F.epsilon_norm_eq_one,?_,?_⟩
  · exact F.one_lt_selectedReal_epsilon
  · intro u hu_norm hu_one
    exact F.epsilon_minimal u hu_norm hu_one
public noncomputable def toRealQuadraticUnitData (F:RealQuadraticFieldData K) :
    RealQuadraticUnitData K where
  toRealQuadraticFieldData:=F
  epsilon:=F.epsilon
  epsilon_isFundamental:=F.epsilon_isFundamental
end RealQuadraticFieldData
end SIC
end
end
section -- SICs.Quadratic.RankOneFields
noncomputable section
open scoped NumberField Polynomial ComplexConjugate
namespace SIC
open Polynomial NumberField NumberField.InfinitePlace
public def rankOnePolynomialInt (d:ℕ):ℤ[X] :=
  X ^ 2 - C ((d:ℤ) - 1)*X+1
public def rankOnePolynomialRat (d:ℕ):ℚ[X] :=
  X ^ 2 - C ((d:ℚ) - 1)*X+1
lemma rankOnePolynomialInt_map (d:ℕ) :
    (rankOnePolynomialInt d).map (algebraMap ℤ ℚ)=rankOnePolynomialRat d:=by
  simp [rankOnePolynomialInt,rankOnePolynomialRat]
lemma rankOnePolynomialInt_monic (d:ℕ):(rankOnePolynomialInt d).Monic:=by
  have h:=Polynomial.isMonicOfDegree_sub_add_two ((d:ℤ) - 1) 1
  simpa [rankOnePolynomialInt] using h.monic
lemma rankOnePolynomialRat_monic (d:ℕ):(rankOnePolynomialRat d).Monic:=by
  have h:=Polynomial.isMonicOfDegree_sub_add_two ((d:ℚ) - 1) 1
  simpa [rankOnePolynomialRat] using h.monic
@[simp]
lemma rankOnePolynomialRat_natDegree (d:ℕ):(rankOnePolynomialRat d).natDegree=2:=by
  have h:=Polynomial.isMonicOfDegree_sub_add_two ((d:ℚ) - 1) 1
  simpa [rankOnePolynomialRat] using h.natDegree_eq
lemma rankOnePolynomial_discrim (d:ℕ) :
    discrim (1:ℚ) (1 - d) 1=(rankOneRadicand d:ℚ):=by
  norm_num [discrim,rankOneRadicand]
  ring
lemma rankOnePolynomialRat_not_isRoot (d:ℕ) (hd:3 < d) (x:ℚ) :
    ¬ IsRoot (rankOnePolynomialRat d) x:=by
  intro hx
  have hquad:(1:ℚ)*(x*x)+(1 - d)*x+1=0:=by
    have hx':x*x - ((d:ℚ) - 1)*x+1=0:=by
      simpa [IsRoot,rankOnePolynomialRat,pow_two] using hx
    linarith
  have hdisc:discrim (1:ℚ) (1 - d) 1=(2*x+(1 - d)) ^ 2 :=
    by simpa using discrim_eq_sq_of_quadratic_eq_zero hquad
  have hsquare:IsSquare (rankOneRadicand d:ℚ):=by
    refine ⟨2*x+(1 - d),?_⟩
    calc
      (rankOneRadicand d:ℚ)=discrim (1:ℚ) (1 - d) 1 :=
        (rankOnePolynomial_discrim d).symm
      _=(2*x+(1 - d)) ^ 2:=hdisc
      _=(2*x+(1 - d))*(2*x+(1 - d)):=pow_two _
  exact rankOneRadicand_not_square d hd (Rat.isSquare_intCast_iff.mp hsquare)
lemma rankOnePolynomialRat_irreducible (d:ℕ) (hd:3 < d) :
    Irreducible (rankOnePolynomialRat d):=by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · exact rankOnePolynomialRat_not_isRoot d hd
public abbrev RankOneField (d:RankOneDimension) :=
  AdjoinRoot (rankOnePolynomialRat d)
public instance rankOnePolynomialRat_fact (d:RankOneDimension) :
    Fact (Irreducible (rankOnePolynomialRat d)) :=
  ⟨rankOnePolynomialRat_irreducible d d.property⟩
lemma rankOneField_finrank (d:RankOneDimension) :
    Module.finrank ℚ (RankOneField d)=2:=by
  change Module.finrank ℚ (ℚ[X] ⧸ (Ideal.span {rankOnePolynomialRat d}))=2
  rw [finrank_quotient_span_eq_natDegree]
  exact rankOnePolynomialRat_natDegree d
public def rankOneFieldRoot (d:RankOneDimension):RankOneField d :=
  AdjoinRoot.root (rankOnePolynomialRat d)
lemma rankOneFieldRoot_quadratic (d:RankOneDimension) :
    rankOneFieldRoot d ^ 2 -
        AdjoinRoot.of (rankOnePolynomialRat d) ((d:ℚ) - 1)*rankOneFieldRoot d+1=0:=by
  have h:=AdjoinRoot.eval₂_root (rankOnePolynomialRat d)
  rw [rankOnePolynomialRat,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,
    eval₂_C,eval₂_X,eval₂_one] at h
  exact h
lemma rankOneFieldRoot_isIntegral (d:RankOneDimension) :
    IsIntegral ℤ (rankOneFieldRoot d):=by
  refine ⟨rankOnePolynomialInt d,rankOnePolynomialInt_monic d,?_⟩
  change eval₂ (algebraMap ℤ (RankOneField d)) (rankOneFieldRoot d)
    (rankOnePolynomialInt d)=0
  rw [AdjoinRoot.algebraMap_eq' ℤ,<- eval₂_map,rankOnePolynomialInt_map]
  exact AdjoinRoot.eval₂_root (rankOnePolynomialRat d)
public def rankOneRootInteger (d:RankOneDimension) :
    NumberField.RingOfIntegers (RankOneField d) :=
  ⟨rankOneFieldRoot d,rankOneFieldRoot_isIntegral d⟩
lemma rankOnePolynomialRat_eval_rankOneRoot (d:RankOneDimension) :
    eval₂ (algebraMap ℚ ℝ) (rankOneRoot d) (rankOnePolynomialRat d)=0:=by
  rw [rankOnePolynomialRat,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,
    eval₂_C,eval₂_X,eval₂_one]
  norm_num
  exact rankOneRoot_satisfies_quadratic d d.property
public def rankOneRealEmbedding (d:RankOneDimension):RankOneField d →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (rankOneRoot d)
    (rankOnePolynomialRat_eval_rankOneRoot d)
public def rankOneComplexEmbedding (d:RankOneDimension):RankOneField d →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp (rankOneRealEmbedding d)).toRatAlgHom
@[simp]
lemma rankOneRealEmbedding_root (d:RankOneDimension) :
    rankOneRealEmbedding d (rankOneFieldRoot d)=rankOneRoot d:=by
  exact AdjoinRoot.lift_root _
lemma rankOneFieldRoot_mul_sub (d:RankOneDimension) :
    rankOneFieldRoot d *
        (AdjoinRoot.of (rankOnePolynomialRat d) ((d:ℚ) - 1) - rankOneFieldRoot d)=1:=by
  have h:=rankOneFieldRoot_quadratic d
  calc
    rankOneFieldRoot d *
        (AdjoinRoot.of (rankOnePolynomialRat d) ((d:ℚ) - 1) - rankOneFieldRoot d) =
        AdjoinRoot.of (rankOnePolynomialRat d) ((d:ℚ) - 1)*rankOneFieldRoot d -
          rankOneFieldRoot d ^ 2:=by ring
    _=1:=by linear_combination -h
public def rankOneRootIntegerInv (d:RankOneDimension) :
    NumberField.RingOfIntegers (RankOneField d) :=
  algebraMap ℤ (NumberField.RingOfIntegers (RankOneField d)) ((d:ℤ) - 1) -
    rankOneRootInteger d
lemma rankOneRootInteger_mul_inv (d:RankOneDimension) :
    rankOneRootInteger d*rankOneRootIntegerInv d=1:=by
  apply Subtype.ext
  change rankOneFieldRoot d *
    (algebraMap ℤ (RankOneField d) ((d:ℤ) - 1) - rankOneFieldRoot d)=1
  rw [AdjoinRoot.algebraMap_eq' ℤ]
  simpa using rankOneFieldRoot_mul_sub d
public def rankOneRootUnit (d:RankOneDimension) :
    (NumberField.RingOfIntegers (RankOneField d))ˣ :=
  Units.mkOfMulEqOne (rankOneRootInteger d) (rankOneRootIntegerInv d)
    (rankOneRootInteger_mul_inv d)
lemma rankOneFieldRoot_minpoly (d:RankOneDimension) :
    minpoly ℚ (rankOneFieldRoot d)=rankOnePolynomialRat d:=by
  symm
  apply minpoly.eq_of_irreducible_of_monic (rankOnePolynomialRat_irreducible d d.property)
  · rw [aeval_def]
    change eval₂ (AdjoinRoot.of (rankOnePolynomialRat d))
      (AdjoinRoot.root (rankOnePolynomialRat d)) (rankOnePolynomialRat d)=0
    exact AdjoinRoot.eval₂_root (rankOnePolynomialRat d)
  · exact rankOnePolynomialRat_monic d
lemma rankOneFieldRoot_norm (d:RankOneDimension) :
    Algebra.norm ℚ (rankOneFieldRoot d)=1:=by
  let pb:=AdjoinRoot.powerBasis (rankOnePolynomialRat_monic d).ne_zero
  change Algebra.norm ℚ pb.gen=1
  calc
    Algebra.norm ℚ pb.gen =
        (-1) ^ pb.dim*coeff (minpoly ℚ pb.gen) 0 :=
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    _=1:=by
      dsimp [pb]
      simp only [AdjoinRoot.powerBasis_gen,AdjoinRoot.powerBasis_dim]
      change (-1:ℚ) ^ (rankOnePolynomialRat d).natDegree *
        coeff (minpoly ℚ (rankOneFieldRoot d)) 0=1
      rw [rankOnePolynomialRat_natDegree,rankOneFieldRoot_minpoly]
      simp [rankOnePolynomialRat]
@[simp]
lemma rankOneRootUnit_coe (d:RankOneDimension) :
    ((rankOneRootUnit d:NumberField.RingOfIntegers (RankOneField d)) :
      RankOneField d)=rankOneFieldRoot d:=by
  rfl
lemma rankOneRootUnit_norm (d:RankOneDimension) :
    Algebra.norm ℚ ((rankOneRootUnit d :
      NumberField.RingOfIntegers (RankOneField d)):RankOneField d)=1:=by
  rw [rankOneRootUnit_coe]
  exact rankOneFieldRoot_norm d
lemma eq_rankOneRoot_or_conjugate_of_complex_quadratic
    (d:RankOneDimension) (z:ℂ)
    (hz:z ^ 2 - ((d:ℂ) - 1)*z+1=0) :
    z=(rankOneRoot d:ℂ) \/ z=(rankOneConjugateRoot d:ℂ):=by
  have hsumReal:=rankOneRoot_add_conjugate d
  have hsum:=congrArg (fun x:ℝ ↦ (x:ℂ)) hsumReal
  have hprodReal:=rankOneRoot_mul_conjugate d d.property
  have hprod:=congrArg (fun x:ℝ ↦ (x:ℂ)) hprodReal
  have hfac :
      (z - (rankOneRoot d:ℂ))*(z - (rankOneConjugateRoot d:ℂ))=0:=by
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_one] at hsum
    simp only [Complex.ofReal_mul,Complex.ofReal_one] at hprod
    rw [mul_sub,sub_mul,sub_mul,hprod]
    linear_combination hz - z*hsum
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)
lemma rankOnePolynomialRat_aeval_complex (d:RankOneDimension) (z:ℂ) :
    aeval z (rankOnePolynomialRat d)=z ^ 2 - ((d:ℂ) - 1)*z+1:=by
  simp [rankOnePolynomialRat]
lemma complexEmbedding_rankOneFieldRoot_real (d:RankOneDimension)
    (phi:RankOneField d →+* ℂ) :
    conj (phi (rankOneFieldRoot d))=phi (rankOneFieldRoot d):=by
  have hz0:phi (rankOneFieldRoot d) ^ 2 -
      ((d:ℂ) - 1)*phi (rankOneFieldRoot d)+1=0:=by
    have hroot:=AdjoinRoot.aeval_algHom_eq_zero
      (rankOnePolynomialRat d) phi.toRatAlgHom
    rw [rankOnePolynomialRat_aeval_complex] at hroot
    have happ:phi.toRatAlgHom (rankOneFieldRoot d)=phi (rankOneFieldRoot d) :=
      RingHom.toRatAlgHom_apply phi _
    erw [happ] at hroot
    exact hroot
  rcases eq_rankOneRoot_or_conjugate_of_complex_quadratic d _ hz0 with h | h
  · rw [h,Complex.conj_ofReal]
  · rw [h,Complex.conj_ofReal]
theorem rankOneField_isTotallyReal (d:RankOneDimension) :
    NumberField.IsTotallyReal (RankOneField d) where
  isReal v:=by
    rw [NumberField.InfinitePlace.isReal_iff,
      NumberField.ComplexEmbedding.isReal_iff]
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · exact complexEmbedding_rankOneFieldRoot_real d v.embedding
public noncomputable instance rankOneFieldTotallyReal (d:RankOneDimension) :
    NumberField.IsTotallyReal (RankOneField d) :=
  rankOneField_isTotallyReal d
public def rankOneInfinitePlace (d:RankOneDimension):InfinitePlace (RankOneField d) :=
  InfinitePlace.mk (rankOneComplexEmbedding d).toRingHom
lemma rankOneComplexEmbedding_isReal (d:RankOneDimension) :
    ComplexEmbedding.IsReal (rankOneComplexEmbedding d).toRingHom:=by
  unfold rankOneComplexEmbedding
  rw [ComplexEmbedding.isReal_iff]
  apply AdjoinRoot.ringHom_ext
  · exact Subsingleton.elim _ _
  · erw [ComplexEmbedding.conjugate_coe_eq]
    simp
lemma realEmbeddingAt_rankOneInfinitePlace (d:RankOneDimension) :
    realEmbeddingAt (RankOneField d) (rankOneInfinitePlace d) =
      rankOneRealEmbedding d:=by
  apply DFunLike.coe_injective
  funext x
  apply Complex.ofReal_injective
  unfold realEmbeddingAt rankOneInfinitePlace
  rw [InfinitePlace.embedding_of_isReal_apply]
  rw [InfinitePlace.embedding_mk_eq_of_isReal (rankOneComplexEmbedding_isReal d)]
  rfl
public def rankOneRealQuadraticFieldData (d:RankOneDimension) :
    RealQuadraticFieldData (RankOneField d) where
  finrank_eq_two:=rankOneField_finrank d
  place:=rankOneInfinitePlace d
public def rankOneRealQuadraticUnitData (d:RankOneDimension) :
    RealQuadraticUnitData (RankOneField d) :=
  (rankOneRealQuadraticFieldData d).toRealQuadraticUnitData
lemma realEmbeddingAt_rankOneRootUnit (d:RankOneDimension) :
    realEmbeddingAt (RankOneField d) (rankOneInfinitePlace d)
      ((rankOneRootUnit d:NumberField.RingOfIntegers (RankOneField d)) :
        RankOneField d)=rankOneRoot d:=by
  rw [realEmbeddingAt_rankOneInfinitePlace,rankOneRootUnit_coe,
    rankOneRealEmbedding_root]
theorem exists_rankOneFieldLevel (d:RankOneDimension) :
    ∃ L:(rankOneRealQuadraticUnitData d).RankOneLevel d,
      rankOneRootUnit d =
        (rankOneRealQuadraticUnitData d).epsilon ^ (L.j:ℕ):=by
  apply RealQuadraticUnitData.exists_rankOneLevel_of_rankOneUnit d.property
    (rankOneRealQuadraticUnitData d) (rankOneRootUnit d)
    (rankOneRootUnit_norm d)
  exact realEmbeddingAt_rankOneRootUnit d
public noncomputable def rankOneFieldLevel (d:RankOneDimension) :
    (rankOneRealQuadraticUnitData d).RankOneLevel d :=
  Classical.choose (exists_rankOneFieldLevel d)
lemma rankOneRootUnit_eq_epsilon_pow (d:RankOneDimension) :
    rankOneRootUnit d =
      (rankOneRealQuadraticUnitData d).epsilon ^ ((rankOneFieldLevel d).j:ℕ) :=
  Classical.choose_spec (exists_rankOneFieldLevel d)
end SIC
end
end
section -- SICs.Admissible.RankOne
noncomputable section
namespace SIC
universe u
public structure RankOneAdmissibleTriple where
  K:Type u
  [fieldK:Field K]
  [numberFieldK:NumberField K]
  [totallyRealK:NumberField.IsTotallyReal K]
  tower:RealQuadraticUnitData K
  j:ℕ+
public instance (T:RankOneAdmissibleTriple):Field T.K:=T.fieldK
public instance (T:RankOneAdmissibleTriple):NumberField T.K:=T.numberFieldK
public instance (T:RankOneAdmissibleTriple):NumberField.IsTotallyReal T.K:=T.totallyRealK
namespace RankOneAdmissibleTriple
public noncomputable def dimension (T:RankOneAdmissibleTriple):ℕ :=
  T.tower.canonicalDimension T.j
public def rank (_T:RankOneAdmissibleTriple):ℕ:=1
public noncomputable def towerConductor (T:RankOneAdmissibleTriple):ℕ+ :=
  T.tower.canonicalConductor T.j
public def IsAssociatedPair (T:RankOneAdmissibleTriple) (p:AdmissiblePair):Prop :=
  p.d=T.dimension /\ p.r=T.rank
end RankOneAdmissibleTriple
public structure BundledRankOneLevel (d:ℕ) where
  K:Type u
  [fieldK:Field K]
  [numberFieldK:NumberField K]
  [totallyRealK:NumberField.IsTotallyReal K]
  tower:RealQuadraticUnitData K
  level:tower.RankOneLevel d
public instance {d:ℕ} (T:BundledRankOneLevel d):Field T.K:=T.fieldK
public instance {d:ℕ} (T:BundledRankOneLevel d):NumberField T.K:=T.numberFieldK
public instance {d:ℕ} (T:BundledRankOneLevel d):NumberField.IsTotallyReal T.K:=T.totallyRealK
namespace BundledRankOneLevel
lemma three_lt {d:ℕ} (L:BundledRankOneLevel d):3 < d :=
  L.level.three_lt
public def admissibleTriple {d:ℕ} (L:BundledRankOneLevel d):RankOneAdmissibleTriple where
  K:=L.K
  tower:=L.tower
  j:=L.level.j
@[simp]
lemma admissibleTriple_dimension {d:ℕ} (L:BundledRankOneLevel d) :
    L.admissibleTriple.dimension=d :=
  (L.tower.canonicalDimension_spec L.level.j).unique L.level.dimension_spec
@[simp]
lemma admissibleTriple_towerConductor {d:ℕ} (L:BundledRankOneLevel d) :
    L.admissibleTriple.towerConductor=L.level.f :=
  (L.tower.canonicalConductor_spec L.level.j).unique L.level.conductor_spec
lemma admissibleTriple_isAssociatedPair {d:ℕ} (L:BundledRankOneLevel d) :
    L.admissibleTriple.IsAssociatedPair (AdmissiblePair.rankOne d L.three_lt) :=
  ⟨L.admissibleTriple_dimension.symm,rfl⟩
end BundledRankOneLevel
public noncomputable def rankOneBundledLevel (d:RankOneDimension) :
    BundledRankOneLevel.{0} d where
  K:=RankOneField d
  tower:=rankOneRealQuadraticUnitData d
  level:=rankOneFieldLevel d
public structure RankOneAdmissibleTuple where
  triple:RankOneAdmissibleTriple
  pair:AdmissiblePair
  Q:BinaryQF
  associated:triple.IsAssociatedPair pair
  form_admissible:Q.IsAdmissible
  formConductor:ℕ+
  formConductor_spec:Q.IsConductor (NumberField.discr triple.K) (formConductor:ℕ)
  formConductor_dvd:(formConductor:ℕ) ∣ (triple.towerConductor:ℕ)
namespace RankOneAdmissibleTuple
public abbrev d (t:RankOneAdmissibleTuple):ℕ :=
  t.pair.d
lemma d_eq_dimension (t:RankOneAdmissibleTuple):t.d=t.triple.dimension :=
  t.associated.1
end RankOneAdmissibleTuple
end SIC
end
end
section -- SICs.Quadratic.DimensionGrids
noncomputable section
namespace SIC
namespace RealQuadraticUnitData
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
public def rankGridInt (T:RealQuadraticUnitData K) (j:ℕ+):ℕ -> ℤ
  | 0 => 0
  | 1 => 1
  | (m+2) =>
      (T.dimensionInt (j:ℕ) - 1)*T.rankGridInt j (m+1) - T.rankGridInt j m
@[simp]
lemma rankGridInt_zero (T:RealQuadraticUnitData K) (j:ℕ+):T.rankGridInt j 0=0 :=
  rfl
@[simp]
lemma rankGridInt_one (T:RealQuadraticUnitData K) (j:ℕ+):T.rankGridInt j 1=1 :=
  rfl
lemma rankGridInt_add_two (T:RealQuadraticUnitData K) (j:ℕ+) (m:ℕ) :
    T.rankGridInt j (m+2) =
      (T.dimensionInt (j:ℕ) - 1)*T.rankGridInt j (m+1) - T.rankGridInt j m :=
  rfl
private lemma dimensionInt_sub_one_cast (T:RealQuadraticUnitData K) (j:ℕ+) :
    ((T.dimensionInt (j:ℕ) - 1:ℤ):ℝ) =
      T.epsilonReal ^ (j:ℕ)+(T.epsilonReal ^ (j:ℕ))⁻¹:=by
  have h:=T.dimensionInt_cast_eq_dimensionValue j
  rw [dimensionValue] at h
  push_cast
  rw [h]
  ring
lemma rankGridInt_mul_epsilonSub (T:RealQuadraticUnitData K) (j:ℕ+) (m:ℕ) :
    (T.rankGridInt j m:ℝ) *
        (T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹) =
      (T.epsilonReal ^ (j:ℕ)) ^ m - ((T.epsilonReal ^ (j:ℕ)) ^ m)⁻¹:=by
  have hx:(0:ℝ) < T.epsilonReal ^ (j:ℕ):=T.epsilonReal_pow_pos j
  have hxne:T.epsilonReal ^ (j:ℕ) ≠ 0:=ne_of_gt hx
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 ih2 =>
      have hs:=T.dimensionInt_sub_one_cast j
      rw [rankGridInt_add_two,Int.cast_sub,Int.cast_mul,hs,sub_mul,mul_assoc,ih2,ih1]
      field_simp
      ring
private lemma epsilonSub_pos (T:RealQuadraticUnitData K) (j:ℕ+) :
    0 < T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹:=by
  have hx:1 < T.epsilonReal ^ (j:ℕ):=T.one_lt_epsilonReal_pow j
  have hinv:(T.epsilonReal ^ (j:ℕ))⁻¹ < 1:=inv_lt_one_of_one_lt₀ hx
  linarith
lemma rankGridInt_pos (T:RealQuadraticUnitData K) (j:ℕ+) {m:ℕ} (hm:0 < m) :
    0 < T.rankGridInt j m:=by
  have hx:1 < T.epsilonReal ^ (j:ℕ):=T.one_lt_epsilonReal_pow j
  have hpow:1 < (T.epsilonReal ^ (j:ℕ)) ^ m:=one_lt_pow₀ hx hm.ne'
  have hinv:((T.epsilonReal ^ (j:ℕ)) ^ m)⁻¹ < 1:=inv_lt_one_of_one_lt₀ hpow
  have hspec:=T.rankGridInt_mul_epsilonSub j m
  have hsub:=T.epsilonSub_pos j
  have hreal:(0:ℝ) < (T.rankGridInt j m:ℝ):=by nlinarith
  exact_mod_cast hreal
public def rankGrid (T:RealQuadraticUnitData K) (j m:ℕ+):ℕ+ :=
  ⟨(T.rankGridInt j (m:ℕ)).toNat,by
    have h:0 < T.rankGridInt j (m:ℕ):=T.rankGridInt_pos j m.property
    omega⟩
lemma rankGrid_coe_int (T:RealQuadraticUnitData K) (j m:ℕ+) :
    ((T.rankGrid j m:ℕ):ℤ)=T.rankGridInt j (m:ℕ):=by
  have h:0 < T.rankGridInt j (m:ℕ):=T.rankGridInt_pos j m.property
  change ((T.rankGridInt j (m:ℕ)).toNat:ℤ)=T.rankGridInt j (m:ℕ)
  omega
theorem canonicalConductor_mul_eq (T:RealQuadraticUnitData K) (j m:ℕ+) :
    (T.canonicalConductor (j*m):ℕ) =
      (T.canonicalConductor j:ℕ)*(T.rankGrid j m:ℕ):=by
  have hsqrt:0 < Real.sqrt (NumberField.discr K) :=
    Real.sqrt_pos.2 (by exact_mod_cast T.discr_pos)
  have hj:=T.canonicalConductor_spec j
  have hjm:=T.canonicalConductor_spec (j*m)
  change ((T.canonicalConductor j:ℕ):ℝ)*Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹ at hj
  change ((T.canonicalConductor (j*m):ℕ):ℝ)*Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ ((j*m:ℕ+):ℕ) - (T.epsilonReal ^ ((j*m:ℕ+):ℕ))⁻¹ at hjm
  have hpow:T.epsilonReal ^ ((j*m:ℕ+):ℕ)=(T.epsilonReal ^ (j:ℕ)) ^ (m:ℕ):=by
    rw [<- pow_mul]
    norm_cast
  have hgrid:=T.rankGridInt_mul_epsilonSub j (m:ℕ)
  have hcast:((T.rankGrid j m:ℕ):ℝ)=(T.rankGridInt j (m:ℕ):ℝ):=by
    exact_mod_cast congrArg (fun z:ℤ ↦ (z:ℝ)) (T.rankGrid_coe_int j m)
  have hreal:((T.canonicalConductor (j*m):ℕ):ℝ) =
      ((T.canonicalConductor j:ℕ):ℝ)*((T.rankGrid j m:ℕ):ℝ):=by
    apply mul_right_cancel₀ (ne_of_gt hsqrt)
    calc ((T.canonicalConductor (j*m):ℕ):ℝ)*Real.sqrt (NumberField.discr K)
        = (T.epsilonReal ^ (j:ℕ)) ^ (m:ℕ) - ((T.epsilonReal ^ (j:ℕ)) ^ (m:ℕ))⁻¹:=by
          rw [hjm,hpow]
      _=(T.rankGridInt j (m:ℕ):ℝ) *
            (T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹):=hgrid.symm
      _=(T.rankGridInt j (m:ℕ):ℝ) *
            (((T.canonicalConductor j:ℕ):ℝ)*Real.sqrt (NumberField.discr K)):=by
          rw [hj]
      _=((T.canonicalConductor j:ℕ):ℝ)*((T.rankGrid j m:ℕ):ℝ) *
            Real.sqrt (NumberField.discr K):=by
          rw [hcast];ring
  exact_mod_cast hreal
theorem canonicalConductor_dvd (T:RealQuadraticUnitData K) (j m:ℕ+) :
    (T.canonicalConductor j:ℕ) ∣ (T.canonicalConductor (j*m):ℕ) :=
  ⟨(T.rankGrid j m:ℕ),T.canonicalConductor_mul_eq j m⟩
@[simp]
theorem rankGrid_one (T:RealQuadraticUnitData K) (j:ℕ+):T.rankGrid j 1=1:=by
  have h:((T.rankGrid j 1:ℕ):ℤ)=1:=by
    rw [T.rankGrid_coe_int j 1]
    rfl
  apply Subtype.ext
  change (T.rankGrid j 1:ℕ)=1
  exact_mod_cast h
theorem rankGrid_two (T:RealQuadraticUnitData K) (j:ℕ+) :
    ((T.rankGrid j 2:ℕ):ℤ)=T.dimensionInt (j:ℕ) - 1:=by
  rw [T.rankGrid_coe_int j 2]
  change T.rankGridInt j (0+2)=_
  rw [rankGridInt_add_two]
  simp
public def dimensionGrid (T:RealQuadraticUnitData K) (j m:ℕ+):ℕ :=
  (T.rankGrid j (m+1):ℕ)+(T.rankGrid j m:ℕ)
lemma dimensionGrid_pos (T:RealQuadraticUnitData K) (j m:ℕ+):0 < T.dimensionGrid j m:=by
  have h:0 < (T.rankGrid j m:ℕ):=(T.rankGrid j m).property
  unfold dimensionGrid
  omega
theorem dimensionGrid_one (T:RealQuadraticUnitData K) (j:ℕ+) :
    T.dimensionGrid j 1=T.canonicalDimension j:=by
  have hdim:=T.canonicalDimension_coe_int j
  have htwo:=T.rankGrid_two j
  have:((T.dimensionGrid j 1:ℕ):ℤ)=(T.canonicalDimension j:ℤ):=by
    unfold dimensionGrid
    push_cast
    rw [show ((1:ℕ+)+1)=(2:ℕ+) from rfl,htwo,hdim]
    simp
  exact_mod_cast this
theorem rankGridInt_cassini (T:RealQuadraticUnitData K) (j:ℕ+) (m:ℕ) :
    T.rankGridInt j (m+1) ^ 2+T.rankGridInt j m ^ 2 -
        (T.dimensionInt (j:ℕ) - 1)*T.rankGridInt j (m+1) *
          T.rankGridInt j m=1:=by
  induction m with
  | zero => simp [rankGridInt]
  | succ m ih =>
      rw [rankGridInt_add_two]
      ring_nf at ih ⊢
      linear_combination ih
theorem dimensionGrid_equation (T:RealQuadraticUnitData K) (j m:ℕ+) :
    (T.canonicalDimension j+1)*(T.rankGrid j m:ℕ) *
        (T.dimensionGrid j m - (T.rankGrid j m:ℕ)) =
      (T.dimensionGrid j m) ^ 2 - 1:=by
  have hcassini:=T.rankGridInt_cassini j (m:ℕ)
  have hdim:(T.canonicalDimension j:ℤ)=T.dimensionInt (j:ℕ) :=
    Int.toNat_of_nonneg (le_of_lt (lt_trans (by norm_num) (T.dimensionInt_gt_three j)))
  have hr:=T.rankGrid_coe_int j m
  have hrnext:=T.rankGrid_coe_int j (m+1)
  have hmnext:((m+1:ℕ+):ℕ)=(m:ℕ)+1:=rfl
  have heq :
      ((T.canonicalDimension j+1:ℕ):ℤ)*((T.rankGrid j m:ℕ):ℤ) *
          ((T.rankGrid j (m+1):ℕ):ℤ) =
        (((T.rankGrid j (m+1):ℕ):ℤ)+((T.rankGrid j m:ℕ):ℤ)) ^ 2 - 1:=by
    push_cast
    rw [hdim,hr,hrnext,hmnext]
    nlinarith [hcassini]
  unfold dimensionGrid
  rw [Nat.add_sub_cancel_right]
  have hsq:1 <= ((T.rankGrid j (m+1):ℕ)+(T.rankGrid j m:ℕ)) ^ 2:=by
    exact Nat.one_le_pow _ _ (by positivity)
  zify [hsq]
  exact heq
theorem rankGridInt_lt_succ (T:RealQuadraticUnitData K) (j:ℕ+) (m:ℕ) :
    T.rankGridInt j m < T.rankGridInt j (m+1):=by
  induction m with
  | zero => simp
  | succ m ih =>
      have hpos:0 < T.rankGridInt j (m+1):=T.rankGridInt_pos j (by omega)
      have hcoef:(2:ℤ) <= T.dimensionInt (j:ℕ) - 2:=by
        have:=T.dimensionInt_gt_three j
        omega
      have hmul:2*T.rankGridInt j (m+1) <=
          (T.dimensionInt (j:ℕ) - 2)*T.rankGridInt j (m+1) :=
        Int.mul_le_mul_of_nonneg_right hcoef hpos.le
      rw [show m+1+1=m+2 by omega,T.rankGridInt_add_two j m]
      nlinarith
lemma epsilonAddInv_mul_rankGridInt (T:RealQuadraticUnitData K) (j m:ℕ+) :
    (T.epsilonReal ^ (j:ℕ)+(T.epsilonReal ^ (j:ℕ))⁻¹) *
        (T.rankGridInt j (m:ℕ):ℝ) =
      (T.rankGridInt j ((m:ℕ)+1):ℝ) +
        (T.rankGridInt j ((m:ℕ) - 1):ℝ):=by
  have hm:(m:ℕ) - 1+1=(m:ℕ):=Nat.sub_add_cancel m.property
  have hrec:=congrArg (fun z:ℤ ↦ (z:ℝ))
    (T.rankGridInt_add_two j ((m:ℕ) - 1))
  push_cast at hrec
  have hmnext:(m:ℕ) - 1+2=(m:ℕ)+1:=by omega
  rw [hm,hmnext] at hrec
  rw [<- T.dimensionInt_sub_one_cast j]
  push_cast
  nlinarith
lemma epsilonPow_add_inv_eq_rankGridInt_sub (T:RealQuadraticUnitData K) (j m:ℕ+) :
    (T.epsilonReal ^ (j:ℕ)) ^ (m:ℕ) +
        ((T.epsilonReal ^ (j:ℕ)) ^ (m:ℕ))⁻¹ =
      (T.rankGridInt j ((m:ℕ)+1):ℝ) -
        (T.rankGridInt j ((m:ℕ) - 1):ℝ):=by
  obtain ⟨k,hk⟩:∃ k:ℕ,(m:ℕ)=k+1 :=
    ⟨(m:ℕ) - 1,by symm;exact Nat.sub_add_cancel m.property⟩
  have hx:T.epsilonReal ^ (j:ℕ) ≠ 0:=ne_of_gt (T.epsilonReal_pow_pos j)
  have hsub:T.epsilonReal ^ (j:ℕ) - (T.epsilonReal ^ (j:ℕ))⁻¹ ≠ 0 :=
    ne_of_gt (T.epsilonSub_pos j)
  apply mul_right_cancel₀ hsub
  rw [sub_mul,T.rankGridInt_mul_epsilonSub j ((m:ℕ)+1),
    T.rankGridInt_mul_epsilonSub j ((m:ℕ) - 1)]
  rw [hk]
  simp only [Nat.add_sub_cancel]
  field_simp [hx,pow_succ]
  ring
theorem rankGridInt_add_add_one (T:RealQuadraticUnitData K) (j:ℕ+) (a b:ℕ) :
    T.rankGridInt j (a+b+1) =
      T.rankGridInt j (a+1)*T.rankGridInt j (b+1) -
        T.rankGridInt j a*T.rankGridInt j b:=by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one =>
      have h2:T.rankGridInt j 2=T.dimensionInt (j:ℕ) - 1:=by
        rw [show (2:ℕ)=0+2 from rfl,rankGridInt_add_two]
        simp
      rw [show a+1+1=a+2 from rfl,rankGridInt_add_two,h2,rankGridInt_one]
      ring
  | more b ih1 ih2 =>
      rw [show a+(b+2)+1=a+b+1+2 by omega,
        T.rankGridInt_add_two j (a+b+1),show a+b+1+1=a+(b+1)+1 by omega,
        ih2,ih1,T.rankGridInt_add_two j (b+1),T.rankGridInt_add_two j b]
      ring
theorem rankGridInt_two_mul_add_one (T:RealQuadraticUnitData K) (j:ℕ+) (m:ℕ) :
    T.rankGridInt j (2*m+1) =
      T.rankGridInt j (m+1) ^ 2 - T.rankGridInt j m ^ 2:=by
  rw [show 2*m+1=m+m+1 by ring,T.rankGridInt_add_add_one j m m]
  ring
lemma dimensionGrid_coe_int (T:RealQuadraticUnitData K) (j m:ℕ+) :
    ((T.dimensionGrid j m:ℕ):ℤ) =
      T.rankGridInt j ((m:ℕ)+1)+T.rankGridInt j (m:ℕ):=by
  unfold dimensionGrid
  push_cast
  rw [T.rankGrid_coe_int j (m+1),T.rankGrid_coe_int j m]
  rfl
theorem rankGridInt_two_mul_add_one_eq_mul_dimensionGrid (T:RealQuadraticUnitData K)
    (j m:ℕ+) :
    T.rankGridInt j (2*(m:ℕ)+1) =
      (T.rankGridInt j ((m:ℕ)+1) - T.rankGridInt j (m:ℕ)) *
        (T.dimensionGrid j m:ℤ):=by
  rw [T.rankGridInt_two_mul_add_one j (m:ℕ),T.dimensionGrid_coe_int j m]
  ring
theorem rankGridInt_even_add_one_eq (T:RealQuadraticUnitData K)
    (j m:ℕ+) :
    T.rankGridInt j (2*(m:ℕ))+1 =
      (T.dimensionGrid j m:ℤ) *
        (T.rankGridInt j (m:ℕ) - T.rankGridInt j ((m:ℕ) - 1)):=by
  let k:=(m:ℕ) - 1
  have hk:(m:ℕ)=k+1:=by
    dsimp [k]
    exact (Nat.sub_add_cancel m.property).symm
  have hadd:=T.rankGridInt_add_add_one j (k+1) k
  rw [show k+1+k+1=2*(m:ℕ) by omega] at hadd
  have hcas:=T.rankGridInt_cassini j k
  have hrec:=T.rankGridInt_add_two j k
  rw [T.dimensionGrid_coe_int j m]
  change T.rankGridInt j (2*(m:ℕ))+1 =
      (T.rankGridInt j ((m:ℕ)+1)+T.rankGridInt j (m:ℕ)) *
      (T.rankGridInt j (m:ℕ) - T.rankGridInt j ((m:ℕ) - 1))
  rw [hadd,hk]
  simp only [Nat.add_sub_cancel]
  linear_combination T.rankGridInt j k*hrec - hcas
theorem rankGridInt_prev_eq (T:RealQuadraticUnitData K) (j m:ℕ+) :
    T.rankGridInt j ((m:ℕ) - 1) =
      T.dimensionInt (j:ℕ)*T.rankGridInt j (m:ℕ) -
        (T.dimensionGrid j m:ℤ):=by
  have hrec:=T.rankGridInt_add_two j ((m:ℕ) - 1)
  have hm:0 < (m:ℕ):=m.property
  have hidx:((m:ℕ) - 1)+1=(m:ℕ):=by omega
  have hidx':((m:ℕ) - 1)+2=(m:ℕ)+1:=by omega
  rw [hidx,hidx'] at hrec
  rw [T.dimensionGrid_coe_int j m]
  linear_combination hrec
private lemma rankGridInt_scalar_part_aux (T:RealQuadraticUnitData K) (j:ℕ+) (k:ℕ) :
    (T.dimensionInt (j:ℕ) - 1)*T.rankGridInt j (2*(k+1)+1) -
        2*T.rankGridInt j (2*(k+1)) - 2 =
      (T.rankGridInt j (k+2)+T.rankGridInt j (k+1)) ^ 2 *
        (T.dimensionInt (j:ℕ) - 3):=by
  have hodd:T.rankGridInt j (2*(k+1)+1) =
      T.rankGridInt j (k+2) ^ 2 - T.rankGridInt j (k+1) ^ 2 :=
    T.rankGridInt_two_mul_add_one j (k+1)
  have heven:T.rankGridInt j (2*(k+1)) =
      T.rankGridInt j (k+2)*T.rankGridInt j (k+1) -
        T.rankGridInt j (k+1)*T.rankGridInt j k:=by
    have h:=T.rankGridInt_add_add_one j (k+1) k
    rwa [show k+1+k+1=2*(k+1) by omega] at h
  have hstep:=T.rankGridInt_add_two j k
  have hcassini:T.rankGridInt j (k+2) ^ 2+T.rankGridInt j (k+1) ^ 2 -
      (T.dimensionInt (j:ℕ) - 1)*T.rankGridInt j (k+2)*T.rankGridInt j (k+1)=1 :=
    T.rankGridInt_cassini j (k+1)
  rw [hodd,heven]
  linear_combination (2:ℤ)*hcassini+2*T.rankGridInt j (k+1)*hstep
theorem rankGridInt_scalar_part (T:RealQuadraticUnitData K) (j m:ℕ+) :
    (T.dimensionInt (j:ℕ) - 1)*T.rankGridInt j (2*(m:ℕ)+1) -
        2*T.rankGridInt j (2*(m:ℕ)) - 2 =
      (T.dimensionGrid j m:ℤ) ^ 2*(T.dimensionInt (j:ℕ) - 3):=by
  obtain ⟨k,hk⟩:∃ k:ℕ,(m:ℕ)=k+1:=⟨(m:ℕ) - 1,by have:=m.pos;omega⟩
  rw [T.dimensionGrid_coe_int j m,hk]
  exact T.rankGridInt_scalar_part_aux j k
private lemma two_dvd_rankGridInt_sub (T:RealQuadraticUnitData K) (j:ℕ+)
    (hj:(2:ℤ) ∣ T.dimensionInt (j:ℕ) - 1) (k:ℕ) :
    (2:ℤ) ∣ T.rankGridInt j (k+2) - T.rankGridInt j k:=by
  obtain ⟨c,hc⟩:=hj
  refine ⟨c*T.rankGridInt j (k+1) - T.rankGridInt j k,?_⟩
  rw [rankGridInt_add_two,hc]
  ring
theorem rankGridInt_emod_two_of_two_dvd_sub_one (T:RealQuadraticUnitData K) (j:ℕ+)
    (hj:(2:ℤ) ∣ T.dimensionInt (j:ℕ) - 1) (m:ℕ) :
    T.rankGridInt j m % 2=(m:ℤ) % 2:=by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih1 _ =>
      have hd:=T.two_dvd_rankGridInt_sub j hj m
      have hm:((m+2:ℕ):ℤ)=(m:ℤ)+2:=by push_cast;ring
      omega
theorem dimensionGrid_emod_two_of_two_dvd_sub_one (T:RealQuadraticUnitData K) (j m:ℕ+)
    (hj:(2:ℤ) ∣ T.dimensionInt (j:ℕ) - 1) :
    ((T.dimensionGrid j m:ℕ):ℤ) % 2=1:=by
  rw [T.dimensionGrid_coe_int j m]
  have h1:=T.rankGridInt_emod_two_of_two_dvd_sub_one j hj ((m:ℕ)+1)
  have h0:=T.rankGridInt_emod_two_of_two_dvd_sub_one j hj (m:ℕ)
  have hm:(((m:ℕ)+1:ℕ):ℤ)=((m:ℕ):ℤ)+1:=by push_cast;ring
  omega
lemma pow_succ_eq_rankGridInt_mul_sub {R:Type*} [CommRing R] (T:RealQuadraticUnitData K)
    (j:ℕ+) {z:R} (hz:z ^ 2=((T.dimensionInt (j:ℕ) - 1:ℤ):R)*z - 1) (n:ℕ) :
    z ^ (n+1)=(T.rankGridInt j (n+1):R)*z - (T.rankGridInt j n:R):=by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,ih,T.rankGridInt_add_two j n]
      push_cast at hz ⊢
      linear_combination (T.rankGridInt j (n+1):R)*hz
theorem pow_two_mul_add_one_sub_one_eq_dimensionGrid_mul {R:Type*} [CommRing R]
    (T:RealQuadraticUnitData K) (j:ℕ+) {z:R}
    (hz:z ^ 2=((T.dimensionInt (j:ℕ) - 1:ℤ):R)*z - 1) (m:ℕ+) :
    z ^ (2*(m:ℕ)+1) - 1 =
      ((T.dimensionGrid j m:ℕ):R)*(z ^ (m:ℕ)*(z - 1)):=by
  obtain ⟨k,hk⟩:∃ k:ℕ,(m:ℕ)=k+1:=⟨(m:ℕ) - 1,by have:=m.pos;omega⟩
  have hodd:=T.pow_succ_eq_rankGridInt_mul_sub j hz (2*(m:ℕ))
  have hm:=T.pow_succ_eq_rankGridInt_mul_sub j hz k
  have hcoef1:=T.rankGridInt_two_mul_add_one_eq_mul_dimensionGrid j m
  have hcoef2:T.rankGridInt j (2*(m:ℕ))+1 =
      (T.dimensionGrid j m:ℤ)*(T.rankGridInt j (k+1) - T.rankGridInt j k):=by
    have hadd:=T.rankGridInt_add_add_one j (k+1) k
    rw [show k+1+k+1=2*(m:ℕ) by omega] at hadd
    have hcas:=T.rankGridInt_cassini j k
    have hrec:=T.rankGridInt_add_two j k
    rw [T.dimensionGrid_coe_int j m,hadd,hk]
    linear_combination T.rankGridInt j k*hrec - hcas
  have hc1:=congrArg (Int.cast:ℤ -> R) hcoef1
  have hc2:=congrArg (Int.cast:ℤ -> R) hcoef2
  have hr:=congrArg (Int.cast:ℤ -> R) (T.rankGridInt_add_two j k)
  push_cast at hc1 hc2 hr hz
  rw [hk] at hc1 hc2 hodd ⊢
  rw [hodd,hm]
  linear_combination z*hc1 - hc2 -
    ((T.dimensionGrid j m:ℕ):R)*(T.rankGridInt j (k+1):R)*hz +
    ((T.dimensionGrid j m:ℕ):R)*z*hr
end RealQuadraticUnitData
end SIC
end
end
section -- SICs.Admissible.Triples
noncomputable section
open scoped NumberField
namespace SIC
universe u
public structure AdmissibleTriple where
  K:Type u
  [fieldK:Field K]
  [numberFieldK:NumberField K]
  [totallyRealK:NumberField.IsTotallyReal K]
  tower:RealQuadraticUnitData K
  j:ℕ+
  m:ℕ+
public instance (T:AdmissibleTriple):Field T.K:=T.fieldK
public instance (T:AdmissibleTriple):NumberField T.K:=T.numberFieldK
public instance (T:AdmissibleTriple):NumberField.IsTotallyReal T.K:=T.totallyRealK
namespace AdmissibleTriple
public noncomputable def dimension (T:AdmissibleTriple):ℕ :=
  T.tower.dimensionGrid T.j T.m
public noncomputable def rank (T:AdmissibleTriple):ℕ :=
  (T.tower.rankGrid T.j T.m:ℕ)
public noncomputable def towerDimension (T:AdmissibleTriple):ℕ :=
  T.tower.canonicalDimension T.j
lemma three_lt_towerDimension (T:AdmissibleTriple):3 < T.towerDimension :=
  (T.tower.canonicalDimension_spec T.j).three_lt
public noncomputable def towerConductor (T:AdmissibleTriple):ℕ+ :=
  T.tower.canonicalConductor T.j
public noncomputable def gridConductor (T:AdmissibleTriple):ℕ+ :=
  T.tower.canonicalConductor (T.j*T.m)
lemma dimension_pos (T:AdmissibleTriple):0 < T.dimension :=
  T.tower.dimensionGrid_pos T.j T.m
lemma gridConductor_eq (T:AdmissibleTriple) :
    (T.gridConductor:ℕ)=(T.towerConductor:ℕ)*T.rank :=
  T.tower.canonicalConductor_mul_eq T.j T.m
lemma towerConductor_dvd_gridConductor (T:AdmissibleTriple) :
    (T.towerConductor:ℕ) ∣ (T.gridConductor:ℕ) :=
  T.tower.canonicalConductor_dvd T.j T.m
public def IsAssociatedPair (T:AdmissibleTriple) (p:AdmissiblePair):Prop :=
  p.d=T.dimension /\ p.r=T.rank
lemma IsAssociatedPair.d_eq {T:AdmissibleTriple} {p:AdmissiblePair}
    (h:T.IsAssociatedPair p):p.d=T.dimension :=
  h.1
lemma IsAssociatedPair.r_eq {T:AdmissibleTriple} {p:AdmissiblePair}
    (h:T.IsAssociatedPair p):p.r=T.rank :=
  h.2
lemma IsAssociatedPair.n_eq {T:AdmissibleTriple} {p:AdmissiblePair}
    (h:T.IsAssociatedPair p):p.n=T.towerDimension+1:=by
  symm
  apply p.n_unique
  rw [h.d_eq,h.r_eq]
  exact T.tower.dimensionGrid_equation T.j T.m
end AdmissibleTriple
public structure AdmissibleTuple where
  triple:AdmissibleTriple
  pair:AdmissiblePair
  Q:BinaryQF
  associated:triple.IsAssociatedPair pair
  form_admissible:Q.IsAdmissible
  formConductor:ℕ+
  formConductor_spec:Q.IsConductor (NumberField.discr triple.K) (formConductor:ℕ)
  formConductor_dvd:(formConductor:ℕ) ∣ (triple.towerConductor:ℕ)
namespace AdmissibleTuple
public abbrev d (t:AdmissibleTuple):ℕ :=
  t.pair.d
public abbrev r (t:AdmissibleTuple):ℕ :=
  t.pair.r
lemma d_eq_dimension (t:AdmissibleTuple):t.d=t.triple.dimension :=
  t.associated.1
lemma r_eq_rank (t:AdmissibleTuple):t.r=t.triple.rank :=
  t.associated.2
lemma pair_n_eq (t:AdmissibleTuple) :
    t.pair.n=t.triple.towerDimension+1 :=
  t.associated.n_eq
lemma even_towerDimension_of_even_d (t:AdmissibleTuple) (hd:Even t.d) :
    Even t.triple.towerDimension:=by
  rw [Nat.even_iff]
  have hn:=Nat.odd_iff.mp (t.pair.odd_n_of_even_d hd)
  rw [t.pair_n_eq] at hn
  omega
lemma formConductor_dvd_gridConductor (t:AdmissibleTuple) :
    (t.formConductor:ℕ) ∣ (t.triple.gridConductor:ℕ) :=
  t.formConductor_dvd.trans t.triple.towerConductor_dvd_gridConductor
public noncomputable def towerConductorRatio (t:AdmissibleTuple):ℕ :=
  (t.triple.towerConductor:ℕ) / (t.formConductor:ℕ)
lemma towerConductorRatio_mul_formConductor (t:AdmissibleTuple) :
    t.towerConductorRatio*(t.formConductor:ℕ)=(t.triple.towerConductor:ℕ) :=
  Nat.div_mul_cancel t.formConductor_dvd
lemma towerConductorRatio_pos (t:AdmissibleTuple):0 < t.towerConductorRatio :=
  Nat.div_pos
    (Nat.le_of_dvd t.triple.towerConductor.property t.formConductor_dvd)
    t.formConductor.property
lemma towerConductorRatio_sq_mul_disc (t:AdmissibleTuple) :
    (t.towerConductorRatio:ℤ) ^ 2*t.Q.disc =
      ((t.triple.towerDimension:ℤ) - 3)*((t.triple.towerDimension:ℤ)+1):=by
  have hdisc:=t.triple.tower.canonicalConductor_sq_mul_discr t.triple.j
  change ((t.triple.towerConductor:ℕ):ℤ) ^ 2*NumberField.discr t.triple.K =
    ((t.triple.towerDimension:ℤ) - 3)*((t.triple.towerDimension:ℤ)+1) at hdisc
  have hf:(t.towerConductorRatio:ℤ)*((t.formConductor:ℕ):ℤ) =
      ((t.triple.towerConductor:ℕ):ℤ):=by
    exact_mod_cast t.towerConductorRatio_mul_formConductor
  rw [t.formConductor_spec.disc_eq]
  linear_combination hdisc+NumberField.discr t.triple.K *
    ((t.towerConductorRatio:ℤ)*((t.formConductor:ℕ):ℤ) +
      ((t.triple.towerConductor:ℕ):ℤ))*hf
public noncomputable def conductorRatio (t:AdmissibleTuple):ℕ :=
  (t.triple.gridConductor:ℕ) / (t.formConductor:ℕ)
lemma conductorRatio_mul_formConductor (t:AdmissibleTuple) :
    t.conductorRatio*(t.formConductor:ℕ)=(t.triple.gridConductor:ℕ) :=
  Nat.div_mul_cancel t.formConductor_dvd_gridConductor
lemma conductorRatio_eq_rank_mul (t:AdmissibleTuple) :
    t.conductorRatio=t.triple.rank*t.towerConductorRatio:=by
  refine Nat.eq_of_mul_eq_mul_right t.formConductor.property ?_
  calc t.conductorRatio*(t.formConductor:ℕ)=(t.triple.gridConductor:ℕ) :=
        t.conductorRatio_mul_formConductor
    _=(t.triple.towerConductor:ℕ)*t.triple.rank:=t.triple.gridConductor_eq
    _=t.triple.rank*(t.towerConductorRatio*(t.formConductor:ℕ)):=by
        rw [t.towerConductorRatio_mul_formConductor];ring
    _=t.triple.rank*t.towerConductorRatio*(t.formConductor:ℕ):=by ring
lemma three_lt_d (t:AdmissibleTuple):3 < t.d :=
  t.pair.three_lt_d
public instance (t:AdmissibleTuple):NeZero t.d :=
  ⟨by have:=t.three_lt_d;omega⟩
end AdmissibleTuple
namespace RankOneAdmissibleTriple
public noncomputable def toAdmissibleTriple (T:RankOneAdmissibleTriple):AdmissibleTriple where
  K:=T.K
  tower:=T.tower
  j:=T.j
  m:=1
@[simp]
lemma toAdmissibleTriple_rank (T:RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.rank=T.rank:=by
  change (T.tower.rankGrid T.j 1:ℕ)=1
  rw [T.tower.rankGrid_one T.j]
  rfl
@[simp]
lemma toAdmissibleTriple_dimension (T:RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.dimension=T.dimension :=
  T.tower.dimensionGrid_one T.j
@[simp]
lemma toAdmissibleTriple_towerDimension (T:RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.towerDimension=T.dimension :=
  rfl
@[simp]
lemma toAdmissibleTriple_gridConductor (T:RankOneAdmissibleTriple) :
    T.toAdmissibleTriple.gridConductor=T.towerConductor:=by
  change T.tower.canonicalConductor (T.j*1)=T.tower.canonicalConductor T.j
  rw [mul_one]
lemma isAssociatedPair_iff (T:RankOneAdmissibleTriple) (p:AdmissiblePair) :
    T.toAdmissibleTriple.IsAssociatedPair p <-> T.IsAssociatedPair p:=by
  unfold AdmissibleTriple.IsAssociatedPair RankOneAdmissibleTriple.IsAssociatedPair
  rw [toAdmissibleTriple_dimension,toAdmissibleTriple_rank]
end RankOneAdmissibleTriple
namespace RankOneAdmissibleTuple
public noncomputable def toAdmissibleTuple (t:RankOneAdmissibleTuple):AdmissibleTuple where
  triple:=t.triple.toAdmissibleTriple
  pair:=t.pair
  Q:=t.Q
  associated:=(t.triple.isAssociatedPair_iff t.pair).2 t.associated
  form_admissible:=t.form_admissible
  formConductor:=t.formConductor
  formConductor_spec:=t.formConductor_spec
  formConductor_dvd:=t.formConductor_dvd
@[simp]
lemma toAdmissibleTuple_d (t:RankOneAdmissibleTuple):t.toAdmissibleTuple.d=t.d :=
  rfl
@[simp]
lemma toAdmissibleTuple_Q (t:RankOneAdmissibleTuple):t.toAdmissibleTuple.Q=t.Q :=
  rfl
@[simp]
lemma toAdmissibleTuple_conductorRatio (t:RankOneAdmissibleTuple) :
    t.toAdmissibleTuple.conductorRatio =
      (t.triple.towerConductor:ℕ) / (t.formConductor:ℕ):=by
  change ((t.triple.toAdmissibleTriple.gridConductor:ℕ)) / ((t.formConductor:ℕ))=_
  rw [RankOneAdmissibleTriple.toAdmissibleTriple_gridConductor]
public noncomputable abbrev conductorRatio (t:RankOneAdmissibleTuple):ℕ :=
  (t.triple.towerConductor:ℕ) / (t.formConductor:ℕ)
lemma conductorRatio_mul_formConductor (t:RankOneAdmissibleTuple) :
    t.conductorRatio*(t.formConductor:ℕ)=(t.triple.towerConductor:ℕ) :=
  by
    have h:=t.toAdmissibleTuple.conductorRatio_mul_formConductor
    change t.toAdmissibleTuple.conductorRatio*(t.formConductor:ℕ) =
      (t.triple.toAdmissibleTriple.gridConductor:ℕ) at h
    simpa using h
lemma conductorRatio_eq_one_iff (t:RankOneAdmissibleTuple) :
    t.conductorRatio=1 <-> (t.formConductor:ℕ)=(t.triple.towerConductor:ℕ):=by
  constructor
  · intro h
    have:=t.conductorRatio_mul_formConductor
    rwa [h,one_mul] at this
  · intro h
    change (t.triple.towerConductor:ℕ) / (t.formConductor:ℕ)=1
    rw [h]
    exact Nat.div_self t.triple.towerConductor.property
end RankOneAdmissibleTuple
end SIC
end
end
section -- SICs.Analysis.Irrational
namespace SIC
theorem ratCast_eq_zero_of_irrational_mul {τ:ℝ} (hτ:Irrational τ) {a b:ℚ}
    (h:(a:ℝ)*τ=(b:ℝ)):a=0 /\ b=0:=by
  have ha:a=0:=by
    by_contra ha
    exact (irrational_ratCast_mul_iff.mpr ⟨ha,hτ⟩) ⟨b,h.symm⟩
  exact ⟨ha,by simpa [ha] using h.symm⟩
lemma intCast_add_intCast_mul_eq_iff_of_irrational (τ:ℝ) (hirr:Irrational τ)
    (m n m' n':ℤ) :
    (m:ℂ)+(n:ℂ)*τ=(m':ℂ)+(n':ℂ)*τ <-> m=m' /\ n=n':=by
  constructor
  · intro h
    have hreal:(m:ℝ)+(n:ℝ)*τ=(m':ℝ)+(n':ℝ)*τ:=by
      simpa using congrArg Complex.re h
    have hrel:(((n - n':ℤ):ℚ):ℝ)*τ=(((m' - m:ℤ):ℚ):ℝ):=by
      push_cast
      linear_combination hreal
    have hn:n=n':=by
      have h:=(ratCast_eq_zero_of_irrational_mul hirr hrel).1
      exact sub_eq_zero.mp (by exact_mod_cast h)
    subst n'
    have hm:(m:ℝ)=(m':ℝ):=by nlinarith [hreal]
    exact ⟨by exact_mod_cast hm,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl
end SIC
end
section -- SICs.SL2Z.Basic
open ModularGroup
open scoped MatrixGroups
namespace SIC
theorem det_fin_two_cast_eq_one {R:Type*} [Ring R] (M:SL(2,ℤ)) :
    (M 0 0:R)*M 1 1 - M 0 1*M 1 0=1:=by
  have h:=congrArg (Int.cast:ℤ -> R) M.2
  rw [Matrix.det_fin_two] at h
  push_cast at h
  exact h
theorem gl_det_eq_one_or_neg_one (M:GL (Fin 2) ℤ) :
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1 \/
      (M:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=-1 :=
  Int.isUnit_iff.mp (Matrix.GeneralLinearGroup.det M).isUnit
theorem eq_T_zpow_of_lowerLeft_eq_zero (M:SL(2,ℤ)) (h0:M 1 0=0) (ha:0 < M 0 0) :
    M=T ^ (M 0 1):=by
  have hdet:(M:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1:=M.2
  rw [Matrix.det_fin_two,h0,mul_zero,sub_zero] at hdet
  have h1:M 0 0=1:=by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
    · exact h
    · omega
  have h11:M 1 1=1:=by rw [h1] at hdet;linarith
  ext i j
  simp only [coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp_all
private theorem mul_inv_bottom_row_of_row_one_eq {M N:SL(2,ℤ)} (h:M 1=N 1) :
    (M*N⁻¹) 1 0=0 /\ (M*N⁻¹) 1 1=1:=by
  have h10:M 1 0=N 1 0:=congrFun h 0
  have h11:M 1 1=N 1 1:=congrFun h 1
  have hinv00:(N⁻¹) 0 0=N 1 1:=by
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    rfl
  have hinv10:(N⁻¹) 1 0=-N 1 0:=by
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    rfl
  have hinv01:(N⁻¹) 0 1=-N 0 1:=by
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    rfl
  have hinv11:(N⁻¹) 1 1=N 0 0:=by
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    rfl
  constructor
  · rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hinv00,hinv10,h10,h11]
    ring
  · rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hinv01,hinv11,h10,h11]
    have hdet:=Matrix.SpecialLinearGroup.det_coe N
    rw [Matrix.det_fin_two] at hdet
    nlinarith
theorem exists_T_zpow_mul_eq_of_row_one_eq {M N:SL(2,ℤ)} (h:M 1=N 1) :
    ∃ k:ℤ,M=T ^ k*N:=by
  obtain ⟨hP10,hP11⟩:=mul_inv_bottom_row_of_row_one_eq h
  have hP00:(M*N⁻¹) 0 0=1:=by
    have hdet:=Matrix.SpecialLinearGroup.det_coe (M*N⁻¹)
    rw [Matrix.det_fin_two,hP10,hP11] at hdet
    simpa using hdet
  let k:ℤ:=(M*N⁻¹) 0 1
  have hP:M*N⁻¹=T ^ k :=
    eq_T_zpow_of_lowerLeft_eq_zero (M*N⁻¹) hP10 (by rw [hP00];decide)
  exact ⟨k,eq_mul_of_mul_inv_eq hP⟩
namespace SL2Z
lemma gamma_mem_iff_modEq {d:ℕ} {M:SL(2,ℤ)} :
    M ∈ CongruenceSubgroup.Gamma d <->
      ∀ i j,M i j ≡ (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j [ZMOD (d:ℤ)]:=by
  rw [CongruenceSubgroup.Gamma_mem',Matrix.SpecialLinearGroup.ext_iff]
  constructor
  · intro h i j
    apply (ZMod.intCast_eq_intCast_iff (M i j)
      ((1:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j) d).mp
    simpa [SL_reduction_mod_hom_val,Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply] using h i j
  · intro h i j
    have hij:=(ZMod.intCast_eq_intCast_iff (M i j)
      ((1:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j) d).mpr (h i j)
    simpa [SL_reduction_mod_hom_val,Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply] using hij
@[simp]
lemma lowerLeft_inv (M:SL(2,ℤ)) :
    (M⁻¹) 1 0=-M 1 0:=by
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  rfl
lemma sq_eq_trace_smul_sub_one (M:SL(2,ℤ)) :
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ 2 =
      Matrix.trace (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) • (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1:=by
  have h:=Matrix.aeval_self_charpoly (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
  rw [Matrix.charpoly_fin_two,M.2] at h
  simp only [map_add,map_sub,map_mul,map_pow,Polynomial.aeval_X,
    Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,
    Matrix.one_mul,one_smul] at h
  rw [sub_add_eq_add_sub,sub_eq_zero] at h
  exact eq_sub_of_add_eq h
lemma inv_eq_trace_smul_sub (M:SL(2,ℤ)) :
    ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      Matrix.trace (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) - (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  change (M:Matrix (Fin (2)) (Fin (2)) (ℤ)).adjugate=_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.intCast_apply,
      Matrix.sub_apply]
lemma pow_succ_eq_smul_sub_smul (M:SL(2,ℤ)) {r:ℕ -> ℤ} (h0:r 0=0) (h1:r 1=1)
    (hrec:∀ n,r (n+2) =
      Matrix.trace (M:Matrix (Fin (2)) (Fin (2)) (ℤ))*r (n+1) - r n) (n:ℕ) :
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ (n+1) =
      r (n+1) • (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - r n • 1:=by
  induction n with
  | zero => simp [h0,h1]
  | succ n ih =>
      rw [pow_succ,ih,sub_mul,smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,<- pow_two,
        sq_eq_trace_smul_sub_one,hrec n]
      module
end SL2Z
end SIC
end
section -- SICs.SL2Z.FractionalLinear
open ModularGroup
open scoped MatrixGroups
namespace SIC
section DivisionRing
variable {K L:Type*} [DivisionRing K] [DivisionRing L]
public def flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:K):K :=
  ((M 0 0:K)*τ+(M 0 1:K)) / ((M 1 0:K)*τ+(M 1 1:K))
public def fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:K):K :=
  (M 1 0:K)*τ+(M 1 1:K)
theorem map_fltDenominator (f:K →+* L) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:K) :
    f (fltDenominator M τ)=fltDenominator M (f τ):=by
  simp [fltDenominator]
theorem map_flt (f:K →+* L) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:K) :
    f (flt M τ)=flt M (f τ):=by
  simp [flt]
theorem flt_upperTriangular (a b d:ℤ) (x:K) :
    flt !![a,b;0,d] x=((a:K)*x+b) / d:=by
  simp [flt]
theorem fltDenominator_upperTriangular (a b d:ℤ) (x:K) :
    fltDenominator !![a,b;0,d] x=d:=by
  simp [fltDenominator]
end DivisionRing
@[simp]
lemma ofReal_fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℝ) :
    ((fltDenominator M τ:ℝ):ℂ)=fltDenominator M (τ:ℂ) :=
  map_fltDenominator Complex.ofRealHom M τ
@[simp]
lemma ofReal_flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℝ) :
    ((flt M τ:ℝ):ℂ)=flt M (τ:ℂ) :=
  map_flt Complex.ofRealHom M τ
theorem fltDenominator_tendsto {ι:Type*} {l:Filter ι} (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
    {f:ι -> ℂ} {τ:ℂ} (h:Filter.Tendsto f l (nhds τ)) :
    Filter.Tendsto (fun n => fltDenominator M (f n)) l (nhds (fltDenominator M τ)):=by
  unfold fltDenominator
  exact (tendsto_const_nhds.mul h).add tendsto_const_nhds
theorem flt_tendsto {ι:Type*} {l:Filter ι} (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
    {f:ι -> ℂ} {τ:ℂ} (h:Filter.Tendsto f l (nhds τ)) (hden:fltDenominator M τ ≠ 0) :
    Filter.Tendsto (fun n => flt M (f n)) l (nhds (flt M τ)):=by
  unfold flt
  exact ((tendsto_const_nhds.mul h).add tendsto_const_nhds).div
    (fltDenominator_tendsto M h) hden
theorem fltDenominator_ne_zero_of_irrational_of_det {τ:ℝ} (hτ:Irrational τ)
    {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hM:M.det ≠ 0):fltDenominator M τ ≠ 0:=by
  intro h
  obtain ⟨hc,hd⟩:=ratCast_eq_zero_of_irrational_mul (a:=(M 1 0:ℚ))
    (b:=-(M 1 1:ℚ)) hτ
    (by unfold fltDenominator at h;push_cast;linarith)
  have hc':M 1 0=0:=by exact_mod_cast hc
  have hd':M 1 1=0:=by
    have:((M 1 1:ℤ):ℚ)=0:=by linarith [hd]
    exact_mod_cast this
  apply hM
  rw [Matrix.det_fin_two,hc',hd']
  ring
theorem Irrational.flt_of_det_ne_zero {τ:ℝ} (hτ:Irrational τ)
    {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hM:M.det ≠ 0):Irrational (SIC.flt M τ):=by
  have hden:=fltDenominator_ne_zero_of_irrational_of_det hτ hM
  unfold SIC.flt
  rintro ⟨q,hq⟩
  have hden':(M 1 0:ℝ)*τ+(M 1 1:ℝ) ≠ 0:=hden
  rw [eq_div_iff hden'] at hq
  obtain ⟨ha,hb⟩:=ratCast_eq_zero_of_irrational_mul
    (a:=(M 0 0:ℚ) - q*(M 1 0:ℚ))
    (b:=q*(M 1 1:ℚ) - (M 0 1:ℚ)) hτ (by push_cast;linear_combination -hq)
  apply hM
  have hzero:((M.det:ℤ):ℚ)=0:=by
    rw [Matrix.det_fin_two]
    push_cast
    linear_combination (M 1 1:ℚ)*ha+(M 1 0:ℚ)*hb
  exact_mod_cast hzero
theorem fltDenominator_ne_zero_of_irrational {τ:ℝ} (hτ:Irrational τ)
    (M:SL(2,ℤ)):fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 :=
  fltDenominator_ne_zero_of_irrational_of_det hτ (by simp [M.2])
theorem Irrational.flt {τ:ℝ} (hτ:Irrational τ) (M:SL(2,ℤ)) :
    Irrational (SIC.flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :=
  Irrational.flt_of_det_ne_zero hτ (by simp [M.2])
section Field
variable {K:Type*} [Field K]
lemma flt_inv_flt (M:SL(2,ℤ)) (τ:K)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    flt ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)=τ:=by
  have hdet':(M.1 0 0:K)*M.1 1 1 - M.1 0 1*M.1 1 0=1 :=
    det_fin_two_cast_eq_one M
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl M]
  simp only [flt,fltDenominator] at hτ ⊢
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hτ2:τ*(M.1 1 0:K)+(M.1 1 1:K) ≠ 0:=by rw [mul_comm];exact hτ
  field_simp [hτ2]
  refine (div_eq_iff ?_).mpr ?_
  · push_cast
    have hone:(M.1 0 0:K)*τ*(-M.1 1 0)+M.1 0 1*(-M.1 1 0) +
        M.1 0 0*(τ*M.1 1 0+M.1 1 1)=1:=by linear_combination hdet'
    rw [show (M.1 0 0:K)*τ*(-M.1 1 0)+M.1 0 1*(-M.1 1 0) +
        M.1 0 0*(τ*M.1 1 0+M.1 1 1)=(M.1 0 0*τ+M.1 0 1)*(-M.1 1 0) +
        M.1 0 0*(τ*M.1 1 0+M.1 1 1) from by ring] at hone
    rw [hone]
    norm_num
  · push_cast
    ring
lemma flt_inv_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    flt ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ:=by
  have h:=flt_inv_flt M τ hτ
  rwa [hfix] at h
theorem fltDenominator_mul (A B:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:K)
    (hB:fltDenominator B τ ≠ 0) :
    fltDenominator (A*B) τ=fltDenominator A (flt B τ)*fltDenominator B τ:=by
  unfold fltDenominator flt at *
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  push_cast
  field_simp
  ring
theorem flt_mul (A B:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:K) (hB:fltDenominator B τ ≠ 0) :
    flt (A*B) τ=flt A (flt B τ):=by
  unfold flt fltDenominator at *
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at *
  push_cast at *
  field_simp
  ring
theorem fltDenominator_of_mul_eq_of_flt_eq_self {A A' R:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    (hconj:A'*R=R*A) {β:ℝ} (hjR:fltDenominator R β ≠ 0)
    (hjA:fltDenominator A β ≠ 0) (hfix:flt A β=β) :
    fltDenominator A' (flt R β)=fltDenominator A β:=by
  have h1:=fltDenominator_mul A' R β hjR
  have h2:=fltDenominator_mul R A β hjA
  rw [hfix] at h2
  rw [hconj,h2,mul_comm] at h1
  exact mul_right_cancel₀ hjR h1.symm
theorem flt_of_mul_eq_of_flt_eq_self {A A' R:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    (hconj:A'*R=R*A) {β:ℝ} (hjR:fltDenominator R β ≠ 0)
    (hjA:fltDenominator A β ≠ 0) (hfix:flt A β=β) :
    flt A' (flt R β)=flt R β:=by
  rw [<- flt_mul A' R β hjR,hconj,
    flt_mul R A β hjA,hfix]
lemma fltDenominator_inv_flt (M:SL(2,ℤ)) (τ:K)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    fltDenominator ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))
        (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) *
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=1:=by
  have h:=fltDenominator_mul
    ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ hτ
  rw [<- Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one] at h
  simpa [fltDenominator] using h.symm
theorem inv_fltDenominator_eq (M:SL(2,ℤ)) (τ:K)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    (fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)⁻¹ =
      (M 0 0:K) - (M 1 0:K)*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  have h:=fltDenominator_inv_flt M τ hτ
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl M] at h
  simp only [fltDenominator,Matrix.cons_val_one,Matrix.cons_val_zero] at h
  push_cast at h
  have h':((M 0 0:K) - (M 1 0:K)*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) *
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=1:=by
    convert (postTransparency:=.default) h using 1
    simp only [fltDenominator]
    ring
  exact (eq_inv_of_mul_eq_one_left h').symm
theorem div_fltDenominator_eq (M:SL(2,ℤ)) (τ:K)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    τ / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      (M 1 1:K)*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - (M 0 1:K):=by
  have hdet:(M.1 0 0:K)*M.1 1 1 - M.1 0 1*M.1 1 0=1 :=
    det_fin_two_cast_eq_one M
  simp only [flt,fltDenominator] at hτ ⊢
  apply (div_eq_iff hτ).2
  have hτ':τ*(M.1 1 0:K)+(M.1 1 1:K) ≠ 0:=by
    rw [mul_comm]
    exact hτ
  field_simp [hτ']
  linear_combination -τ*hdet
theorem intCast_add_intCast_mul_div_fltDenominator (M:SL(2,ℤ)) (τ:K)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) (m n:ℤ) :
    ((m:K)+n*τ) / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      ((m*M 0 0 - n*M 0 1:ℤ):K) +
        ((n*M 1 1 - m*M 1 0:ℤ):K)*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  calc
    _=(m:K)*(fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)⁻¹ +
          n*(τ / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by ring
    _=_:=by
      rw [inv_fltDenominator_eq M τ hτ,div_fltDenominator_eq M τ hτ]
      push_cast
      ring
theorem fltDenominator_mul_intCast_add_intCast_mul (M:SL(2,ℤ)) (τ:K)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) (m n:ℤ) :
    fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*((m:K)+n*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) =
      ((m*M 1 1+n*M 0 1:ℤ):K)+((m*M 1 0+n*M 0 0:ℤ):K)*τ:=by
  have hnum:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      (M 0 0:K)*τ+(M 0 1:K):=by
    simp only [flt,fltDenominator] at hτ ⊢
    field_simp [hτ]
  calc
    _=(m:K)*fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
          n*(fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
            flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by ring
    _=_:=by
      rw [hnum]
      simp only [fltDenominator]
      push_cast
      ring
theorem fltDenominator_im (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) :
    (fltDenominator M τ).im=(M 1 0:ℝ)*τ.im:=by
  simp [fltDenominator,Complex.mul_im]
theorem flt_im (M:SL(2,ℤ)) (τ:ℂ) :
    (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ).im =
      τ.im / Complex.normSq (fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by
  have hdet:(M 0 0:ℝ)*(M 1 1:ℝ) - (M 0 1:ℝ)*(M 1 0:ℝ)=1:=by
    have h:=M.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  simp only [flt,fltDenominator] at *
  rw [Complex.div_im,div_sub_div_same]
  congr 1
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im]
  linear_combination τ.im*hdet
theorem fltDenominator_ne_zero_of_im_ne_zero (M:SL(2,ℤ)) {τ:ℂ} (hτ:τ.im ≠ 0) :
    fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=by
  intro h
  have him:(M 1 0:ℝ)*τ.im=0:=by
    have:=congrArg Complex.im h
    simpa [fltDenominator] using this
  have hc:M 1 0=0:=by
    rcases mul_eq_zero.mp him with h' | h'
    · exact_mod_cast h'
    · exact absurd h' hτ
  have hd:M 1 1=0:=by
    rw [fltDenominator,hc] at h
    exact_mod_cast (by simpa using h:((M 1 1:ℤ):ℂ)=0)
  have:(0:ℤ)=1:=by rw [<- M.2,Matrix.det_fin_two,hc,hd];ring
  exact absurd this (by decide)
theorem flt_im_pos (M:SL(2,ℤ)) {τ:ℂ} (hτ:0 < τ.im) :
    0 < (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ).im:=by
  have hne:=fltDenominator_ne_zero_of_im_ne_zero M hτ.ne'
  rw [flt_im M]
  exact div_pos hτ (Complex.normSq_pos.mpr hne)
@[simp]
theorem fltDenominator_one (τ:K) :
    fltDenominator (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=1:=by
  simp [fltDenominator]
@[simp]
theorem flt_one (τ:K):flt (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ:=by
  simp [flt]
theorem fltDenominator_pow_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) (k:ℕ) :
    fltDenominator ((M ^ k:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ^ k:=by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,Matrix.SpecialLinearGroup.coe_mul,fltDenominator_mul _ _ τ hden,hfix,
        ih,pow_succ]
theorem flt_pow_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) (k:ℕ) :
    flt ((M ^ k:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ:=by
  induction k with
  | zero => simp [flt]
  | succ n ih =>
      rw [pow_succ,Matrix.SpecialLinearGroup.coe_mul,flt_mul _ _ τ hden,hfix,ih]
theorem flt_mul_of_flt_eq_self {M N:Matrix (Fin (2)) (Fin (2)) (ℤ)} {τ:K}
    (hM:flt M τ=τ) (hN:flt N τ=τ) (hNden:fltDenominator N τ ≠ 0):flt (M*N) τ=τ:=by
  rw [flt_mul _ _ τ hNden,hN,hM]
theorem fltDenominator_mul_of_flt_eq_self {M N:Matrix (Fin (2)) (Fin (2)) (ℤ)} {τ:K}
    (hN:flt N τ=τ) (hNden:fltDenominator N τ ≠ 0) :
    fltDenominator (M*N) τ=fltDenominator M τ*fltDenominator N τ:=by
  rw [fltDenominator_mul _ _ τ hNden,hN]
theorem fltDenominator_inv_mul_self_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    fltDenominator ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=1:=by
  simpa only [hfix] using fltDenominator_inv_flt M τ hden
theorem fltDenominator_zpow_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) (k:ℤ) :
    fltDenominator ((M ^ k:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ^ k:=by
  obtain ⟨n,rfl | rfl⟩:=Int.eq_nat_or_neg k
  · rw [zpow_natCast,zpow_natCast]
    exact fltDenominator_pow_of_flt_eq_self hden hfix n
  · have hpowfix:=flt_pow_of_flt_eq_self hden hfix n
    have hpowden:=fltDenominator_pow_of_flt_eq_self hden hfix n
    have hpowden_ne :
        fltDenominator ((M ^ n:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=by
      rw [hpowden]
      exact pow_ne_zero n hden
    have hinv:=fltDenominator_inv_mul_self_of_flt_eq_self hpowden_ne hpowfix
    rw [zpow_neg,zpow_natCast]
    change fltDenominator
        (((M ^ n)⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ^ (-(n:ℤ))
    rw [zpow_neg,zpow_natCast]
    rw [hpowden] at hinv
    exact eq_inv_of_mul_eq_one_left hinv
theorem flt_zpow_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) (k:ℤ) :
    flt ((M ^ k:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ:=by
  obtain ⟨n,rfl | rfl⟩:=Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    exact flt_pow_of_flt_eq_self hden hfix n
  · have hpowfix:=flt_pow_of_flt_eq_self hden hfix n
    have hpowden:=fltDenominator_pow_of_flt_eq_self hden hfix n
    have hpowden_ne :
        fltDenominator ((M ^ n:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=by
      rw [hpowden]
      exact pow_ne_zero n hden
    rw [zpow_neg,zpow_natCast]
    exact flt_inv_of_flt_eq_self hpowden_ne hpowfix
theorem flt_ne_zero_of_irrational {τ:ℝ} (hτ:Irrational τ)
    (M:SL(2,ℤ)):flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 :=
  (Irrational.flt hτ M).ne_zero
theorem flt_T_zpow (r:ℤ) (x:K) :
    flt ((T ^ r:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) x=x+r:=by
  unfold flt
  rw [coe_T_zpow]
  norm_num
@[simp]
theorem fltDenominator_T_zpow (r:ℤ) (x:K) :
    fltDenominator ((T ^ r:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) x=1:=by
  unfold fltDenominator
  rw [coe_T_zpow]
  norm_num
theorem flt_S (y:K):flt ((S:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) y=-1 / y:=by
  unfold flt
  rw [coe_S]
  norm_num
theorem fltDenominator_S (y:K) :
    fltDenominator ((S:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) y=y:=by
  unfold fltDenominator
  rw [coe_S]
  norm_num
theorem flt_sub_flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (x τ:K)
    (hx:fltDenominator M x ≠ 0) (hτ:fltDenominator M τ ≠ 0) :
    flt M x - flt M τ =
      (M.det:K)*(x - τ) / (fltDenominator M x*fltDenominator M τ):=by
  unfold flt fltDenominator at *
  rw [div_sub_div _ _ hx hτ,Matrix.det_fin_two]
  push_cast
  congr 1
  ring
theorem topLeft_div_lowerLeft_sub_flt (M:SL(2,ℤ)) (τ:K)
    (hc:(M 1 0:K) ≠ 0)
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    (M 0 0:K) / (M 1 0:K) - flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      1 / ((M 1 0:K)*fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by
  have hdet':(M 0 0:K)*(M 1 1:K) - (M 0 1:K)*(M 1 0:K)=1 :=
    det_fin_two_cast_eq_one M
  unfold flt fltDenominator at *
  field_simp
  linear_combination hdet'
lemma fltDenominator_add_inv_of_flt_eq_self {M:SL(2,ℤ)} {τ:K}
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hj0:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
        (fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)⁻¹=((M 0 0+M 1 1:ℤ):K):=by
  have hjval:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      (M 1 0:K)*τ+(M 1 1:K):=rfl
  have hnum:(M 0 0:K)*τ+(M 0 1:K) =
      τ*fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    have h:((M 0 0:K)*τ+(M 0 1:K)) /
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ:=hfix
    rw [div_eq_iff hj0] at h
    exact h
  have hdet:(M 0 0:K)*(M 1 1:K) - (M 0 1:K)*(M 1 0:K)=1 :=
    det_fin_two_cast_eq_one M
  have hquad:((M 0 0:K)+(M 1 1:K)) *
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ^ 2+1:=by
    rw [hjval] at hnum ⊢
    linear_combination hdet+(M 1 0:K)*hnum
  push_cast
  field_simp
  linear_combination -hquad
lemma trace_pos_of_flt_eq_self {M:SL(2,ℤ)} {τ:ℝ}
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    0 < M 0 0+M 1 1:=by
  have h:=fltDenominator_add_inv_of_flt_eq_self hfix hjac.ne'
  have hpos:(0:ℝ) < ((M 0 0+M 1 1:ℤ):ℝ):=by
    rw [<- h]
    positivity
  exact_mod_cast hpos
theorem diag_eq_one_of_lowerLeft_eq_zero {M:SL(2,ℤ)} {τ:ℝ} (hz:M 1 0=0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):M 0 0=1 /\ M 1 1=1:=by
  have hdet:M 0 0*M 1 1=1:=by
    have h:=M.2
    rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at h
    exact h
  have h11:0 < M 1 1:=by
    have h:(0:ℝ) < (M 1 0:ℝ)*τ+(M 1 1:ℝ):=hjac
    rw [hz,Int.cast_zero,zero_mul,zero_add] at h
    exact_mod_cast h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
theorem topLeft_pos_of_lowerLeft_eq_zero {M:SL(2,ℤ)} {τ:ℝ}
    (hdenM:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (hz:M 1 0=0) :
    0 < M 0 0:=by
  rw [(diag_eq_one_of_lowerLeft_eq_zero hz hdenM).1]
  exact one_pos
theorem fltDenominator_eq_one_of_lowerLeft_eq_zero {M:SL(2,ℤ)} {τ:ℝ} (hz:M 1 0=0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=1:=by
  change (M 1 0:ℝ)*τ+(M 1 1:ℝ)=1
  rw [hz,(diag_eq_one_of_lowerLeft_eq_zero hz hjac).2]
  norm_num
theorem flt_eq_add_of_lowerLeft_eq_zero {M:SL(2,ℤ)} {τ:ℝ} (hz:M 1 0=0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ+(M 0 1:ℝ):=by
  obtain ⟨h00,h11⟩:=diag_eq_one_of_lowerLeft_eq_zero hz hjac
  change ((M 0 0:ℝ)*τ+(M 0 1:ℝ)) / ((M 1 0:ℝ)*τ+(M 1 1:ℝ))=τ+(M 0 1:ℝ)
  rw [hz,h00,h11]
  push_cast
  ring
end Field
end SIC
end
section -- SICs.Quadratic.FormActions
noncomputable section
open scoped MatrixGroups
namespace SIC.BinaryQF
public def gl2zAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (Q:BinaryQF):BinaryQF :=
  let detM:=M.det
  let α:=M 0 0
  let β:=M 0 1
  let γ:=M 1 0
  let δ:=M 1 1
  { a:=detM*(Q.a*α ^ 2+Q.b*α*γ+Q.c*γ ^ 2)
    b:=detM*(2*Q.a*α*β+Q.b*(α*δ+β*γ)+2*Q.c*γ*δ)
    c:=detM*(Q.a*β ^ 2+Q.b*β*δ+Q.c*δ ^ 2) }
@[simp]
lemma gl2zAction_one (Q:BinaryQF) :
    gl2zAction (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q=Q:=by
  change BinaryQF.mk _ _ _=BinaryQF.mk _ _ _
  congr 1 <;> simp
lemma gl2zAction_mul (M N:Matrix (Fin (2)) (Fin (2)) (ℤ)) (Q:BinaryQF) :
    gl2zAction (M*N) Q=gl2zAction N (gl2zAction M Q):=by
  apply toQuadraticForm_injective
  apply QuadraticMap.ext
  intro v
  simp only [toQuadraticForm_apply]
  simp [gl2zAction,eval,Matrix.mul_apply,Matrix.det_mul,Fin.sum_univ_two]
  ring
lemma mul_twiceSQ_gl2zAction
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (Q:BinaryQF) :
    M*(gl2zAction M Q).twiceSQ=M.det ^ 2 • (Q.twiceSQ*M):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twiceSQ,gl2zAction,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.det_fin_two,Matrix.vecMul,dotProduct] <;> ring
instance:MulAction (GL (Fin 2) ℤ)ᵐᵒᵖ BinaryQF where
  smul M Q:=gl2zAction (M.unop:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q
  one_smul Q:=gl2zAction_one Q
  mul_smul M N Q:=by
    change gl2zAction (((M*N).unop:GL (Fin 2) ℤ):Matrix (Fin (2)) (Fin (2)) (ℤ)) Q =
      gl2zAction (M.unop:Matrix (Fin (2)) (Fin (2)) (ℤ))
        (gl2zAction (N.unop:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q)
    rw [MulOpposite.unop_mul,Matrix.GeneralLinearGroup.coe_mul]
    exact gl2zAction_mul (N.unop:Matrix (Fin (2)) (Fin (2)) (ℤ))
      (M.unop:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q
private lemma coe_mul_twiceSQ_gl2zAction (M:GL (Fin 2) ℤ) (Q:BinaryQF) :
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ))*(gl2zAction M Q).twiceSQ =
      Q.twiceSQ*(M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  have h:=mul_twiceSQ_gl2zAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q
  rcases gl_det_eq_one_or_neg_one M with hdet | hdet <;> simpa [hdet] using h
public def stabilityGroup (Q:BinaryQF):Subgroup (GL (Fin 2) ℤ) :=
  (MulAction.stabilizer (GL (Fin 2) ℤ)ᵐᵒᵖ Q).unop
@[simp]
lemma mem_stabilityGroup_iff {Q:BinaryQF} {M:GL (Fin 2) ℤ} :
    M ∈ stabilityGroup Q <-> gl2zAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q=Q :=
  Iff.rfl
lemma mem_stabilityGroup_iff_commute_twiceSQ {Q:BinaryQF} {M:GL (Fin 2) ℤ} :
    M ∈ stabilityGroup Q <->
      Commute Q.twiceSQ (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  rw [mem_stabilityGroup_iff]
  constructor
  · intro hfix
    have h:=coe_mul_twiceSQ_gl2zAction M Q
    rw [hfix] at h
    exact h.symm
  · intro hcomm
    apply twiceSQ_injective
    have h:=(coe_mul_twiceSQ_gl2zAction M Q).trans hcomm.eq
    have h':=congrArg
      (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) => (M⁻¹:Matrix (Fin (2)) (Fin (2)) (ℤ))*A) h
    simpa [Matrix.mul_assoc,<- Matrix.GeneralLinearGroup.coe_mul] using h'
public def stabilityGroupSL (Q:BinaryQF):Subgroup SL(2,ℤ) :=
  (stabilityGroup Q).comap Matrix.SpecialLinearGroup.toGL
public def stabilityGroupLevel (Q:BinaryQF) (d:ℕ):Subgroup SL(2,ℤ) :=
  stabilityGroupSL Q ⊓ CongruenceSubgroup.Gamma d
@[simp]
lemma mem_stabilityGroupLevel_iff {d:ℕ} {Q:BinaryQF} {M:SL(2,ℤ)} :
    M ∈ stabilityGroupLevel Q d <->
      gl2zAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) Q=Q /\
        M ∈ CongruenceSubgroup.Gamma d :=
  Iff.rfl
end SIC.BinaryQF
end
end
section -- SICs.Quadratic.FormStabilizers
noncomputable section
open scoped MatrixGroups
namespace SIC.BinaryQF
lemma IsPrimitive.exists_linear_combination {Q:BinaryQF} (hQ:Q.IsPrimitive) :
    ∃ x y z:ℤ,x*Q.a+y*Q.b+z*Q.c=1:=by
  have hab:=Int.gcd_eq_gcd_ab Q.a Q.b
  have habc:=Int.gcd_eq_gcd_ab (Int.gcd Q.a Q.b) Q.c
  rw [show Int.gcd (Int.gcd Q.a Q.b) Q.c=1 from hQ] at habc
  refine ⟨Int.gcdA (Int.gcd Q.a Q.b) Q.c*Int.gcdA Q.a Q.b,
    Int.gcdA (Int.gcd Q.a Q.b) Q.c*Int.gcdB Q.a Q.b,
    Int.gcdB (Int.gcd Q.a Q.b) Q.c,?_⟩
  nth_rw 1 [hab] at habc
  norm_num only [Int.natCast_one] at habc
  linear_combination -habc
private lemma commute_twiceSQ_entries {Q:BinaryQF}
    {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hM:Commute Q.twiceSQ M) :
    Q.a*M 0 1+Q.c*M 1 0=0 /\
      Q.b*M 1 0=Q.a*(M 1 1 - M 0 0) /\
      Q.b*M 0 1=Q.c*(M 0 0 - M 1 1):=by
  have h00:=congrArg (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) ↦ A 0 0) hM.eq
  have h10:=congrArg (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) ↦ A 1 0) hM.eq
  have h01:=congrArg (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) ↦ A 0 1) hM.eq
  simp [twiceSQ,Matrix.mul_apply,Fin.sum_univ_two] at h00 h10 h01
  exact ⟨by linarith,by linarith,by linarith⟩
private lemma IsPrimitive.exists_stabilizer_coordinates {Q:BinaryQF}
    (hQ:Q.IsPrimitive) {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hM:Commute Q.twiceSQ M) :
    ∃ n:ℤ,M 1 0=n*Q.a /\ M 1 1 - M 0 0=n*Q.b /\ M 0 1=-n*Q.c:=by
  obtain ⟨x,y,z,hxyz⟩:=hQ.exists_linear_combination
  obtain ⟨h1,h2,h3⟩:=commute_twiceSQ_entries hM
  refine ⟨x*M 1 0+y*(M 1 1 - M 0 0) - z*M 0 1,?_,?_,?_⟩
  · linear_combination -M 1 0*hxyz+z*h1+y*h2
  · linear_combination -(M 1 1 - M 0 0)*hxyz - x*h2+z*h3
  · linear_combination -M 0 1*hxyz+x*h1+y*h3
lemma IsPrimitive.commute_twiceSQ_iff {Q:BinaryQF} (hQ:Q.IsPrimitive)
    {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} :
    Commute Q.twiceSQ M <->
      ∃ n:ℤ,(2:ℤ) • M=Matrix.trace M • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
        n • Q.twiceSQ:=by
  constructor
  · intro hM
    obtain ⟨n,ha,hb,hc⟩:=hQ.exists_stabilizer_coordinates hM
    refine ⟨n,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>
      simp [twiceSQ,Matrix.trace_fin_two] <;> nlinarith
  · rintro ⟨n,hn⟩
    have hc:Q.twiceSQ*((2:ℤ) • M)=((2:ℤ) • M)*Q.twiceSQ:=by
      rw [hn]
      simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul]
    apply smul_right_injective _ (two_ne_zero:(2:ℤ) ≠ 0)
    simpa only [Matrix.mul_smul,Matrix.smul_mul] using hc
lemma trace_eq_of_twice_eq {Q:BinaryQF} {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {t n:ℤ}
    (hM:(2:ℤ) • M=t • (1:Matrix (Fin (2)) (Fin (2)) (ℤ))+n • Q.twiceSQ) :
    Matrix.trace M=t:=by
  have h00:=congrArg (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) ↦ A 0 0) hM
  have h11:=congrArg (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) ↦ A 1 1) hM
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h00 h11
  simp [twiceSQ] at h00 h11
  rw [Matrix.trace_fin_two]
  omega
end SIC.BinaryQF
end
end
section -- SICs.Admissible.AssociatedStabilizers
noncomputable section
open scoped MatrixGroups
namespace SIC
namespace AdmissibleTuple
public structure IsAssociatedStabilizerPair (t:AdmissibleTuple)
    (A_t Lz:SL(2,ℤ)):Prop where
  twice_Lz_eq :
    (2:ℤ) • (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      ((t.triple.towerDimension:ℤ) - 1) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
        ((t.towerConductorRatio:ℤ)) • t.Q.twiceSQ
  A_eq_Lz_pow:A_t=Lz ^ (2*(t.triple.m:ℕ)+1)
  A_sign:BinaryQF.signMatrix (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ))=t.Q.sign
  A_generates:t.Q.stabilityGroupLevel t.d=Subgroup.zpowers A_t
lemma IsAssociatedStabilizerPair.A_mem_stabilityGroupLevel {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (h:t.IsAssociatedStabilizerPair A_t Lz) :
    A_t ∈ t.Q.stabilityGroupLevel t.d:=by
  rw [h.A_generates]
  exact Subgroup.mem_zpowers A_t
theorem IsAssociatedStabilizerPair.unique {t:AdmissibleTuple}
    {A_t Lz A_t' Lz':SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz)
    (h':t.IsAssociatedStabilizerPair A_t' Lz') :
    A_t=A_t' /\ Lz=Lz':=by
  have hcoe:(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ))=(Lz':Matrix (Fin (2)) (Fin (2)) (ℤ)) :=
    smul_right_injective _ two_ne_zero (h.twice_Lz_eq.trans h'.twice_Lz_eq.symm)
  have hLz:Lz=Lz':=Subtype.ext hcoe
  exact ⟨by rw [h.A_eq_Lz_pow,h'.A_eq_Lz_pow,hLz],hLz⟩
lemma IsAssociatedStabilizerPair.trace_Lz {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    Matrix.trace (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ))=(t.triple.towerDimension:ℤ) - 1 :=
  BinaryQF.trace_eq_of_twice_eq h.twice_Lz_eq
private lemma IsAssociatedStabilizerPair.rankGridInt_rec {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (h:t.IsAssociatedStabilizerPair A_t Lz) (n:ℕ) :
    t.triple.tower.rankGridInt t.triple.j (n+2) =
      Matrix.trace (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) *
        t.triple.tower.rankGridInt t.triple.j (n+1) -
          t.triple.tower.rankGridInt t.triple.j n:=by
  rw [h.trace_Lz]
  change t.triple.tower.rankGridInt t.triple.j (n+2) =
    ((t.triple.tower.canonicalDimension t.triple.j:ℤ) - 1) *
      t.triple.tower.rankGridInt t.triple.j (n+1) -
        t.triple.tower.rankGridInt t.triple.j n
  rw [t.triple.tower.canonicalDimension_coe_int t.triple.j]
  exact t.triple.tower.rankGridInt_add_two t.triple.j n
private lemma IsAssociatedStabilizerPair.pow_succ_eq {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (h:t.IsAssociatedStabilizerPair A_t Lz) (n:ℕ) :
    (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ (n+1) =
      t.triple.tower.rankGridInt t.triple.j (n+1) • (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) -
        t.triple.tower.rankGridInt t.triple.j n • 1:=by
  exact SL2Z.pow_succ_eq_smul_sub_smul Lz
    (t.triple.tower.rankGridInt_zero t.triple.j)
    (t.triple.tower.rankGridInt_one t.triple.j)
    h.rankGridInt_rec n
theorem IsAssociatedStabilizerPair.twice_A_sub_one_eq {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    (2:ℤ) • ((A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) =
      ((t.d:ℤ) ^ 2*((t.triple.towerDimension:ℤ) - 3)) •
          (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
        ((t.d:ℤ) *
            (t.triple.tower.rankGridInt t.triple.j ((t.triple.m:ℕ)+1) -
              t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ)) *
            (t.towerConductorRatio:ℤ)) • t.Q.twiceSQ:=by
  have hcd:(t.triple.towerDimension:ℤ) =
      t.triple.tower.dimensionInt (t.triple.j:ℕ) :=
    t.triple.tower.canonicalDimension_coe_int t.triple.j
  have hd:(t.d:ℤ)=(t.triple.tower.dimensionGrid t.triple.j t.triple.m:ℤ):=by
    rw [t.d_eq_dimension];rfl
  have hA:(A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)+1) •
          (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) -
        t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)) • 1:=by
    rw [h.A_eq_Lz_pow,Matrix.SpecialLinearGroup.coe_pow]
    exact h.pow_succ_eq (2*(t.triple.m:ℕ))
  have hscalar:(t.d:ℤ) ^ 2*((t.triple.towerDimension:ℤ) - 3) =
      ((t.triple.towerDimension:ℤ) - 1) *
          t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)+1) -
        2*t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)) - 2:=by
    rw [hd,hcd]
    exact (t.triple.tower.rankGridInt_scalar_part t.triple.j t.triple.m).symm
  have hvec:(t.d:ℤ) *
      (t.triple.tower.rankGridInt t.triple.j ((t.triple.m:ℕ)+1) -
        t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ)) =
      t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)+1):=by
    rw [hd,t.triple.tower.rankGridInt_two_mul_add_one_eq_mul_dimensionGrid t.triple.j t.triple.m]
    ring
  rw [hscalar,hvec,hA]
  have hkey:(2:ℤ) •
      (t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)+1) •
          (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) -
        t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)) • 1 - 1) =
      t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ)+1) •
          ((2:ℤ) • (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ))) -
        (2*t.triple.tower.rankGridInt t.triple.j (2*(t.triple.m:ℕ))+2) •
          (1:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
    module
  rw [hkey,h.twice_Lz_eq]
  module
lemma IsAssociatedStabilizerPair.trace_A {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    Matrix.trace (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      (t.d:ℤ) ^ 2*((t.triple.towerDimension:ℤ) - 3)+2:=by
  have h00:=congrFun (congrFun h.twice_A_sub_one_eq 0) 0
  have h11:=congrFun (congrFun h.twice_A_sub_one_eq 1) 1
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul] at h00 h11
  simp [BinaryQF.twiceSQ] at h00 h11
  simp only [Matrix.trace_fin_two]
  linarith
lemma IsAssociatedStabilizerPair.trace_A_add_two {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    Matrix.trace (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ))+2 =
      ((t.d:ℤ) - 2*t.r) ^ 2*((t.triple.towerDimension:ℤ)+1):=by
  have heq:=t.pair.equation_int
  rw [t.pair_n_eq] at heq
  push_cast at heq
  rw [h.trace_A]
  linear_combination 4*heq
theorem IsAssociatedStabilizerPair.Lz_inv_eq {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    ((Lz⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      ((t.triple.towerDimension:ℤ) - 1) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) - (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  rw [<- h.trace_Lz]
  exact SL2Z.inv_eq_trace_smul_sub Lz
private lemma IsAssociatedStabilizerPair.pow_mul_sub_one {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (h:t.IsAssociatedStabilizerPair A_t Lz) (k:ℕ) :
    (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ (k+1)*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) =
      (t.triple.tower.rankGridInt t.triple.j (k+2) -
        t.triple.tower.rankGridInt t.triple.j (k+1)) • (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) -
      (t.triple.tower.rankGridInt t.triple.j (k+1) -
        t.triple.tower.rankGridInt t.triple.j k) • 1:=by
  let r:ℕ -> ℤ:=t.triple.tower.rankGridInt t.triple.j
  let M:Matrix (Fin (2)) (Fin (2)) (ℤ):=Lz
  change M ^ (k+1)*(M - 1) =
    (r (k+2) - r (k+1)) • M - (r (k+1) - r k) • 1
  have hrec:r (k+2)=Matrix.trace M*r (k+1) - r k :=
    h.rankGridInt_rec k
  rw [show M ^ (k+1)=r (k+1) • M - r k • 1 from h.pow_succ_eq k]
  have hsq:M ^ 2=Matrix.trace M • M - 1:=SL2Z.sq_eq_trace_smul_sub_one Lz
  calc
    (r (k+1) • M - r k • 1)*(M - 1) =
        r (k+1) • M ^ 2 - (r (k+1)+r k) • M+r k • 1:=by
          rw [sub_mul,mul_sub,mul_sub]
          simp only [smul_mul_assoc,Matrix.one_mul,Matrix.mul_one,<- pow_two,one_pow]
          module
    _=(r (k+2) - r (k+1)) • M - (r (k+1) - r k) • 1:=by
      rw [hsq,hrec]
      module
theorem IsAssociatedStabilizerPair.A_sub_one_eq {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1 =
      (t.d:ℤ) • ((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ (t.triple.m:ℕ)*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1)):=by
  let T:=t.triple.tower
  let j:=t.triple.j
  let m:ℕ:=t.triple.m
  let r:ℕ -> ℤ:=T.rankGridInt j
  let M:Matrix (Fin (2)) (Fin (2)) (ℤ):=Lz
  let d:ℤ:=t.d
  obtain ⟨k,hk⟩:∃ k:ℕ,m=k+1 :=
    ⟨m - 1,by dsimp [m];have:=t.triple.m.pos;omega⟩
  have hcoef1:r (2*m+1)=d*(r (m+1) - r m):=by
    dsimp [r]
    rw [show d=(T.dimensionGrid j t.triple.m:ℤ) by
      dsimp [d,T,j];rw [t.d_eq_dimension];rfl,
      T.rankGridInt_two_mul_add_one_eq_mul_dimensionGrid j t.triple.m]
    ring
  have hcoef2:r (2*m)+1=d*(r m - r (m - 1)):=by
    simpa only [r,d,m,T,j,t.d_eq_dimension,AdmissibleTriple.dimension] using
      T.rankGridInt_even_add_one_eq j t.triple.m
  have hA:(A_t:Matrix (Fin (2)) (Fin (2)) (ℤ))=r (2*m+1) • M - r (2*m) • 1:=by
    rw [h.A_eq_Lz_pow,Matrix.SpecialLinearGroup.coe_pow]
    exact h.pow_succ_eq (2*m)
  change (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1=d • (M ^ m*(M - 1))
  rw [hA,hk]
  rw [h.pow_mul_sub_one k]
  have hcoef2':r (2*(k+1))=d*(r (k+1) - r k) - 1:=by
    rw [hk] at hcoef2
    simp only [Nat.add_sub_cancel] at hcoef2
    omega
  rw [hk] at hcoef1
  rw [hcoef1,hcoef2']
  module
theorem IsAssociatedStabilizerPair.Lz_pow_m_eq {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
    (h:t.IsAssociatedStabilizerPair A_t Lz) :
    (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ (t.triple.m:ℕ) =
      t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ) • (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) -
        t.triple.tower.rankGridInt t.triple.j ((t.triple.m:ℕ) - 1) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  obtain ⟨k,hk⟩:∃ k:ℕ,(t.triple.m:ℕ)=k+1 :=
    ⟨(t.triple.m:ℕ) - 1,by have:=t.triple.m.pos;omega⟩
  rw [hk]
  simpa [hk] using h.pow_succ_eq k
theorem IsAssociatedStabilizerPair.Lz_pow_m_succ_eq {t:AdmissibleTuple}
    {A_t Lz:SL(2,ℤ)} (h:t.IsAssociatedStabilizerPair A_t Lz) :
    (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ ((t.triple.m:ℕ)+1) =
      ((t.d:ℤ) - (t.r:ℤ)) • (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) -
        (t.r:ℤ) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  have hsq:=SL2Z.sq_eq_trace_smul_sub_one Lz
  rw [h.trace_Lz] at hsq
  calc
    _=((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) ^ (t.triple.m:ℕ))*(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
      rw [pow_succ]
    _=_:=by
      rw [h.Lz_pow_m_eq,sub_mul]
      simp only [smul_mul_assoc,Matrix.one_mul,<- pow_two]
      rw [hsq]
      have hprev:=t.triple.tower.rankGridInt_prev_eq t.triple.j t.triple.m
      rw [<- t.triple.tower.canonicalDimension_coe_int t.triple.j] at hprev
      have hprev':t.triple.tower.rankGridInt t.triple.j ((t.triple.m:ℕ) - 1) =
          (t.triple.towerDimension:ℤ) *
            t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ) - (t.d:ℤ):=by
        rw [t.d_eq_dimension]
        exact hprev
      have hr:t.triple.tower.rankGridInt t.triple.j (t.triple.m:ℕ) =
          (t.r:ℤ):=by
        rw [t.r_eq_rank]
        exact (t.triple.tower.rankGrid_coe_int t.triple.j t.triple.m).symm
      rw [hprev',hr]
      module
end AdmissibleTuple
end SIC
end
end
section -- SICs.Cocycle.Domains
noncomputable section
open scoped MatrixGroups
namespace SIC
public def sfDomain (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):Set ℂ :=
  {τ:ℂ | τ.im ≠ 0 \/ 0 < M.det*(fltDenominator M τ).re}
theorem mem_sfDomain_ofReal_iff (M:SL(2,ℤ)) (τ:ℝ) :
    ((τ:ℝ):ℂ) ∈ sfDomain (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) <->
      0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  simp [sfDomain,<- ofReal_fltDenominator,M.2]
end SIC
end
end
section -- SICs.Admissible.StabilizerDomain
noncomputable section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
namespace AdmissibleTuple
namespace IsAssociatedStabilizerPair
variable {t:AdmissibleTuple} {A_t Lz:SL(2,ℤ)}
private lemma entry_aux (hp:t.IsAssociatedStabilizerPair A_t Lz) (i j:Fin 2) :
    2*(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j =
      ((t.triple.towerDimension:ℤ) - 1)*(if i=j then 1 else 0) +
        (t.towerConductorRatio:ℤ)*t.Q.twiceSQ i j:=by
  have h:=congrFun (congrFun hp.twice_Lz_eq i) j
  simpa only [Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,smul_eq_mul] using h
lemma twice_Lz_lowerLeft (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    2*(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0=2*(t.towerConductorRatio:ℤ)*t.Q.a:=by
  have h:=hp.entry_aux 1 0
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_Lz_lowerRight (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    2*(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1 =
      ((t.triple.towerDimension:ℤ) - 1)+(t.towerConductorRatio:ℤ)*t.Q.b:=by
  have h:=hp.entry_aux 1 1
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_Lz_upperLeft (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    2*(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0 =
      ((t.triple.towerDimension:ℤ) - 1) - (t.towerConductorRatio:ℤ)*t.Q.b:=by
  have h:=hp.entry_aux 0 0
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_Lz_upperRight (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    2*(Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 1=-(2*(t.towerConductorRatio:ℤ)*t.Q.c):=by
  have h:=hp.entry_aux 0 1
  simp only [BinaryQF.twiceSQ] at h
  norm_num at h
  linarith
lemma twice_fltDenominator_Lz_rootPlus (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    2*fltDenominator (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus =
      (t.towerConductorRatio:ℝ)*Real.sqrt t.Q.disc+((t.triple.towerDimension:ℝ) - 1):=by
  have hr10:2*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℝ) =
      2*(t.towerConductorRatio:ℝ)*(t.Q.a:ℝ):=by exact_mod_cast hp.twice_Lz_lowerLeft
  have hr11:2*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ) =
      ((t.triple.towerDimension:ℝ) - 1)+(t.towerConductorRatio:ℝ)*(t.Q.b:ℝ):=by
    exact_mod_cast hp.twice_Lz_lowerRight
  have hroot:=t.Q.two_mul_a_mul_rootPlus t.form_admissible.a_ne_zero
  rw [fltDenominator]
  linear_combination t.Q.rootPlus*hr10+hr11+(t.towerConductorRatio:ℝ)*hroot
lemma fltDenominator_Lz_rootPlus_pos (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    0 < fltDenominator (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus:=by
  have hu:(0:ℝ) < (t.towerConductorRatio:ℝ):=by exact_mod_cast t.towerConductorRatio_pos
  have hdisc:(0:ℝ) < (t.Q.disc:ℝ):=by exact_mod_cast t.form_admissible.disc_pos
  have hsqrt:(0:ℝ) < Real.sqrt t.Q.disc:=Real.sqrt_pos.mpr hdisc
  have hdim:(3:ℝ) < (t.triple.towerDimension:ℝ):=by
    exact_mod_cast t.triple.three_lt_towerDimension
  have h:=hp.twice_fltDenominator_Lz_rootPlus
  nlinarith [mul_pos hu hsqrt]
lemma flt_Lz_rootPlus (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    flt (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus=t.Q.rootPlus:=by
  have hden:=hp.fltDenominator_Lz_rootPlus_pos
  have hr00:2*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0:ℝ) =
      ((t.triple.towerDimension:ℝ) - 1) - (t.towerConductorRatio:ℝ)*(t.Q.b:ℝ):=by
    exact_mod_cast hp.twice_Lz_upperLeft
  have hr01:2*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 1:ℝ) =
      -(2*(t.towerConductorRatio:ℝ)*(t.Q.c:ℝ)):=by exact_mod_cast hp.twice_Lz_upperRight
  have hr10:2*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℝ) =
      2*(t.towerConductorRatio:ℝ)*(t.Q.a:ℝ):=by exact_mod_cast hp.twice_Lz_lowerLeft
  have hr11:2*((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ) =
      ((t.triple.towerDimension:ℝ) - 1)+(t.towerConductorRatio:ℝ)*(t.Q.b:ℝ):=by
    exact_mod_cast hp.twice_Lz_lowerRight
  have hq:=t.Q.rootPlus_satisfies_quadratic t.form_admissible
  have hden':(((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℤ):ℝ)*t.Q.rootPlus +
      (((Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℤ):ℝ) ≠ 0:=hden.ne'
  rw [flt,div_eq_iff hden']
  linear_combination (t.Q.rootPlus / 2)*hr00+(1 / 2)*hr01 -
    (t.Q.rootPlus ^ 2 / 2)*hr10 - (t.Q.rootPlus / 2)*hr11 - (t.towerConductorRatio:ℝ)*hq
lemma flt_A_rootPlus (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    flt (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus=t.Q.rootPlus:=by
  rw [hp.A_eq_Lz_pow]
  exact flt_pow_of_flt_eq_self hp.fltDenominator_Lz_rootPlus_pos.ne'
    hp.flt_Lz_rootPlus _
lemma fltDenominator_A_rootPlus (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    fltDenominator (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus =
      fltDenominator (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus ^
        (2*(t.triple.m:ℕ)+1):=by
  rw [hp.A_eq_Lz_pow]
  exact fltDenominator_pow_of_flt_eq_self hp.fltDenominator_Lz_rootPlus_pos.ne'
    hp.flt_Lz_rootPlus _
lemma fltDenominator_A_rootPlus_pos (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    0 < fltDenominator (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus:=by
  rw [hp.fltDenominator_A_rootPlus]
  exact pow_pos hp.fltDenominator_Lz_rootPlus_pos _
theorem ofReal_rootPlus_mem_sfDomain (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    ((t.Q.rootPlus:ℝ):ℂ) ∈ sfDomain (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) :=
  (mem_sfDomain_ofReal_iff A_t t.Q.rootPlus).mpr hp.fltDenominator_A_rootPlus_pos
lemma fltDenominator_A_inv_rootPlus_pos (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    0 < fltDenominator ((A_t⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus:=by
  have hpos:=hp.fltDenominator_A_rootPlus_pos
  have h:=fltDenominator_inv_mul_self_of_flt_eq_self hpos.ne' hp.flt_A_rootPlus
  nlinarith [h,hpos]
theorem ofReal_rootPlus_mem_sfDomain_inv (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    ((t.Q.rootPlus:ℝ):ℂ) ∈ sfDomain ((A_t⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) :=
  (mem_sfDomain_ofReal_iff A_t⁻¹ t.Q.rootPlus).mpr hp.fltDenominator_A_inv_rootPlus_pos
lemma one_lt_fltDenominator_Lz_rootPlus (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    1 < fltDenominator (Lz:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus:=by
  have hu:(1:ℝ) <= (t.towerConductorRatio:ℝ):=by
    exact_mod_cast t.towerConductorRatio_pos
  have hdisc:(0:ℝ) < (t.Q.disc:ℝ):=by exact_mod_cast t.form_admissible.disc_pos
  have hsqrt:(0:ℝ) < Real.sqrt t.Q.disc:=Real.sqrt_pos.mpr hdisc
  have hdim:(3:ℝ) < (t.triple.towerDimension:ℝ):=by
    exact_mod_cast t.triple.three_lt_towerDimension
  have h:=hp.twice_fltDenominator_Lz_rootPlus
  nlinarith
lemma one_lt_fltDenominator_A_rootPlus (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    1 < fltDenominator (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) t.Q.rootPlus:=by
  rw [hp.fltDenominator_A_rootPlus]
  exact one_lt_pow₀ hp.one_lt_fltDenominator_Lz_rootPlus (by omega)
lemma lowerLeft_A_ne_zero (hp:t.IsAssociatedStabilizerPair A_t Lz) :
    (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0 ≠ 0:=by
  intro h0
  have hone:=hp.one_lt_fltDenominator_A_rootPlus
  rw [fltDenominator,h0] at hone
  push_cast at hone
  have hdet:(A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1:=A_t.2
  rw [Matrix.det_fin_two,h0] at hdet
  have h11:(A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1=1 \/
      (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1=-1:=by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one'
      (by linarith:(A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0 *
        (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1=1) with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
  rcases h11 with h | h <;> rw [h] at hone <;> norm_num at hone
lemma lowerLeft_A_pos (hp:t.IsAssociatedStabilizerPair A_t Lz) (ha:0 < t.Q.a) :
    0 < (A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:=by
  have hsign:Int.sign ((A_t:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0)=1:=by
    rw [<- BinaryQF.signMatrix_of_lowerLeft_ne (hp.lowerLeft_A_ne_zero),hp.A_sign]
    exact Int.sign_eq_one_of_pos ha
  exact Int.sign_eq_one_iff_pos.mp hsign
end IsAssociatedStabilizerPair
end AdmissibleTuple
end SIC
end
end
section -- SICs.SL2Z.Characteristics
noncomputable section
open scoped MatrixGroups
namespace SIC
public def gammaSubgroup (r:Fin 2 -> ℚ):Subgroup SL(2,ℤ) where
  carrier:={M | ∀ i,∃ n:ℤ,
    ∑ j,(((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j:ℚ) - if i=j then 1 else 0)*r j =
      (n:ℚ)}
  one_mem':=by
    intro i
    exact ⟨0,by simp [Matrix.one_apply]⟩
  mul_mem':=by
    intro M N hM hN i
    obtain ⟨n₀,hn₀⟩:=hN 0
    obtain ⟨n₁,hn₁⟩:=hN 1
    obtain ⟨m,hm⟩:=hM i
    refine ⟨M i 0*n₀+M i 1*n₁+m,?_⟩
    fin_cases i <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two] at hn₀ hn₁ hm ⊢ <;>
      linear_combination (M _ 0:ℚ)*hn₀+(M _ 1:ℚ)*hn₁+hm
  inv_mem':=by
    intro M hM
    obtain ⟨n₀,hn₀⟩:=hM 0
    obtain ⟨n₁,hn₁⟩:=hM 1
    intro i
    refine ⟨-(M⁻¹ i 0*n₀+M⁻¹ i 1*n₁),?_⟩
    have h:=congrArg (fun A:SL(2,ℤ) => ∑ j,(A i j:ℚ)*r j)
      (inv_mul_cancel M)
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at h
    generalize M⁻¹=N at *
    fin_cases i <;> norm_num [Fin.sum_univ_two,Matrix.one_apply] at h hn₀ hn₁ ⊢ <;>
      linear_combination h - (N _ 0:ℚ)*hn₀ - (N _ 1:ℚ)*hn₁
lemma neg_mem_gammaSubgroup {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r):M ∈ gammaSubgroup (-r):=by
  intro i
  obtain ⟨n,hn⟩:=hM i
  refine ⟨-n,?_⟩
  rw [Fin.sum_univ_two] at hn ⊢
  simp only [Pi.neg_apply]
  push_cast
  linear_combination -hn
lemma inv_mem_gammaSubgroup {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r):M⁻¹ ∈ gammaSubgroup r :=
  (gammaSubgroup r).inv_mem hM
lemma add_intVec_mem_gammaSubgroup {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (s:Fin 2 -> ℤ) :
    M ∈ gammaSubgroup (r+fun i => (s i:ℚ)):=by
  intro i
  obtain ⟨n,hn⟩:=hM i
  rw [Fin.sum_univ_two] at hn
  fin_cases i
  · refine ⟨n+(M 0 0 - 1)*s 0+M 0 1*s 1,?_⟩
    rw [Fin.sum_univ_two]
    simp only [Pi.add_apply] at hn ⊢
    norm_num at hn ⊢
    linarith
  · refine ⟨n+M 1 0*s 0+(M 1 1 - 1)*s 1,?_⟩
    rw [Fin.sum_univ_two]
    simp only [Pi.add_apply] at hn ⊢
    norm_num at hn ⊢
    linarith
section DivisionRing
variable {K L:Type*} [DivisionRing K] [DivisionRing L]
public def fracSymplecticFormRat (r:Fin 2 -> ℚ) (τ:K):K :=
  (r 1:K)*τ - (r 0:K)
theorem map_fracSymplecticFormRat (f:K →+* L) (r:Fin 2 -> ℚ) (τ:K) :
    f (fracSymplecticFormRat r τ)=fracSymplecticFormRat r (f τ):=by
  simp [fracSymplecticFormRat]
lemma fracSymplecticFormRat_neg (r:Fin 2 -> ℚ) (τ:K) :
    fracSymplecticFormRat (-r) τ=-fracSymplecticFormRat r τ:=by
  simp only [fracSymplecticFormRat,Pi.neg_apply,Rat.cast_neg,neg_mul]
  abel
theorem fracSymplecticFormRat_add [CharZero K] (u v:Fin 2 -> ℚ) (τ:K) :
    fracSymplecticFormRat (u+v) τ =
      fracSymplecticFormRat u τ+fracSymplecticFormRat v τ:=by
  simp only [fracSymplecticFormRat,Pi.add_apply,Rat.cast_add,add_mul]
  abel
theorem fracSymplecticFormRat_sub [CharZero K] (u v:Fin 2 -> ℚ) (τ:K) :
    fracSymplecticFormRat (u - v) τ =
      fracSymplecticFormRat u τ - fracSymplecticFormRat v τ:=by
  simp only [fracSymplecticFormRat,Pi.sub_apply,Rat.cast_sub,sub_mul]
  abel
theorem fracSymplecticFormRat_smul [CharZero K] (q:ℚ) (r:Fin 2 -> ℚ) (τ:K) :
    fracSymplecticFormRat (q • r) τ=(q:K)*fracSymplecticFormRat r τ:=by
  simp only [fracSymplecticFormRat,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,mul_sub]
end DivisionRing
@[simp]
lemma ofReal_fracSymplecticFormRat (r:Fin 2 -> ℚ) (τ:ℝ) :
    ((fracSymplecticFormRat r τ:ℝ):ℂ)=fracSymplecticFormRat r (τ:ℂ) :=
  map_fracSymplecticFormRat Complex.ofRealHom r τ
theorem fracSymplecticFormRat_tendsto {ι:Type*} {l:Filter ι} (r:Fin 2 -> ℚ) {f:ι -> ℂ}
    {τ:ℝ} (h:Filter.Tendsto f l (nhds (τ:ℂ))) :
    Filter.Tendsto (fun k => fracSymplecticFormRat r (f k)) l
      (nhds ((fracSymplecticFormRat r τ:ℝ):ℂ)):=by
  rw [ofReal_fracSymplecticFormRat]
  unfold fracSymplecticFormRat
  exact (tendsto_const_nhds.mul h).sub tendsto_const_nhds
public def nQP (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℚ :=
  -(M 1 0:ℚ)*r 0+(1 - (M 1 1:ℚ))*r 1
lemma nQP_neg (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) :
    nQP (-r) M=-nQP r M:=by
  simp only [nQP,Pi.neg_apply]
  ring
public def ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (r:Fin 2 -> ℚ):Fin 2 -> ℚ :=
  (M.map (Int.cast:ℤ -> ℚ)).mulVec r
theorem ratVecAction_sub_intVec_of_mem_gammaSubgroup {M:SL(2,ℤ)}
    {r:Fin 2 -> ℚ} (hM:M ∈ gammaSubgroup r) :
    ∀ i,∃ m:ℤ,
      ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r i - r i=(m:ℚ):=by
  intro i
  obtain ⟨m,hm⟩:=hM i
  refine ⟨m,?_⟩
  fin_cases i <;>
    simp only [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.map_apply] at hm ⊢ <;>
    norm_num at hm ⊢ <;>
    linarith
theorem fracSymplecticFormRat_ratVecAction {K:Type*} [Field K] [CharZero K]
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (r:Fin 2 -> ℚ) (τ:K) (hτ:fltDenominator M τ ≠ 0) :
    fracSymplecticFormRat (ratVecAction M r) (flt M τ) =
      (M.det:K)*fracSymplecticFormRat r τ / fltDenominator M τ:=by
  unfold fracSymplecticFormRat ratVecAction flt fltDenominator at *
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply]
  rw [Matrix.det_fin_two]
  push_cast
  field_simp
  ring
public def nQPInt (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℤ :=
  (nQP r M).num
theorem nQPInt_cast_of_mem {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) :
    ((nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℤ):ℚ) =
      nQP r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  obtain ⟨n,hn⟩:=hM 1
  rw [Fin.sum_univ_two] at hn
  have:nQP r M=((-n:ℤ):ℚ):=by
    rw [nQP]
    push_cast
    norm_num at hn
    linarith
  rw [nQPInt,this,Rat.num_intCast]
lemma nQPInt_neg (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) :
    nQPInt (-r) M=-nQPInt r M:=by
  rw [nQPInt,nQPInt,nQP_neg,Rat.neg_num]
public def IsIntegralIndex (r:Fin 2 -> ℚ):Prop:=∀ i,∃ m:ℤ,r i=(m:ℚ)
theorem fracSymplecticFormRat_of_isIntegralIndex {K:Type*} [DivisionRing K]
    {r:Fin 2 -> ℚ} (hr:IsIntegralIndex r) (τ:K) :
    fracSymplecticFormRat r τ=((r 1).num:K)*τ - ((r 0).num:K):=by
  obtain ⟨a,ha⟩:=hr 0
  obtain ⟨b,hb⟩:=hr 1
  simp [fracSymplecticFormRat,ha,hb]
theorem nQPInt_of_isIntegralIndex {r:Fin 2 -> ℚ} (hr:IsIntegralIndex r)
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) :
    nQPInt r M=-(M 1 0)*(r 0).num+(1 - M 1 1)*(r 1).num:=by
  obtain ⟨a,ha⟩:=hr 0
  obtain ⟨b,hb⟩:=hr 1
  have haNum:(r 0).num=a:=by rw [ha];simp
  have hbNum:(r 1).num=b:=by rw [hb];simp
  have hq:nQP r M=(((-(M 1 0)*a+(1 - M 1 1)*b:ℤ)):ℚ):=by
    simp only [nQP,ha,hb]
    push_cast
    ring
  change (nQP r M).num=_
  rw [hq,Rat.num_intCast,haNum,hbNum]
theorem exists_natCast_mul_eq_intCast (r:Fin 2 -> ℚ) :
    ∃ N:ℕ,0 < N /\ ∀ i,∃ t:ℤ,(N:ℚ)*r i=(t:ℚ):=by
  have key:∀ (q:ℚ) (m:ℕ),∃ t:ℤ,((q.den*m:ℕ):ℚ)*q=(t:ℚ) :=
    fun q m => ⟨m*q.num,by
      push_cast
      rw [mul_comm (q.den:ℚ) (m:ℚ),mul_assoc,Rat.den_mul_eq_num]⟩
  refine ⟨(r 0).den*(r 1).den,by positivity,fun i => ?_⟩
  fin_cases i
  · exact key (r 0) (r 1).den
  · rw [Nat.mul_comm]
    exact key (r 1) (r 0).den
theorem isIntegralIndex_of_coords {r:Fin 2 -> ℚ} (h0:∃ m:ℤ,r 0=(m:ℚ))
    (h1:∃ m:ℤ,r 1=(m:ℚ)):IsIntegralIndex r:=by
  intro i
  fin_cases i
  exacts [h0,h1]
theorem not_isIntegralIndex_div (d:ℕ) (hd:0 < d) (p q:ℤ)
    (hne:¬((d:ℤ) ∣ p /\ (d:ℤ) ∣ q)):¬ IsIntegralIndex ![(p:ℚ) / d,(q:ℚ) / d]:=by
  have hdQ:((d:ℚ)) ≠ 0:=by positivity
  intro h
  obtain ⟨m₀,hm₀⟩:=h 0
  obtain ⟨m₁,hm₁⟩:=h 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hm₀ hm₁
  rw [div_eq_iff hdQ] at hm₀ hm₁
  exact hne ⟨⟨m₀,by exact_mod_cast hm₀.trans (mul_comm _ _)⟩,
    ⟨m₁,by exact_mod_cast hm₁.trans (mul_comm _ _)⟩⟩
theorem exists_fracSymplecticFormRat_div_fltDenominator {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) {τ:ℝ}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    ∃ c:ℤ,fracSymplecticFormRat r τ /
          fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
        fracSymplecticFormRat r τ -
          (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℝ)*τ+(c:ℝ):=by
  obtain ⟨n₀,hn₀⟩:=hM 0
  rw [Fin.sum_univ_two] at hn₀
  norm_num at hn₀
  refine ⟨-n₀,?_⟩
  have hn₀R:((M 0 0:ℝ) - 1)*(r 0:ℝ)+(M 0 1:ℝ)*(r 1:ℝ)=(n₀:ℝ):=by
    exact_mod_cast congrArg (fun q:ℚ => (q:ℝ)) hn₀
  have hnR:(nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℝ) =
      -(M 1 0:ℝ)*(r 0:ℝ)+(1 - (M 1 1:ℝ))*(r 1:ℝ):=by
    have h:=congrArg (fun q:ℚ => (q:ℝ)) (nQPInt_cast_of_mem hM)
    simpa [nQP] using h
  have hdetR:(M 0 0:ℝ)*(M 1 1:ℝ) - (M 0 1:ℝ)*(M 1 0:ℝ)=1:=by
    have h:(M:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1:=M.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hden':((M 1 0:ℝ)*τ+(M 1 1:ℝ)) ≠ 0:=hden
  have hfixeq:(M 0 0:ℝ)*τ+(M 0 1:ℝ)=τ*((M 1 0:ℝ)*τ+(M 1 1:ℝ)):=by
    have h:((M 0 0:ℝ)*τ+(M 0 1:ℝ)) / ((M 1 0:ℝ)*τ+(M 1 1:ℝ))=τ:=hfix
    rwa [div_eq_iff hden'] at h
  have hJval:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      (M 1 0:ℝ)*τ+(M 1 1:ℝ):=rfl
  rw [div_eq_iff hden,hnR,hJval,fracSymplecticFormRat]
  push_cast
  linear_combination
    ((M 1 0:ℝ)*(r 0:ℝ)+(M 1 1:ℝ)*(r 1:ℝ))*hfixeq -
      ((r 1:ℝ)*τ - (r 0:ℝ))*hdetR - ((M 1 0:ℝ)*τ+(M 1 1:ℝ))*hn₀R
theorem nQPInt_add_intVec {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (s:Fin 2 -> ℤ) :
    nQPInt (r+fun i => (s i:ℚ)) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
        (-(M 1 0)*s 0+(1 - M 1 1)*s 1):=by
  have hnq:nQP (r+fun i => (s i:ℚ)) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      nQP r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) +
        ((-(M 1 0)*s 0+(1 - M 1 1)*s 1:ℤ):ℚ):=by
    simp only [nQP,Pi.add_apply]
    push_cast
    ring
  have hcast:((nQPInt (r+fun i => (s i:ℚ)) M:ℤ):ℚ) =
      ((nQPInt r M+(-(M 1 0)*s 0+(1 - M 1 1)*s 1):ℤ):ℚ):=by
    rw [nQPInt_cast_of_mem (add_intVec_mem_gammaSubgroup hM s),hnq,<- nQPInt_cast_of_mem hM]
    push_cast
    ring
  exact_mod_cast hcast
lemma div_fltDenominator_add_nQPInt_mul {r:Fin 2 -> ℚ} {M:SL(2,ℤ)} {τ:ℝ}
    (hM:M ∈ gammaSubgroup r)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ)
    (hJ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    ∃ m:ℤ,
      fracSymplecticFormRat r τ /
            fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
          (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℝ)*τ =
        fracSymplecticFormRat r τ+(m:ℝ):=by
  obtain ⟨m,hm⟩:=exists_fracSymplecticFormRat_div_fltDenominator hM hJ hfix
  exact ⟨m,by linarith⟩
@[simp] lemma ratVecAction_one (r:Fin 2 -> ℚ) :
    ratVecAction (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) r=r:=by
  ext i
  simp only [ratVecAction,Matrix.map_one,Int.cast_zero,Int.cast_one,Matrix.one_mulVec]
lemma ratVecAction_mul (M N:Matrix (Fin (2)) (Fin (2)) (ℤ)) (r:Fin 2 -> ℚ) :
    ratVecAction (M*N) r=ratVecAction M (ratVecAction N r):=by
  have hmap:(M*N).map (Int.cast:ℤ -> ℚ) =
      M.map (Int.cast:ℤ -> ℚ)*N.map (Int.cast:ℤ -> ℚ):=by
    simpa using Matrix.map_mul (L:=M) (M:=N) (f:=Int.castRingHom ℚ)
  simp only [ratVecAction,hmap,Matrix.mulVec_mulVec]
@[simp] lemma ratVecAction_ratVecAction_inv (M:SL(2,ℤ)) (r:Fin 2 -> ℚ) :
    ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
      (ratVecAction ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) r)=r:=by
  rw [<- ratVecAction_mul,<- Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one,ratVecAction_one]
@[simp] lemma ratVecAction_inv_ratVecAction (M:SL(2,ℤ)) (r:Fin 2 -> ℚ) :
    ratVecAction ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))
      (ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r)=r:=by
  rw [<- ratVecAction_mul,<- Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,ratVecAction_one]
lemma ratVecAction_sub (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (v w:Fin 2 -> ℚ) :
    ratVecAction M (v - w)=ratVecAction M v - ratVecAction M w:=by
  simp only [ratVecAction,Matrix.mulVec_sub]
lemma ratVecAction_neg (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (r:Fin 2 -> ℚ) :
    ratVecAction M (-r)=-ratVecAction M r:=by
  simp only [ratVecAction,Matrix.mulVec_neg]
lemma isIntegralIndex_neg_iff (r:Fin 2 -> ℚ):IsIntegralIndex (-r) <-> IsIntegralIndex r:=by
  have key:∀ s:Fin 2 -> ℚ,IsIntegralIndex s -> IsIntegralIndex (-s):=by
    intro s hs i
    obtain ⟨m,hm⟩:=hs i
    exact ⟨-m,by simp [hm]⟩
  exact ⟨fun h => by simpa using key _ h,key r⟩
lemma isIntegralIndex_add {r s:Fin 2 -> ℚ} (hr:IsIntegralIndex r) (hs:IsIntegralIndex s) :
    IsIntegralIndex (r+s):=by
  intro i
  obtain ⟨m,hm⟩:=hr i
  obtain ⟨n,hn⟩:=hs i
  exact ⟨m+n,by simp [hm,hn]⟩
lemma isIntegralIndex_sub {r s:Fin 2 -> ℚ} (hr:IsIntegralIndex r) (hs:IsIntegralIndex s) :
    IsIntegralIndex (r - s):=by
  rw [sub_eq_add_neg]
  exact isIntegralIndex_add hr ((isIntegralIndex_neg_iff s).mpr hs)
theorem isIntegralIndex_iff_of_isIntegralIndex_sub {r r':Fin 2 -> ℚ}
    (h:IsIntegralIndex (r' - r)):IsIntegralIndex r' <-> IsIntegralIndex r:=by
  constructor
  · intro hr'
    have heq:r=r' - (r' - r):=by abel
    rw [heq]
    exact isIntegralIndex_sub hr' h
  · intro hr
    have heq:r'=(r' - r)+r:=by abel
    rw [heq]
    exact isIntegralIndex_add h hr
lemma mem_gammaSubgroup_of_isIntegralIndex_sub {r r':Fin 2 -> ℚ} (h:IsIntegralIndex (r' - r))
    {M:SL(2,ℤ)} (hM:M ∈ gammaSubgroup r):M ∈ gammaSubgroup r':=by
  let s:Fin 2 -> ℤ:=fun i => Classical.choose (h i)
  have hs (i:Fin 2):(r' - r) i=(s i:ℚ):=Classical.choose_spec (h i)
  have hr':r'=r+fun i => (s i:ℚ):=by
    funext i
    have hi:=hs i
    simp only [Pi.sub_apply,Pi.add_apply] at hi ⊢
    linarith
  rw [hr']
  exact add_intVec_mem_gammaSubgroup hM s
lemma gammaSubgroup_eq_of_isIntegralIndex_sub {r r':Fin 2 -> ℚ}
    (h:IsIntegralIndex (r' - r)):gammaSubgroup r'=gammaSubgroup r:=by
  have h':IsIntegralIndex (r - r'):=by
    have:=(isIntegralIndex_neg_iff (r' - r)).mpr h
    rwa [neg_sub] at this
  ext M
  exact ⟨mem_gammaSubgroup_of_isIntegralIndex_sub h',
    mem_gammaSubgroup_of_isIntegralIndex_sub h⟩
lemma mem_gammaSubgroup_of_integral {r:Fin 2 -> ℚ} (hr:IsIntegralIndex r)
    (M:SL(2,ℤ)):M ∈ gammaSubgroup r:=by
  rw [gammaSubgroup_eq_of_isIntegralIndex_sub (r:=0) (by simpa using hr)]
  exact fun _ => ⟨0,by simp⟩
lemma isIntegralIndex_ratVecAction {r:Fin 2 -> ℚ} (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (h:IsIntegralIndex r):IsIntegralIndex (ratVecAction M r):=by
  obtain ⟨m₀,hm₀⟩:=h 0
  obtain ⟨m₁,hm₁⟩:=h 1
  refine isIntegralIndex_of_coords ⟨M 0 0*m₀+M 0 1*m₁,?_⟩ ⟨M 1 0*m₀+M 1 1*m₁,?_⟩ <;>
    simp only [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply,
      hm₀,hm₁] <;>
    push_cast <;> ring
lemma isIntegralIndex_ratVecAction_iff {r:Fin 2 -> ℚ} (M:SL(2,ℤ)) :
    IsIntegralIndex (ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r) <-> IsIntegralIndex r:=by
  refine ⟨fun h => ?_,isIntegralIndex_ratVecAction _⟩
  have hback:=isIntegralIndex_ratVecAction ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) h
  rwa [<- ratVecAction_mul,<- Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,ratVecAction_one] at hback
theorem isIntegralIndex_ratVecAction_iff_of_det {M:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    (hM:M.det=1 \/ M.det=-1) (r:Fin 2 -> ℚ) :
    IsIntegralIndex (ratVecAction M r) <-> IsIntegralIndex r:=by
  refine ⟨?_,isIntegralIndex_ratVecAction M⟩
  intro h
  have hback:=isIntegralIndex_ratVecAction M.adjugate h
  rw [<- ratVecAction_mul,Matrix.adjugate_mul] at hback
  rcases hM with hdet | hdet
  · rw [hdet,one_smul,ratVecAction_one] at hback
    exact hback
  · rw [hdet,neg_one_smul] at hback
    change IsIntegralIndex (ratVecAction (-(1:Matrix (Fin (2)) (Fin (2)) (ℤ))) r) at hback
    have hneg:ratVecAction (-(1:Matrix (Fin (2)) (Fin (2)) (ℤ))) r=-r:=by
      ext i
      fin_cases i <;>
        simp [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [hneg] at hback
    exact (isIntegralIndex_neg_iff r).mp hback
lemma mem_gammaSubgroup_of_isIntegralIndex {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:IsIntegralIndex (ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r - r)) :
    M ∈ gammaSubgroup r:=by
  intro i
  obtain ⟨n,hn⟩:=hM i
  refine ⟨n,?_⟩
  rw [Fin.sum_univ_two]
  fin_cases i <;>
    simp only [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.map_apply,Pi.sub_apply] at hn ⊢ <;>
    norm_num at hn ⊢ <;>
    linarith
theorem mem_gammaSubgroup_ratVecAction_of_mul_eq {r:Fin 2 -> ℚ} {A A':SL(2,ℤ)}
    {R:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hA:A ∈ gammaSubgroup r)
    (hconj:(A':Matrix (Fin (2)) (Fin (2)) (ℤ))*R=R*(A:Matrix (Fin (2)) (Fin (2)) (ℤ))) :
    A' ∈ gammaSubgroup (ratVecAction R r):=by
  apply mem_gammaSubgroup_of_isIntegralIndex
  have hint:IsIntegralIndex
      (ratVecAction (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) r - r) :=
    ratVecAction_sub_intVec_of_mem_gammaSubgroup hA
  have himage:=isIntegralIndex_ratVecAction R hint
  have heq:ratVecAction (A':Matrix (Fin (2)) (Fin (2)) (ℤ)) (ratVecAction R r) -
      ratVecAction R r=ratVecAction R
        (ratVecAction (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) r - r):=by
    rw [ratVecAction_sub,<- ratVecAction_mul,<- ratVecAction_mul,hconj]
  rwa [heq]
lemma isIntegralIndex_ratVecAction_sub_iff {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {r s:Fin 2 -> ℚ} :
    IsIntegralIndex (ratVecAction M s - r) <->
      ∀ i,∃ t:ℤ,(∑ j,(M i j:ℚ)*s j) - r i=(t:ℚ):=by
  simp only [IsIntegralIndex,ratVecAction,Matrix.mulVec,dotProduct,Matrix.map_apply,
    Pi.sub_apply]
lemma exists_eq_one_add_smul_of_mem_Gamma {N:ℕ} {A:SL(2,ℤ)}
    (hA:A ∈ CongruenceSubgroup.Gamma N) :
    ∃ A₁:Matrix (Fin (2)) (Fin (2)) (ℤ),
      (A:Matrix (Fin (2)) (Fin (2)) (ℤ))=1+(N:ℤ) • A₁:=by
  have hdvd:∀ i j,(N:ℤ) ∣ ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j -
      (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j):=by
    have h:=CongruenceSubgroup.Gamma_mem.mp hA
    intro i j
    rw [<- ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases i <;> fin_cases j <;>
      simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  refine ⟨Matrix.of fun i j =>
    ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j - (1:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j) / (N:ℤ),?_⟩
  ext i j
  have:=Int.mul_ediv_cancel' (hdvd i j)
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  omega
theorem exists_pow_mem_Gamma (M:ℕ) [NeZero M] (A:SL(2,ℤ)) :
    ∃ n:ℕ,0 < n /\ A ^ n ∈ CongruenceSubgroup.Gamma M:=by
  classical
  set φ:=Matrix.SpecialLinearGroup.map (n:=Fin 2) (Int.castRingHom (ZMod M)) with hφ
  refine ⟨orderOf (φ A),orderOf_pos _,?_⟩
  rw [CongruenceSubgroup.Gamma_mem',<- hφ,map_pow,pow_orderOf_eq_one]
lemma mem_gammaSubgroup_of_mem_Gamma {M:ℕ} {C:SL(2,ℤ)}
    (hC:C ∈ CongruenceSubgroup.Gamma M) {s:Fin 2 -> ℚ}
    (hs:∀ i,∃ t:ℤ,(M:ℚ)*s i=(t:ℚ)) :
    C ∈ gammaSubgroup s:=by
  obtain ⟨C₁,hC₁⟩:=exists_eq_one_add_smul_of_mem_Gamma hC
  obtain ⟨t₀,ht₀⟩:=hs 0
  obtain ⟨t₁,ht₁⟩:=hs 1
  intro i
  refine ⟨C₁ i 0*t₀+C₁ i 1*t₁,?_⟩
  have hentry:∀ j,((C:Matrix (Fin (2)) (Fin (2)) (ℤ)) i j:ℚ) -
      (if i=j then 1 else 0)=(M:ℚ)*(C₁ i j:ℚ):=by
    intro j
    have:=congrArg (fun N:Matrix (Fin (2)) (Fin (2)) (ℤ) => N i j) hC₁
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at this
    rw [this]
    push_cast
    split <;> ring
  rw [Fin.sum_univ_two,hentry 0,hentry 1]
  push_cast
  rw [show (M:ℚ)*(C₁ i 0:ℚ)*s 0=(C₁ i 0:ℚ)*((M:ℚ)*s 0) by ring,
    show (M:ℚ)*(C₁ i 1:ℚ)*s 1=(C₁ i 1:ℚ)*((M:ℚ)*s 1) by ring,ht₀,ht₁]
lemma mul_mem_gammaSubgroup {r:Fin 2 -> ℚ} {M N:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (hN:N ∈ gammaSubgroup r):M*N ∈ gammaSubgroup r :=
  (gammaSubgroup r).mul_mem hM hN
lemma pow_mem_gammaSubgroup {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (k:ℕ):M ^ k ∈ gammaSubgroup r :=
  (gammaSubgroup r).pow_mem hM k
theorem fracSymplecticFormRat_ratVecAction_of_flt_eq_self {M:SL(2,ℤ)} {τ:ℝ}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) (u:Fin 2 -> ℚ) :
    fracSymplecticFormRat (ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) u) τ =
      fracSymplecticFormRat u τ / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  have h:=fracSymplecticFormRat_ratVecAction
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) u τ hden
  simpa only [hfix,M.2,Int.cast_one,one_mul] using h
end SIC
end
end
section -- SICs.Analysis.PeriodLattice
noncomputable section
open Complex Filter Topology Set
open scoped MatrixGroups
namespace SIC
lemma ofReal_add_ofReal_mul_eq_iff (tau:ℂ) (htau:tau.im ≠ 0) (x y x' y':ℝ) :
    (x:ℂ)+(y:ℂ)*tau=(x':ℂ)+(y':ℂ)*tau <-> x=x' /\ y=y':=by
  constructor
  · intro h
    have him:=congr_arg Complex.im h
    have hy:y=y':=by
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        zero_mul,zero_add] at him
      exact mul_right_cancel₀ htau (by simpa only [add_zero] using him)
    subst y'
    have hre:=congr_arg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_left_inj] at hre
    exact ⟨hre,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl
lemma intCast_add_intCast_mul_eq_iff (tau:ℂ) (htau:tau.im ≠ 0) (m n m' n':ℤ) :
    (m:ℂ)+(n:ℂ)*tau=(m':ℂ)+(n':ℂ)*tau <-> m=m' /\ n=n':=by
  simpa only [Complex.ofReal_intCast,Int.cast_inj] using
    ofReal_add_ofReal_mul_eq_iff tau htau (m:ℝ) n m' n'
public def IsPeriodLatticePoint (tau z:ℂ):Prop :=
  ∃ m n:ℤ,z=(m:ℂ)+(n:ℂ)*tau
theorem isPeriodLatticePoint_ofReal_iff (τ:ℂ) (hτ:τ.im ≠ 0) (y:ℝ) :
    IsPeriodLatticePoint τ (y:ℂ) <-> ∃ n:ℤ,y=n:=by
  constructor
  · rintro ⟨m,n,hmn⟩
    have hcoeff:y=(m:ℝ) /\ (0:ℝ)=n :=
      (ofReal_add_ofReal_mul_eq_iff τ hτ y 0 m n).mp (by simpa using hmn)
    exact ⟨m,hcoeff.1⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,0,by simp⟩
theorem not_isPeriodLatticePoint_ofReal (τ:ℂ) (hτ:τ.im ≠ 0)
    (y:ℝ) (hy:∀ n:ℤ,y ≠ n) :
    ¬ IsPeriodLatticePoint τ (y:ℂ):=by
  intro hyLattice
  obtain ⟨n,hn⟩:=(isPeriodLatticePoint_ofReal_iff τ hτ y).mp hyLattice
  exact hy n hn
public def SigmaSLatticeFree (τ z:ℝ):Prop:=∀ a b:ℤ,z ≠ a*τ+b
lemma SigmaSLatticeFree.ne_intCast {τ z:ℝ} (h:SigmaSLatticeFree τ z) (m:ℤ):z ≠ m:=by
  simpa using h 0 m
lemma SigmaSLatticeFree.neg {τ z:ℝ} (h:SigmaSLatticeFree τ z) :
    SigmaSLatticeFree τ (-z):=by
  intro a b hz
  refine h (-a) (-b) ?_
  push_cast
  linarith
lemma SigmaSLatticeFree.add {τ z:ℝ} (h:SigmaSLatticeFree τ z) (c e:ℤ) :
    SigmaSLatticeFree τ (z+c*τ+e):=by
  intro a b hab
  refine h (a - c) (b - e) ?_
  push_cast
  linarith
lemma SigmaSLatticeFree.add_intCast_of_add_one_iff {τ:ℝ} {P:ℝ -> Prop}
    (hP:∀ w:ℝ,SigmaSLatticeFree τ w -> (P w <-> P (w+1)))
    {w:ℝ} (hw:SigmaSLatticeFree τ w) (h:P w) (n:ℤ):P (w+n):=by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ k ih =>
      have hk:SigmaSLatticeFree τ (w+(k:ℝ)):=by
        simpa using hw.add 0 k
      have hstep:=(hP _ hk).mp ih
      convert (postTransparency:=.default) hstep using 1;push_cast;ring
  | pred k ih =>
      have hk:SigmaSLatticeFree τ (w+((-k - 1:ℤ):ℝ)):=by
        simpa using hw.add 0 (-k - 1)
      apply (hP _ hk).mpr
      convert (postTransparency:=.default) ih using 1;push_cast;ring
lemma sigmaSLatticeFree_iff_not_isPeriodLatticePoint (τ z:ℝ) :
    SigmaSLatticeFree τ z <-> ¬ IsPeriodLatticePoint (τ:ℂ) (z:ℂ):=by
  constructor
  · intro h ⟨m,n,hmn⟩
    apply h n m
    have hre:z=(m:ℝ)+(n:ℝ)*τ:=by
      simpa using congrArg Complex.re hmn
    simpa only [add_comm,mul_comm] using hre
  · intro h a b hab
    apply h
    refine ⟨b,a,?_⟩
    have hcast:=congrArg (fun x:ℝ => (x:ℂ)) hab
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,
      add_comm] using hcast
lemma not_isPeriodLatticePoint_of_im_ne_zero (z:ℂ) (τ:ℝ)
    (hz:z.im ≠ 0):¬ IsPeriodLatticePoint τ z:=by
  rintro ⟨m,n,hmn⟩
  apply hz
  rw [hmn]
  simp
lemma not_isPeriodLatticePoint_vertical (τ x t:ℝ)
    (hx:¬ IsPeriodLatticePoint τ (x:ℂ)) :
    ¬ IsPeriodLatticePoint τ ((x:ℂ)+t*Complex.I):=by
  rintro ⟨m,n,hmn⟩
  apply hx
  refine ⟨m,n,?_⟩
  apply Complex.ext
  · simpa using congrArg Complex.re hmn
  · simp
public structure IsRegularPeriodLatticeCrossing (τ y x:ℝ):Prop where
  base:¬ IsPeriodLatticePoint τ (x:ℂ)
  shifted:¬ IsPeriodLatticePoint τ ((x:ℂ)+y)
lemma not_isPeriodLatticePoint_iff (tau z:ℂ) :
    ¬ IsPeriodLatticePoint tau z <-> ∀ m n:ℤ,z ≠ (m:ℂ)+(n:ℂ)*tau:=by
  simp [IsPeriodLatticePoint]
lemma isPeriodLatticePoint_add_int_mul_add_int_iff (τ z:ℂ) (m n:ℤ) :
    IsPeriodLatticePoint τ (z+(m:ℂ)*τ+n) <-> IsPeriodLatticePoint τ z:=by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a - n,b - m,?_⟩
    rw [Int.cast_sub,Int.cast_sub]
    linear_combination h
  · rintro ⟨a,b,h⟩
    refine ⟨a+n,b+m,?_⟩
    rw [Int.cast_add,Int.cast_add]
    linear_combination h
lemma isPeriodLatticePoint_add_int_mul_sub_int_iff (τ z:ℂ) (m n:ℤ) :
    IsPeriodLatticePoint τ (z+m*τ - n) <-> IsPeriodLatticePoint τ z:=by
  simpa only [Int.cast_neg,sub_eq_add_neg] using
    isPeriodLatticePoint_add_int_mul_add_int_iff τ z m (-n)
theorem IsRegularPeriodLatticeCrossing.add_int_mul_add_int
    (τ y x:ℝ) (K L:ℤ) (h:IsRegularPeriodLatticeCrossing τ y x) :
    IsRegularPeriodLatticeCrossing τ y (x+(K:ℝ)*τ+L):=by
  constructor
  · have ht:=(isPeriodLatticePoint_add_int_mul_add_int_iff
      (τ:ℂ) (x:ℂ) K L).not.mpr h.base
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast] using ht
  · have ht:=(isPeriodLatticePoint_add_int_mul_add_int_iff
      (τ:ℂ) ((x:ℂ)+y) K L).not.mpr h.shifted
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,
      add_assoc,add_comm,add_left_comm] using ht
lemma isPeriodLatticePoint_add_one_iff (tau z:ℂ) :
    IsPeriodLatticePoint tau (z+1) <-> IsPeriodLatticePoint tau z:=by
  simpa using isPeriodLatticePoint_add_int_mul_add_int_iff tau z 0 1
lemma isPeriodLatticePoint_add_tau_iff (tau z:ℂ) :
    IsPeriodLatticePoint tau (z+tau) <-> IsPeriodLatticePoint tau z:=by
  simpa using isPeriodLatticePoint_add_int_mul_add_int_iff tau z 1 0
lemma isPeriodLatticePoint_zero (tau:ℂ):IsPeriodLatticePoint tau 0 :=
  ⟨0,0,by simp⟩
theorem countable_setOf_isPeriodLatticePoint (tau:ℂ) :
    {z | IsPeriodLatticePoint tau z}.Countable:=by
  apply (Set.countable_range (fun mn:ℤ × ℤ => (mn.1:ℂ)+mn.2*tau)).mono
  rintro z ⟨m,n,rfl⟩
  exact ⟨(m,n),rfl⟩
theorem isPeriodLatticePoint_div_fltDenominator_iff (M:SL(2,ℤ)) {τ:ℂ}
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) (z:ℂ) :
    IsPeriodLatticePoint (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        (z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) <-> IsPeriodLatticePoint τ z:=by
  constructor
  · rintro ⟨m,n,hmn⟩
    refine ⟨m*M 1 1+n*M 0 1,m*M 1 0+n*M 0 0,?_⟩
    have h:=fltDenominator_mul_intCast_add_intCast_mul M τ hτ m n
    rw [<- hmn,mul_div_cancel₀ z hτ] at h
    exact h
  · rintro ⟨m,n,hmn⟩
    refine ⟨m*M 0 0 - n*M 0 1,n*M 1 1 - m*M 1 0,?_⟩
    rw [hmn]
    exact intCast_add_intCast_mul_div_fltDenominator M τ hτ m n
theorem not_isPeriodLatticePoint_div_fltDenominator_add (M:SL(2,ℤ)) {z τ:ℂ}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hz:¬ IsPeriodLatticePoint τ z) (k n:ℤ) :
    ¬ IsPeriodLatticePoint (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+k*flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - n):=by
  exact (isPeriodLatticePoint_add_int_mul_sub_int_iff _ _ k n).not.mpr
    ((isPeriodLatticePoint_div_fltDenominator_iff M hden z).not.mpr hz)
public def periodPair (tau:ℂ) (htau:tau.im ≠ 0):PeriodPair where
  ω₁:=1
  ω₂:=tau
  indep:=by
    rw [LinearIndependent.pair_iff]
    intro x y h
    apply (ofReal_add_ofReal_mul_eq_iff tau htau x y 0 0).mp
    simpa [Complex.real_smul] using h
lemma isPeriodLatticePoint_iff_mem_lattice (tau:ℂ) (htau:tau.im ≠ 0) (z:ℂ) :
    IsPeriodLatticePoint tau z <-> z ∈ (periodPair tau htau).lattice:=by
  simp [IsPeriodLatticePoint,PeriodPair.mem_lattice,periodPair,eq_comm]
theorem finite_periodLattice_inter_compact (tau:ℂ) (htau:tau.im ≠ 0)
    {K:Set ℂ} (hK:IsCompact K) :
    (K ∩ {z | IsPeriodLatticePoint tau z}).Finite:=by
  let P:=periodPair tau htau
  have hdisc:DiscreteTopology (P.lattice:Set ℂ):=by
    change DiscreteTopology P.lattice
    infer_instance
  have hdiscrete:IsDiscrete (P.lattice:Set ℂ):=⟨hdisc⟩
  have hset:{z | IsPeriodLatticePoint tau z}=(P.lattice:Set ℂ):=by
    ext z
    exact isPeriodLatticePoint_iff_mem_lattice tau htau z
  rw [hset]
  exact (hK.inter_right P.isClosed_lattice).finite (hdiscrete.mono inter_subset_right)
lemma eventually_not_isPeriodLatticePoint (tau:ℂ) (htau:tau.im ≠ 0) (z:ℂ) :
    ∀ᶠ w in 𝓝[≠] z,¬ IsPeriodLatticePoint tau w:=by
  have h:=(periodPair tau htau).compl_lattice_sdiff_singleton_mem_nhds z
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with w hw hwz
  rw [isPeriodLatticePoint_iff_mem_lattice tau htau]
  exact fun hmem => hw ⟨hmem,hwz⟩
theorem half_height_le_norm_sub_periodLatticePoint (τ:ℂ) (hτ:0 < τ.im) (r:ℤ)
    (u:ℂ) (hu:IsPeriodLatticePoint τ u) (s:ℝ) :
    τ.im / 2 <= ‖((s:ℂ)+(((r:ℝ)+1 / 2)*τ.im)*I) - u‖:=by
  obtain ⟨k,j,rfl⟩:=hu
  have hhalf:(1 / 2:ℝ) <= |(r:ℝ)+1 / 2 - (j:ℝ)|:=by
    rcases le_or_gt j r with hj | hj
    · have hj':(j:ℝ) <= r:=by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hj':r+1 <= j:=by omega
      have hj'':(r:ℝ)+1 <= j:=by exact_mod_cast hj'
      rw [abs_of_nonpos (by linarith)]
      linarith
  have him:(((s:ℂ)+(((r:ℝ)+1 / 2)*τ.im)*I) -
      ((k:ℂ)+(j:ℂ)*τ)).im=((r:ℝ)+1 / 2 - j)*τ.im:=by
    simp [Complex.sub_im,Complex.add_im,Complex.mul_im]
    ring
  calc
    τ.im / 2 <= |((r:ℝ)+1 / 2 - j)*τ.im|:=by
      rw [abs_mul,abs_of_pos hτ]
      nlinarith [mul_le_mul_of_nonneg_right hhalf hτ.le]
    _=|(((s:ℂ)+(((r:ℝ)+1 / 2)*τ.im)*I) -
        ((k:ℂ)+(j:ℂ)*τ)).im|:=by rw [him]
    _ <= _:=Complex.abs_im_le_norm _
lemma exists_real_not_periodLattice_re (tau:ℂ) :
    ∃ x:ℝ,∀ z:ℂ,IsPeriodLatticePoint tau z -> z.re ≠ x:=by
  let S:Set ℝ:=Set.range (fun mn:ℤ × ℤ =>
    ((mn.1:ℂ)+(mn.2:ℂ)*tau).re)
  have hS:S.Countable:=Set.countable_range _
  have hne:S ≠ Set.univ:=by
    intro heq
    exact Set.not_countable_univ (heq ▸ hS)
  obtain ⟨x,hx⟩:=(Set.ne_univ_iff_exists_notMem S).mp hne
  refine ⟨x,fun z hz heq => hx ?_⟩
  obtain ⟨m,n,rfl⟩:=hz
  exact ⟨(m,n),heq⟩
lemma exists_pos_dist_vertical_periodLattice (tau:ℂ) (htau:tau.im ≠ 0)
    (a b x:ℝ) (hx:∀ z:ℂ,IsPeriodLatticePoint tau z -> z.re ≠ x) :
    ∃ δ:ℝ,0 < δ /\ ∀ t ∈ Set.uIcc a b,∀ z:ℂ,
      IsPeriodLatticePoint tau z -> δ <= ‖((x:ℂ)+t*I) - z‖:=by
  let K:Set ℂ:=(fun t:ℝ => (x:ℂ)+(t:ℂ)*I) '' Set.uIcc a b
  have hK:IsCompact K:=isCompact_uIcc.image (by fun_prop)
  have hdisjoint:Disjoint K (periodPair tau htau).lattice :=
    Set.disjoint_left.mpr (by
      rintro z ⟨t,ht,rfl⟩ hz
      have hz':=(isPeriodLatticePoint_iff_mem_lattice tau htau _).mpr hz
      exact hx _ hz' (by simp))
  obtain ⟨r,hr,hdist⟩ :=
    Metric.exists_pos_forall_lt_edist hK (periodPair tau htau).isClosed_lattice hdisjoint
  refine ⟨r,NNReal.coe_pos.mpr hr,?_⟩
  intro t ht z hz
  have h:=hdist ((x:ℂ)+t*I) ⟨t,ht,rfl⟩ z
    ((isPeriodLatticePoint_iff_mem_lattice tau htau z).mp hz)
  have hnn:r < nndist ((x:ℂ)+t*I) z:=by
    exact ENNReal.coe_lt_coe.mp (by simpa only [edist_nndist] using h)
  have hdist':(r:ℝ) < dist ((x:ℂ)+t*I) z:=by exact_mod_cast hnn
  simpa only [dist_eq_norm] using hdist'.le
theorem exists_periodLattice_right_sides (tau:ℂ) (htau:tau.im ≠ 0)
    (a b:ℝ) :
    ∃ δ:ℝ,0 < δ /\ ∃ X:ℕ -> ℝ,Filter.Tendsto X Filter.atTop Filter.atTop /\
      (∀ n,∀ t ∈ Set.uIcc a b,∀ z:ℂ,IsPeriodLatticePoint tau z ->
        δ <= ‖((X n:ℂ)+t*I) - z‖) /\
      (∀ n,∀ z:ℂ,IsPeriodLatticePoint tau z -> z.re ≠ X n):=by
  obtain ⟨x,hx⟩:=exists_real_not_periodLattice_re tau
  obtain ⟨δ,hδ,hdist⟩:=exists_pos_dist_vertical_periodLattice tau htau a b x hx
  have hshift:∀ n:ℕ,∀ z:ℂ,
      IsPeriodLatticePoint tau z -> IsPeriodLatticePoint tau (z - (n:ℂ)):=by
    intro n z hz
    apply (isPeriodLatticePoint_add_int_mul_add_int_iff tau
      (z - (n:ℂ)) 0 (n:ℤ)).mp
    simpa using hz
  refine ⟨δ,hδ,fun n => x+n,?_,?_,?_⟩
  · simpa [add_comm] using
      ((tendsto_natCast_atTop_atTop:Filter.Tendsto (fun n:ℕ => (n:ℝ))
        Filter.atTop Filter.atTop).atTop_add
        (tendsto_const_nhds:Filter.Tendsto (fun _:ℕ => x) Filter.atTop (𝓝 x)))
  · intro n t ht z hz
    calc
      δ <= ‖((x:ℂ)+t*I) - (z - n)‖:=hdist t ht _ (hshift n z hz)
      _=‖(((x+n:ℝ):ℂ)+t*I) - z‖:=by
        congr 1
        push_cast
        ring
  · intro n z hz heq
    exact hx _ (hshift n z hz)
      (by simp only [Complex.sub_re,Complex.natCast_re];linarith)
lemma isBounded_range_of_periodic_one_of_periodic (tau:ℂ) (htau:tau.im ≠ 0)
    {f:ℂ -> ℂ} (hf:Continuous f) (h₁:Function.Periodic f 1)
    (hτ:Function.Periodic f tau) :
    Bornology.IsBounded (range f):=by
  apply (IsZLattice.isCompact_range_of_periodic (periodPair tau htau).lattice f hf ?_).isBounded
  intro z w hw
  obtain ⟨m,n,rfl⟩:=(isPeriodLatticePoint_iff_mem_lattice tau htau w).mpr hw
  rw [<- add_assoc,hτ.int_mul n]
  simpa using h₁.int_mul m z
theorem apply_eq_apply_of_differentiable_of_periodic (tau:ℂ)
    (htau:tau.im ≠ 0) {f:ℂ -> ℂ} (hf:Differentiable ℂ f)
    (h₁:Function.Periodic f 1) (hτ:Function.Periodic f tau) (z w:ℂ) :
    f z=f w:=by
  exact hf.apply_eq_apply_of_bounded
    (isBounded_range_of_periodic_one_of_periodic tau htau hf.continuous h₁ hτ) z w
lemma periodic_of_forall_not_isPeriodLatticePoint (tau:ℂ) (htau:tau.im ≠ 0)
    {f:ℂ -> ℂ} (hf:Continuous f) (p:ℂ)
    (hoff:∀ z,¬ IsPeriodLatticePoint tau z -> f (z+p)=f z) :
    Function.Periodic f p:=by
  intro z
  by_cases hz:IsPeriodLatticePoint tau z
  · have hleft:Tendsto (fun w => f (w+p)) (𝓝[≠] z) (𝓝 (f (z+p))) :=
      (hf.continuousAt.comp (continuousAt_id.add_const p)).mono_left inf_le_left
    have hright:Tendsto f (𝓝[≠] z) (𝓝 (f z)):=hf.continuousAt.mono_left inf_le_left
    have heq:(fun w => f (w+p)) =ᶠ[𝓝[≠] z] f :=
      (eventually_not_isPeriodLatticePoint tau htau z).mono fun w hw => hoff w hw
    exact tendsto_nhds_unique (hleft.congr' heq) hright
  · exact hoff z hz
lemma periodic_of_differentiable_of_eqOn {g:ℂ -> ℂ} (hg:Differentiable ℂ g) (p:ℂ)
    {U:Set ℂ} (hU:IsOpen U) (hne:U.Nonempty) (h:∀ z ∈ U,g (z+p)=g z) :
    Function.Periodic g p:=by
  obtain ⟨z₀,hz₀⟩:=hne
  have hshift:Differentiable ℂ (fun z:ℂ => g (z+p)):=hg.comp (by fun_prop)
  have hevent:(fun z:ℂ => g (z+p)) =ᶠ[𝓝 z₀] g:=eventuallyEq_of_mem (hU.mem_nhds hz₀) h
  have heqOn:EqOn (fun z:ℂ => g (z+p)) g univ :=
    (hshift.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ z₀) hevent
  exact fun z => heqOn (mem_univ z)
private lemma apply_sub_natCast_eq_of_periodic_on_strip {L:ℝ} {f:ℂ -> ℂ}
    (hper:∀ z:ℂ,0 < z.re -> z.re < L - 1 -> f (z+1)=f z) (m:ℕ) :
    ∀ z:ℂ,0 < z.re -> z.re < L -> (m:ℝ) < z.re -> f (z - (m:ℂ))=f z:=by
  induction m with
  | zero =>
      intro z _ _ _
      simp
  | succ m ih =>
      intro z hz0 hzL hm
      have hstep0:0 < (z - ((m+1:ℕ):ℂ)).re:=by
        simpa using hm
      have hstepL:(z - ((m+1:ℕ):ℂ)).re < L - 1:=by
        simp only [Complex.sub_re,Complex.natCast_re]
        have hm1:(1:ℝ) <= (m+1:ℕ):=by exact_mod_cast Nat.succ_pos m
        linarith
      calc
        f (z - ((m+1:ℕ):ℂ)) =
            f ((z - ((m+1:ℕ):ℂ))+1) :=
          (hper (z - ((m+1:ℕ):ℂ)) hstep0 hstepL).symm
        _=f (z - (m:ℂ)):=by
          congr 1
          push_cast
          ring
        _=f z:=by
          have hmCast:(m:ℝ) < (m+1:ℕ):=by
            exact_mod_cast Nat.lt_succ_self m
          exact ih z hz0 hzL (hmCast.trans hm)
private lemma periodic_extension_eventuallyEq {L:ℝ} (hL:1 < L) {f:ℂ -> ℂ}
    (hper:∀ z:ℂ,0 < z.re -> z.re < L - 1 -> f (z+1)=f z) (z₀:ℂ) :
    (fun z:ℂ => f (z - ((⌈z.re⌉ - 1:ℤ):ℂ))) =ᶠ[𝓝 z₀]
      fun z => f (z - ((⌈z₀.re⌉ - 1:ℤ):ℂ)):=by
  set k:ℤ:=⌈z₀.re⌉ with hk
  have hkLower:(k:ℝ) - 1 < z₀.re:=by
    rw [hk]
    linarith [Int.ceil_lt_add_one z₀.re]
  have hkUpper:z₀.re <= (k:ℝ):=Int.le_ceil z₀.re
  have hmin:0 < min 1 (L - 1):=lt_min one_pos (sub_pos.mpr hL)
  have hnhds:{z:ℂ | (k:ℝ) - 1 < z.re /\
      z.re < (k:ℝ)+min 1 (L - 1)} ∈ 𝓝 z₀:=by
    apply ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds
    exact ⟨hkLower,hkUpper.trans_lt (lt_add_of_pos_right _ hmin)⟩
  filter_upwards [hnhds] with z hz
  rcases le_or_gt z.re (k:ℝ) with hzk | hzk
  · have hceil:⌈z.re⌉=k:=Int.ceil_eq_iff.mpr ⟨hz.1,hzk⟩
    simp only [hceil]
  · have hzUpper:z.re <= ((k+1:ℤ):ℝ):=by
      calc
        z.re <= (k:ℝ)+min 1 (L - 1):=hz.2.le
        _ <= (k:ℝ)+1:=add_le_add_right (min_le_left 1 (L - 1)) _
        _=((k+1:ℤ):ℝ):=by norm_num
    have hceil:⌈z.re⌉=k+1:=by
      apply Int.ceil_eq_iff.mpr
      refine ⟨?_,hzUpper⟩
      push_cast
      linarith
    have hz0:0 < (z - (k:ℂ)).re:=by
      simpa using hzk
    have hzL:(z - (k:ℂ)).re < L - 1:=by
      simp only [Complex.sub_re,Complex.intCast_re]
      linarith [min_le_right 1 (L - 1)]
    simp only [hceil]
    calc
      f (z - (((k+1:ℤ) - 1:ℤ):ℂ))=f (z - (k:ℂ)):=by
        congr 1
        push_cast
        ring
      _=f ((z - (k:ℂ))+1):=(hper (z - (k:ℂ)) hz0 hzL).symm
      _=f (z - ((k - 1:ℤ):ℂ)):=by
        congr 1
        push_cast
        ring
theorem exists_differentiable_periodic_one_extension {L:ℝ} (hL:1 < L) {f:ℂ -> ℂ}
    (hf:DifferentiableOn ℂ f {z | 0 < z.re /\ z.re < L})
    (hper:∀ z:ℂ,0 < z.re -> z.re < L - 1 -> f (z+1)=f z) :
    ∃ g:ℂ -> ℂ,Differentiable ℂ g /\ Function.Periodic g 1 /\
      ∀ z:ℂ,0 < z.re -> z.re < L -> g z=f z:=by
  refine ⟨fun z => f (z - ((⌈z.re⌉ - 1:ℤ):ℂ)),?_,?_,?_⟩
  · intro z₀
    have hpoint0:0 < (z₀ - ((⌈z₀.re⌉ - 1:ℤ):ℂ)).re:=by
      simp only [Complex.sub_re,Complex.intCast_re,Int.cast_sub,Int.cast_one,Complex.one_re]
      linarith [Int.ceil_lt_add_one z₀.re]
    have hpointL:(z₀ - ((⌈z₀.re⌉ - 1:ℤ):ℂ)).re < L:=by
      simp only [Complex.sub_re,Complex.intCast_re,Int.cast_sub,Int.cast_one,Complex.one_re]
      linarith [Int.le_ceil z₀.re]
    have hopen:IsOpen {z:ℂ | 0 < z.re /\ z.re < L} :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)
    have hfdiff:DifferentiableAt ℂ f (z₀ - ((⌈z₀.re⌉ - 1:ℤ):ℂ)) :=
      hf.differentiableAt (hopen.mem_nhds ⟨hpoint0,hpointL⟩)
    exact (hfdiff.comp z₀ (differentiableAt_id.sub_const _)).congr_of_eventuallyEq
      (periodic_extension_eventuallyEq hL hper z₀)
  · intro z
    simp only [Complex.add_re,Complex.one_re,Int.ceil_add_one]
    congr 1
    push_cast
    ring
  · intro z hz0 hzL
    have hnNonneg:0 <= ⌈z.re⌉ - 1:=by
      rw [sub_nonneg,Int.one_le_ceil_iff]
      exact hz0
    have hnCast:(((⌈z.re⌉ - 1).toNat:ℕ):ℂ)=((⌈z.re⌉ - 1:ℤ):ℂ):=by
      exact_mod_cast Int.toNat_of_nonneg hnNonneg
    have hnLt:(((⌈z.re⌉ - 1).toNat:ℕ):ℝ) < z.re:=by
      rw [show (((⌈z.re⌉ - 1).toNat:ℕ):ℝ)=((⌈z.re⌉ - 1:ℤ):ℝ) by
        exact_mod_cast Int.toNat_of_nonneg hnNonneg]
      push_cast
      linarith [Int.ceil_lt_add_one z.re]
    have h:=apply_sub_natCast_eq_of_periodic_on_strip hper (⌈z.re⌉ - 1).toNat z hz0 hzL hnLt
    rwa [hnCast] at h
theorem sigmaSLatticeFree_fracSymplecticFormRat_div {τ:ℝ} (hτ:Irrational τ)
    {r:Fin 2 -> ℚ} (hr:¬ IsIntegralIndex r) (M:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (hden:fltDenominator M τ ≠ 0) :
    SigmaSLatticeFree (flt M τ)
      (fracSymplecticFormRat r τ / fltDenominator M τ):=by
  intro a b hab
  have hd:fltDenominator M τ=(M 1 0:ℝ)*τ+(M 1 1:ℝ):=rfl
  have hden':((M 1 0:ℝ)*τ+(M 1 1:ℝ)) ≠ 0:=by rw [<- hd];exact hden
  rw [div_eq_iff hden,flt,hd] at hab
  have hnum:(r 1:ℝ)*τ - (r 0:ℝ) =
      (a:ℝ)*((M 0 0:ℝ)*τ+(M 0 1:ℝ)) +
        (b:ℝ)*((M 1 0:ℝ)*τ+(M 1 1:ℝ)):=by
    rw [show ((r 1:ℝ)*τ - (r 0:ℝ))=fracSymplecticFormRat r τ from rfl,hab,
      add_mul,mul_assoc,div_mul_cancel₀ _ hden']
  obtain ⟨h1,h0⟩:=ratCast_eq_zero_of_irrational_mul
    (a:=r 1 - ((a*M 0 0+b*M 1 0:ℤ):ℚ))
    (b:=r 0+((a*M 0 1+b*M 1 1:ℤ):ℚ)) hτ (by push_cast;linear_combination hnum)
  exact hr (isIntegralIndex_of_coords ⟨-(a*M 0 1+b*M 1 1),by push_cast at h0 ⊢;linarith⟩
    ⟨a*M 0 0+b*M 1 0,by push_cast at h1 ⊢;linarith⟩)
theorem sigmaSLatticeFree_fracSymplecticFormRat {τ:ℝ} (hτ:Irrational τ) {r:Fin 2 -> ℚ}
    (hr:¬ IsIntegralIndex r):SigmaSLatticeFree τ (fracSymplecticFormRat r τ):=by
  have h:=sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr 1
    (by rw [fltDenominator_one];exact one_ne_zero)
  rwa [flt_one,fltDenominator_one,div_one] at h
theorem isPeriodLatticePoint_fracSymplecticFormRat_iff {τ:ℝ} (hτ:Irrational τ)
    (r:Fin 2 -> ℚ) :
    IsPeriodLatticePoint (τ:ℂ) (fracSymplecticFormRat r (τ:ℂ)) <-> IsIntegralIndex r:=by
  constructor
  · intro hlat
    by_contra hr
    have hfree:=sigmaSLatticeFree_fracSymplecticFormRat hτ hr
    have hoff:=(sigmaSLatticeFree_iff_not_isPeriodLatticePoint τ
      (fracSymplecticFormRat r τ)).mp hfree
    rw [ofReal_fracSymplecticFormRat] at hoff
    exact hoff hlat
  · intro hr
    obtain ⟨a,ha⟩:=hr 0
    obtain ⟨b,hb⟩:=hr 1
    refine ⟨-a,b,?_⟩
    rw [fracSymplecticFormRat,ha,hb]
    push_cast
    ring
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.SigmaSExponent
noncomputable section
open Complex Real
namespace SIC
public def faddeevSExpArg (z τ:ℂ):ℂ :=
  π*I / (12*τ)*(6*z ^ 2+6*(1 - τ)*z+τ ^ 2 - 3*τ+1)
theorem faddeevSExpArg_reflect (z τ:ℂ) :
    faddeevSExpArg (τ - 1 - z) τ=faddeevSExpArg z τ:=by
  unfold faddeevSExpArg
  ring
theorem faddeevSExpArg_add_one (z τ:ℂ) (hτ:τ ≠ 0) :
    faddeevSExpArg (z+1) τ - faddeevSExpArg z τ =
      π*I*((z+1) / τ) - π*I / 2:=by
  unfold faddeevSExpArg
  field_simp
  ring
theorem faddeevSExpArg_add_tau (z τ:ℂ) (hτ:τ ≠ 0) :
    faddeevSExpArg (z+τ) τ - faddeevSExpArg z τ =
      π*I*(z+1) - π*I / 2:=by
  unfold faddeevSExpArg
  field_simp
  ring
theorem faddeevSExpArg_sub_one (z τ:ℂ) (hτ:τ ≠ 0) :
    faddeevSExpArg (z - 1) τ =
      2*π*I*((τ - 3+τ⁻¹) / 24+(τ - z)*(1 - z) / (4*τ)):=by
  unfold faddeevSExpArg
  field_simp
  ring
theorem continuousAt_faddeevSExpArg {z τ:ℂ} (hτ:τ ≠ 0) :
    ContinuousAt (fun p:ℂ × ℂ => faddeevSExpArg p.1 p.2) (z,τ):=by
  have hfirst:ContinuousAt (fun p:ℂ × ℂ => π*I / (12*p.2)) (z,τ) :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_snd)
      (mul_ne_zero (by norm_num) hτ)
  have hpoly:ContinuousAt (fun p:ℂ × ℂ =>
      6*p.1 ^ 2+6*(1 - p.2)*p.1+p.2 ^ 2 - 3*p.2+1) (z,τ):=by
    fun_prop
  unfold faddeevSExpArg
  exact hfirst.mul hpoly
theorem analyticAt_exp_neg_faddeevSExpArg (z τ:ℂ) :
    AnalyticAt ℂ (fun w => Complex.exp (-faddeevSExpArg w τ)) z:=by
  unfold faddeevSExpArg
  fun_prop
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.Finite
noncomputable section
open Complex Real
namespace SIC
lemma one_sub_exp_two_pi_I_eq (x:ℂ) :
    1 - Complex.exp (2*π*I*x) =
      -2*I*Complex.exp (π*I*x)*Complex.sin (π*x):=by
  rw [Complex.sin]
  rw [show (π*x)*I=π*I*x by ring,
    show -(π*x)*I=-(π*I*x) by ring]
  rw [show 2*π*I*x=(π*I*x)+(π*I*x) by ring,
    Complex.exp_add,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  simp [I_sq]
lemma one_sub_exp_two_pi_I_eq_two_exp_shift (x:ℂ) :
    1 - Complex.exp (2*π*I*x) =
      2*Complex.exp (π*I*x - π / 2*I)*Complex.sin (π*x):=by
  rw [one_sub_exp_two_pi_I_eq]
  rw [show π*I*x - π / 2*I=π*I*x+(-π / 2*I) by ring,
    Complex.exp_add,Complex.exp_neg_pi_div_two_mul_I]
  ring
public noncomputable def qPochhammerFin (n:ℤ) (z τ:ℂ):ℂ :=
  if n=0 then 1
  else if 0 < n then
    ∏ j ∈ Finset.range n.toNat,(1 - Complex.exp (2*π*I*(z+j*τ)))
  else
    (∏ j ∈ Finset.range (-n).toNat,
      (1 - Complex.exp (2*π*I*(z+(n+(j:ℤ):ℂ)*τ))))⁻¹
lemma analyticAt_qPochhammerFin_of_ne_zero (n:ℤ) (z τ:ℂ)
    (h:qPochhammerFin n z τ ≠ 0) :
    AnalyticAt ℂ (fun w => qPochhammerFin n w τ) z:=by
  unfold qPochhammerFin at h ⊢
  split_ifs at h ⊢ with hn hnpos
  · exact analyticAt_const
  · exact (by fun_prop:Differentiable ℂ (fun w =>
      ∏ j ∈ Finset.range n.toNat,
        (1 - Complex.exp (2*π*I*(w+j*τ))))).analyticAt z
  · apply AnalyticAt.inv _ (by simpa only [ne_eq,inv_eq_zero] using h)
    exact (by fun_prop:Differentiable ℂ (fun w =>
      ∏ j ∈ Finset.range (-n).toNat,
        (1 - Complex.exp (2*π*I*(w+(n+(j:ℤ):ℂ)*τ))))).analyticAt z
lemma one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int (x:ℝ)
    (hx:∀ m:ℤ,x ≠ m) :
    1 - Complex.exp (2*π*I*x) ≠ 0:=by
  rw [sub_ne_zero]
  intro heq
  obtain ⟨m,hm⟩:=Complex.exp_eq_one_iff.mp heq.symm
  apply hx m
  have hcast:(x:ℂ)=(m:ℂ):=by
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    calc
      (x:ℂ)*(2*π*I)=2*π*I*x:=by ring
      _=(m:ℂ)*(2*π*I):=hm
  exact_mod_cast hcast
lemma one_sub_exp_two_pi_I_ne_zero_of_im_ne_zero {z:ℂ} (hz:z.im ≠ 0) :
    1 - Complex.exp (2*π*I*z) ≠ 0:=by
  rw [sub_ne_zero]
  intro heq
  obtain ⟨m,hm⟩:=Complex.exp_eq_one_iff.mp heq.symm
  have hzint:z=(m:ℂ):=by
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    calc
      z*(2*π*I)=2*π*I*z:=by ring
      _=(m:ℂ)*(2*π*I):=hm
  exact hz (by simp [hzint])
lemma qPochhammerFin_ne_zero_of_forall_ne_int (n:ℤ) (z τ:ℝ)
    (h:∀ k:ℤ,((0 ≤ k /\ k < n) \/ (n ≤ k /\ k < 0)) ->
      ∀ m:ℤ,z+k*τ ≠ m) :
    qPochhammerFin n z τ ≠ 0:=by
  unfold qPochhammerFin
  split_ifs with hn0 hnpos
  · exact one_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hj':(j:ℤ) < n:=by
      rw [<- Int.toNat_of_nonneg hnpos.le]
      exact_mod_cast Finset.mem_range.mp hj
    have hne:∀ m:ℤ,z+(j:ℝ)*τ ≠ m:=by
      intro m hm
      exact h j (Or.inl ⟨by omega,hj'⟩) m (by exact_mod_cast hm)
    simpa only [ofReal_add,ofReal_mul,ofReal_natCast] using
      one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int (z+(j:ℝ)*τ) hne
  · apply inv_ne_zero
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hj':(j:ℤ) < -n:=by
      rw [<- Int.toNat_of_nonneg (by omega:0 <= -n)]
      exact_mod_cast Finset.mem_range.mp hj
    have hne:∀ m:ℤ,z+((n:ℝ)+(j:ℝ))*τ ≠ m:=by
      intro m hm
      exact h (n+j) (Or.inr ⟨by omega,by omega⟩) m (by exact_mod_cast hm)
    convert (postTransparency:=.default) one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
      (z+((n:ℝ)+(j:ℝ))*τ) hne using 1
    push_cast
    ring
lemma qPochhammerFin_ne_zero_of_forall_factor_ne_zero (n:ℤ) (z τ:ℂ)
    (h:∀ j:ℤ,(1:ℂ) - Complex.exp (2*π*I*(z+(j:ℂ)*τ)) ≠ 0) :
    qPochhammerFin n z τ ≠ 0:=by
  unfold qPochhammerFin
  split_ifs with h0 hpos
  · exact one_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have hj:=h (j:ℤ)
    push_cast at hj ⊢
    exact hj
  · refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    have hj:=h (n+(j:ℤ))
    push_cast at hj ⊢
    exact hj
lemma neg_intCast_div_natCast_ne_int (d:ℕ) (q m:ℤ)
    (hq0:0 < q) (hq1:q < (d:ℤ)) :
    -(q:ℝ) / d ≠ m:=by
  intro h
  have hdR:(0:ℝ) < d:=by exact_mod_cast (show (0:ℤ) < d from hq0.trans hq1)
  have hq0R:(0:ℝ) < q:=by exact_mod_cast hq0
  have hq1R:(q:ℝ) < d:=by exact_mod_cast hq1
  have hmNeg:(m:ℝ) < 0:=h ▸ div_neg_of_neg_of_pos (by linarith) hdR
  have hmGt:(-1:ℝ) < m:=by
    rw [<- h,neg_div,neg_lt]
    simpa only [neg_neg] using (div_lt_one hdR).2 hq1R
  have hmNegZ:m < 0:=by exact_mod_cast hmNeg
  have hmGtZ:(-1:ℤ) < m:=by exact_mod_cast hmGt
  omega
lemma qPochhammerFin_one (z τ:ℂ) :
    qPochhammerFin 1 z τ=1 - Complex.exp (2*π*I*z):=by
  simp [qPochhammerFin]
lemma qPochhammerFin_neg_one (z τ:ℂ) :
    qPochhammerFin (-1) z τ=(1 - Complex.exp (2*π*I*(z - τ)))⁻¹:=by
  rw [qPochhammerFin,if_neg (by norm_num),if_neg (by norm_num)]
  norm_num
  ring_nf
lemma qPochhammerFin_natCast (k:ℕ) (z τ:ℂ) :
    qPochhammerFin (k:ℤ) z τ =
      ∏ j ∈ Finset.range k,(1 - Complex.exp (2*π*I*(z+j*τ))):=by
  rcases eq_or_ne k 0 with hk0 | hk0
  · subst hk0;simp [qPochhammerFin]
  · simp only [qPochhammerFin,if_neg (by exact_mod_cast hk0:(k:ℤ) ≠ 0),
      if_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0:(0:ℤ) < (k:ℤ)),Int.toNat_natCast]
lemma continuousAt_qPochhammerFin (n:ℤ) {z τ:ℂ} (h:qPochhammerFin n z τ ≠ 0) :
    ContinuousAt (fun p:ℂ × ℂ => qPochhammerFin n p.1 p.2) (z,τ):=by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [qPochhammerFin]
    exact continuousAt_const
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hnlt:¬ (0:ℤ) < n:=not_lt.mpr hneg.le
    have hcont:Continuous (fun p:ℂ × ℂ => ∏ j ∈ Finset.range (-n).toNat,
        (1 - Complex.exp (2*π*I*(p.1+(n+(j:ℤ):ℂ)*p.2)))) :=
      continuous_finsetProd _ fun j _ => by fun_prop
    have hne:(∏ j ∈ Finset.range (-n).toNat,
        (1 - Complex.exp (2*π*I*(z+(n+(j:ℤ):ℂ)*τ)))) ≠ 0:=by
      intro hzero
      exact h (by rw [qPochhammerFin,if_neg hn0,if_neg hnlt,hzero,inv_zero])
    simp only [qPochhammerFin,if_neg hn0,if_neg hnlt]
    exact hcont.continuousAt.inv₀ hne
  · simp only [qPochhammerFin,if_neg hn0,if_pos hpos]
    exact (continuous_finsetProd _ fun j _ => by fun_prop).continuousAt
lemma qPochhammerFin_add_intCast (n:ℤ) (z τ:ℂ) (k:ℤ) :
    qPochhammerFin n (z+k) τ=qPochhammerFin n z τ:=by
  unfold qPochhammerFin
  split_ifs with h h
  · rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ k (by ring)
  · congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ k (by push_cast;ring)
lemma qPochhammerFin_tau_add_intCast (n:ℤ) (z τ:ℂ) (k:ℤ) :
    qPochhammerFin n z (τ+k)=qPochhammerFin n z τ:=by
  unfold qPochhammerFin
  split_ifs with h h
  · rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ ((j:ℤ)*k) (by push_cast;ring)
  · congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    exact exp_two_pi_I_eq_of_sub_intCast _ _ ((n+(j:ℤ))*k) (by push_cast;ring)
lemma qPochhammerFin_add_one (n:ℤ) (z τ:ℂ)
    (hne:n < 0 -> (1:ℂ) - Complex.exp (2*π*I*(z+n*τ)) ≠ 0) :
    qPochhammerFin (n+1) z τ =
      qPochhammerFin n z τ*(1 - Complex.exp (2*π*I*(z+n*τ))):=by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hfac:=hne hn
    rcases eq_or_lt_of_le (by omega:n+1 <= 0) with hn1 | hn1
    ·
      have hn':n=-1:=by omega
      subst hn'
      simp only [qPochhammerFin]
      rw [if_neg (by norm_num:(-1:ℤ) ≠ 0),if_neg (by norm_num:¬ (0:ℤ) < -1)]
      norm_num
      rw [inv_mul_cancel₀]
      simpa using hfac
    ·
      have hn1':n+1 < 0:=hn1
      unfold qPochhammerFin
      rw [if_neg hn.ne,if_neg (not_lt.mpr hn.le),
          if_neg hn1'.ne,if_neg (not_lt.mpr hn1'.le)]
      have hcast:(-(n+1)).toNat+1=(-n).toNat:=by omega
      rw [<- hcast,Finset.prod_range_succ']
      push_cast
      have hprod_eq :
          (∏ x ∈ Finset.range (-(n+1)).toNat,
              (1 - cexp (2*(π:ℂ)*I*(z+(↑n+1+↑x)*τ))))
          = ∏ x ∈ Finset.range (-(n+1)).toNat,
              (1 - cexp (2*(π:ℂ)*I*(z+(↑n+(↑x+1))*τ))):=by
        refine Finset.prod_congr rfl fun x _ => ?_
        ring_nf
      rw [<- hprod_eq]
      have h0:(1:ℂ) - cexp (2*(π:ℂ)*I*(z+(↑n+0)*τ)) =
          1 - cexp (2*(π:ℂ)*I*(z+↑n*τ)):=by ring_nf
      rw [h0,mul_inv,inv_mul_cancel_right₀ hfac]
  · subst hn
    simp [qPochhammerFin]
  ·
    have hn1:(0:ℤ) < n+1:=by omega
    unfold qPochhammerFin
    rw [if_neg hn.ne',if_pos hn,if_neg hn1.ne',if_pos hn1]
    have hcast:(n+1).toNat=n.toNat+1:=by omega
    rw [hcast,Finset.prod_range_succ]
    have hcast2:((n.toNat:ℕ):ℂ)=(n:ℂ):=by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [hcast2]
lemma qPochhammerFin_add (p q:ℤ) (z τ:ℂ)
    (hne:∀ j:ℤ,(1:ℂ) - Complex.exp (2*π*I*(z+(j:ℂ)*τ)) ≠ 0) :
    qPochhammerFin (p+q) z τ =
      qPochhammerFin p z τ*qPochhammerFin q (z+(p:ℂ)*τ) τ:=by
  set f:ℤ -> ℂ:=fun j => 1 - Complex.exp (2*π*I*(z+(j:ℂ)*τ)) with hf
  have key:∀ n:ℤ,qPochhammerFin (n+1) z τ=qPochhammerFin n z τ*f n :=
    fun n => qPochhammerFin_add_one n z τ (fun _ => hne n)
  have harg:∀ n:ℤ,(z+(p:ℂ)*τ)+(n:ℂ)*τ=z+((p+n:ℤ):ℂ)*τ:=by
    intro n;push_cast;ring
  have key':∀ n:ℤ,qPochhammerFin (n+1) (z+(p:ℂ)*τ) τ =
      qPochhammerFin n (z+(p:ℂ)*τ) τ*f (p+n):=by
    intro n
    rw [qPochhammerFin_add_one n (z+(p:ℂ)*τ) τ (fun _ => by rw [harg n];exact hne (p+n)),
      hf]
    simp only [harg n]
  induction q using Int.induction_on with
  | zero => simp [qPochhammerFin]
  | succ k ih =>
      rw [show p+((k:ℤ)+1)=(p+(k:ℤ))+1 by ring,key,ih,key' (k:ℤ),<- mul_assoc]
  | pred k ih =>
      have hstep:qPochhammerFin (p+(-(k:ℤ) - 1)+1) z τ =
          qPochhammerFin (p+(-(k:ℤ) - 1)) z τ*f (p+(-(k:ℤ) - 1)):=key _
      have hstep':qPochhammerFin ((-(k:ℤ) - 1)+1) (z+(p:ℂ)*τ) τ =
          qPochhammerFin (-(k:ℤ) - 1) (z+(p:ℂ)*τ) τ*f (p+(-(k:ℤ) - 1)) :=
        key' _
      rw [show p+(-(k:ℤ) - 1)+1=p+-(k:ℤ) by ring] at hstep
      rw [show (-(k:ℤ) - 1)+1=-(k:ℤ) by ring] at hstep'
      refine mul_right_cancel₀ (hne (p+(-(k:ℤ) - 1))) ?_
      rw [<- hstep,ih,hstep',<- mul_assoc]
lemma qPochhammerFin_mul_neg_reflect (n:ℤ) (x ν:ℂ)
    (hne:∀ j:ℤ,(1:ℂ) - Complex.exp (2*π*I*(x+(j:ℂ)*ν)) ≠ 0) :
    qPochhammerFin n x ν*qPochhammerFin (-n) (-x) ν *
        (1 - Complex.exp (2*π*I*(x+(n:ℂ)*ν))) =
      (-1:ℂ) ^ n *
        Complex.exp (2*π*I*((n:ℂ)*x+(n:ℂ)*((n:ℂ)+1) / 2*ν)) *
        (1 - Complex.exp (2*π*I*x)):=by
  set f:ℤ -> ℂ:=fun k => 1 - Complex.exp (2*π*I*(x+(k:ℂ)*ν)) with hf
  set G:ℤ -> ℂ :=
    fun k => 1 - Complex.exp (2*π*I*(-x+((-(k+1):ℤ):ℂ)*ν)) with hG
  set E:ℤ -> ℂ:=fun k => Complex.exp (2*π*I*(x+((k+1:ℤ):ℂ)*ν)) with hE
  set L:ℤ -> ℂ:=fun k => qPochhammerFin k x ν*qPochhammerFin (-k) (-x) ν*f k with hL
  set R:ℤ -> ℂ:=fun k => (-1:ℂ) ^ k *
    Complex.exp (2*π*I*((k:ℂ)*x+(k:ℂ)*((k:ℂ)+1) / 2*ν))*f 0 with hR
  have hE0:∀ k:ℤ,E k ≠ 0:=fun _ => Complex.exp_ne_zero _
  have hrefl:∀ k:ℤ,E k*G k=-f (k+1):=by
    intro k
    simp only [hE,hG,hf]
    rw [show (2:ℂ)*π*I*(-x+((-(k+1):ℤ):ℂ)*ν) =
          -(2*π*I*(x+((k+1:ℤ):ℂ)*ν)) from by push_cast;ring,Complex.exp_neg]
    field_simp
    ring
  have hGne:∀ k:ℤ,G k ≠ 0:=by
    intro k h0
    have h:=hrefl k
    rw [h0,mul_zero,eq_comm,neg_eq_zero] at h
    exact hne (k+1) (by simpa [hf] using h)
  have hstep:∀ k:ℤ,L (k+1)=-(E k)*L k:=by
    intro k
    have hA:qPochhammerFin (k+1) x ν=qPochhammerFin k x ν*f k :=
      qPochhammerFin_add_one k x ν (fun _ => hne k)
    have hB:qPochhammerFin (-k) (-x) ν=qPochhammerFin (-(k+1)) (-x) ν*G k:=by
      have h:=qPochhammerFin_add_one (-(k+1)) (-x) ν (fun _ => hGne k)
      rwa [show -(k+1)+1=-k from by ring] at h
    have hr:=hrefl k
    simp only [hL,hE,hG,hf] at hr ⊢
    rw [hA,hB]
    simp only [hG,hf] at hr ⊢
    linear_combination
      (qPochhammerFin k x ν*qPochhammerFin (-(k+1)) (-x) ν *
        (1 - Complex.exp (2*π*I*(x+(k:ℂ)*ν))))*hr
  have hstepR:∀ k:ℤ,R (k+1)=-(E k)*R k:=by
    intro k
    simp only [hR,hE]
    rw [zpow_add₀ (by norm_num:(-1:ℂ) ≠ 0),zpow_one,
      show (2:ℂ)*π*I *
            (((k+1:ℤ):ℂ)*x+((k+1:ℤ):ℂ)*(((k+1:ℤ):ℂ)+1) / 2*ν) =
          2*π*I*((k:ℂ)*x+(k:ℂ)*((k:ℂ)+1) / 2*ν) +
            2*π*I*(x+((k+1:ℤ):ℂ)*ν) from by push_cast;ring,
      Complex.exp_add]
    ring
  have hiff:∀ k:ℤ,L k=R k <-> L (k+1)=R (k+1):=by
    intro k
    rw [hstep k,hstepR k]
    exact ⟨fun h => by rw [h],fun h => mul_left_cancel₀ (neg_ne_zero.mpr (hE0 k)) h⟩
  have hzero:L 0=R 0:=by simp [hL,hR,qPochhammerFin]
  have hmain:∀ k:ℤ,L k=R k:=by
    intro k
    induction k using Int.induction_on with
    | zero => exact hzero
    | succ i ih => exact (hiff i).mp ih
    | pred i ih =>
        refine (hiff (-(i:ℤ) - 1)).mpr ?_
        rwa [show -(i:ℤ) - 1+1=-(i:ℤ) from by ring]
  simpa [hL,hR,hf] using hmain n
lemma qPochhammerFin_add_one_sub_period (k:ℤ) (v τ:ℂ)
    (hne:k < 0 -> (1:ℂ) - Complex.exp (2*π*I*(v - τ)) ≠ 0) :
    qPochhammerFin (k+1) (v - τ) τ =
      qPochhammerFin k v τ*(1 - Complex.exp (2*π*I*(v - τ))):=by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hfac:=hne hk
    rcases eq_or_lt_of_le (by omega:k+1 <= 0) with hk1 | hk1
    ·
      have hk':k=-1:=by omega
      subst hk'
      simp only [qPochhammerFin]
      rw [if_neg (by norm_num:(-1:ℤ) ≠ 0),if_neg (by norm_num:¬ (0:ℤ) < -1)]
      norm_num
      rw [show v+-τ=v - τ from by ring,inv_mul_cancel₀ hfac]
    ·
      have hk1':k+1 < 0:=hk1
      unfold qPochhammerFin
      rw [if_neg hk.ne,if_neg (not_lt.mpr hk.le),
          if_neg hk1'.ne,if_neg (not_lt.mpr hk1'.le)]
      have hcast:(-k).toNat=(-(k+1)).toNat+1:=by omega
      rw [hcast,Finset.prod_range_succ]
      push_cast
      have hlast:(1:ℂ) - cexp (2*(π:ℂ)*I*(v+(↑k+(-(k+1)).toNat)*τ)) =
          1 - cexp (2*(π:ℂ)*I*(v - τ)):=by
        have hnn:(0:ℤ) <= -(k+1):=by omega
        have heq:((-(k+1)).toNat:ℂ)=-((k:ℂ)+1):=by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [heq];ring_nf
      rw [hlast]
      have hprod_eq :
          (∏ x ∈ Finset.range (-(k+1)).toNat,
              (1 - cexp (2*(π:ℂ)*I*(v+(↑k+↑x)*τ))))
          = ∏ x ∈ Finset.range (-(k+1)).toNat,
              (1 - cexp (2*(π:ℂ)*I*(v - τ+(↑k+1+↑x)*τ))):=by
        refine Finset.prod_congr rfl fun x _ => ?_
        ring_nf
      rw [hprod_eq,mul_inv,inv_mul_cancel_right₀ hfac]
  · subst hk
    simp [qPochhammerFin]
  ·
    have hk1:(0:ℤ) < k+1:=by omega
    unfold qPochhammerFin
    rw [if_neg hk1.ne',if_pos hk1,if_neg hk.ne',if_pos hk]
    have hcast:(k+1).toNat=k.toNat+1:=by omega
    rw [hcast,Finset.prod_range_succ']
    push_cast
    have hfirst:(1:ℂ) - cexp (2*(π:ℂ)*I*(v - τ+0*τ)) =
        1 - cexp (2*(π:ℂ)*I*(v - τ)):=by ring_nf
    rw [hfirst]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    ring_nf
lemma qPochhammerFin_mul_neg_div_eq_one (v τ:ℝ) (m n:ℤ) (hτ:τ ≠ 0)
    (hm:τ+τ⁻¹=(m:ℝ)) (hne:qPochhammerFin n v τ ≠ 0) :
    qPochhammerFin n v τ*qPochhammerFin (-n) (v - n / τ) τ=1:=by
  have hmC:(τ:ℂ)+(τ:ℂ)⁻¹=(m:ℂ):=by exact_mod_cast hm
  have hτC:(τ:ℂ) ≠ 0:=by exact_mod_cast hτ
  have hmC2:(τ:ℂ)*τ+1=τ*(m:ℂ):=by
    linear_combination τ*hmC - mul_inv_cancel₀ hτC
  have hcore:∀ (n':ℤ) (v':ℝ),0 < n' ->
      qPochhammerFin (-n') (v' - n' / τ) τ=(qPochhammerFin n' v' τ)⁻¹:=by
    intro n' v' hn'
    have hn0:n' ≠ 0:=hn'.ne'
    have hnn0:-n' ≠ 0:=by omega
    have hnnotpos:¬ (0 < -n'):=by omega
    unfold qPochhammerFin
    rw [if_neg hnn0,if_neg hnnotpos,if_neg hn0,if_pos hn',neg_neg]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    apply exp_two_pi_I_eq_of_sub_intCast _ _ (-(n'*m))
    push_cast
    field_simp
    linear_combination -(n':ℂ)*hmC2
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hn':0 < -n:=by omega
    have heqn:=hcore (-n) (v - n / τ) hn'
    have hsimp:((v - (n:ℝ) / τ:ℝ):ℂ) - ((-n:ℤ):ℂ) / (τ:ℂ)=(v:ℂ):=by
      push_cast;ring
    rw [hsimp,neg_neg] at heqn
    push_cast at heqn
    have hbne:qPochhammerFin (-n) (v - n / τ) τ ≠ 0:=by
      intro hb0
      exact hne (by rw [heqn,hb0,inv_zero])
    rw [heqn]
    exact inv_mul_cancel₀ hbne
  · subst hn
    simp [qPochhammerFin]
  · rw [hcore n v hn]
    exact mul_inv_cancel₀ hne
end SIC
end
end
section -- SICs.Cocycle.SigmaS.Basic
noncomputable section
open Complex Real
namespace SIC
public noncomputable def sfExpArg (z τ:ℝ):ℂ:=faddeevSExpArg z τ
public noncomputable def sigmaSBase (z τ:ℝ):ℂ :=
  Complex.exp (sfExpArg z τ) /
    (doubleSine' (z+1) τ:ℂ)
public noncomputable def sigmaS (z τ:ℝ) (m₁ m₂:ℤ):ℂ :=
  qPochhammerFin m₁ z τ / qPochhammerFin (-m₂) (z / τ) (-1 / τ)*sigmaSBase z τ
@[simp]
lemma sigmaS_zero_zero (z τ:ℝ):sigmaS z τ 0 0=sigmaSBase z τ:=by
  simp [sigmaS,qPochhammerFin]
lemma sigmaS_triple_eq (w1 w2 w3 τ:ℝ) (k ℓ:ℤ) :
    sigmaS w3 τ 0 0*sigmaS w2 τ 0 (-k)*sigmaS w1 τ k (-ℓ) =
      qPochhammerFin k w1 τ /
        (qPochhammerFin k (w2 / τ) (-1 / τ)*qPochhammerFin ℓ (w1 / τ) (-1 / τ)) *
        (sigmaSBase w3 τ*sigmaSBase w2 τ*sigmaSBase w1 τ):=by
  rw [sigmaS_zero_zero]
  unfold sigmaS
  have h0:qPochhammerFin 0 w2 τ=1:=by simp [qPochhammerFin]
  rw [h0,neg_neg,neg_neg]
  ring
lemma sigmaSBase_eq_exp_div (z τ:ℝ) :
    sigmaSBase z τ=Complex.exp (sfExpArg z τ) / (doubleSine' (z+1) τ:ℂ):=rfl
lemma sfExpArg_reflect (z τ:ℝ):sfExpArg (τ - 1 - z) τ=sfExpArg z τ:=by
  unfold sfExpArg
  push_cast
  exact faddeevSExpArg_reflect z τ
theorem sigmaSBase_mul_reflect (z τ:ℝ) :
    sigmaSBase z τ*sigmaSBase (τ - 1 - z) τ=Complex.exp (2*sfExpArg z τ):=by
  have hrefl:(doubleSine' (τ - 1 - z+1) τ:ℝ)*(doubleSine' (z+1) τ:ℝ)=1:=by
    have h:=doubleSine_mul_reflect (z+1) τ 1
    have harg:τ+1 - (z+1)=τ - 1 - z+1:=by ring
    rw [harg] at h
    exact h
  have hreflC:((doubleSine' (z+1) τ:ℝ):ℂ)*((doubleSine' (τ - 1 - z+1) τ:ℝ):ℂ)
      = 1:=by
    rw [<- Complex.ofReal_mul,mul_comm,hrefl,Complex.ofReal_one]
  rw [sigmaSBase_eq_exp_div,sigmaSBase_eq_exp_div,div_mul_div_comm,hreflC,div_one,
    <- Complex.exp_add,sfExpArg_reflect]
  ring_nf
lemma one_sub_exp_two_mul_I_eq (θ:ℝ) :
    (1:ℂ) - Complex.exp (2*I*θ) =
      Complex.exp (I*θ - π*I / 2)*(2*(Real.sin θ:ℂ)):=by
  have h:=one_sub_exp_two_pi_I_eq ((θ:ℂ) / π)
  have hπ:(π:ℂ) ≠ 0:=ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2:ℂ)*π*I*(θ / π)=2*I*θ by field_simp,
    show (π:ℂ)*I*(θ / π)=I*θ by field_simp,
    mul_div_cancel₀ _ hπ,<- Complex.ofReal_sin] at h
  rw [h,Complex.exp_sub,show (π:ℂ)*I / 2=π / 2*I by ring,
    Complex.exp_pi_div_two_mul_I]
  field_simp
  simp [I_sq]
lemma sfExpArg_add_one (z τ:ℝ) (hτ:τ ≠ 0) :
    sfExpArg (z+1) τ - sfExpArg z τ=π*I*(z+1) / τ - π*I / 2:=by
  unfold sfExpArg
  have hτC:(τ:ℂ) ≠ 0:=by exact_mod_cast hτ
  push_cast
  rw [faddeevSExpArg_add_one (z:ℂ) (τ:ℂ) hτC]
  ring
lemma sigmaSBase_add_one (z τ:ℝ) (hτ:0 < τ) (hz:0 < z+1) (hzu:z+1 < τ) :
    sigmaSBase (z+1) τ =
      sigmaSBase z τ*(1 - Complex.exp (2*π*I*((z+1) / τ))):=by
  have hds:doubleSine' (z+1+1) τ =
      doubleSine' (z+1) τ / (2*Real.sin (π*(z+1) / τ)) :=
    doubleSine'_quasiperiod_one (z+1) τ hτ hz hzu
  have hsin_pos:0 < Real.sin (π*(z+1) / τ):=by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hτ];nlinarith [Real.pi_pos]
  have hexp:Complex.exp (sfExpArg (z+1) τ) =
      Complex.exp (sfExpArg z τ)*Complex.exp (π*I*(z+1) / τ - π*I / 2):=by
    rw [<- Complex.exp_add,<- sfExpArg_add_one z τ hτ.ne']
    congr 1;ring
  have hone_sub:(1:ℂ) - Complex.exp (2*π*I*((z+1) / τ)) =
      Complex.exp (π*I*(z+1) / τ - π*I / 2)*(2*(Real.sin (π*(z+1) / τ):ℂ)):=by
    have hkey:=one_sub_exp_two_mul_I_eq (π*(z+1) / τ)
    rw [show (2:ℂ)*I*((π*(z+1) / τ:ℝ):ℂ)=2*π*I*((z+1) / τ) from by
        push_cast;ring,
      show I*((π*(z+1) / τ:ℝ):ℂ) - π*I / 2=π*I*(z+1) / τ - π*I / 2 from by
        push_cast;ring] at hkey
    exact hkey
  rw [sigmaSBase_eq_exp_div,sigmaSBase_eq_exp_div,hds,hexp,hone_sub]
  have h2sin_ne:(2*(Real.sin (π*(z+1) / τ):ℂ)) ≠ 0:=by
    simp only [ne_eq,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,Complex.ofReal_eq_zero]
    exact hsin_pos.ne'
  push_cast
  field_simp
theorem sigmaS_add_one_sub_one (z τ:ℝ) (n:ℤ) (hτ:0 < τ) (hz:0 < z+1) (hzu:z+1 < τ) :
    sigmaS (z+1) τ 0 (n - 1)=sigmaS z τ 0 n:=by
  have hτ0:τ ≠ 0:=hτ.ne'
  set w:ℂ:=(((z+1) / τ:ℝ):ℂ) with hw_def
  have hq0:qPochhammerFin (0:ℤ) (z:ℂ) (τ:ℂ)=1:=by simp [qPochhammerFin]
  have hq0':qPochhammerFin (0:ℤ) ((z+1:ℝ):ℂ) (τ:ℂ)=1:=by simp [qPochhammerFin]
  have hrw1:sigmaS z τ 0 n=sigmaSBase z τ / qPochhammerFin (-n) (z / τ) (-1 / τ):=by
    unfold sigmaS;rw [hq0];ring
  have hA1:((z:ℂ)+1) / τ=w:=by rw [hw_def];push_cast;ring
  have hA1':(((z+1:ℝ):ℂ)) / τ=w:=by rw [hw_def,Complex.ofReal_div]
  have hrw2:sigmaS (z+1) τ 0 (n - 1) =
      sigmaSBase (z+1) τ / qPochhammerFin (-(n - 1)) w (-1 / τ):=by
    unfold sigmaS;rw [hq0',hA1']
    ring
  have hA2:(z:ℂ) / τ - (-1 / τ)=w:=by rw [hw_def];push_cast;ring
  have hval:(1:ℂ) - Complex.exp (2*π*I*w) ≠ 0:=by
    rw [hw_def]
    apply one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
    intro m hm
    have hmR:((z+1) / τ:ℝ)=(m:ℝ):=hm
    rw [div_eq_iff hτ0] at hmR
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have:(m:ℝ)*τ < 0:=mul_neg_of_neg_of_pos (by exact_mod_cast hm0) hτ
      linarith
    · rw [hm0] at hmR;simp at hmR;linarith
    · have hm1:(1:ℝ) <= (m:ℝ):=by exact_mod_cast hm0
      nlinarith
  have hkey:=qPochhammerFin_add_one_sub_period (-n) ((z:ℂ) / τ) (-1 / τ)
    (fun _ => by rw [hA2];exact hval)
  rw [show (-n+1:ℤ)=-(n - 1) from by ring,hA2] at hkey
  rw [hrw1,hrw2,sigmaSBase_add_one z τ hτ hz hzu,hA1,hkey]
  field_simp
theorem sigmaS_add_natCast_sub_natCast (z τ:ℝ) (n:ℤ) (k:ℕ) (hτ:0 < τ)
    (hz:-1 < z) (hzu:z+k < τ) :
    sigmaS (z+k) τ 0 (n - k)=sigmaS z τ 0 n:=by
  induction k with
  | zero => simp
  | succ m ih =>
    have hzu_m:(z:ℝ)+m < τ:=by push_cast at hzu ⊢;linarith
    have hstep:=sigmaS_add_one_sub_one (z+m) τ (n - m) hτ
      (by push_cast at hzu ⊢;linarith) (by push_cast at hzu ⊢;linarith)
    have heq1:(z:ℝ)+((m+1:ℕ):ℝ)=z+m+1:=by push_cast;ring
    have heq2:n - ((m+1:ℕ):ℤ)=n - m - 1:=by push_cast;ring
    rw [heq1,heq2,hstep]
    exact ih hzu_m
lemma sfExpArg_add_period (z τ:ℝ) (hτ:τ ≠ 0) :
    sfExpArg (z+τ) τ - sfExpArg z τ=π*I*z+π*I / 2:=by
  have hτC:(τ:ℂ) ≠ 0:=by exact_mod_cast hτ
  calc
    _=π*I*((z:ℂ)+1) - π*I / 2:=by
      simpa only [sfExpArg,Complex.ofReal_add] using
        (faddeevSExpArg_add_tau (z:ℂ) (τ:ℂ) hτC)
    _=_:=by ring
lemma sigmaSBase_add_period (z τ:ℝ) (hτ:0 < τ) (hz:-1 < z) (hzu:z < 0) :
    sigmaSBase (z+τ) τ=sigmaSBase z τ*(1 - Complex.exp (2*π*I*z)):=by
  have hds:doubleSine' (z+1+τ) τ=doubleSine' (z+1) τ / (2*Real.sin (π*(z+1))) :=
    doubleSine'_quasiperiod_tau (z+1) τ hτ (by linarith) (by linarith)
  have hz1:0 < z+1:=by linarith
  have hsin_pos:0 < Real.sin (π*(z+1)):=by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    nlinarith [Real.pi_pos]
  have hexp:Complex.exp (sfExpArg (z+τ) τ) =
      Complex.exp (sfExpArg z τ)*Complex.exp (π*I*z+π*I / 2):=by
    rw [<- Complex.exp_add,<- sfExpArg_add_period z τ hτ.ne']
    congr 1;ring
  have hone_sub:(1:ℂ) - Complex.exp (2*π*I*z) =
      Complex.exp (π*I*z+π*I / 2)*(2*(Real.sin (π*(z+1)):ℂ)):=by
    have hkey:=one_sub_exp_two_mul_I_eq (π*(z+1))
    rw [show (2:ℂ)*I*((π*(z+1):ℝ):ℂ)=2*π*I*((z:ℂ)+1) from by
        push_cast;ring,
      show I*((π*(z+1):ℝ):ℂ) - π*I / 2=π*I*z+π*I / 2 from by
        push_cast;ring] at hkey
    rw [exp_two_pi_I_eq_of_sub_intCast ((z:ℂ)+1) (z:ℂ) 1 (by push_cast;ring)] at hkey
    exact hkey
  rw [sigmaSBase_eq_exp_div,sigmaSBase_eq_exp_div,
    show z+τ+1=z+1+τ from by ring,hds,hexp,hone_sub]
  have h2sin_ne:(2*(Real.sin (π*(z+1)):ℂ)) ≠ 0:=by
    simp only [ne_eq,mul_eq_zero,OfNat.ofNat_ne_zero,false_or,Complex.ofReal_eq_zero]
    exact hsin_pos.ne'
  push_cast
  field_simp
lemma sigmaS_eq_qPochhammerFin_mul (z τ:ℝ) (m₁ m₂:ℤ) :
    sigmaS z τ m₁ m₂=qPochhammerFin m₁ z τ*sigmaS z τ 0 m₂:=by
  unfold sigmaS
  rw [show qPochhammerFin (0:ℤ) (z:ℂ) (τ:ℂ)=1 from by simp [qPochhammerFin]]
  ring
theorem sigmaS_add_natCast_sub_natCast' (z τ:ℝ) (m₁ n:ℤ) (k:ℕ) (hτ:0 < τ)
    (hz:-1 < z) (hzu:z+k < τ) :
    sigmaS (z+k) τ m₁ (n - k)=sigmaS z τ m₁ n:=by
  have hq:qPochhammerFin m₁ (((z+k:ℝ)):ℂ) (τ:ℂ)=qPochhammerFin m₁ (z:ℂ) (τ:ℂ):=by
    rw [show (((z+k:ℝ)):ℂ)=(z:ℂ)+((k:ℤ):ℂ) from by push_cast;ring]
    exact qPochhammerFin_add_intCast m₁ (z:ℂ) τ (k:ℤ)
  rw [sigmaS_eq_qPochhammerFin_mul (z+(k:ℝ)) τ m₁ (n - (k:ℤ)),
    sigmaS_eq_qPochhammerFin_mul z τ m₁ n,hq,
    sigmaS_add_natCast_sub_natCast z τ n k hτ hz hzu]
private lemma sigmaS_secondFactor_add_period (z τ:ℝ) (m:ℤ) (hτ:τ ≠ 0) :
    qPochhammerFin (-m) (((z+τ:ℝ)) / (τ:ℂ)) (-1 / (τ:ℂ)) =
      qPochhammerFin (-m) ((z:ℂ) / (τ:ℂ)) (-1 / (τ:ℂ)):=by
  rw [show ((((z+τ:ℝ)):ℂ)) / (τ:ℂ) =
      (z:ℂ) / (τ:ℂ)+((1:ℤ):ℂ) by
    have hτC:(τ:ℂ) ≠ 0:=by exact_mod_cast hτ
    push_cast
    field_simp]
  exact qPochhammerFin_add_intCast (-m) ((z:ℂ) / (τ:ℂ)) (-1 / (τ:ℂ)) 1
theorem sigmaS_add_period_sub_one (z τ:ℝ) (m₁ m₂:ℤ) (hτ:0 < τ) (hz:-1 < z) (hzu:z < 0) :
    sigmaS (z+τ) τ (m₁ - 1) m₂=sigmaS z τ m₁ m₂:=by
  have hne:(1:ℂ) - Complex.exp (2*π*I*z) ≠ 0:=by
    refine one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int z fun m hm => ?_
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have hm1:m <= -1:=by omega
      have:(m:ℝ) <= -1:=by exact_mod_cast hm1
      rw [hm] at hz;linarith
    · rw [hm0] at hm;norm_num at hm;linarith
    · have:(1:ℝ) <= (m:ℝ):=by exact_mod_cast hm0
      rw [hm] at hzu;linarith
  have hfirst:qPochhammerFin m₁ (z:ℂ) (τ:ℂ) =
      qPochhammerFin (m₁ - 1) (((z+τ:ℝ)):ℂ) (τ:ℂ)*(1 - Complex.exp (2*π*I*z)):=by
    have hkey:=qPochhammerFin_add_one_sub_period (m₁ - 1) ((z:ℂ)+(τ:ℂ)) (τ:ℂ)
      (fun _ => by rw [show (z:ℂ)+(τ:ℂ) - (τ:ℂ)=(z:ℂ) from by ring];exact hne)
    rw [show m₁ - 1+1=m₁ from by ring,
      show (z:ℂ)+(τ:ℂ) - (τ:ℂ)=(z:ℂ) from by ring] at hkey
    rw [hkey,show (((z+τ:ℝ)):ℂ)=(z:ℂ)+(τ:ℂ) from by push_cast;ring]
  unfold sigmaS
  rw [sigmaS_secondFactor_add_period z τ m₂ hτ.ne',hfirst,sigmaSBase_add_period z τ hτ hz hzu]
  ring
lemma one_sub_exp_dual_ne_zero {ν w:ℝ} (hν:0 < ν) (hlat:SigmaSLatticeFree ν w)
    (j:ℤ) :
    (1:ℂ) - Complex.exp (2*π*I*((w:ℂ) / (ν:ℂ)+(j:ℂ)*(-1 / (ν:ℂ)))) ≠ 0:=by
  have hν0:ν ≠ 0:=hν.ne'
  have hνC:(ν:ℂ) ≠ 0:=by exact_mod_cast hν0
  have harg:(w:ℂ) / (ν:ℂ)+(j:ℂ)*(-1 / (ν:ℂ))=(((w - j) / ν:ℝ):ℂ):=by
    push_cast
    field_simp
    ring
  rw [harg]
  refine one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int _ fun m hm => ?_
  refine hlat m j ?_
  field_simp at hm
  linarith
lemma SigmaSLatticeFree.one_sub_exp_ne_zero {ν w:ℝ} (hlat:SigmaSLatticeFree ν w) (j:ℤ) :
    (1:ℂ) - Complex.exp (2*π*I*((w:ℂ)+(j:ℂ)*(ν:ℂ))) ≠ 0:=by
  have harg:(w:ℂ)+(j:ℂ)*(ν:ℂ)=((w+(j:ℝ)*ν:ℝ):ℂ):=by push_cast;ring
  rw [harg]
  refine one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int _ fun m hm => ?_
  refine hlat (-j) m ?_
  push_cast
  linarith
end SIC
end
end
section -- SICs.Cocycle.SigmaS.Reduction
noncomputable section
open Complex Real
namespace SIC
public noncomputable def sfShift (w:ℝ):ℤ:=⌈w⌉
lemma neg_one_lt_sub_sfShift (w:ℝ):-1 < w - sfShift w:=by
  have hlt:=Int.ceil_lt_add_one w
  unfold sfShift
  linarith
lemma sub_sfShift_lt (w τ:ℝ) (hτ:0 < τ):w - sfShift w < τ:=by
  have hle:=Int.le_ceil w
  unfold sfShift
  linarith
lemma sfShift_intCast (n:ℤ):sfShift (n:ℝ)=n:=by
  unfold sfShift
  exact Int.ceil_intCast n
public noncomputable def sigmaSHonest (w τ:ℝ):ℂ :=
  sigmaS (w - sfShift w) τ 0 (sfShift w)
private lemma sigmaS_shift_agree_of_le (w τ:ℝ) (n m:ℤ) (hτ:0 < τ) (hnm:n <= m)
    (hm1:-1 < w - m) (hn2:w - n < τ) :
    sigmaS (w - m) τ 0 m=sigmaS (w - n) τ 0 n:=by
  have hk:((m - n).toNat:ℤ)=m - n:=Int.toNat_of_nonneg (by omega)
  have hkR:((m - n).toNat:ℝ)=((m - n:ℤ):ℝ):=by exact_mod_cast hk
  have heq1:(w - m)+((m - n).toNat:ℝ)=w - n:=by rw [hkR];push_cast;ring
  have heq2:m - ((m - n).toNat:ℤ)=n:=by omega
  have hstep:=sigmaS_add_natCast_sub_natCast (w - m) τ m (m - n).toNat hτ hm1
    (by rw [heq1];exact hn2)
  rw [heq1,heq2] at hstep
  exact hstep.symm
theorem sigmaSHonest_eq_sigmaS_of_mem (w τ:ℝ) (hτ:0 < τ) (n:ℤ)
    (hn1:-1 < w - n) (hn2:w - n < τ) :
    sigmaSHonest w τ=sigmaS (w - n) τ 0 n:=by
  unfold sigmaSHonest
  rcases le_total n (sfShift w) with hle | hle
  · exact sigmaS_shift_agree_of_le w τ n (sfShift w) hτ hle (neg_one_lt_sub_sfShift w) hn2
  · exact (sigmaS_shift_agree_of_le w τ (sfShift w) n hτ hle hn1 (sub_sfShift_lt w τ hτ)).symm
lemma sigmaSHonest_intCast (n:ℤ) (τ:ℝ):sigmaSHonest (n:ℝ) τ=sigmaS 0 τ 0 n:=by
  unfold sigmaSHonest
  rw [sfShift_intCast]
  norm_num
lemma sigmaSHonest_zero (τ:ℝ):sigmaSHonest 0 τ=sigmaSBase 0 τ:=by
  have h:=sigmaSHonest_intCast 0 τ
  rw [Int.cast_zero] at h
  rw [h,sigmaS_zero_zero]
private lemma sigmaS_zero_congr_of_le (z₁ z₂ τ:ℝ) (n₁ n₂:ℤ) (hτ:0 < τ)
    (h₁:-1 < z₁) (h₂u:z₂ < τ) (hk:n₂ <= n₁) (heq:z₁+n₁=z₂+n₂) :
    sigmaS z₂ τ 0 n₂=sigmaS z₁ τ 0 n₁:=by
  obtain ⟨k,hk'⟩:∃ k:ℕ,n₁ - n₂=(k:ℤ) :=
    ⟨(n₁ - n₂).toNat,(Int.toNat_of_nonneg (by omega)).symm⟩
  have hkR:((k:ℕ):ℝ)=(n₁:ℝ) - n₂:=by
    have h':(((n₁ - n₂:ℤ)):ℝ)=(((k:ℤ)):ℝ):=by rw [hk']
    push_cast at h';linarith
  have hz2:z₂=z₁+(k:ℝ):=by rw [hkR];linarith
  have hn2:n₂=n₁ - (k:ℤ):=by omega
  rw [hz2,hn2]
  exact sigmaS_add_natCast_sub_natCast z₁ τ n₁ k hτ h₁ (by rw [<- hz2];exact h₂u)
theorem sigmaS_zero_congr (z₁ z₂ τ:ℝ) (n₁ n₂:ℤ) (hτ:0 < τ)
    (h₁:-1 < z₁) (h₁u:z₁ < τ) (h₂:-1 < z₂) (h₂u:z₂ < τ)
    (heq:z₁+n₁=z₂+n₂) :
    sigmaS z₁ τ 0 n₁=sigmaS z₂ τ 0 n₂:=by
  rcases le_total n₂ n₁ with hle | hle
  · exact (sigmaS_zero_congr_of_le z₁ z₂ τ n₁ n₂ hτ h₁ h₂u hle heq).symm
  · exact sigmaS_zero_congr_of_le z₂ z₁ τ n₂ n₁ hτ h₂ h₁u hle heq.symm
private lemma sigmaS_period_down (z τ:ℝ) (m₁ m₂:ℤ) (hτ:0 < τ) (hz:-1 < z) (hzu:z < τ)
    (hlat:SigmaSLatticeFree τ z) :
    ∃ (z':ℝ) (m₂':ℤ),-1 < z' /\ z' < τ /\ SigmaSLatticeFree τ z' /\
      z'+(m₁ - 1)*τ+m₂'=z+m₁*τ+m₂ /\
      sigmaS z τ m₁ m₂=sigmaS z' τ (m₁ - 1) m₂':=by
  have hfl_le:((⌊z⌋:ℝ)) <= z:=Int.floor_le z
  have hfl_lt:z < ⌊z⌋+1:=Int.lt_floor_add_one z
  have hfl_ne:((⌊z⌋:ℝ)) ≠ z:=fun h => hlat.ne_intCast ⌊z⌋ h.symm
  have hy1:-1 < z - (⌊z⌋+1):=by
    rcases hfl_le.lt_or_eq with h | h
    · linarith
    · exact absurd h hfl_ne
  have hy2:z - ((⌊z⌋:ℝ)+1) < 0:=by linarith
  have hk0:(0:ℤ) <= ⌊z⌋+1:=by
    have:(-1:ℤ) <= ⌊z⌋:=Int.le_floor.mpr (by push_cast;linarith)
    omega
  have hkR:((((⌊z⌋+1).toNat:ℕ)):ℝ)=((⌊z⌋:ℝ)+1):=by
    rw [show ((((⌊z⌋+1).toNat:ℕ)):ℝ)=((((⌊z⌋+1).toNat:ℕ):ℤ):ℝ) from by
      push_cast;ring,Int.toNat_of_nonneg hk0]
    push_cast;ring
  have hstep1:sigmaS z τ m₁ m₂=sigmaS (z - (⌊z⌋+1)) τ m₁ (m₂+(⌊z⌋+1)):=by
    have:=sigmaS_add_natCast_sub_natCast' (z - ((⌊z⌋:ℝ)+1)) τ m₁ (m₂+(⌊z⌋+1))
      ((⌊z⌋+1).toNat) hτ hy1 (by rw [hkR];linarith)
    rw [hkR] at this
    rw [show z - ((⌊z⌋:ℝ)+1)+((⌊z⌋:ℝ)+1)=z from by ring] at this
    rw [show m₂+(⌊z⌋+1) - (((⌊z⌋+1).toNat:ℕ):ℤ)=m₂ from by
      rw [Int.toNat_of_nonneg hk0];ring] at this
    exact this
  refine ⟨z - ((⌊z⌋:ℝ)+1)+τ,m₂+(⌊z⌋+1),by linarith,by linarith,?_,
    by push_cast;ring,?_⟩
  · rw [show z - ((⌊z⌋:ℝ)+1)+τ=z+((1:ℤ):ℝ)*τ+((-(⌊z⌋+1):ℤ):ℝ) from by
      push_cast;ring]
    exact hlat.add 1 (-(⌊z⌋+1))
  · rw [hstep1,<- sigmaS_add_period_sub_one (z - ((⌊z⌋:ℝ)+1)) τ m₁ (m₂+(⌊z⌋+1)) hτ hy1 hy2]
private lemma sigmaS_period_up (z τ:ℝ) (m₁ m₂:ℤ) (hτ:0 < τ) (hz:-1 < z) (hzu:z < τ)
    (hlat:SigmaSLatticeFree τ z) :
    ∃ (z':ℝ) (m₂':ℤ),-1 < z' /\ z' < τ /\ SigmaSLatticeFree τ z' /\
      z'+(m₁+1)*τ+m₂'=z+m₁*τ+m₂ /\
      sigmaS z τ m₁ m₂=sigmaS z' τ (m₁+1) m₂':=by
  have hce_le:τ - z <= ⌈τ - z⌉:=Int.le_ceil _
  have hce_lt:((⌈τ - z⌉:ℝ)) < τ - z+1:=by exact_mod_cast Int.ceil_lt_add_one _
  have hce_ne:((⌈τ - z⌉:ℝ)) ≠ τ - z:=fun h => hlat 1 (-⌈τ - z⌉) (by push_cast;linarith)
  have hk0:(0:ℤ) <= ⌈τ - z⌉ - 1:=by
    have:(0:ℤ) < ⌈τ - z⌉:=Int.ceil_pos.mpr (by linarith)
    omega
  have hkR:((((⌈τ - z⌉ - 1).toNat:ℕ)):ℝ)=((⌈τ - z⌉:ℝ) - 1):=by
    rw [show ((((⌈τ - z⌉ - 1).toNat:ℕ)):ℝ)=((((⌈τ - z⌉ - 1).toNat:ℕ):ℤ):ℝ) from by
      push_cast;ring,Int.toNat_of_nonneg hk0]
    push_cast;ring
  have hu2:z+((⌈τ - z⌉:ℝ) - 1) < τ:=by linarith
  have hv1:-1 < z+((⌈τ - z⌉:ℝ) - 1) - τ:=by
    rcases hce_le.lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hce_ne
  have hv2:z+((⌈τ - z⌉:ℝ) - 1) - τ < 0:=by linarith
  have hstep1:sigmaS z τ m₁ m₂=sigmaS (z+((⌈τ - z⌉:ℝ) - 1)) τ m₁ (m₂ - (⌈τ - z⌉ - 1)):=by
    have:=sigmaS_add_natCast_sub_natCast' z τ m₁ m₂ ((⌈τ - z⌉ - 1).toNat) hτ hz
      (by rw [hkR];exact hu2)
    rw [hkR] at this
    rw [show m₂ - (((⌈τ - z⌉ - 1).toNat:ℕ):ℤ)=m₂ - (⌈τ - z⌉ - 1) from by
      rw [Int.toNat_of_nonneg hk0]] at this
    exact this.symm
  refine ⟨z+((⌈τ - z⌉:ℝ) - 1) - τ,m₂ - (⌈τ - z⌉ - 1),hv1,by linarith,?_,
    by push_cast;ring,?_⟩
  · rw [show z+((⌈τ - z⌉:ℝ) - 1) - τ
        = z+((-1:ℤ):ℝ)*τ+(((⌈τ - z⌉ - 1):ℤ):ℝ) from by push_cast;ring]
    exact hlat.add (-1) (⌈τ - z⌉ - 1)
  · rw [hstep1,<- sigmaS_add_period_sub_one (z+((⌈τ - z⌉:ℝ) - 1) - τ) τ (m₁+1)
      (m₂ - (⌈τ - z⌉ - 1)) hτ hv1 hv2]
    rw [show z+((⌈τ - z⌉:ℝ) - 1) - τ+τ=z+((⌈τ - z⌉:ℝ) - 1) from by ring,
      show m₁+1 - 1=m₁ from by ring]
private lemma sigmaS_exists_period_zero (τ:ℝ) (hτ:0 < τ) :
    ∀ (N:ℕ) (m₁:ℤ),m₁.natAbs=N -> ∀ (z:ℝ) (m₂:ℤ),-1 < z -> z < τ ->
      SigmaSLatticeFree τ z ->
      ∃ (z':ℝ) (n:ℤ),-1 < z' /\ z' < τ /\ z'+n=z+m₁*τ+m₂ /\
        sigmaS z τ m₁ m₂=sigmaS z' τ 0 n:=by
  intro N
  induction N with
  | zero =>
      intro m₁ hm₁ z m₂ hz hzu _
      obtain rfl:m₁=0:=Int.natAbs_eq_zero.mp hm₁
      exact ⟨z,m₂,hz,hzu,by push_cast;ring,rfl⟩
  | succ M ih =>
      intro m₁ hm₁ z m₂ hz hzu hlat
      rcases lt_or_gt_of_ne (show m₁ ≠ 0 by omega) with hneg | hpos
      · obtain ⟨z',m₂',h1,h2,h3,h4,h5⟩:=sigmaS_period_up z τ m₁ m₂ hτ hz hzu hlat
        obtain ⟨z'',n,g1,g2,g3,g4⟩:=ih (m₁+1) (by omega) z' m₂' h1 h2 h3
        exact ⟨z'',n,g1,g2,by push_cast at g3 h4 ⊢;linarith,h5.trans g4⟩
      · obtain ⟨z',m₂',h1,h2,h3,h4,h5⟩:=sigmaS_period_down z τ m₁ m₂ hτ hz hzu hlat
        obtain ⟨z'',n,g1,g2,g3,g4⟩:=ih (m₁ - 1) (by omega) z' m₂' h1 h2 h3
        exact ⟨z'',n,g1,g2,by push_cast at g3 h4 ⊢;linarith,h5.trans g4⟩
theorem sigmaS_congr (z₁ z₂ τ:ℝ) (a₁ b₁ a₂ b₂:ℤ) (hτ:0 < τ)
    (h₁:-1 < z₁) (h₁u:z₁ < τ) (h₂:-1 < z₂) (h₂u:z₂ < τ)
    (hlat:SigmaSLatticeFree τ z₁)
    (heq:z₁+a₁*τ+b₁=z₂+a₂*τ+b₂) :
    sigmaS z₁ τ a₁ b₁=sigmaS z₂ τ a₂ b₂:=by
  have hlat₂:SigmaSLatticeFree τ z₂:=by
    intro a b hab
    refine hlat (a+a₂ - a₁) (b+b₂ - b₁) ?_
    push_cast at heq ⊢
    linarith
  obtain ⟨u₁,n₁,p₁,p₂,p₃,p₄⟩ :=
    sigmaS_exists_period_zero τ hτ a₁.natAbs a₁ rfl z₁ b₁ h₁ h₁u hlat
  obtain ⟨u₂,n₂,q₁,q₂,q₃,q₄⟩ :=
    sigmaS_exists_period_zero τ hτ a₂.natAbs a₂ rfl z₂ b₂ h₂ h₂u hlat₂
  rw [p₄,q₄]
  exact sigmaS_zero_congr u₁ u₂ τ n₁ n₂ hτ p₁ p₂ q₁ q₂ (by rw [p₃,q₃,heq])
theorem sigmaSHonest_eq_sigmaS (w z τ:ℝ) (m₁ m₂:ℤ) (hτ:0 < τ)
    (hz:-1 < z) (hzu:z < τ) (hlat:SigmaSLatticeFree τ z)
    (heq:z+m₁*τ+m₂=w) :
    sigmaSHonest w τ=sigmaS z τ m₁ m₂:=by
  rw [sigmaSHonest]
  refine (sigmaS_congr z (w - sfShift w) τ m₁ m₂ 0 (sfShift w) hτ hz hzu
    (neg_one_lt_sub_sfShift w) (sub_sfShift_lt w τ hτ) hlat ?_).symm
  push_cast
  linarith
theorem sigmaSHonest_lattice_shift (w ν:ℝ) (m₁ m₂:ℤ) (hν:0 < ν)
    (hlat:SigmaSLatticeFree ν w) :
    sigmaSHonest (w+m₁*ν+m₂) ν*qPochhammerFin (-m₂) ((w:ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)) =
      sigmaSHonest w ν*qPochhammerFin m₁ (w:ℂ) (ν:ℂ):=by
  have hν0:ν ≠ 0:=hν.ne'
  have hνC:(ν:ℂ) ≠ 0:=by exact_mod_cast hν0
  have hlo:-1 < w - (sfShift w:ℝ):=neg_one_lt_sub_sfShift w
  have hhi:w - (sfShift w:ℝ) < ν:=sub_sfShift_lt w ν hν
  have hlat₀:SigmaSLatticeFree ν (w - (sfShift w:ℝ)):=by
    have h:=hlat.add 0 (-(sfShift w))
    push_cast at h
    simpa [sub_eq_add_neg] using h
  have h2:sigmaSHonest (w+m₁*ν+m₂) ν =
      sigmaS (w - (sfShift w:ℝ)) ν m₁ (m₂+sfShift w):=by
    refine sigmaSHonest_eq_sigmaS _ _ ν m₁ (m₂+sfShift w) hν hlo hhi hlat₀ ?_
    push_cast
    ring
  have h1:sigmaSHonest w ν=sigmaS (w - (sfShift w:ℝ)) ν 0 (sfShift w):=rfl
  have hshift:((w - (sfShift w:ℝ):ℝ):ℂ)=(w:ℂ)+((-sfShift w:ℤ):ℂ):=by
    push_cast;ring
  have hplain:qPochhammerFin m₁ ((w - (sfShift w:ℝ):ℝ):ℂ) (ν:ℂ) =
      qPochhammerFin m₁ (w:ℂ) (ν:ℂ):=by
    rw [hshift]
    exact qPochhammerFin_add_intCast m₁ (w:ℂ) ν (-sfShift w)
  have hdual:((w - (sfShift w:ℝ):ℝ):ℂ) / (ν:ℂ) +
      ((-sfShift w:ℤ):ℂ)*(-1 / (ν:ℂ))=(w:ℂ) / (ν:ℂ):=by
    push_cast
    field_simp
    ring
  have hsplit:qPochhammerFin (-(m₂+sfShift w))
        (((w - (sfShift w:ℝ):ℝ):ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)) =
      qPochhammerFin (-sfShift w) (((w - (sfShift w:ℝ):ℝ):ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)) *
        qPochhammerFin (-m₂) ((w:ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)):=by
    have hadd:=qPochhammerFin_add (-sfShift w) (-m₂)
      (((w - (sfShift w:ℝ):ℝ):ℂ) / (ν:ℂ)) (-1 / (ν:ℂ))
      (one_sub_exp_dual_ne_zero hν hlat₀)
    rw [hdual] at hadd
    rw [show -(m₂+sfShift w)=-sfShift w+-m₂ from by ring,hadd]
  have hAne:qPochhammerFin (-sfShift w)
      (((w - (sfShift w:ℝ):ℝ):ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ (one_sub_exp_dual_ne_zero hν hlat₀)
  have hBne:qPochhammerFin (-m₂) ((w:ℂ) / (ν:ℂ)) (-1 / (ν:ℂ)) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ (one_sub_exp_dual_ne_zero hν hlat)
  rw [h1,h2,sigmaS,sigmaS,hsplit,hplain,
    show qPochhammerFin (0:ℤ) ((w - (sfShift w:ℝ):ℝ):ℂ) (ν:ℂ)=1 from by
      simp [qPochhammerFin]]
  set A:=qPochhammerFin (-sfShift w) (((w - (sfShift w:ℝ):ℝ):ℂ) / (ν:ℂ)) (-1 / (ν:ℂ))
  set B:=qPochhammerFin (-m₂) ((w:ℂ) / (ν:ℂ)) (-1 / (ν:ℂ))
  field_simp
lemma sigmaSHonest_add_one (w ν:ℝ) (hν:0 < ν) (hlat:SigmaSLatticeFree ν w) :
    sigmaSHonest (w+1) ν =
      sigmaSHonest w ν*(1 - Complex.exp (2*π*I*((w+1) / ν))):=by
  have hνC:(ν:ℂ) ≠ 0:=by exact_mod_cast hν.ne'
  have harg:(w:ℂ) / (ν:ℂ) - -1 / (ν:ℂ)=((w:ℂ)+1) / (ν:ℂ):=by
    field_simp
    ring
  have hne:(1:ℂ) - Complex.exp (2*π*I*(((w:ℂ)+1) / (ν:ℂ))) ≠ 0:=by
    have h:=one_sub_exp_dual_ne_zero hν hlat (-1)
    have harg':(w:ℂ) / (ν:ℂ)+((-1:ℤ):ℂ)*(-1 / (ν:ℂ)) =
        ((w:ℂ)+1) / (ν:ℂ):=by push_cast;field_simp
    rwa [harg'] at h
  have h:=sigmaSHonest_lattice_shift w ν 0 1 hν hlat
  rw [show w+((0:ℤ):ℝ)*ν+((1:ℤ):ℝ)=w+1 by push_cast;ring,
    show (-(1:ℤ))=-1 from rfl,qPochhammerFin_neg_one,harg,
    show qPochhammerFin (0:ℤ) (w:ℂ) (ν:ℂ)=1 by simp [qPochhammerFin],mul_one,
    <- div_eq_mul_inv,div_eq_iff hne] at h
  exact h
end SIC
end
end
section -- SICs.SL2Z.Words
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
public def hjStep (M:SL(2,ℤ)):ℤ × SL(2,ℤ) :=
  (-((-(M 0 0)) / (M 1 0)),S⁻¹*T ^ (-(-((-(M 0 0)) / (M 1 0))))*M)
theorem hjStep_reconstruct (M:SL(2,ℤ)) :
    M=T ^ (hjStep M).1*S*(hjStep M).2:=by
  simp only [hjStep]
  group
theorem hjStep_reconstruct_coe (M:SL(2,ℤ)) :
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      ((T ^ (hjStep M).1:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) *
        ((S:Matrix (Fin (2)) (Fin (2)) (ℤ))*((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ))):=by
  have h:=congrArg (fun N:SL(2,ℤ) => (N:Matrix (Fin (2)) (Fin (2)) (ℤ))) (hjStep_reconstruct M)
  simpa only [Matrix.SpecialLinearGroup.coe_mul,mul_assoc] using h
theorem hjStep_snd_entries (M:SL(2,ℤ)) :
    (hjStep M).2 0 0=M 1 0 /\
      (hjStep M).2 1 0=(hjStep M).1*M 1 0 - M 0 0:=by
  simp only [hjStep]
  rw [S_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg,
    coe_T_zpow,coe_S]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply]
  norm_num [zpow_neg]
  ring
theorem hjStep_snd_topRight (M:SL(2,ℤ)):(hjStep M).2 0 1=M 1 1:=by
  simp only [hjStep]
  rw [S_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg,
    coe_T_zpow,coe_S]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply]
  norm_num [zpow_neg]
theorem hjStep_snd_lowerLeft (M:SL(2,ℤ)) :
    (hjStep M).2 1 0=(-(M 0 0)) % (M 1 0):=by
  rw [(hjStep_snd_entries M).2]
  have h:=Int.ediv_mul_add_emod (-(M 0 0)) (M 1 0)
  have hcomm:(-(M 0 0)) / (M 1 0)*(M 1 0)=(M 1 0)*((-(M 0 0)) / (M 1 0)):=mul_comm _ _
  simp only [hjStep]
  linarith
public def wordToMatrix:List ℤ -> SL(2,ℤ)
  | [] => 1
  | [r] => T ^ r
  | r :: rs => T ^ r*S*wordToMatrix rs
theorem wordToMatrix_cons_of_ne_nil (r:ℤ) (rs:List ℤ) (h:rs ≠ []) :
    wordToMatrix (r :: rs)=T ^ r*S*wordToMatrix rs:=by
  match rs,h with
  | _ :: _,_ => rfl
public def letterWord (bs:List ℤ):SL(2,ℤ) :=
  (bs.map fun b => T ^ b*S).prod
@[simp]
theorem letterWord_nil:letterWord []=1:=rfl
@[simp]
theorem letterWord_cons (b:ℤ) (bs:List ℤ) :
    letterWord (b :: bs)=T ^ b*S*letterWord bs:=by
  simp [letterWord]
@[simp]
theorem letterWord_singleton (a:ℤ):letterWord [a]=T ^ a*S:=by
  rw [letterWord_cons,letterWord_nil,mul_one]
public structure IsHJWord (l:List ℤ):Prop where
  two_le_length:2 <= l.length
  interior_ge_two:∀ x ∈ (l.drop 1).dropLast,2 ≤ x
public structure IsHJTail (l:List ℤ):Prop where
  ne_nil:l ≠ []
  dropLast_ge_two:∀ x ∈ l.dropLast,2 ≤ x
theorem T_zpow_mul_S_mul_firstCol (r:ℤ) (N:SL(2,ℤ)) :
    (T ^ r*S*N:SL(2,ℤ)) 0 0=r*N 0 0 - N 1 0 /\
      (T ^ r*S*N:SL(2,ℤ)) 1 0=N 0 0:=by
  simp only [Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow,coe_S,Matrix.mul_apply,
    Fin.sum_univ_two]
  norm_num
  ring
theorem T_zpow_firstCol (r:ℤ) :
    (T ^ r:SL(2,ℤ)) 0 0=1 /\ (T ^ r:SL(2,ℤ)) 1 0=0:=by
  simp [coe_T_zpow]
theorem wordToMatrix_lowerLeft_lt_topLeft :
    ∀ {l:List ℤ},IsHJTail l ->
      0 <= (wordToMatrix l) 1 0 /\ (wordToMatrix l) 1 0 < (wordToMatrix l) 0 0:=by
  intro l
  induction l with
  | nil => intro hl;exact absurd rfl hl.ne_nil
  | cons r rest ih =>
    intro hl
    rcases eq_or_ne rest [] with hrest | hrest
    · subst hrest
      obtain ⟨ha,hc⟩:=T_zpow_firstCol r
      refine ⟨?_,?_⟩ <;> rw [show wordToMatrix [r]=T ^ r from rfl] <;> omega
    · have hrec:IsHJTail rest :=
        ⟨hrest,fun x hx => hl.dropLast_ge_two x (by
          rw [List.dropLast_cons_of_ne_nil hrest];exact List.mem_cons_of_mem _ hx)⟩
      have hr:2 <= r:=hl.dropLast_ge_two r (by
        rw [List.dropLast_cons_of_ne_nil hrest];exact List.mem_cons_self)
      obtain ⟨hc0,hlt⟩:=ih hrec
      obtain ⟨ha,hc⟩:=T_zpow_mul_S_mul_firstCol r (wordToMatrix rest)
      rw [wordToMatrix_cons_of_ne_nil r rest hrest,ha,hc]
      constructor
      · omega
      · nlinarith
theorem hjStep_wordToMatrix_cons {r:ℤ} {rest:List ℤ} (h:IsHJTail rest) :
    hjStep (wordToMatrix (r :: rest))=(r,wordToMatrix rest):=by
  obtain ⟨hc0,hlt⟩:=wordToMatrix_lowerLeft_lt_topLeft h
  set N:=wordToMatrix rest with hN
  have hcons:wordToMatrix (r :: rest)=T ^ r*S*N :=
    wordToMatrix_cons_of_ne_nil r rest h.ne_nil
  obtain ⟨ha,hc⟩:=T_zpow_mul_S_mul_firstCol r N
  have hpos:0 < N 0 0:=lt_of_le_of_lt hc0 hlt
  have hexp:-((-((wordToMatrix (r :: rest)) 0 0)) / ((wordToMatrix (r :: rest)) 1 0))=r:=by
    rw [hcons,ha,hc]
    have hrw:-(r*N 0 0 - N 1 0)=N 1 0+(-r)*(N 0 0):=by ring
    rw [hrw,Int.add_mul_ediv_right _ _ hpos.ne',Int.ediv_eq_zero_of_lt hc0 hlt]
    ring
  refine Prod.ext ?_ ?_
  · exact hexp
  · change S⁻¹*T ^ (-(-((-((wordToMatrix (r :: rest)) 0 0)) /
      ((wordToMatrix (r :: rest)) 1 0))))*wordToMatrix (r :: rest)=N
    rw [hexp,hcons]
    group
theorem IsHJWord.isHJTail_tail {r:ℤ} {rest:List ℤ} (h:IsHJWord (r :: rest)) :
    IsHJTail rest :=
  ⟨fun hnil => by
      rw [hnil] at h
      simpa using h.two_le_length,
    fun x hx => h.interior_ge_two x (by simpa using hx)⟩
theorem wordToMatrix_lowerLeft_pos {l:List ℤ} (hl:IsHJWord l) :
    0 < (wordToMatrix l) 1 0:=by
  match l,hl with
  | r :: rest,hl =>
    have htail:=hl.isHJTail_tail
    obtain ⟨hc0,hlt⟩:=wordToMatrix_lowerLeft_lt_topLeft htail
    rw [wordToMatrix_cons_of_ne_nil r rest htail.ne_nil,
      (T_zpow_mul_S_mul_firstCol r (wordToMatrix rest)).2]
    omega
end SIC
end
section -- SICs.SL2Z.WordPeriods
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
private theorem hjStep_setup (M:SL(2,ℤ)) (τ:ℝ) (hτ:Irrational τ) :
    fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 /\
      flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 /\
      fltDenominator
        ((S:Matrix (Fin (2)) (Fin (2)) (ℤ))*((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ))) τ ≠ 0:=by
  have hden':fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_irrational hτ (hjStep M).2
  have hnum':flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 :=
    flt_ne_zero_of_irrational hτ (hjStep M).2
  have hSM':fltDenominator
      ((S:Matrix (Fin (2)) (Fin (2)) (ℤ))*((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ))) τ ≠ 0:=by
    rw [fltDenominator_mul _ _ τ hden',fltDenominator_S]
    exact mul_ne_zero hnum' hden'
  exact ⟨hden',hnum',hSM'⟩
theorem flt_hjStep (M:SL(2,ℤ)) (τ:ℝ) (hτ:Irrational τ) :
    flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      ((hjStep M).1:ℝ) - 1 / flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  obtain ⟨hden',_,hSM'⟩:=hjStep_setup M τ hτ
  have step1:flt
      ((S:Matrix (Fin (2)) (Fin (2)) (ℤ))*((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ))) τ =
      -1 / flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [flt_mul _ _ τ hden',flt_S]
  rw [hjStep_reconstruct_coe M,
    flt_mul _ _ τ hSM',
    step1,flt_T_zpow]
  ring
theorem fltDenominator_hjStep (M:SL(2,ℤ)) (τ:ℝ) (hτ:Irrational τ) :
    fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  obtain ⟨hden',_,hSM'⟩:=hjStep_setup M τ hτ
  rw [hjStep_reconstruct_coe M,fltDenominator_mul _ _ τ hSM',fltDenominator_T_zpow,
    one_mul,fltDenominator_mul _ _ τ hden',fltDenominator_S]
theorem hjStep_topLeft_le (M:SL(2,ℤ)) (hc:0 < M 1 0) :
    (M 0 0:ℝ) <= (hjStep M).1*(M 1 0:ℝ):=by
  have hnn:0 <= (hjStep M).2 1 0:=by
    rw [hjStep_snd_lowerLeft];exact Int.emod_nonneg _ hc.ne'
  rw [(hjStep_snd_entries M).2] at hnn
  have:(M 0 0:ℤ) <= (hjStep M).1*M 1 0:=by linarith
  exact_mod_cast this
theorem flt_and_fltDenominator_pos_of_hjStep (M:SL(2,ℤ)) (τ:ℝ) (hτ:Irrational τ)
    (hc:0 < M 1 0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    0 < flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /\
      0 < fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  have hcR:(0:ℝ) < (M 1 0:ℝ):=by exact_mod_cast hc
  have hbound:=topLeft_div_lowerLeft_sub_flt M τ hcR.ne' hjac.ne'
  have hratio_pos :
      0 < (M 0 0:ℝ) / (M 1 0:ℝ) - flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [hbound];positivity
  have hler:(M 0 0:ℝ) / (M 1 0:ℝ) <= ((hjStep M).1:ℝ) :=
    (div_le_iff₀ hcR).mpr (hjStep_topLeft_le M hc)
  have hlt:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ < (hjStep M).1:=by linarith
  have hrec:=flt_hjStep M τ hτ
  have hinv_pos:0 < 1 / flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    have hkey:1 / flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
        (hjStep M).1 - flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by linarith
    rw [hkey];linarith
  have hMpos:0 < flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=one_div_pos.mp hinv_pos
  have hjac':=fltDenominator_hjStep M τ hτ
  have hjacpos:0 < flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
      fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=hjac' ▸ hjac
  have heq:fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
        flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [hjac'];field_simp
  exact ⟨hMpos,heq ▸ div_pos hjac hMpos⟩
theorem coe_T_zpow_mul_S (b:ℤ) :
    ((T ^ b*S:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))=!![b,-1;1,0]:=by
  rw [Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow,coe_S]
  norm_num [Matrix.mul_fin_two]
theorem flt_T_zpow_mul_S {K:Type*} [Field K] (b:ℤ) {x:K} (hx:x ≠ 0) :
    flt ((T ^ b*S:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) x=b - 1 / x:=by
  rw [flt,coe_T_zpow_mul_S]
  norm_num
  field_simp
  ring
theorem fltDenominator_T_zpow_mul_S {K:Type*} [Field K] (b:ℤ) (x:K) :
    fltDenominator ((T ^ b*S:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) x=x:=by
  rw [fltDenominator,coe_T_zpow_mul_S]
  norm_num
theorem letterWord_cons_apply_one (a:ℤ) (w:List ℤ) (j:Fin 2) :
    letterWord (a :: w) 1 j=letterWord w 0 j:=by
  rw [letterWord_cons,Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow_mul_S]
  simp [Matrix.mul_apply,Fin.sum_univ_two]
theorem letterWord_cons_apply_zero (a:ℤ) (w:List ℤ) (j:Fin 2) :
    letterWord (a :: w) 0 j=a*letterWord w 0 j - letterWord w 1 j:=by
  rw [letterWord_cons,Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow_mul_S]
  simp [Matrix.mul_apply,Fin.sum_univ_two]
  ring
theorem fltDenominator_letterWord_cons {K:Type*} [Field K] (a:ℤ) (w:List ℤ) {τ:K}
    (hden:fltDenominator (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    fltDenominator (letterWord (a :: w):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      flt (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  rw [letterWord_cons,Matrix.SpecialLinearGroup.coe_mul,
    fltDenominator_mul _ _ τ hden,fltDenominator_T_zpow_mul_S]
theorem flt_letterWord_cons {K:Type*} [Field K] (a:ℤ) (w:List ℤ) {τ:K}
    (hden:fltDenominator (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hσ:flt (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    flt (letterWord (a :: w):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      a - 1 / flt (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  rw [letterWord_cons,Matrix.SpecialLinearGroup.coe_mul,flt_mul _ _ τ hden,
    flt_T_zpow_mul_S a hσ]
theorem letterWord_eq_wordToMatrix (bs:List ℤ) :
    letterWord bs=wordToMatrix (bs ++ [0]):=by
  induction bs with
  | nil => simp [wordToMatrix]
  | cons a bs ih =>
      rw [letterWord_cons,List.cons_append,
        wordToMatrix_cons_of_ne_nil a (bs ++ [0]) (by simp),<- ih]
theorem hjStep_letterWord_cons (a:ℤ) {bs:List ℤ} (hbs:∀ b ∈ bs,2 ≤ b) :
    hjStep (letterWord (a :: bs))=(a,letterWord bs):=by
  have htail:IsHJTail (bs ++ [0]):=by
    refine ⟨by simp,?_⟩
    simpa using hbs
  simpa only [letterWord_eq_wordToMatrix,List.cons_append] using
    (hjStep_wordToMatrix_cons (r:=a) htail)
theorem forall_tail_tails_of_cons {P:List ℤ -> Prop} (a:ℤ) (l:List ℤ)
    (h:∀ w ∈ (a :: l).tail.tails,P w) :
    ∀ w ∈ l.tail.tails,P w:=by
  cases l with
  | nil => simpa using h
  | cons b l =>
      intro w hw
      exact h w (by
        simp only [List.tail_cons,List.tails_cons,List.mem_cons]
        exact Or.inr hw)
theorem letterWord_lowerLeft_pos (a:ℤ) {bs:List ℤ}
    (hbs:∀ b ∈ bs,2 ≤ b):0 < letterWord (a :: bs) 1 0:=by
  rw [letterWord_cons_apply_one,letterWord_eq_wordToMatrix]
  have htail:IsHJTail (bs ++ [0]):=by
    refine ⟨by simp,?_⟩
    simpa using hbs
  obtain ⟨hnn,hlt⟩:=wordToMatrix_lowerLeft_lt_topLeft htail
  omega
theorem letterWord_lowerLeft_nonneg {bs:List ℤ} (hbs:∀ b ∈ bs.tail,2 ≤ b) :
    0 <= letterWord bs 1 0:=by
  cases bs with
  | nil => simp [letterWord_nil]
  | cons a bs => exact (letterWord_lowerLeft_pos a hbs).le
end SIC
end
section -- SICs.Cocycle.Word.Basic
open scoped MatrixGroups
namespace SIC
public noncomputable def wordSigmaS (z τ:ℝ):(M:SL(2,ℤ)) -> 0 <= M 1 0 -> ℂ
  | M,h0 =>
    if hz:M 1 0=0 then
      1
    else
      have hpos:0 < M 1 0:=h0.lt_of_ne (Ne.symm hz)
      have h0':0 <= (hjStep M).2 1 0:=by
        rw [hjStep_snd_lowerLeft];exact Int.emod_nonneg _ hpos.ne'
      have hlt:(hjStep M).2 1 0 < M 1 0:=by
        rw [hjStep_snd_lowerLeft];exact Int.emod_lt_of_pos _ hpos
      sigmaSHonest (z / fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        * wordSigmaS z τ (hjStep M).2 h0'
termination_by M _ => M 1 0 |>.toNat
decreasing_by omega
theorem wordSigmaS_of_lowerLeft_eq_zero (z τ:ℝ) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hz:M 1 0=0):wordSigmaS z τ M h0=1:=by
  rw [wordSigmaS,dif_pos hz]
theorem wordSigmaS_of_lowerLeft_ne_zero (z τ:ℝ) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hz:M 1 0 ≠ 0) (h0':0 <= (hjStep M).2 1 0) :
    wordSigmaS z τ M h0 =
      sigmaSHonest (z / fltDenominator ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt ((hjStep M).2:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        * wordSigmaS z τ (hjStep M).2 h0':=by
  rw [wordSigmaS,dif_neg hz]
theorem wordSigmaS_step (z τ:ℝ) {M N:SL(2,ℤ)} (h0:0 <= M 1 0) (hz:M 1 0 ≠ 0)
    (hN:(hjStep M).2=N) (h0N:0 <= N 1 0) :
    wordSigmaS z τ M h0 =
      sigmaSHonest (z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        * wordSigmaS z τ N h0N:=by
  subst hN
  exact wordSigmaS_of_lowerLeft_ne_zero z τ M h0 hz h0N
public inductive WordSigmaSVisits:SL(2,ℤ) -> SL(2,ℤ) -> Prop where
  | base {X:SL(2,ℤ)} (hz:X 1 0 ≠ 0):WordSigmaSVisits X (hjStep X).2
  | tail {X Y:SL(2,ℤ)} (h:WordSigmaSVisits X Y) (hz:Y 1 0 ≠ 0) :
      WordSigmaSVisits X (hjStep Y).2
theorem WordSigmaSVisits.lowerLeft_nonneg {M N:SL(2,ℤ)} (h:WordSigmaSVisits M N) :
    0 <= N 1 0:=by
  induction h with
  | base hz => rw [hjStep_snd_lowerLeft];exact Int.emod_nonneg _ hz
  | tail _ hz _ => rw [hjStep_snd_lowerLeft];exact Int.emod_nonneg _ hz
theorem WordSigmaSVisits.trans {M N P:SL(2,ℤ)} (h₁:WordSigmaSVisits M N)
    (h₂:WordSigmaSVisits N P):WordSigmaSVisits M P:=by
  induction h₂ with
  | base hz => exact h₁.tail hz
  | tail _ hz ih => exact ih.tail hz
theorem WordSigmaSVisits.period_pos (τ:ℝ) (hτ:Irrational τ) {M N:SL(2,ℤ)}
    (h0:0 <= M 1 0) (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (h:WordSigmaSVisits M N) :
    0 < flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /\
      0 < fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  induction h with
  | base hz =>
      exact flt_and_fltDenominator_pos_of_hjStep M τ hτ (h0.lt_of_ne (Ne.symm hz)) hjac
  | tail h hz ih =>
      obtain ⟨-,hjacY⟩:=ih
      have hYpos:=(h.lowerLeft_nonneg).lt_of_ne (Ne.symm hz)
      exact flt_and_fltDenominator_pos_of_hjStep _ τ hτ hYpos hjacY
end SIC
end
section -- SICs.Cocycle.Modular.Values
noncomputable section
open scoped MatrixGroups
namespace SIC
public def sfIntegralCorrection (k:ℤ) (τ τ' j:ℝ):ℂ :=
  if τ'=τ then (if 0 < k then (j:ℂ) else 1)
  else if 0 < k then
    (j:ℂ)*qPochhammerFin (k - 1) τ τ / qPochhammerFin (k - 1) τ' τ'
  else
    qPochhammerFin (-k) ((k:ℂ)*τ') τ' /
      qPochhammerFin (-k) ((k:ℂ)*τ) τ
@[simp] theorem sfIntegralCorrection_zero (τ τ' j:ℝ) :
    sfIntegralCorrection 0 τ τ' j=1:=by
  simp [sfIntegralCorrection,qPochhammerFin]
@[simp] theorem sfIntegralCorrection_self (k:ℤ) (τ j:ℝ) :
    sfIntegralCorrection k τ τ j=if 0 < k then (j:ℂ) else 1:=by
  simp [sfIntegralCorrection]
open scoped Classical in
public def sfModularCocycleReal (r:Fin 2 -> ℚ) (M:SL(2,ℤ))
    (_hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) (τ:ℝ):ℂ :=
  if IsIntegralIndex r then
    wordSigmaS 0 τ M h0*sfIntegralCorrection (r 1).num τ
      (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
  else
    wordSigmaS (fracSymplecticFormRat r τ) τ M h0 /
      qPochhammerFin (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
        (((fracSymplecticFormRat r τ:ℝ):ℂ) /
          ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
        (((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
theorem sfModularCocycleReal_eq_of_not_isIntegralIndex {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hr:¬ IsIntegralIndex r)
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) (τ:ℝ) :
    sfModularCocycleReal r M hM h0 τ =
      wordSigmaS (fracSymplecticFormRat r τ) τ M h0 /
        qPochhammerFin (nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)))
          (((fracSymplecticFormRat r τ:ℝ):ℂ) /
            ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
          (((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)):=by
  rw [sfModularCocycleReal,if_neg hr]
theorem sfModularCocycleReal_of_isIntegralIndex {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hr:IsIntegralIndex r)
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) (τ:ℝ) :
    sfModularCocycleReal r M hM h0 τ=wordSigmaS 0 τ M h0 *
      sfIntegralCorrection (r 1).num τ (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
        (fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):=by
  rw [sfModularCocycleReal,if_pos hr]
@[simp] theorem sfModularCocycleReal_zero {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup 0) (h0:0 <= M 1 0) (τ:ℝ) :
    sfModularCocycleReal 0 M hM h0 τ=wordSigmaS 0 τ M h0:=by
  have hr:IsIntegralIndex 0:=fun _ => ⟨0,rfl⟩
  simp [sfModularCocycleReal_of_isIntegralIndex hr]
theorem sfModularCocycleReal_integral_of_flt_eq_self
    {r:Fin 2 -> ℚ} {M:SL(2,ℤ)} (hr:IsIntegralIndex r)
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) {τ:ℝ}
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    sfModularCocycleReal r M hM h0 τ=wordSigmaS 0 τ M h0 *
      (if 0 < r 1 then (fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℂ) else 1):=by
  simp [sfModularCocycleReal_of_isIntegralIndex hr,hfix,Rat.num_pos]
@[simp] theorem sfModularCocycleReal_one (r:Fin 2 -> ℚ)
    (hM:(1:SL(2,ℤ)) ∈ gammaSubgroup r)
    (h0:0 <= (1:SL(2,ℤ)) 1 0) (τ:ℝ) :
    sfModularCocycleReal r 1 hM h0 τ=1:=by
  have hz:(1:SL(2,ℤ)) 1 0=0:=by simp
  simp [sfModularCocycleReal,wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    flt_one,fltDenominator_one,nQPInt,nQP,qPochhammerFin]
theorem sfModularCocycleReal_eq_of_nQP {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hr:¬ IsIntegralIndex r)
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) (τ:ℝ) {n:ℤ}
    (hn:(n:ℚ)=nQP r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))) :
    sfModularCocycleReal r M hM h0 τ =
      wordSigmaS (fracSymplecticFormRat r τ) τ M h0 /
        qPochhammerFin n
          (((fracSymplecticFormRat r τ:ℝ):ℂ) /
            ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
          (((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)):=by
  have:nQPInt r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=n:=by
    rw [nQPInt,<- hn,Rat.num_intCast]
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr,this]
public def sfModularCocycleRealInv (r:Fin 2 -> ℚ) (M:SL(2,ℤ))
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) (τ:ℝ):ℂ :=
  (sfModularCocycleReal r M hM h0
    (flt ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))⁻¹
theorem sfModularCocycleRealInv_of_flt_eq_self {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) {τ:ℝ}
    (hτ:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    sfModularCocycleRealInv r M hM h0 τ=(sfModularCocycleReal r M hM h0 τ)⁻¹:=by
  rw [sfModularCocycleRealInv,flt_inv_of_flt_eq_self hτ hfix]
lemma sfModularCocycleReal_congr {r:Fin 2 -> ℚ} {M N:SL(2,ℤ)} (hMN:M=N)
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0)
    (hN:N ∈ gammaSubgroup r) (h0':0 <= N 1 0) (τ:ℝ) :
    sfModularCocycleReal r M hM h0 τ=sfModularCocycleReal r N hN h0' τ:=by
  subst hMN;rfl
public def sfModularCocycleRealTotal (r:Fin 2 -> ℚ) (M:SL(2,ℤ))
    (hM:M ∈ gammaSubgroup r) (τ:ℝ):ℂ :=
  if h:0 <= M 1 0 then
    sfModularCocycleReal r M hM h τ
  else
    (sfModularCocycleReal r M⁻¹ (inv_mem_gammaSubgroup hM)
      (by rw [SL2Z.lowerLeft_inv];omega) (flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))⁻¹
theorem sfModularCocycleRealTotal_of_nonneg {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (h0:0 <= M 1 0) (τ:ℝ) :
    sfModularCocycleRealTotal r M hM τ=sfModularCocycleReal r M hM h0 τ :=
  dif_pos h0
theorem sfModularCocycleRealTotal_inv {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (h0:0 < M 1 0) (τ:ℝ) :
    sfModularCocycleRealTotal r M⁻¹ (inv_mem_gammaSubgroup hM) τ =
      sfModularCocycleRealInv r M hM h0.le τ:=by
  rw [sfModularCocycleRealTotal,dif_neg (by rw [SL2Z.lowerLeft_inv];omega),
    sfModularCocycleRealInv]
  congr 1
  exact sfModularCocycleReal_congr (inv_inv M) _ _ _ _ _
theorem sfModularCocycleRealTotal_inv_of_flt_eq_self {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (h0:0 < M 1 0) {τ:ℝ}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    sfModularCocycleRealTotal r M⁻¹ (inv_mem_gammaSubgroup hM) τ =
      (sfModularCocycleRealTotal r M hM τ)⁻¹:=by
  rw [sfModularCocycleRealTotal_inv hM h0,
    sfModularCocycleRealInv_of_flt_eq_self hM h0.le hden hfix,
    sfModularCocycleRealTotal_of_nonneg hM h0.le]
lemma sfModularCocycleRealTotal_congr {r:Fin 2 -> ℚ} {M N:SL(2,ℤ)} (hMN:M=N)
    (hM:M ∈ gammaSubgroup r)
    (hN:N ∈ gammaSubgroup r) (τ:ℝ) :
    sfModularCocycleRealTotal r M hM τ=sfModularCocycleRealTotal r N hN τ:=by
  subst hMN;rfl
lemma sfModularCocycleRealTotal_congr_index {r s:Fin 2 -> ℚ} (hrs:r=s)
    {M:SL(2,ℤ)} (hM:M ∈ gammaSubgroup r)
    (hM':M ∈ gammaSubgroup s) (τ:ℝ) :
    sfModularCocycleRealTotal r M hM τ=sfModularCocycleRealTotal s M hM' τ:=by
  subst s;rfl
theorem sfModularCocycleRealTotal_inv_of_lowerLeft_ne_zero {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r)
    (h0:(M:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0 ≠ 0) {τ:ℝ}
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0)
    (hfix:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ) :
    sfModularCocycleRealTotal r M⁻¹ (inv_mem_gammaSubgroup hM) τ =
      (sfModularCocycleRealTotal r M hM τ)⁻¹:=by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hinvpos:0 < ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:=by
      rw [SL2Z.lowerLeft_inv];omega
    have hfix':flt ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ :=
      flt_inv_of_flt_eq_self hden hfix
    have hden':fltDenominator ((M⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=by
      intro h
      have hmul:=fltDenominator_inv_mul_self_of_flt_eq_self hden hfix
      rw [h,zero_mul] at hmul
      exact zero_ne_one hmul
    have h:=sfModularCocycleRealTotal_inv_of_flt_eq_self (inv_mem_gammaSubgroup hM)
      hinvpos hden' hfix'
    rw [sfModularCocycleRealTotal_congr (inv_inv M) _ hM] at h
    rw [h,inv_inv]
  · exact sfModularCocycleRealTotal_inv_of_flt_eq_self hM hpos hden hfix
open scoped Classical in
public noncomputable def sfModularCocycleReal' (r:Fin 2 -> ℚ) (M:SL(2,ℤ)) (τ:ℝ):ℂ :=
  if h:M ∈ gammaSubgroup r then
    sfModularCocycleRealTotal r M h τ
  else 0
theorem sfModularCocycleReal'_of_mem {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) (τ:ℝ) :
    sfModularCocycleReal' r M τ=sfModularCocycleRealTotal r M hM τ :=
  dif_pos hM
theorem qPochhammerFin_nQPInt_ne_zero_of_irrational {r:Fin 2 -> ℚ} (hr:¬ IsIntegralIndex r)
    (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) {τ:ℝ} (hτ:Irrational τ)
    (hden:fltDenominator M τ ≠ 0) :
    qPochhammerFin (nQPInt r M)
        (((fracSymplecticFormRat r τ:ℝ):ℂ) / ((fltDenominator M τ:ℝ):ℂ))
        (((flt M τ:ℝ):ℂ)) ≠ 0:=by
  have hlat:=sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr M hden
  rw [<- Complex.ofReal_div]
  refine qPochhammerFin_ne_zero_of_forall_ne_int _ _ _ fun k _ m hkm => ?_
  exact hlat (-k) m (by push_cast;linarith)
end SIC
end
end
section -- SICs.Cocycle.Word.Shifts
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
private lemma flt_mul_fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℝ)
    (hden:fltDenominator N τ ≠ 0) :
    flt N τ*fltDenominator N τ=(N 0 0:ℝ)*τ+(N 0 1:ℝ):=by
  have hden':(N 1 0:ℝ)*τ+(N 1 1:ℝ) ≠ 0:=hden
  unfold flt fltDenominator
  exact div_mul_cancel₀ _ hden'
theorem SigmaSLatticeFree.div_fltDenominator {τ z:ℝ} (h:SigmaSLatticeFree τ z)
    {N:Matrix (Fin (2)) (Fin (2)) (ℤ)} (hden:fltDenominator N τ ≠ 0) :
    SigmaSLatticeFree (flt N τ) (z / fltDenominator N τ):=by
  have hJval:fltDenominator N τ=(N 1 0:ℝ)*τ+(N 1 1:ℝ):=rfl
  have hnum:=flt_mul_fltDenominator N τ hden
  intro a b hab
  refine h (a*N 0 0+b*N 1 0) (a*N 0 1+b*N 1 1) ?_
  rw [div_eq_iff hden] at hab
  rw [hab,add_mul,mul_assoc,hnum,hJval]
  push_cast
  ring
theorem div_fltDenominator_add_lattice (M:SL(2,ℤ))
    (τ z:ℝ) (a b:ℤ)
    (hden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0) :
    (z+(a:ℝ)*τ+(b:ℝ)) /
        fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      z / fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
        ((a*M 1 1 - b*M 1 0:ℤ):ℝ) *
          flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
        + ((-(a*M 0 1)+b*M 0 0:ℤ):ℝ):=by
  have hJval:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      (M 1 0:ℝ)*τ+(M 1 1:ℝ):=rfl
  have hnum:=flt_mul_fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ hden
  have hdetR:(M 0 0:ℝ)*(M 1 1:ℝ) - (M 0 1:ℝ)*(M 1 0:ℝ)=1:=by
    exact det_fin_two_cast_eq_one M
  rw [div_eq_iff hden,add_mul,add_mul,div_mul_cancel₀ _ hden,mul_assoc,hnum,hJval]
  push_cast
  linear_combination (-((a:ℝ)*τ+(b:ℝ)))*hdetR
private lemma wordSigmaS_lattice_shift_base {τ:ℝ} (z:ℝ) (a b:ℤ) (M:SL(2,ℤ))
    (h0:0 <= M 1 0) (hz:M 1 0=0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    wordSigmaS (z+a*τ+b) τ M h0 *
        qPochhammerFin (a*M 1 1 - b*M 1 0)
          ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
          ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      wordSigmaS z τ M h0*qPochhammerFin a (z:ℂ) (τ:ℂ):=by
  have hindex:a*M 1 1 - b*M 1 0=a:=by
    rw [(diag_eq_one_of_lowerLeft_eq_zero hz hjac).2,hz];ring
  rw [wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    hindex,fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac,
    flt_eq_add_of_lowerLeft_eq_zero hz hjac,one_mul,one_mul,Complex.ofReal_one,div_one,
    show ((τ+(M 0 1:ℝ):ℝ):ℂ)=((τ:ℝ):ℂ)+((M 0 1:ℤ):ℂ) from by push_cast;ring]
  exact qPochhammerFin_tau_add_intCast a (z:ℂ) τ (M 0 1)
private lemma qPochhammerFin_lattice_hjStep {τ:ℝ} (hτ:Irrational τ)
    (z:ℝ) (a b:ℤ) {M N:SL(2,ℤ)} (hN:(hjStep M).2=N) :
    qPochhammerFin (a*M 1 1 - b*M 1 0)
            ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
            ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
          qPochhammerFin (-(-(a*N 0 1)+b*N 0 0))
            ((z:ℂ) / ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) /
              ((flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
            (-1 / ((flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)):=by
  have hN00:N 0 0=M 1 0:=by rw [<- hN];exact (hjStep_snd_entries M).1
  have hN01:N 0 1=M 1 1:=by rw [<- hN];exact hjStep_snd_topRight M
  have hMden:fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
        fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [<- hN];exact fltDenominator_hjStep M τ hτ
  have hMflt:flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ =
      ((hjStep M).1:ℝ) - 1 / flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
    rw [<- hN];exact flt_hjStep M τ hτ
  rw [show a*M 1 1 - b*M 1 0=-(-(a*N 0 1)+b*N 0 0) from by
        rw [hN00,hN01];ring,
    hMden,hMflt,
    show ((((hjStep M).1:ℝ) - 1 / flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
        (((-1 / flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ)):ℂ)+((hjStep M).1:ℂ)
      from by push_cast;ring,
    qPochhammerFin_tau_add_intCast _ _
      ((-1 / flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ)
      (hjStep M).1]
  congr 1
  · push_cast;ring
  · push_cast;ring
private lemma wordSigmaS_lattice_shift_step {τ:ℝ} (hτ:Irrational τ)
    (z:ℝ) (a b:ℤ) (hlat:SigmaSLatticeFree τ z) {M N:SL(2,ℤ)}
    (h0:0 <= M 1 0) (hz:M 1 0 ≠ 0) (hN:(hjStep M).2=N) (h0N:0 <= N 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (hih :
    wordSigmaS (z+a*τ+b) τ N h0N *
        qPochhammerFin (a*N 1 1 - b*N 1 0)
          ((z:ℂ) / ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
          ((flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      wordSigmaS z τ N h0N*qPochhammerFin a (z:ℂ) (τ:ℂ)) :
    wordSigmaS (z+a*τ+b) τ M h0 *
        qPochhammerFin (a*M 1 1 - b*M 1 0)
          ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
          ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      wordSigmaS z τ M h0*qPochhammerFin a (z:ℂ) (τ:ℂ):=by
  have hpos:0 < M 1 0:=h0.lt_of_ne (Ne.symm hz)
  obtain ⟨hνpos,hJpos⟩:=flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
  rw [hN] at hνpos hJpos
  have hJ0:=hJpos.ne'
  have harg:=div_fltDenominator_add_lattice N τ z a b hJ0
  have hss:=sigmaSHonest_lattice_shift
    (z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
    (flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (a*N 1 1 - b*N 1 0)
    (-(a*N 0 1)+b*N 0 0) hνpos (hlat.div_fltDenominator hJ0)
  rw [show ((z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      (z:ℂ) / ((fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) from by
    push_cast;ring] at hss
  rw [wordSigmaS_step (z+a*τ+b) τ h0 hz hN h0N,wordSigmaS_step z τ h0 hz hN h0N,
    qPochhammerFin_lattice_hjStep hτ z a b hN,harg]
  linear_combination (wordSigmaS (z+a*τ+b) τ N h0N)*hss +
    (sigmaSHonest (z / fltDenominator (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (flt (N:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))*hih
theorem wordSigmaS_lattice_shift {τ:ℝ} (hτ:Irrational τ) (z:ℝ) (a b:ℤ)
    (hlat:SigmaSLatticeFree τ z) (M:SL(2,ℤ)) (h0:0 <= M 1 0)
    (hjac:0 < fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) :
    wordSigmaS (z+a*τ+b) τ M h0 *
        qPochhammerFin (a*M 1 1 - b*M 1 0)
          ((z:ℂ) / ((fltDenominator (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ))
          ((flt (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:ℝ):ℂ) =
      wordSigmaS z τ M h0*qPochhammerFin a (z:ℂ) (τ:ℂ):=by
  induction M,h0 using wordSigmaS.induct with
  | case1 M h0 hz _ => exact wordSigmaS_lattice_shift_base z a b M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      have hJpos:=(flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac).2
      exact wordSigmaS_lattice_shift_step hτ z a b hlat h0 hz rfl h0N hjac (ih hJpos)
end SIC
end

namespace WZ_SM0
open scoped Classical Topology
public def m0 : Prop := type_of% @SIC.wordSigmaS_lattice_shift
end WZ_SM0

section
namespace OMA.R_wp_zauner_s_conjecture_R2
def H1 : Prop := WZ_SM0.m0
def H2 : Prop := WZ_SM0.m0 → ∀ d : ℕ, 2 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, OMA.S_wp_zauner_s_conjecture.herm d φ φ = 1 ∧ ∀ a b : ZMod d × ZMod d, a ≠ b → ‖OMA.S_wp_zauner_s_conjecture.herm d (OMA.S_wp_zauner_s_conjecture.displace d a.1 a.2 φ) (OMA.S_wp_zauner_s_conjecture.displace d b.1 b.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)
theorem main : H1 → H2 → type_of% @OMA.S_wp_zauner_s_conjecture.main :=
  fun h1 h2 => h2 h1
end OMA.R_wp_zauner_s_conjecture_R2
end
