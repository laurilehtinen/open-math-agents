import OMAReductions.R_mo_504015_R3_H2_R1
import Mathlib

/-!
Proves `OMA.R_mo_504015_R3_H2_R1.H1` (effective Dedekind von Mangoldt bound and Prime Ideal
Theorem under ERH). Adapted under Apache-2.0 from `open-math-agents`
`proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean`
(AxiomMath/DedekindZetaZeroFree, LeanPool/lean-pool, @senamakel, @aliuyar1234, @pyaf,
PrimeNumberTheoremAnd, artin-grh; Copyright (c) 2026 The FLT Project / Imperial College London).
-/

namespace ERH
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2
end ERH

/-!
# Dedekind zeta bounds for the Artin tail

Adapted under Apache-2.0 from AxiomMath/DedekindZetaZeroFree at
15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 and LeanPool/lean-pool at
68aa6ee63d20ad76bcc15f595adfc72949991f06. Port from the ERH H1 reference.
Includes Kummer degree positivity and tail components adapted under Apache-2.0
from @senamakel (parts.i.R1.H2/H3/H4), @aliuyar1234, @pyaf (parts.ii.R1), PrimeNumberTheoremAnd, and artin-grh.
Copyright (c) 2026 The FLT Project. All rights reserved.
Authors: The FLT Project
Copyright (c) 2026 Imperial College London. All rights reserved.
-/
section
noncomputable section
open Finset MeasureTheory Module NumberField NumberField.InfinitePlace
 NumberField.Units Set dirichletUnitTheorem
namespace Z0.T0
open mixedEmbedding mixedEmbedding.fundamentalCone
variable {K:Type*} [Field K] [NumberField K]
open scoped Classical in
abbrev qd (K:Type*) [Field K] [NumberField K]:Set (realSpace K):=
 Set.univ.pi fun w=>if w=w₀ then Set.univ else Set.Ico 0 1
lemma vb:MeasurableSet (qd K):=by
 classical
 refine MeasurableSet.univ_pi fun _=>?_
 split_ifs
 . simp
 . simp
lemma qcv (x:realSpace K):x∈qd K <-> ∀ w,w≠w₀->x w∈Set.Ico 0 1:=by simp
open scoped Classical in
def qn0 (x:realSpace K):InfinitePlace K->ℤ :=
 fun w=>if w=w₀ then 0 else ⌊x w⌋
open scoped Classical in
def qn (z:{w:InfinitePlace K // w≠w₀}->ℤ):realSpace K:=
 fun w=>if hw:w=w₀ then 0 else z ⟨w,hw⟩
open scoped Classical in
def qb (z:{w:InfinitePlace K // w≠w₀}->ℤ):(𝓞 K)ˣ:=
 ∏ i,fundSystem K (equivFinRank.symm i)^z i
lemma qbx (x:realSpace K) (z:{w:InfinitePlace K // w≠w₀}->ℤ):expMapBasis (x+qn z) = (fun w=>w (qb z))*expMapBasis x:=by
 classical
 ext w
 rw [expMapBasis_apply',expMapBasis_apply']
 simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
 have hradial :
     (x+qn z) w₀=x w₀:=by
   simp [qn]
 have hcoord (i:{w:InfinitePlace K // w≠w₀}) :
     (x+qn z) i=x i+(z i:ℝ):=by
   simp [qn,i.prop]
 have hrpow (i:{w:InfinitePlace K // w≠w₀}) :
     w (fundSystem K (equivFinRank.symm i)) ^
         (x i+(z i:ℝ)) =
       w (fundSystem K (equivFinRank.symm i))^x i *
         w (fundSystem K (equivFinRank.symm i))^z i:=by
   rw [Real.rpow_add_intCast]
   simp
 rw [hradial]
 simp_rw [hcoord,hrpow]
 rw [Finset.prod_mul_distrib]
 have hunit :
     w (qb z) =
       ∏ i,w (fundSystem K (equivFinRank.symm i))^z i:=by
   rw [qb,Units.coe_prod,map_prod,map_prod]
   apply Finset.prod_congr rfl
   intro i _
   cases z i <;> simp [zpow_negSucc,map_inv₀]
 grind
open scoped Classical in
def q4 (z:{w:InfinitePlace K // w≠w₀}->ℤ):Set (realSpace K):=
 (fun x=>x-qn z) ⁻¹' qd K
lemma qa7 (z:{w:InfinitePlace K // w≠w₀}->ℤ):MeasurableSet (q4 z):=
 (measurable_id.sub_const _)
  vb
lemma qap (x:realSpace K) (z:{w:InfinitePlace K // w≠w₀}->ℤ):x∈q4 z <-> (fun i:{w:InfinitePlace K // w≠w₀}=>qn0 x i)=z:=by
 rw [q4,Set.mem_preimage,
   qcv]
 constructor
 . intro hx
   funext i
   have hi:=hx i i.prop
   have hi':x i-(z i:ℝ)∈Set.Ico 0 1:=by
     simpa [qn,i.prop] using hi
   have hfloor :
       ⌊x i-(z i:ℝ)⌋=0 :=
     Int.floor_eq_zero_iff.mpr hi'
   simp only [Int.floor_sub_intCast] at hfloor
   simpa [qn0,i.prop] using sub_eq_zero.mp hfloor
 . intro hz w hw
   have hfloor:=congr_fun hz ⟨w,hw⟩
   have hfloor':⌊x w⌋=z ⟨w,hw⟩:=by
     simpa [qn0,hw] using hfloor
   have hshift :
       qn z w=(z ⟨w,hw⟩:ℝ):=by
     simp [qn,hw]
   simp only [Pi.sub_apply,hshift]
   rw [<- hfloor']
   simpa only [Int.fract] using
     (show Int.fract (x w)∈Set.Ico (0:ℝ) 1 from
       ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
lemma qak:Pairwise fun (z z':{w:InfinitePlace K // w≠w₀}->ℤ) => Disjoint (q4 z) (q4 z'):=by
 intro z z' hne
 rw [Set.disjoint_left]
 intro x hx hx'
 have hz:=(qap x z).mp hx
 have hz':=(qap x z').mp hx'
 simp_all
lemma zz:⋃ z:{w:InfinitePlace K // w≠w₀}->ℤ, q4 z=Set.univ:=by
 ext x
 simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
 exact ⟨fun i=>qn0 x i,
  (qap _ _).mpr rfl⟩
lemma qgg (z:{w:InfinitePlace K // w≠w₀}->ℤ):q4 z = (fun x=>x+qn z) '' qd K:=by
 ext x
 constructor
 . intro hx
   refine ⟨x-qn z,hx,?_⟩
   simp
 . rintro ⟨y,hy,rfl⟩
   simpa [q4] using hy
lemma qbq
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:realSpace K->E)
   (z:{w:InfinitePlace K // w≠w₀}->ℤ) :
   (∫ x in q4 z,f x) =
     ∫ x in qd K,
       f (x+qn z):=by
 rw [qgg]
 let e:realSpace K ≃ᵐ realSpace K :=
   MeasurableEquiv.addRight (qn z)
 have he:MeasurePreserving e volume volume :=
   ⟨e.measurable,by
     simpa [e] using
       (map_add_right_eq_self volume (qn z))⟩
 exact he.setIntegral_image_emb e.measurableEmbedding f
   (qd K)
lemma qbh
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:realSpace K->E) (hf:Integrable f) :
   (∫ x,f x) =
     ∑' z:{w:InfinitePlace K // w≠w₀}->ℤ,
       ∫ x in q4 z,f x:=by
 calc
   (∫ x,f x) =
       ∫ x in ⋃ z:{w:InfinitePlace K // w≠w₀}->ℤ,
         q4 z,f x:=by
     rw [zz,setIntegral_univ]
   _=_:=integral_iUnion qa7
     qak (by
       rw [zz]
       simp_all)
lemma qbu
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:realSpace K->E) (hf:Integrable f) :
   (∫ x,f x) =
     ∑' z:{w:InfinitePlace K // w≠w₀}->ℤ,
       ∫ x in qd K,
         f (x+qn z):=by
 rw [qbh f hf]
 congr 1
 funext z
 exact qbq f z
open scoped Classical in
lemma qdi
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s:Set (realSpace K)} (hs:MeasurableSet s)
   (f:realSpace K->E) :
   (∫ q in expMapBasis '' s,f q) =
     ∫ x in s,
       (Real.exp (x w₀*Module.finrank ℚ K) *
         (∏ w:{w:InfinitePlace K // IsComplex w},
           expMapBasis x w.1)⁻¹ *
         2⁻¹^nrComplexPlaces K*Module.finrank ℚ K*regulator K) •
           f (expMapBasis x):=by
 rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
   (fun x _=>(hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
   (injective_expMapBasis K).injOn]
 apply setIntegral_congr_fun hs
 intro x _
 change |(fderiv_expMapBasis K x).det| • f (expMapBasis x)=_
 rw [abs_det_fderiv_expMapBasis]
open scoped Classical in
lemma qgc
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s:Set (realSpace K)} (hs:MeasurableSet s)
   (f:realSpace K->E) :
   IntegrableOn f (expMapBasis '' s) <->
     IntegrableOn
       (fun x =>
         (Real.exp (x w₀*Module.finrank ℚ K) *
           (∏ w:{w:InfinitePlace K // IsComplex w},
             expMapBasis x w.1)⁻¹ *
           2⁻¹^nrComplexPlaces K*Module.finrank ℚ K*regulator K) •
             f (expMapBasis x))
       s:=by
 rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
   (fun x _=>(hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
   (injective_expMapBasis K).injOn]
 apply integrableOn_congr_fun _ hs
 intro x _
 dsimp only
 rw [abs_det_fderiv_expMapBasis]
end Z0.T0
end
end
section
noncomputable section
namespace Z0.AbelianQuotient.T0
variable {ι:Type*}
def qo (x:ι->ℝ):UnitAddTorus ι :=
 fun i=>(x i:UnitAddCircle)
lemma isOpenQuotientMap_torusQuotientMap:IsOpenQuotientMap (qo:(ι->ℝ)->UnitAddTorus ι):=by
 change IsOpenQuotientMap
  (Pi.map fun _:ι=>((↑):ℝ->UnitAddCircle))
 exact IsOpenQuotientMap.piMap fun _ =>
  QuotientAddGroup.isOpenQuotientMap_mk
lemma qef:Function.Surjective (qo:(ι->ℝ)->UnitAddTorus ι):=
 isOpenQuotientMap_torusQuotientMap.surjective
lemma qee
   {x y:ι->ℝ} (h:qo x=qo y) :
   ∃ n:ι->ℤ,y=x+fun i=>(n i:ℝ):=by
 classical
 have hi (i:ι) :
     ∃ n:ℤ,y i=x i+(n:ℝ):=by
   have hz:((y i-x i:ℝ):UnitAddCircle)=0:=by
     change (y i:UnitAddCircle)-(x i:UnitAddCircle)=0
     rw [sub_eq_zero]
     exact (congrFun h i).symm
   obtain ⟨n,hn⟩ :=
     (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
   grind
 choose n hn using hi
 exact ⟨n,funext hn⟩
lemma qjp (x:ι->ℝ) (n:ι->ℤ):qo (x+fun i=>(n i:ℝ)) = qo x:=by
 ext i
 simp [qo]
noncomputable def vr (f:(ι->ℝ)->ℂ) (x:ι->ℝ):ℂ :=
 ∑' n:ι->ℤ,f (x+fun i=>(n i:ℝ))
lemma qjt (f:(ι->ℝ)->ℂ) (x:ι->ℝ) (k:ι->ℤ):vr f (x+fun i=>(k i:ℝ)) = vr f x:=by
 unfold vr
 calc
   (∑' n:ι->ℤ,
       f ((x+fun i=>(k i:ℝ))+fun i=>(n i:ℝ))) =
       ∑' n:ι->ℤ,
         f (x+fun i=>((k+n) i:ℝ)):=by
     apply tsum_congr
     intro n
     congr 1
     funext i
     simp [add_assoc]
   _=∑' n:ι->ℤ,f (x+fun i=>(n i:ℝ)) :=
     Equiv.tsum_eq (Equiv.addLeft k)
       (fun n:ι->ℤ=>f (x+fun i=>(n i:ℝ)))
lemma qde (f:(ι->ℝ)->ℂ) {x y:ι->ℝ} (h:qo x=qo y):vr f x=vr f y:=by
 obtain ⟨n,rfl⟩:=qee h
 exact (qjt f x n).symm
noncomputable def qo8 {A:Type*} (f:(ι->ℝ)->A):UnitAddTorus ι->A:=
 fun x=>f (Function.surjInv qef x)
lemma qct {A:Type*} (f:(ι->ℝ)->A) (hf:∀ x y,qo x=qo y->f x=f y):qo8 f ∘ qo=f:=by
 funext x
 apply hf
 exact Function.rightInverse_surjInv
  qef (qo x)
lemma qm0 {A:Type*} [TopologicalSpace A] (f:(ι->ℝ)->A) (hfc:Continuous f) (hf:∀ x y,qo x=qo y->f x=f y):Continuous (qo8 f):=by
 apply isOpenQuotientMap_torusQuotientMap.continuous_comp_iff.mp
 simpa [qct f hf] using hfc
noncomputable def qj0 {A:Type*} [TopologicalSpace A] (f:(ι->ℝ)->A) (hfc:Continuous f) (hf:∀ x y,qo x=qo y->f x=f y):C(UnitAddTorus ι,A):=
 ⟨qo8 f,qm0 f hfc hf⟩
@[simp]
lemma qd3
   {A:Type*} [TopologicalSpace A]
   (f:(ι->ℝ)->A) (hfc:Continuous f)
   (hf:∀ x y,qo x=qo y->f x=f y)
   (x:ι->ℝ) :
   qj0 f hfc hf (qo x)=f x :=
 congrFun (qct f hf) x
noncomputable def qjz (f:(ι->ℝ)->ℂ) (hf:Continuous (vr f)):C(UnitAddTorus ι,ℂ):=
 qj0 (vr f) hf
  (fun _x _y h=>qde f h)
@[simp]
lemma qcb (f:(ι->ℝ)->ℂ) (hf:Continuous (vr f)) (x:ι->ℝ):qjz f hf (qo x) = vr f x:=
 qd3 _ _ _ x
end Z0.AbelianQuotient.T0
namespace Z0.AbelianQuotient.T0
variable {ι:Type*} [Fintype ι]
lemma qj7 (n:ι->ℤ) (x:ι->ℝ):UnitAddTorus.mFourier n (qo x) = Complex.exp (2*Real.pi*Complex.I * ∑ i,(n i:ℂ)*(x i:ℂ)):=by
 simp only [UnitAddTorus.mFourier,qo,
  ContinuousMap.coe_mk,fourier_coe_apply]
 rw [<- Complex.exp_sum]
 push_cast
 rw [Finset.mul_sum]
 ring_nf
lemma qij (n:ι->ℤ) (x:ι->ℝ):UnitAddTorus.mFourier (-n) (qo x) = Complex.exp (-2*Real.pi*Complex.I * ∑ i,(n i:ℂ)*(x i:ℂ)):=by
 rw [qj7]
 simp
@[simp]
lemma qh0 (n:ι->ℤ) (x:ι->ℝ):‖UnitAddTorus.mFourier n (qo x)‖=1:=by
 simp only [UnitAddTorus.mFourier,qo,
  ContinuousMap.coe_mk,norm_prod,fourier_coe_apply]
 apply Finset.prod_eq_one
 intro i _
 rw [Complex.norm_exp]
 simp
end Z0.AbelianQuotient.T0
section
open Module Submodule
open scoped RealInnerProductSpace
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E]
lemma v7 [InnerProductSpace ℝ E]:(innerₗ E).Nondegenerate:=by
 constructor
 . intro x hx
   exact inner_self_eq_zero.mp (hx x)
 . intro x hx
   exact inner_self_eq_zero.mp (hx x)
noncomputable def qaz [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L) :
   Basis ι ℝ E :=
 LinearMap.BilinForm.dualBasis (innerₗ E) v7
   (b.ofZLatticeBasis ℝ L)
lemma qj9 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L)
   (i:ι) (x:E) :
   inner ℝ (qaz L b i) x =
     (b.ofZLatticeBasis ℝ L).repr x i:=by
 change (innerₗ E) (qaz L b i) x=_
 simp [qaz,LinearMap.BilinForm.dualBasis,
   Basis.coe_dualBasis]
noncomputable def dualLattice [InnerProductSpace ℝ E] (L:Submodule ℤ E):Submodule ℤ E:=
 LinearMap.BilinForm.dualSubmodule (innerₗ E) L
lemma qjk [InnerProductSpace ℝ E] (L:Submodule ℤ E) (y:E):y∈dualLattice L<->∀ x:L,∃ n:ℤ,inner ℝ y (x:E)=n:=by
 constructor
 . intro hy x
   obtain ⟨n,hn⟩:=Submodule.mem_one.mp (hy x x.2)
   exact ⟨n,hn.symm⟩
 . intro hy x hx
   obtain ⟨n,hn⟩:=hy ⟨x,hx⟩
   simp_all
lemma qf0 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L) :
   span ℤ (Set.range (qaz L b))=dualLattice L:=by
 unfold dualLattice qaz
 calc
   span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E)
     v7 (b.ofZLatticeBasis ℝ L))) =
       LinearMap.BilinForm.dualSubmodule (innerₗ E)
         (span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) :=
     (LinearMap.BilinForm.dualSubmodule_span_of_basis
       (innerₗ E) v7 (b.ofZLatticeBasis ℝ L)).symm
   _=LinearMap.BilinForm.dualSubmodule (innerₗ E) L:=by
     rw [b.ofZLatticeBasis_span ℝ]
instance dualLattice.instDiscreteTopology [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]:DiscreteTopology (dualLattice L):=by
 classical
 rw [<- qf0 L (Free.chooseBasis ℤ L)]
 infer_instance
noncomputable def z5 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L) :
   Basis ι ℤ (dualLattice L) :=
 ((qaz L b).restrictScalars ℤ).map
   (LinearEquiv.ofEq _ _ (qf0 L b))
@[simp]
lemma qjv [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L)
   (i:ι) :
   ((z5 L b i:dualLattice L):E) =
     qaz L b i:=by
 rw [z5,Basis.map_apply]
 simp
end Z0.AbelianQuotient.T0
end
section
open Filter Asymptotics
open scoped Topology
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E]
noncomputable def qg (a:ℝ) (x:E):ℂ :=
 Complex.exp (-(a:ℂ)*(‖x‖:ℂ)^2)
lemma z1 (a:ℝ) (x:E):‖qg a x‖=Real.exp (-a*‖x‖^2):=by
 have hvalue :
   qg a x =
    ((Real.exp (-a*‖x‖^2):ℝ):ℂ):=by
  unfold qg
  simp
 rw [hvalue,Complex.norm_real,
  Real.norm_of_nonneg (Real.exp_pos _).le]
lemma qi7
   {a:ℝ} (ha:0<=a) (y z:E) :
   ‖qg a (y+z)‖ <=
     Real.exp (a*‖y‖^2)*‖qg (a/2) z‖:=by
 rw [z1,z1,<- Real.exp_add]
 apply Real.exp_le_exp.mpr
 have htri:‖z‖<=‖y+z‖+‖y‖:=by
   calc
     ‖z‖=‖(y+z)-y‖:=by simp
     _<=‖y+z‖+‖y‖:=norm_sub_le _ _
 have hsquare :
     ‖z‖^2<=2*‖y+z‖^2+2*‖y‖^2:=by
   nlinarith [sq_nonneg (‖y+z‖ - ‖y‖),
     norm_nonneg z,norm_nonneg (y+z),norm_nonneg y]
 nlinarith
lemma v6 [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] {a:ℝ} (ha:0 < a):Summable (fun x:L=>qg a (x:E)):=by
 let r:ℝ:=-(Module.finrank ℤ L+1)
 have hr:r < -(Module.finrank ℤ L:ℝ):=by grind
 have hclosed:IsClosed (L:Set E) :=
  by
   change IsClosed (L.toAddSubgroup:Set E)
   exact AddSubgroup.isClosed_of_discrete
 have htend :
   Tendsto (norm ∘ ((↑):L->E)) cofinite atTop :=
  tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
   hclosed.isClosedEmbedding_subtypeVal
 have hdecay :=
  (rexp_neg_quadratic_isLittleO_rpow_atTop
   (a:=-a) (b:=0) (by grind) r).isBigO.comp_tendsto htend
 have hreal :
   Summable (fun x:L=>Real.exp (-a*‖(x:E)‖^2)):=by
  obtain ⟨c,hc,hbound⟩:=hdecay.exists_pos
  apply ((ZLattice.summable_norm_rpow L r hr).mul_left c).of_norm_bounded_eventually
  filter_upwards [hbound.bound] with x hx
  simpa [Function.comp_apply,Real.norm_of_nonneg (Real.exp_pos _).le,
   Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx
 apply hreal.of_norm_bounded
 intro x
 rw [z1]
end Z0.AbelianQuotient.T0
end
section
open Module
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E]
noncomputable def zw (L:Submodule ℤ E) (a:ℝ):ℂ:=
 ∑' x:L,qg a (x:E)
lemma qfe [NormedSpace ℝ E] (L:Submodule ℤ E) (e:E ≃ₗᵢ[ℝ] E) (a:ℝ):zw (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap) a = zw L a:=by
 let eZ:E ≃ₗ[ℤ] E:=e.toLinearEquiv.restrictScalars ℤ
 let eL :
   L ≃ₗ[ℤ] L.map eZ.toLinearMap :=
  Submodule.equivMapOfInjective eZ.toLinearMap eZ.injective L
 rw [zw,zw,<- eL.toEquiv.tsum_eq]
 apply tsum_congr
 intro x
 unfold qg
 rw [show ((eL.toEquiv x:L.map eZ.toLinearMap):E)=e x by rfl,
  e.norm_map]
lemma qlt [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] {a:ℝ} (ha:0 < a):Summable (fun x:L=>qg a (x:E)):=
 v6 L ha
noncomputable def qbc [InnerProductSpace ℝ E] (L:Submodule ℤ E) (a:ℝ):ℂ:=
 zw (dualLattice L) a
end Z0.AbelianQuotient.T0
end
section
open Module
open scoped RealInnerProductSpace
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]
noncomputable def qcg (L:Submodule ℤ E) (b:Basis ι ℤ L) (n:ι->ℤ):E :=
 (b.equivFun.symm n:L)
noncomputable def v1 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι] (b:Basis ι ℤ L) (n:ι->ℤ):E:=
 ((z5 L b).equivFun.symm n:dualLattice L)
lemma qbv [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι] (b:Basis ι ℤ L) (n:ι->ℤ) (x:ι->ℝ):inner ℝ (v1 L b n) ((b.ofZLatticeBasis ℝ L).equivFun.symm x) = ∑ i,(n i:ℝ)*x i:=by
 rw [v1,Basis.equivFun_symm_apply]
 have hn :
   ((↑(∑ i,n i • z5 L b i) :
     dualLattice L):E) =
    ∑ i,(n i:ℝ) • qaz L b i:=by
  change (dualLattice L).subtype
   (∑ i,n i • z5 L b i)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have hd :
    (dualLattice L).subtype (z5 L b i) =
     qaz L b i :=
   qjv L b i
  rw [hd]
  exact (Int.cast_smul_eq_zsmul ℝ (n i)
   (qaz L b i)).symm
 rw [hn,sum_inner]
 have hrepr (i:ι) :
   (b.ofZLatticeBasis ℝ L).repr
     ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i=x i:=by
  change (b.ofZLatticeBasis ℝ L).equivFun
   ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i=x i
  rw [LinearEquiv.apply_symm_apply]
 simp_rw [real_inner_smul_left,
  qj9,hrepr]
lemma qg7 (L:Submodule ℤ E) (b:Basis ι ℤ L) (a:ℝ):zw L a = ∑' n:ι->ℤ,qg a (qcg L b n):=by
 symm
 simpa [zw,qcg] using
  (Equiv.tsum_eq b.equivFun.toEquiv.symm
   (fun x:L=>qg a (x:E)))
lemma qfh [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι] (b:Basis ι ℤ L) (a:ℝ):qbc L a = ∑' n:ι->ℤ,qg a (v1 L b n):=by
 symm
 simpa [qbc,zw,v1] using
  (Equiv.tsum_eq (z5 L b).equivFun.toEquiv.symm
   (fun x:dualLattice L=>qg a (x:E)))
end Z0.AbelianQuotient.T0
end
section
open Module
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]
noncomputable def vl [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (x:ι->ℝ):ℂ:=
 qg a ((b.ofZLatticeBasis ℝ L).equivFun.symm x)
noncomputable def zn [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L):C(ι->ℝ,E):=
 let e:=LinearEquiv.toContinuousLinearEquiv
  (b.ofZLatticeBasis ℝ L).equivFun.symm
 ⟨e,e.continuous⟩
lemma qip [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ):Continuous (vl L b a):=by
 classical
 unfold vl qg
 have hlin:Continuous fun x:ι->ℝ =>
   (b.ofZLatticeBasis ℝ L).equivFun.symm x :=
  (LinearEquiv.toContinuousLinearEquiv
   (b.ofZLatticeBasis ℝ L).equivFun.symm).continuous
 fun_prop
lemma qbd [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (n:ι->ℤ):(b.ofZLatticeBasis ℝ L).equivFun.symm (fun i=>(n i:ℝ)) = qcg L b n:=by
 rw [Basis.equivFun_symm_apply,qcg,
  Basis.equivFun_symm_apply]
 have hcoe :
   ((↑(∑ i,n i • b i):L):E) =
    ∑ i,n i • (b i:E):=by simp
 rw [hcoe]
 apply Finset.sum_congr rfl
 intro i _
 rw [Basis.ofZLatticeBasis_apply]
 exact Int.cast_smul_eq_zsmul ℝ (n i) (b i:E)
noncomputable def q1 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (n:ι->ℤ):C(ι->ℝ,ℂ):=
 ⟨fun x=>vl L b a
   (x+fun i=>(n i:ℝ)),
  (qip L b a).comp
   (continuous_id.add (continuous_pi fun _=>continuous_const))⟩
lemma qdb [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a):Summable (fun n:ι->ℤ => ‖qg a (qcg L b n)‖):=by
 have hs:=(Equiv.summable_iff
  (e:=b.equivFun.toEquiv.symm)).mpr
   (v6 L ha).norm
 simpa [Function.comp_def,qcg] using hs
lemma qdq [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (x:ι->ℝ) (n:ι->ℤ):‖q1 L b a n x‖ <= Real.exp (a*‖zn L b x‖^2) * ‖qg (a/2) (qcg L b n)‖:=by
 classical
 change ‖vl L b a
   (x+fun i=>(n i:ℝ))‖<=_
 have hsplit :
   (b.ofZLatticeBasis ℝ L).equivFun.symm
     (x+fun i=>(n i:ℝ)) =
    zn L b x+qcg L b n:=by
  rw [map_add,qbd]
  rfl
 rw [vl,hsplit]
 exact qi7 ha.le _ _
lemma qcy [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (K:TopologicalSpace.Compacts (ι->ℝ)) (n:ι->ℤ):‖(q1 L b a n).restrict K‖ <= Real.exp (a*‖(zn L b).restrict K‖^2) * ‖qg (a/2) (qcg L b n)‖:=by
 classical
 apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le
  (norm_nonneg _))).2
 intro x
 refine (qdq
  L b ha x n).trans ?_
 apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
 apply Real.exp_le_exp.mpr
 apply mul_le_mul_of_nonneg_left _ ha.le
 have hx:=ContinuousMap.norm_coe_le_norm
  ((zn L b).restrict K) x
 change ‖zn L b (x:ι->ℝ)‖ <=
  ‖(zn L b).restrict K‖ at hx
 nlinarith [norm_nonneg (zn L b x),
  norm_nonneg ((zn L b).restrict K)]
lemma zy [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (K:TopologicalSpace.Compacts (ι->ℝ)):Summable (fun n:ι->ℤ => ‖(q1 L b a n).restrict K‖):=by
 classical
 let C:=Real.exp
  (a*‖(zn L b).restrict K‖^2)
 have hbase:=qdb
  L b (half_pos ha)
 apply (hbase.mul_left C).of_norm_bounded
 intro n
 rw [Real.norm_of_nonneg (norm_nonneg _)]
 exact qcy L b ha K n
lemma qfc [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a):Summable (q1 L b a):=by
 classical
 apply ContinuousMap.summable_of_locally_summable_norm
 intro K
 exact zy L b ha K
lemma qcp [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a):Continuous (vr (vl L b a)):=by
 classical
 let F:=q1 L b a
 have hF:Summable F :=
   qfc L b ha
 have hcontinuous:Continuous fun x:ι->ℝ=>(∑' n,F n) x :=
   (∑' n,F n).continuous
 have heval (x:ι->ℝ) :
     (∑' n,F n) x =
       vr (vl L b a) x:=by
   calc
     (∑' n,F n) x=∑' n,(F n) x :=
       (ContinuousMap.tsum_apply hF x).symm
     _=vr (vl L b a) x:=rfl
 simp_all
noncomputable def q6 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (ha:0 < a):C(UnitAddTorus ι,ℂ):=
 qjz (vl L b a)
  (qcp L b ha)
lemma qhr [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a):q6 L b a ha 0=zw L a:=by
 classical
 rw [show (0:UnitAddTorus ι) =
   qo (0:ι->ℝ) by rfl]
 rw [q6,
  qcb]
 unfold vr vl
 simp_rw [zero_add,
  qbd]
 exact (qg7 L b a).symm
end Z0.AbelianQuotient.T0
end
section
open Module Submodule MeasureTheory Set
namespace Z0.AbelianQuotient.T0
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def qai:Submodule ℤ (ι->ℝ) :=
 span ℤ (Set.range (Pi.basisFun ℝ ι))
noncomputable def qdz:Basis ι ℤ (qai (ι:=ι)):=
 (Pi.basisFun ℝ ι).restrictScalars ℤ
noncomputable def qgv (n:ι->ℤ):qai (ι:=ι):=
 (qdz (ι:=ι)).equivFun.symm n
omit [DecidableEq ι] in
@[simp]
lemma qpi (n:ι->ℤ) (i:ι):(qgv n:ι->ℝ) i=n i:=by
 classical
 rw [qgv,Basis.equivFun_symm_apply]
 change (qai (ι:=ι)).subtype
   (∑ j,n j • qdz j) i=_
 rw [map_sum]
 simp_rw [map_zsmul]
 rw [Finset.sum_apply]
 have hb (j:ι) :
     (qai (ι:=ι)).subtype
       (qdz j) =
         Pi.basisFun ℝ ι j :=
   Basis.restrictScalars_apply ℤ (Pi.basisFun ℝ ι) j
 simp_rw [hb]
 simp only [Pi.basisFun_apply,Pi.smul_apply,zsmul_eq_mul]
 rw [Finset.sum_eq_single i]
 . simp
 . simp_all
 . simp
omit [DecidableEq ι] in
lemma pi_Ioc_ae_eq_pi_Ico :
   ({x:ι->ℝ | ∀ i,x i∈Ioc (0:ℝ) 1}:Set (ι->ℝ)) =ᵐ[volume]
     {x:ι->ℝ | ∀ i,x i∈Ico (0:ℝ) 1}:=by
 have hioc :
     ({x:ι->ℝ | ∀ i,x i∈Ioc (0:ℝ) 1}:Set (ι->ℝ)) =
       Set.pi Set.univ fun _:ι=>Ioc (0:ℝ) 1:=by grind
 have hico :
     ({x:ι->ℝ | ∀ i,x i∈Ico (0:ℝ) 1}:Set (ι->ℝ)) =
       Set.pi Set.univ fun _:ι=>Ico (0:ℝ) 1:=by
   ext
   simp
 rw [hioc,hico,MeasureTheory.volume_pi]
 exact (Measure.pi_Ioc_ae_eq_pi_Icc.trans
   Measure.pi_Ico_ae_eq_pi_Icc.symm)
omit [DecidableEq ι] in
lemma qhb
   {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   (f:(ι->ℝ)->A) (hf:Integrable f) :
   ∫ x,f x =
     ∑' n:ι->ℤ,
       ∫ x in {x:ι->ℝ | ∀ i,x i∈Ico 0 1},
         f ((fun i=>(n i:ℝ))+x):=by
 classical
 let:VAddInvariantMeasure
     (span ℤ (Set.range (Pi.basisFun ℝ ι))) (ι->ℝ) volume :=
   ⟨fun c s _=>measure_preimage_add volume (c:ι->ℝ) s⟩
 have hfund :=
   (ZSpan.isAddFundamentalDomain
     (Pi.basisFun ℝ ι) volume).integral_eq_tsum'' f hf
 rw [ZSpan.fundamentalDomain_pi_basisFun] at hfund
 have hset :
     (Set.pi Set.univ fun _:ι=>Ico (0:ℝ) 1) =
       {x:ι->ℝ | ∀ i,x i∈Ico 0 1}:=by grind
 rw [hset] at hfund
 have hvadd
     (z:span ℤ (Set.range (Pi.basisFun ℝ ι)))
     (x:ι->ℝ) :
     z +ᵥ x=(z:ι->ℝ)+x:=rfl
 simp_rw [hvadd] at hfund
 calc
   ∫ x,f x =
       ∑' z:qai (ι:=ι),
         ∫ x in {x:ι->ℝ | ∀ i,x i∈Ico 0 1},
           f ((z:ι->ℝ)+x):=by
     simpa [qai] using hfund
   _=∑' n:ι->ℤ,
         ∫ x in {x:ι->ℝ | ∀ i,x i∈Ico 0 1},
           f ((qgv n:ι->ℝ)+x):=by
     exact (Equiv.tsum_eq
       (qdz (ι:=ι)).equivFun.toEquiv.symm _).symm
   _=_:=by
     apply tsum_congr
     intro n
     congr 1
     funext x
     congr 2
     funext i
     simp
omit [DecidableEq ι] in
lemma qha
   {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   (f:(ι->ℝ)->A) (hf:Integrable f) :
   ∫ x,f x =
     ∑' n:ι->ℤ,
       ∫ x in {x:ι->ℝ | ∀ i,x i∈Ioc 0 1},
         f ((fun i=>(n i:ℝ))+x):=by
 classical
 rw [qhb f hf]
 apply tsum_congr
 intro n
 exact setIntegral_congr_set pi_Ioc_ae_eq_pi_Ico.symm
end Z0.AbelianQuotient.T0
end
section
open Module MeasureTheory Set
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]
noncomputable def q7 (n:ι->ℤ) (x:ι->ℝ):ℂ:=
 UnitAddTorus.mFourier (-n) (qo x)
lemma qe8 (n:ι->ℤ):Continuous (q7 n):=by
 unfold q7
 exact (UnitAddTorus.mFourier (-n)).continuous.comp
  (continuous_pi fun i =>
   continuous_quotient_mk'.comp (continuous_apply i))
lemma qiv {κ:Type*} [Finite κ]:MeasurableSet {x:κ->ℝ | ∀ i,x i∈Ioc 0 1}:=by
 let:=Fintype.ofFinite κ
 rw [ofPred_forall]
 apply MeasurableSet.iInter
 intro i
 have hi:Measurable (fun x:κ->ℝ=>x i):=measurable_pi_apply i
 exact measurableSet_Ioc.preimage hi
@[simp]
lemma qho (n:ι->ℤ) (x:ι->ℝ):‖q7 n x‖=1:=
 qh0 (-n) x
noncomputable def vj [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (n:ι->ℤ) (x:ι->ℝ):ℂ:=
 q7 n x*vl L b a x
noncomputable def qr [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (n k:ι->ℤ) (x:ι->ℝ):ℂ:=
 q7 n x*q1 L b a k x
lemma z9 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (n k:ι->ℤ):Continuous (qr L b a n k):=by
 classical
 exact (qe8 n).mul
  (q1 L b a k).continuous
lemma qfi (n k:ι->ℤ) (x:ι->ℝ):q7 n ((fun i=>(k i:ℝ))+x) = q7 n x:=by
 unfold q7
 congr 1
 rw [add_comm]
 exact qjp x k
lemma qfu [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) (a:ℝ) (n k:ι->ℤ) (x:ι->ℝ):vj L b a n ((fun i=>(k i:ℝ))+x) = qr L b a n k x:=by
 classical
 rw [vj,
  qr,
  qfi]
 congr 1
 exact congrArg (vl L b a) (add_comm _ _)
lemma qa0 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι->ℤ):Summable (fun k:ι->ℤ => ∫ x in {x:ι->ℝ | ∀ i,x i∈Ioc 0 1}, ‖qr L b a n k x‖):=by
 classical
 let S:Set (ι->ℝ):={x | ∀ i,x i∈Ioc 0 1}
 let K:TopologicalSpace.Compacts (ι->ℝ) :=
   ⟨Icc (0:ι->ℝ) 1,isCompact_Icc⟩
 have hSK:S⊆K:=by
   intro x hx
   exact ⟨fun i=>(hx i).1.le,fun i=>(hx i).2⟩
 have hS:MeasurableSet S:=by
   dsimp [S]
   exact qiv
 have hKsum :=
   zy L b ha K
 have hmeasure:volume S < (⊤:ENNReal) :=
   lt_of_le_of_lt (measure_mono hSK) K.2.measure_lt_top
 have hbound (k:ι->ℤ) :
     ∫ x in S,
         ‖qr L b a n k x‖ <=
       volume.real S *
         ‖(q1 L b a k).restrict K‖:=by
   have hInt :
       IntegrableOn
         (fun x=>‖qr L b a n k x‖)
         S:=by
     exact ((z9
       L b a n k).norm.integrableOn_Icc).mono_set hSK
   have hConst :
       IntegrableOn (fun _:ι->ℝ =>
         ‖(q1 L b a k).restrict K‖) S :=
     integrableOn_const (ne_of_lt hmeasure)
   calc
     ∫ x in S,
         ‖qr L b a n k x‖ <=
         ∫ _x in S,
           ‖(q1 L b a k).restrict K‖:=by
       apply integral_mono_ae hInt hConst
       filter_upwards [ae_restrict_mem hS] with x hx
       rw [qr,norm_mul,
         qho,one_mul]
       exact ContinuousMap.norm_coe_le_norm
         ((q1 L b a k).restrict K) ⟨x,hSK hx⟩
     _=volume.real S *
         ‖(q1 L b a k).restrict K‖:=by simp
 apply Summable.of_nonneg_of_le
     (fun _=>integral_nonneg fun _=>norm_nonneg _) hbound
 exact hKsum.mul_left (volume.real S)
lemma qb9 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι->ℤ):∫ x in {x:ι->ℝ | ∀ i,x i∈Ioc 0 1}, ∑' k:ι->ℤ, qr L b a n k x = ∑' k:ι->ℤ, ∫ x in {x:ι->ℝ | ∀ i,x i∈Ioc 0 1}, qr L b a n k x:=by
 classical
 symm
 apply integral_tsum_of_summable_integral_norm
 . intro k
   let S:Set (ι->ℝ):={x | ∀ i,x i∈Ioc 0 1}
   let K:Set (ι->ℝ):=Icc 0 1
   have hSK:S⊆K:=fun x hx =>
     ⟨fun i=>(hx i).1.le,fun i=>(hx i).2⟩
   exact ((z9
     L b a n k).integrableOn_Icc).mono_set hSK
 . exact qa0
     L b ha n
lemma qd4 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι->ℤ) (hint:Integrable (vj L b a n)):UnitAddTorus.mFourierCoeff (q6 L b a ha) n = ∫ x,vj L b a n x:=by
 classical
 rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
 simp only [Pi.zero_apply,zero_add]
 have hpoint (x:ι->ℝ) :
     UnitAddTorus.mFourier (-n) (qo x) •
         q6 L b a ha
           (qo x) =
       ∑' k:ι->ℤ,
         qr L b a n k x:=by
   rw [q6,
     qcb]
   unfold vr qr
     q7
   rw [smul_eq_mul,tsum_mul_left]
   rfl
 change
   (∫ x in {x:ι->ℝ | ∀ i,x i∈Ioc 0 1},
     UnitAddTorus.mFourier (-n) (qo x) •
       q6 L b a ha (qo x)) =
     ∫ x,vj L b a n x
 simp_rw [hpoint]
 rw [qb9 L b ha n]
 rw [qha
   (vj L b a n) hint]
 apply tsum_congr
 intro k
 apply setIntegral_congr_fun qiv
 intro x hx
 exact (qfu L b a n k x).symm
end Z0.AbelianQuotient.T0
end
section
open Module MeasureTheory
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
 {ι:Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
lemma qay (b:Basis ι ℤ L):Measure.map (b.ofZLatticeBasis ℝ L).equivFun.symm volume = (b.ofZLatticeBasis ℝ L).addHaar:=by
 classical
 let e:(ι->ℝ) ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
   (b.ofZLatticeBasis ℝ L).equivFun.symm
 have hcoord:(Pi.basisFun ℝ ι).addHaar =
   (volume:Measure (ι->ℝ)):=by
  rw [Basis.addHaar_def,Basis.parallelepiped_basisFun,
   addHaarMeasure_eq_volume_pi]
 rw [<- hcoord]
 change Measure.map e (Pi.basisFun ℝ ι).addHaar =
  (b.ofZLatticeBasis ℝ L).addHaar
 rw [Basis.map_addHaar (Pi.basisFun ℝ ι) e]
 congr 1
 ext i
 simp [e]
omit [DecidableEq ι] in
lemma qe7 (b:Basis ι ℤ L):ZLattice.covolume L = volume.real ((b.ofZLatticeBasis ℝ L).parallelepiped:Set E):=by
 classical
 rw [ZLattice.covolume_eq_det_mul_measureReal L volume b
  (b.ofZLatticeBasis ℝ L)]
 have hfun :
   ((fun x:L=>(x:E)) ∘ b) =
    (b.ofZLatticeBasis ℝ L:ι->E):=by
  funext i
  simp
 rw [hfun,Basis.det_self,abs_one,one_mul]
 exact measureReal_congr
  (ZSpan.fundamentalDomain_ae_parallelepiped
   (b.ofZLatticeBasis ℝ L) volume)
omit [DecidableEq ι] in
lemma qe0 (b:Basis ι ℤ L):volume ((b.ofZLatticeBasis ℝ L).parallelepiped:Set E) = ENNReal.ofReal (ZLattice.covolume L):=by
 classical
 have hfinite :
   volume ((b.ofZLatticeBasis ℝ L).parallelepiped:Set E) < ⊤ :=
  (b.ofZLatticeBasis ℝ L).parallelepiped.isCompact.measure_lt_top
 rw [qe7 L b]
 exact (ENNReal.ofReal_toReal hfinite.ne).symm
omit [DecidableEq ι] in
lemma zu (b:Basis ι ℤ L):(b.ofZLatticeBasis ℝ L).addHaar = (Real.toNNReal (ZLattice.covolume L))⁻¹ • volume:=by
 classical
 rw [Basis.addHaar_eq_iff]
 rw [Measure.smul_apply,
  qe0 L b]
 have hc:Real.toNNReal (ZLattice.covolume L)≠0:=by
  rw [ne_eq,Real.toNNReal_eq_zero]
  exact not_le_of_gt (ZLattice.covolume_pos L)
 change
  (↑((Real.toNNReal (ZLattice.covolume L))⁻¹):ENNReal) *
   ENNReal.ofReal (ZLattice.covolume L)=1
 rw [ENNReal.coe_inv hc,ENNReal.ofNNReal_toNNReal]
 exact ENNReal.inv_mul_cancel
  (ENNReal.ofReal_ne_zero_iff.mpr (ZLattice.covolume_pos L))
  ENNReal.ofReal_ne_top
omit [DecidableEq ι] in
lemma qc7 (b:Basis ι ℤ L) (f:E->ℂ):(∫ x:ι->ℝ, f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) = (Real.toNNReal (ZLattice.covolume L))⁻¹ • ∫ y:E,f y:=by
 classical
 let e:(ι->ℝ) ≃ᵐ E :=
  (LinearEquiv.toContinuousLinearEquiv
   (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
 change (∫ x:ι->ℝ,f (e x))=_
 rw [<- integral_map_equiv (μ:=volume) e f]
 change (∫ y:E,f y ∂Measure.map
  (b.ofZLatticeBasis ℝ L).equivFun.symm volume)=_
 rw [qay L b,
  zu L b,
  integral_smul_nnreal_measure]
omit [DecidableEq ι] in
lemma qcs (b:Basis ι ℤ L) {f:E->ℂ} (hf:Integrable f):Integrable (fun x:ι->ℝ => f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)):=by
 classical
 let e:(ι->ℝ) ≃ᵐ E :=
  (LinearEquiv.toContinuousLinearEquiv
   (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
 change Integrable (f ∘ e)
 rw [<- integrable_map_equiv e f]
 change Integrable f (Measure.map
  (b.ofZLatticeBasis ℝ L).equivFun.symm volume)
 rw [
  qay L b,
  zu L b]
 exact hf.smul_measure_nnreal
end Z0.AbelianQuotient.T0
end
section
open Module MeasureTheory
open scoped RealInnerProductSpace
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]
noncomputable def z2 [InnerProductSpace ℝ E] (a:ℝ) (w y:E):ℂ:=
 Complex.exp
  (-(a:ℂ)*(‖y‖:ℂ)^2 +
   (-2*(Real.pi:ℂ)*Complex.I)*(inner ℝ w y:ℂ))
lemma qgm
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   {a:ℝ} (ha:0 < a) (w:E) :
   Integrable (z2 a w):=by
 have h :=
   GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
     (b:=(a:ℂ)) (by simp_all) (-2*(Real.pi:ℂ)*Complex.I) w
 convert h using 1 with y
 unfold z2
 simp
lemma qbs [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι] (b:Basis ι ℤ L) (a:ℝ) (n:ι->ℤ) (x:ι->ℝ):vj L b a n x = z2 a (v1 L b n) ((b.ofZLatticeBasis ℝ L).equivFun.symm x):=by
 rw [vj,q7,
  qij]
 unfold vl qg z2
 rw [<- Complex.exp_add]
 rw [qbv L b n x]
 push_cast
 ring_nf
lemma qff [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι->ℤ):Integrable (vj L b a n):=by
 classical
 have h:=qcs L b
  (qgm
   (E:=E) ha (v1 L b n))
 apply h.congr
 filter_upwards with x
 exact (qbs L b a n x).symm
lemma qhq
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   {a:ℝ} (ha:0 < a) (w:E) :
   (∫ y:E,z2 a w y) =
     ((Real.pi:ℂ)/a) ^
         (Module.finrank ℝ E/2:ℂ) *
       Complex.exp
         (-(Real.pi:ℂ)^2*(‖w‖:ℂ)^2/a):=by
 rw [<- fourier_gaussian_innerProductSpace (b:=(a:ℂ))
   (by simp_all) w]
 rw [Real.fourier_eq']
 apply integral_congr_ae
 filter_upwards with y
 unfold z2
 rw [smul_eq_mul,<- Complex.exp_add]
 push_cast
 rw [real_inner_comm y w]
 ring_nf
lemma qaf
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι->ℤ) :
   UnitAddTorus.mFourierCoeff
       (q6 L b a ha) n =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ •
       (((Real.pi:ℂ)/a) ^
           (Module.finrank ℝ E/2:ℂ) *
         Complex.exp
           (-(Real.pi:ℂ)^2 *
             (‖v1 L b n‖:ℂ)^2/a)):=by
 rw [qd4 L b ha n
   (qff L b ha n)]
 simp_rw [qbs L b a n]
 rw [qc7 L b,
   qhq ha]
end Z0.AbelianQuotient.T0
end
section
open Module MeasureTheory
namespace Z0.AbelianQuotient.T0
variable {E:Type*} [NormedAddCommGroup E] {ι:Type*}
lemma qa8
   {a:ℝ} (_ha:0 < a) (w:E) :
   Complex.exp
       (-(Real.pi:ℂ)^2*(‖w‖:ℂ)^2/a) =
     qg (Real.pi^2/a) w:=by
 unfold qg
 push_cast
 grind
lemma qb3 [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a):Summable (UnitAddTorus.mFourierCoeff (q6 L b a ha)):=by
 classical
 have hp:0 < Real.pi^2/a:=div_pos (sq_pos_of_pos Real.pi_pos) ha
 have hdual :
   Summable (fun n:ι->ℤ =>
    qg (Real.pi^2/a)
     (v1 L b n)):=by
  have hs:=(Equiv.summable_iff
   (e:=(z5 L b).equivFun.toEquiv.symm)).mpr
    (v6 (dualLattice L) hp)
  simpa [Function.comp_def,v1] using hs
 let C:ℂ :=
  (Real.toNNReal (ZLattice.covolume L))⁻¹ •
   (((Real.pi:ℂ)/a) ^
    (Module.finrank ℝ E/2:ℂ))
 have hscaled:Summable (fun n:ι->ℤ =>
   C*qg (Real.pi^2/a)
    (v1 L b n)) :=
  hdual.mul_left C
 apply hscaled.congr
 intro n
 rw [qaf L b ha n,
  qa8 ha]
 dsimp [C]
 simp
lemma qds [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Finite ι] (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a):zw L a = (Real.toNNReal (ZLattice.covolume L))⁻¹ • (((Real.pi:ℂ)/a) ^ (Module.finrank ℝ E/2:ℂ) * qbc L (Real.pi^2/a)):=by
 classical
 let:=Fintype.ofFinite ι
 have hsummable :=
  qb3 L b ha
 have hseries :=
  UnitAddTorus.hasSum_mFourier_series_apply_of_summable
   hsummable (0:UnitAddTorus ι)
 have hsum :
   (∑' n:ι->ℤ,
     UnitAddTorus.mFourierCoeff
      (q6 L b a ha) n) =
    q6 L b a ha 0:=by
  rw [<- hseries.tsum_eq]
  apply tsum_congr
  intro n
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,
   Pi.zero_apply,fourier_eval_zero,Finset.prod_const_one,
   smul_eq_mul,mul_one]
 rw [<- qhr L b ha,<- hsum]
 simp_rw [qaf L b ha,
  qa8 ha]
 have hp:0 < Real.pi^2/a:=div_pos (sq_pos_of_pos Real.pi_pos) ha
 have hdual :
   Summable (fun n:ι->ℤ =>
    qg (Real.pi^2/a)
     (v1 L b n)):=by
  have hs:=(Equiv.summable_iff
   (e:=(z5 L b).equivFun.toEquiv.symm)).mpr
    (v6 (dualLattice L) hp)
  simpa [Function.comp_def,v1] using hs
 have hinner:=hdual.mul_left
  (((Real.pi:ℂ)/a) ^
   (Module.finrank ℝ E/2:ℂ))
 let c:NNReal :=
  (Real.toNNReal (ZLattice.covolume L volume))⁻¹
 change
  (∑' n:ι->ℤ,
   c • (((Real.pi:ℂ)/a) ^
    (Module.finrank ℝ E/2:ℂ) *
    qg (Real.pi^2/a)
     (v1 L b n))) =
   c • (((Real.pi:ℂ)/a) ^
    (Module.finrank ℝ E/2:ℂ) *
    qbc L (Real.pi^2/a))
 rw [hinner.tsum_const_smul c]
 rw [tsum_mul_left]
 rw [<- qfh L b]
lemma qg8
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {a:ℝ} (ha:0 < a) :
   zw L a =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ •
       (((Real.pi:ℂ)/a) ^
           (Module.finrank ℝ E/2:ℂ) *
         qbc L (Real.pi^2/a)):=by
 let b:=Free.chooseBasis ℤ L
 exact qds L b ha
end Z0.AbelianQuotient.T0
end
end
end
section
namespace Z0
end Z0
end
section
noncomputable section
open scoped ContDiff
namespace Z0.AbelianQuotient.T0.GaussianSchwartz
end Z0.AbelianQuotient.T0.GaussianSchwartz
end
end
section
noncomputable section
open scoped nonZeroDivisors
open NumberField
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
noncomputable def qj (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):(FractionalIdeal (𝓞 K)⁰ K)ˣ:=
 Units.mk0
  (FractionalIdeal.dual ℤ ℚ
   (I:FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))
@[simp]
lemma qhn (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):(qj K I:FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ (I:FractionalIdeal (𝓞 K)⁰ K):=
 rfl
@[simp]
lemma qmk (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):qj K (qj K I)=I:=by
 ext
 simp
lemma qal (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):(qj K I:FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.dual ℤ ℚ (1:FractionalIdeal (𝓞 K)⁰ K) * (I:FractionalIdeal (𝓞 K)⁰ K)⁻¹:=by
 rw [qhn,
  FractionalIdeal.dual_eq_mul_inv]
lemma qjy (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):FractionalIdeal.absNorm (qj K I:FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1:FractionalIdeal (𝓞 K)⁰ K)) * (FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K))⁻¹:=by
 rw [qal,
  map_mul,map_inv₀]
lemma qmd:FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1:FractionalIdeal (𝓞 K)⁰ K)) = ((|(discr K:ℤ)|:ℚ))⁻¹:=by
 have hdifferent :=
  congrArg FractionalIdeal.absNorm
   (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K))
 rw [map_inv₀,FractionalIdeal.coeIdeal_absNorm,
  NumberField.absNorm_differentIdeal K] at hdifferent
 simp_all
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
section
open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def zc (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K):=
 ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
  (mixedEmbedding.euclidean.toMixed K).toLinearMap
open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):DiscreteTopology (zc K I):=by
 unfold zc
 infer_instance
open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):IsZLattice ℝ (zc K I):=by
 unfold zc
 infer_instance
open Classical in
lemma qh7 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):ZLattice.covolume (zc K I) = FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K) * (2⁻¹)^nrComplexPlaces K*√|discr K|:=by
 rw [zc,
  ZLattice.covolume_comap (mixedEmbedding.idealLattice K I)
   MeasureTheory.volume MeasureTheory.volume
   (mixedEmbedding.euclidean.volumePreserving_toMixed K),
  mixedEmbedding.covolume_idealLattice]
end Z0.AbelianQuotient.T0
end
section
open Complex NumberField NumberField.InfinitePlace
open scoped ComplexConjugate
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def qht (x y:mixedEmbedding.mixedSpace K):ℝ:=
 (∑ w:{w:InfinitePlace K // IsReal w},x.1 w*y.1 w) +
   ∑ w:{w:InfinitePlace K // IsComplex w},
     2*(x.2 w*y.2 w).re
open Classical in
lemma qiz (z:K):(∑ φ:K →+* ℂ,φ z) = (∑ w:{w:InfinitePlace K // IsReal w}, ((embedding_of_isReal w.2 z:ℝ):ℂ)) + ∑ w:{w:InfinitePlace K // IsComplex w}, (w.1.embedding z+conj (w.1.embedding z)):=by
 have hfiber (w:InfinitePlace K) :
     ∑ φ∈(Finset.univ.filter fun φ:K →+* ℂ =>
       InfinitePlace.mk φ=w),φ z =
       if hw:IsReal w then
         w.embedding z
       else
         w.embedding z+conj (w.embedding z):=by
   have hmk (φ:K →+* ℂ) :
       InfinitePlace.mk φ=w <->
         φ=w.embedding \/
           ComplexEmbedding.conjugate φ=w.embedding:=by
     constructor
     . intro h
       apply mk_eq_iff.mp
       simp_all
     . intro h
       exact (mk_eq_iff.mpr h).trans (mk_embedding w)
   by_cases hw:IsReal w
   . have hconj :
         ComplexEmbedding.conjugate w.embedding=w.embedding :=
       ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw)
     have hfilter :
         Finset.univ.filter (fun φ:K →+* ℂ =>
           InfinitePlace.mk φ=w) =
           {w.embedding}:=by
       ext φ
       simp only [Finset.mem_filter,Finset.mem_univ,true_and,
         Finset.mem_singleton]
       rw [hmk]
       constructor
       . rintro (h | h)
         . simp_all
         . have hc:=congrArg ComplexEmbedding.conjugate h
           simpa [hconj] using hc
       . simp_all
     simp_all
   . have hne :
         ComplexEmbedding.conjugate w.embedding≠w.embedding:=by
       rwa [Ne,<- ComplexEmbedding.isReal_iff,<- isReal_iff]
     have hfilter :
         Finset.univ.filter (fun φ:K →+* ℂ =>
           InfinitePlace.mk φ=w) =
           {w.embedding,ComplexEmbedding.conjugate w.embedding}:=by
       ext φ
       simp only [Finset.mem_filter,Finset.mem_univ,true_and,
         Finset.mem_insert,Finset.mem_singleton]
       rw [hmk]
       constructor
       . rintro (rfl | h)
         . simp
         . right
           have hc:=congrArg ComplexEmbedding.conjugate h
           simpa using hc
       . rintro (rfl | rfl) <;> simp
     simp [hfilter,hne.symm,hw,
       ComplexEmbedding.conjugate_coe_eq]
 rw [<- Finset.sum_fiberwise Finset.univ InfinitePlace.mk
   (fun φ:K →+* ℂ=>φ z)]
 simp_rw [hfiber]
 rw [<- Fintype.sum_subtype_add_sum_subtype
   (p:=fun w:InfinitePlace K=>IsReal w)]
 apply congrArg₂
 . apply Finset.sum_congr rfl
   simp_all
 . rw [Fintype.sum_equiv
     (Equiv.subtypeEquivRight
       (fun w:InfinitePlace K=>not_isReal_iff_isComplex))]
   simp_all
open Classical in
lemma qg5 (x y:K):qht K (mixedEmbedding K x) (mixedEmbedding K y) = Algebra.trace ℚ K (x*y):=by
 have hemb :
     (∑ σ:K →ₐ[ℚ] ℂ,σ (x*y)) =
       ∑ φ:K →+* ℂ,φ (x*y):=by
   rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)]
   simp
 have htrace :
     ((Algebra.trace ℚ K (x*y):ℚ):ℂ) =
       (∑ w:{w:InfinitePlace K // IsReal w},
           ((embedding_of_isReal w.2 (x*y):ℝ):ℂ)) +
         ∑ w:{w:InfinitePlace K // IsComplex w},
           (w.1.embedding (x*y) +
             conj (w.1.embedding (x*y))):=by
   rw [<- qiz K (x*y),<- hemb]
   exact trace_eq_sum_embeddings
     (K:=ℚ) (L:=K) (E:=ℂ) (x:=x*y)
 have hre :
     Algebra.trace ℚ K (x*y) =
       (∑ w:{w:InfinitePlace K // IsReal w},
           embedding_of_isReal w.2 (x*y)) +
         ∑ w:{w:InfinitePlace K // IsComplex w},
           (w.1.embedding (x*y) +
             conj (w.1.embedding (x*y))).re:=by
   simpa only [Complex.add_re,Complex.re_sum,Complex.ofReal_re,
     Complex.ratCast_re] using congrArg Complex.re htrace
 have hreal (w:{w:InfinitePlace K // IsReal w}) :
     embedding_of_isReal w.2 (x*y) =
       embedding_of_isReal w.2 x*embedding_of_isReal w.2 y:=by simp
 have hcomplex (w:{w:InfinitePlace K // IsComplex w}) :
     (w.1.embedding (x*y)+conj (w.1.embedding (x*y))).re =
       2*(w.1.embedding x*w.1.embedding y).re:=by
   rw [map_mul]
   simp only [Complex.add_re,Complex.conj_re]
   ring
 simp_rw [hreal,hcomplex] at hre
 simpa only [qht,mixedEmbedding.mixedEmbedding_apply_isReal,
   mixedEmbedding.mixedEmbedding_apply_isComplex] using hre.symm
end Z0.AbelianQuotient.T0
end
section
open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def divideBySqrtTwo:ℂ ≃L[ℝ] ℂ :=
 ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=ℂ)
  (Units.mk0 (Real.sqrt 2)⁻¹
   (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))))
open Classical in
@[simp]
lemma qey (z:ℂ):divideBySqrtTwo.symm z=Real.sqrt 2 • z:=by
 apply divideBySqrtTwo.injective
 rw [ContinuousLinearEquiv.apply_symm_apply]
 change z=((Real.sqrt 2)⁻¹:ℝ) • (Real.sqrt 2 • z)
 simp
open Classical in
noncomputable def q9:({w:InfinitePlace K // IsComplex w}->ℂ) ≃L[ℝ] ({w:InfinitePlace K // IsComplex w}->ℂ):=
 ContinuousLinearEquiv.piCongrRight fun _=>divideBySqrtTwo
open Classical in
noncomputable def qt:mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.mixedSpace K:=
 (mixedEmbedding.euclidean.toMixed K).trans
   ((ContinuousLinearEquiv.refl ℝ
     ({w:InfinitePlace K // IsReal w}->ℝ)).prodCongr
       (q9 K))
open Classical in
noncomputable def qp (x:K):mixedEmbedding.euclidean.mixedSpace K:=
 (qt K).symm (mixedEmbedding K x)
open Classical in
noncomputable def qk (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K):=
 ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
  (qt K).toLinearMap
open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):DiscreteTopology (qk K I):=by
 unfold qk
 infer_instance
open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):IsZLattice ℝ (qk K I):=by
 unfold qk
 infer_instance
open Classical in
lemma qbp (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) {x:K}:qp K x∈qk K I <-> x∈(I:FractionalIdeal (𝓞 K)⁰ K):=by
 change
   qt K (qp K x) ∈
       mixedEmbedding.idealLattice K I<->_
 rw [qp,ContinuousLinearEquiv.apply_symm_apply,
   mixedEmbedding.mem_idealLattice]
 constructor
 . rintro ⟨y,hy,hxy⟩
   exact (mixedEmbedding_injective K hxy).symm ▸ hy
 . intro hx
   exact ⟨x,hx,rfl⟩
open Classical in
lemma vz
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   {v:mixedEmbedding.euclidean.mixedSpace K}
   (hv:v∈qk K I) :
   ∃ x∈(I:FractionalIdeal (𝓞 K)⁰ K),
     qp K x=v:=by
 change qt K v∈mixedEmbedding.idealLattice K I at hv
 rw [mixedEmbedding.mem_idealLattice] at hv
 obtain ⟨x,hx,hvx⟩:=hv
 refine ⟨x,hx,?_⟩
 apply (qt K).injective
 rw [qp,ContinuousLinearEquiv.apply_symm_apply]
 simp_all
open Classical in
noncomputable def qy:mixedEmbedding.euclidean.mixedSpace K ≃ₗᵢ[ℝ] mixedEmbedding.euclidean.mixedSpace K:=
 LinearIsometryEquiv.withLpProdCongr 2
   (LinearIsometryEquiv.refl ℝ
     (EuclideanSpace ℝ {w:InfinitePlace K // IsReal w}))
   (LinearIsometryEquiv.piLpCongrRight 2 fun _=>Complex.conjLIE)
open Classical in
@[simp]
lemma qow (x:mixedEmbedding.euclidean.mixedSpace K):qy K (qy K x)=x:=by
 apply WithLp.ofLp_injective
 apply Prod.ext
 . rfl
 . apply WithLp.ofLp_injective
   funext w
   simp [qy]
open Classical in
lemma qe6 (x y:K):inner ℝ (qp K x) (qy K (qp K y)) = Algebra.trace ℚ K (x*y):=by
 rw [<- qg5 K x y]
 suffices
   (∑ w:{w:InfinitePlace K // IsReal w},
       embedding_of_isReal w.2 y*embedding_of_isReal w.2 x) +
     ((∑ w:{w:InfinitePlace K // IsComplex w},
         Real.sqrt 2*(w.1.embedding y).re *
           (Real.sqrt 2*(w.1.embedding x).re)) -
       ∑ w:{w:InfinitePlace K // IsComplex w},
         Real.sqrt 2*(w.1.embedding y).im *
           (Real.sqrt 2*(w.1.embedding x).im)) =
     (∑ w:{w:InfinitePlace K // IsReal w},
         embedding_of_isReal w.2 x*embedding_of_isReal w.2 y) +
       ∑ w:{w:InfinitePlace K // IsComplex w},
         2*((w.1.embedding x).re*(w.1.embedding y).re -
           (w.1.embedding x).im*(w.1.embedding y).im) by
   simpa [qp,qt,q9,
     mixedEmbedding.euclidean.toMixed,qy,qht,
     WithLp.prod_inner_apply,PiLp.inner_apply,
     LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.prodCongr_symm,ContinuousLinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.piCongrRight_symm_apply,
     mixedEmbedding.mixedEmbedding_apply_isReal,
     mixedEmbedding.mixedEmbedding_apply_isComplex]
 have hmul (a b:ℝ) :
     Real.sqrt 2*a*(Real.sqrt 2*b)=2*(a*b):=by grind
 simp_rw [hmul,mul_sub,Finset.sum_sub_distrib]
 grind
end Z0.AbelianQuotient.T0
end
section
open Complex Module NumberField NumberField.InfinitePlace Submodule
open scoped nonZeroDivisors RealInnerProductSpace
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def v2 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):Basis (Free.ChooseBasisIndex ℤ I) ℝ (mixedEmbedding.euclidean.mixedSpace K):=
 (mixedEmbedding.fractionalIdealLatticeBasis K I).map
  (qt K).symm.toLinearEquiv
open Classical in
@[simp]
lemma qj5 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (i:Free.ChooseBasisIndex ℤ I):v2 K I i = qp K (basisOfFractionalIdeal K I i):=by
 rw [v2,Basis.map_apply,
  mixedEmbedding.fractionalIdealLatticeBasis_apply]
 rfl
open Classical in
lemma qkj (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):span ℤ (Set.range (v2 K I)) = qk K I:=by
 rw [qk]
 let eZ :
     mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
       mixedEmbedding.mixedSpace K :=
   (qt K).toLinearEquiv.restrictScalars ℤ
 have hrange :
     Set.range (v2 K I) =
       eZ.symm '' Set.range
         (mixedEmbedding.fractionalIdealLatticeBasis K I):=by
   ext x
   simp [eZ,v2]
 calc
   span ℤ (Set.range (v2 K I)) =
       (span ℤ
         (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I))).map
           eZ.symm.toLinearMap:=by simp_all
   _=(mixedEmbedding.idealLattice K I).map
         eZ.symm.toLinearMap:=by
     rw [mixedEmbedding.span_idealLatticeBasis]
   _=ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
         (qt K).toLinearMap:=by
     change (mixedEmbedding.idealLattice K I).map eZ.symm.toLinearMap =
       (mixedEmbedding.idealLattice K I).comap eZ.toLinearMap
     exact Submodule.map_equiv_eq_comap_symm eZ.symm _
open Classical in
lemma qd6 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (i:Free.ChooseBasisIndex ℤ I):LinearMap.BilinForm.dualBasis (innerₗ (mixedEmbedding.euclidean.mixedSpace K)) v7 (v2 K I) i = qy K (qp K ((basisOfFractionalIdeal K I).traceDual i)):=by
 have h :
   LinearMap.BilinForm.dualBasis
     (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
     v7 (v2 K I) =
    fun i=>qy K
     (qp K
      ((basisOfFractionalIdeal K I).traceDual i)):=by
  rw [LinearMap.BilinForm.dualBasis_eq_iff]
  intro a b
  rw [qj5]
  change inner ℝ
   (qy K
    (qp K
     ((basisOfFractionalIdeal K I).traceDual a)))
   (qp K (basisOfFractionalIdeal K I b))=_
  rw [real_inner_comm,
   qe6 K]
  rw [Module.Basis.trace_mul_traceDual]
  split_ifs <;> norm_num
 exact congrFun h i
open Classical in
lemma qe3 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual) = ((qj K I:FractionalIdeal (𝓞 K)⁰ K):Submodule (𝓞 K) K).restrictScalars ℤ:=by
 rw [qhn,
  FractionalIdeal.coe_dual (A:=ℤ) (K:=ℚ)
   (Units.ne_zero I)]
 symm
 apply Submodule.traceDual_span_of_basis ℤ
 ext x
 exact (mem_span_basisOfFractionalIdeal K).symm
open Classical in
noncomputable def z0:K →ₗ[ℤ] mixedEmbedding.euclidean.mixedSpace K:=
 ((qt K).symm.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
  (mixedEmbedding K).toIntAlgHom.toLinearMap
open Classical in
@[simp]
lemma qn1 (x:K):z0 K x=qp K x:=
 rfl
open Classical in
noncomputable def qas (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K):=
 (qk K I).map
  ((qy K).toLinearEquiv.restrictScalars ℤ).toLinearMap
open Classical in
lemma qco (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):((I:Submodule (𝓞 K) K).restrictScalars ℤ).map (z0 K) = qk K I:=by
 ext v
 constructor
 . rintro ⟨x,hx,rfl⟩
   exact (qbp K I).2 hx
 . intro hv
   obtain ⟨x,hx,hxv⟩ :=
     vz K I hv
   exact ⟨x,hx,by simpa using hxv⟩
open Classical in
lemma qci (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):span ℤ (Set.range fun i:Free.ChooseBasisIndex ℤ I => qy K (qp K ((basisOfFractionalIdeal K I).traceDual i))) = qas K (qj K I):=by
 let cZ :
     mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
     mixedEmbedding.euclidean.mixedSpace K :=
   (qy K).toLinearEquiv.restrictScalars ℤ
 have hrange :
     Set.range (fun i:Free.ChooseBasisIndex ℤ I =>
       qy K
         (qp K
           ((basisOfFractionalIdeal K I).traceDual i))) =
       (cZ.toLinearMap.comp (z0 K)) ''
         Set.range (basisOfFractionalIdeal K I).traceDual:=by
   ext x
   simp [cZ]
 calc
   span ℤ (Set.range fun i:Free.ChooseBasisIndex ℤ I =>
       qy K
         (qp K
           ((basisOfFractionalIdeal K I).traceDual i))) =
       (span ℤ (Set.range
         (basisOfFractionalIdeal K I).traceDual)).map
           (cZ.toLinearMap.comp (z0 K)):=by
     rw [hrange,Submodule.map_span]
   _=(((qj K I :
         FractionalIdeal (𝓞 K)⁰ K) :
       Submodule (𝓞 K) K).restrictScalars ℤ).map
           (cZ.toLinearMap.comp (z0 K)):=by
     rw [qe3]
   _=qas K (qj K I):=by
     rw [Submodule.map_comp,qco]
     rfl
open Classical in
lemma qim (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):dualLattice (qk K I) = qas K (qj K I):=by
 rw [dualLattice,<- qkj K I]
 rw [LinearMap.BilinForm.dualSubmodule_span_of_basis
  (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
  v7 (v2 K I)]
 rw [show Set.range
   (LinearMap.BilinForm.dualBasis
    (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
    v7 (v2 K I)) =
   Set.range (fun i:Free.ChooseBasisIndex ℤ I =>
    qy K
     (qp K
      ((basisOfFractionalIdeal K I).traceDual i))) by
  congr 1
  funext i
  exact qd6 K I i]
 exact qci K I
end Z0.AbelianQuotient.T0
end
end
end
section
noncomputable section
section
open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def qfo:mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.euclidean.mixedSpace K:=
 (qt K).trans (mixedEmbedding.euclidean.toMixed K).symm
open Classical in
lemma qb8 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):qk K I = ZLattice.comap ℝ (zc K I) (qfo K).toLinearMap:=by
 rfl
open Classical in
lemma qjd:(divideBySqrtTwo:ℂ ≃L[ℝ] ℂ).toLinearMap = (Real.sqrt 2)⁻¹ • LinearMap.id:=by
 rfl
open Classical in
lemma qnf:LinearMap.det (divideBySqrtTwo:ℂ ≃L[ℝ] ℂ).toLinearMap=2⁻¹:=by
 rw [qjd,LinearMap.det_smul]
 simp
omit [NumberField K] in
open Classical in
lemma qe1:(q9 K).toLinearMap = LinearMap.pi (fun w => (divideBySqrtTwo:ℂ ≃L[ℝ] ℂ).toLinearMap.comp (LinearMap.proj w)):=by
 apply LinearMap.ext
 intro z
 funext w
 simp [q9]
open Classical in
lemma qio:LinearMap.det (q9 K).toLinearMap = (2⁻¹)^nrComplexPlaces K:=by
 rw [qe1,LinearMap.det_pi]
 simp [qnf]
open Classical in
lemma qmy:LinearMap.det (qfo K).toLinearMap = (2⁻¹)^nrComplexPlaces K:=by
 let u :=
   (ContinuousLinearEquiv.refl ℝ
     ({w:InfinitePlace K // IsReal w}->ℝ)).prodCongr
       (q9 K)
 have hmap :
     (qfo K).toLinearMap =
       (mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
         (u.toLinearMap.comp
           (mixedEmbedding.euclidean.toMixed K).toLinearMap):=by
   rfl
 rw [hmap]
 rw [show LinearMap.det
     ((mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
       (u.toLinearMap.comp
         (mixedEmbedding.euclidean.toMixed K).toLinearMap)) =
     LinearMap.det u.toLinearMap by
       exact LinearMap.det_conj u.toLinearMap
         (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv]
 change LinearMap.det
     (LinearMap.prodMap
       (LinearMap.id (R:=ℝ)
         (M:={w:InfinitePlace K // IsReal w}->ℝ))
       (q9 K).toLinearMap)=_
 rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul,
   qio]
open Classical in
lemma qbr
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (μ:MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
   (e:E ≃L[ℝ] E) :
   ZLattice.covolume
       (ZLattice.comap ℝ L e.toLinearMap) μ =
     |LinearMap.det e.toLinearMap|⁻¹ *
       ZLattice.covolume L μ:=by
 let b:=Free.chooseBasis ℤ L
 have hfund :
     ZSpan.fundamentalDomain
         ((b.ofZLatticeComap ℝ L e.toLinearEquiv).ofZLatticeBasis
           ℝ (ZLattice.comap ℝ L e.toLinearMap)) =
       e ⁻¹'
         ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L):=by
   rw [<- e.image_symm_eq_preimage,<- e.symm.coe_toLinearEquiv,
     ZSpan.map_fundamentalDomain]
   congr 1
   ext
   simp
 have hmeasure :
     μ (e ⁻¹' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) =
       ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| *
         μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)):=by
   exact MeasureTheory.Measure.addHaar_preimage_linearMap
     μ (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero _
 rw [ZLattice.covolume_eq_measure_fundamentalDomain _
     μ
     (ZLattice.isAddFundamentalDomain
       (b.ofZLatticeComap ℝ L e.toLinearEquiv)
       μ),
   ZLattice.covolume_eq_measure_fundamentalDomain L
     μ (ZLattice.isAddFundamentalDomain b μ),
   hfund,MeasureTheory.measureReal_def,
   MeasureTheory.measureReal_def,
   hmeasure,
   ENNReal.toReal_mul,
   ENNReal.toReal_ofReal (abs_nonneg _)]
 simp
open Classical in
lemma qjw (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):ZLattice.covolume (qk K I) = FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K) * √|discr K|:=by
 rw [qb8 K I,
  qbr
   (zc K I) MeasureTheory.volume
   (qfo K),
  qmy,
  qh7]
 have hpos:0 < (2⁻¹:ℝ)^nrComplexPlaces K:=by positivity
 grind
end Z0.AbelianQuotient.T0
end
section
open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
open mixedEmbedding
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def vy
   (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) :
   (mixedSpace K)ˣ where
 val:=mixedSpaceOfRealSpace q
 inv:=mixedSpaceOfRealSpace fun w=>(q w)⁻¹
 val_inv:=by
   rw [mixedSpaceOfRealSpace_apply,mixedSpaceOfRealSpace_apply]
   apply Prod.ext
   . funext w
     simp [hq w.1]
   . funext w
     simp_all
 inv_val:=by
   rw [mixedSpaceOfRealSpace_apply,mixedSpaceOfRealSpace_apply]
   apply Prod.ext
   . funext w
     simp [hq w.1]
   . funext w
     simp_all
omit [NumberField K] in
open Classical in
@[simp]
lemma qph (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):(vy K q hq:mixedSpace K) = mixedSpaceOfRealSpace q:=
 rfl
open Classical in
noncomputable def qa (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.euclidean.mixedSpace K:=
 ((qt K).toLinearEquiv.trans
   ((vy K q hq).mulLeftLinearEquiv ℝ (mixedSpace K))).trans
  (qt K).symm.toLinearEquiv |>.toContinuousLinearEquiv
open Classical in
lemma v0 (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (v:mixedEmbedding.euclidean.mixedSpace K):qt K (qa K q hq v) = mixedSpaceOfRealSpace q*qt K v:=by
 rw [qa]
 simp
open Classical in
lemma qhj (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (v z:mixedEmbedding.euclidean.mixedSpace K):inner ℝ (qa K q hq v) z = inner ℝ v (qa K q hq z):=by
 suffices
   (∑ w:{w:InfinitePlace K // IsReal w},
       (WithLp.fst z).ofLp w*(q w.1*(WithLp.fst v).ofLp w)) +
     ∑ w:{w:InfinitePlace K // IsComplex w},
       (((WithLp.snd z).ofLp w).re *
           (Real.sqrt 2 *
             (q w.1*divideBySqrtTwo ((WithLp.snd v).ofLp w)).re) +
         ((WithLp.snd z).ofLp w).im *
           (Real.sqrt 2 *
             (q w.1*divideBySqrtTwo ((WithLp.snd v).ofLp w)).im)) =
     (∑ w:{w:InfinitePlace K // IsReal w},
         q w.1*(WithLp.fst z).ofLp w*(WithLp.fst v).ofLp w) +
       ∑ w:{w:InfinitePlace K // IsComplex w},
         (Real.sqrt 2 *
             (q w.1*divideBySqrtTwo ((WithLp.snd z).ofLp w)).re *
             ((WithLp.snd v).ofLp w).re +
           Real.sqrt 2 *
             (q w.1*divideBySqrtTwo ((WithLp.snd z).ofLp w)).im *
             ((WithLp.snd v).ofLp w).im) by
   simpa [qa,qt,q9,
     mixedEmbedding.euclidean.toMixed,mixedSpaceOfRealSpace_apply,
     vy,WithLp.prod_inner_apply,PiLp.inner_apply,
     LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.prodCongr_symm,ContinuousLinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.piCongrRight_symm_apply]
 apply congrArg₂ (·+·)
 . grind
 . apply Finset.sum_congr rfl
   intro w _
   simp [divideBySqrtTwo]
   ring
open Classical in
lemma qi5 (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (v:mixedEmbedding.euclidean.mixedSpace K):(qa K q hq).symm v = qa K (fun w=>(q w)⁻¹) (fun w=>inv_ne_zero (hq w)) v:=by
 apply (qt K).injective
 rw [v0]
 have h:=v0 K q hq
   ((qa K q hq).symm v)
 rw [ContinuousLinearEquiv.apply_symm_apply] at h
 rw [mixedSpaceOfRealSpace_apply]
 apply Prod.ext
 . funext w
   have hw:=congrFun (congrArg Prod.fst h) w
   change (qt K ((qa K q hq).symm v)).1 w =
     (q w.1)⁻¹*(qt K v).1 w
   change (qt K v).1 w =
     q w.1*(qt K ((qa K q hq).symm v)).1 w at hw
   rw [hw]
   simp_all
 . funext w
   have hw:=congrFun (congrArg Prod.snd h) w
   change (qt K ((qa K q hq).symm v)).2 w =
     ((↑((q w.1)⁻¹):ℂ)*(qt K v).2 w)
   change (qt K v).2 w =
     (q w.1:ℂ) *
       (qt K ((qa K q hq).symm v)).2 w at hw
   rw [hw]
   simp_all
open Classical in
lemma qgh (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (v:mixedEmbedding.euclidean.mixedSpace K):qy K (qa K q hq v) = qa K q hq (qy K v):=by
 suffices
  (fun w=>(Real.sqrt 2:ℂ) *
    ((q w.1:ℂ) *
     starRingEnd ℂ (divideBySqrtTwo ((WithLp.snd v).ofLp w)))) =
   (ContinuousLinearEquiv.piCongrRight
    (fun _=>divideBySqrtTwo)).symm
     ((fun w=>(q w.1:ℂ)) *
      (ContinuousLinearEquiv.piCongrRight
       (fun _=>divideBySqrtTwo))
        (fun w=>starRingEnd ℂ ((WithLp.snd v).ofLp w))) by
  simpa [qy,qa,qt,
   q9,mixedEmbedding.euclidean.toMixed,
   mixedSpaceOfRealSpace_apply,vy,
   LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,
   ContinuousLinearEquiv.prodCongr_symm,ContinuousLinearEquiv.prodCongr_apply,
   ContinuousLinearEquiv.piCongrRight_symm_apply]
 funext w
 rw [ContinuousLinearEquiv.piCongrRight_symm_apply,
  qey]
 simp [divideBySqrtTwo]
open Classical in
noncomputable def qq (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K):=
 ZLattice.comap ℝ (qk K I)
  (qa K q hq).symm.toLinearMap
open Classical in
instance
  (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
  (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) :
  DiscreteTopology (qq K I q hq):=by
 unfold qq
 infer_instance
open Classical in
instance
  (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
  (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) :
  IsZLattice ℝ (qq K I q hq):=by
 unfold qq
 infer_instance
open Classical in
noncomputable def qb5 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K):=
 (qq K I q hq).map
  ((qy K).toLinearEquiv.restrictScalars ℤ).toLinearMap
open Classical in
lemma qgb (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (v:mixedEmbedding.euclidean.mixedSpace K):v∈qb5 K I q hq <-> qy K v∈qq K I q hq:=by
 constructor
 . rintro ⟨x,hx,rfl⟩
   simpa using hx
 . intro hv
   refine ⟨qy K v,hv,?_⟩
   simp
open Classical in
lemma qga (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (v:mixedEmbedding.euclidean.mixedSpace K):v∈qas K I <-> qy K v∈qk K I:=by
 constructor
 . rintro ⟨x,hx,rfl⟩
   simpa using hx
 . intro hv
   refine ⟨qy K v,hv,?_⟩
   simp
open Classical in
lemma qe5 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (v:mixedEmbedding.euclidean.mixedSpace K):v∈dualLattice (qq K I q hq) <-> qa K q hq v∈dualLattice (qk K I):=by
 rw [qjk,qjk]
 constructor
 . intro hv x
   have hx :
       qa K q hq (x:mixedEmbedding.euclidean.mixedSpace K) ∈
         qq K I q hq:=by
     change
       (qa K q hq).symm
           (qa K q hq
             (x:mixedEmbedding.euclidean.mixedSpace K)) ∈
         qk K I
     simp
   obtain ⟨n,hn⟩:=hv
     ⟨qa K q hq
       (x:mixedEmbedding.euclidean.mixedSpace K),hx⟩
   exact ⟨n,(qhj K q hq v x).trans hn⟩
 . intro hv z
   have hz :
       (qa K q hq).symm
           (z:mixedEmbedding.euclidean.mixedSpace K) ∈
         qk K I :=
     z.prop
   obtain ⟨n,hn⟩:=hv
     ⟨(qa K q hq).symm
       (z:mixedEmbedding.euclidean.mixedSpace K),hz⟩
   refine ⟨n,?_⟩
   rw [qhj K q hq,
     ContinuousLinearEquiv.apply_symm_apply] at hn
   simp_all
open Classical in
lemma qin (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):dualLattice (qq K I q hq) = qb5 K (qj K I) (fun w=>(q w)⁻¹) (fun w=>inv_ne_zero (hq w)):=by
 ext v
 rw [qe5,
  qim,
  qga,
  qgb]
 change
  qy K (qa K q hq v) ∈
    qk K (qj K I) <->
   (qa K (fun w=>(q w)⁻¹)
    (fun w=>inv_ne_zero (hq w))).symm (qy K v) ∈
    qk K (qj K I)
 rw [qi5,
  qgh]
 simp
open Classical in
lemma zj (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (x:K):qa K q hq (qp K x) ∈ qq K I q hq <-> x∈(I:FractionalIdeal (𝓞 K)⁰ K):=by
 change
  (qa K q hq).symm
   (qa K q hq (qp K x)) ∈
    qk K I<->_
 rw [ContinuousLinearEquiv.symm_apply_apply,
  qbp]
open Classical in
lemma qgd (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):qbc (qq K I q hq) Real.pi = zw (qq K (qj K I) (fun w=>(q w)⁻¹) (fun w=>inv_ne_zero (hq w))) Real.pi:=by
 rw [qbc,qin,
  qb5]
 exact qfe
  (qq K (qj K I)
   (fun w=>(q w)⁻¹) (fun w=>inv_ne_zero (hq w)))
  (qy K) Real.pi
end Z0.AbelianQuotient.T0
end
section
open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
open mixedEmbedding
variable (K:Type*) [Field K] [NumberField K]
omit [NumberField K] in
open Classical in
lemma qg0 (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):((vy K q hq).mulLeftLinearEquiv ℝ (mixedSpace K)).toLinearMap = LinearMap.prodMap (LinearMap.pi (fun w => (q w.1 • LinearMap.id).comp (LinearMap.proj w))) (LinearMap.pi (fun w => (q w.1 • LinearMap.id).comp (LinearMap.proj w))):=by
 apply LinearMap.ext
 intro x
 apply Prod.ext
 . funext w
   simp [vy,mixedSpaceOfRealSpace_apply]
 . funext w
   simp [vy,mixedSpaceOfRealSpace_apply]
open Classical in
lemma qkp (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):LinearMap.det ((vy K q hq).mulLeftLinearEquiv ℝ (mixedSpace K)).toLinearMap = (∏ w:{w:InfinitePlace K // IsReal w},q w.1) * ∏ w:{w:InfinitePlace K // IsComplex w},(q w.1)^2:=by
 rw [qg0,
  LinearMap.det_prodMap,LinearMap.det_pi,LinearMap.det_pi]
 simp [LinearMap.det_smul]
open Classical in
lemma qmz (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):LinearMap.det (qa K q hq).toLinearMap = (∏ w:{w:InfinitePlace K // IsReal w},q w.1) * ∏ w:{w:InfinitePlace K // IsComplex w},(q w.1)^2:=by
 let r :=
  ((vy K q hq).mulLeftLinearEquiv ℝ
   (mixedSpace K)).toLinearMap
 have hdet :
   LinearMap.det (qa K q hq).toLinearMap =
    LinearMap.det r:=by
  exact LinearMap.det_conj r (qt K).symm.toLinearEquiv
 rw [hdet]
 exact qkp K q hq
open Classical in
lemma qjx
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) :
   ZLattice.covolume (qq K I q hq) =
     |(∏ w:{w:InfinitePlace K // IsReal w},q w.1) *
       ∏ w:{w:InfinitePlace K // IsComplex w},(q w.1)^2| *
       (FractionalIdeal.absNorm
         (I:FractionalIdeal (𝓞 K)⁰ K)*√|discr K|):=by
 have hsymm :
     LinearMap.det (qa K q hq).symm.toLinearMap =
       (LinearMap.det (qa K q hq).toLinearMap)⁻¹ :=
   LinearEquiv.det_coe_symm (qa K q hq).toLinearEquiv
 rw [qq,
   qbr
     (qk K I) MeasureTheory.volume
     (qa K q hq).symm,
   hsymm,
   qmz,abs_inv,inv_inv,
   qjw]
end Z0.AbelianQuotient.T0
end
section
open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
noncomputable def qc2 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (x:↥((I:FractionalIdeal (𝓞 K)⁰ K):Submodule (𝓞 K) K)):qq K I q hq:=
 ⟨qa K q hq (qp K (x:K)),
  (zj
   K I q hq _).2 x.prop⟩
open Classical in
lemma qd7 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):Function.Bijective (qc2 K I q hq):=by
 constructor
 . intro x y hxy
   have htrace :
       qp K (x:K)=qp K (y:K) :=
     (qa K q hq).injective (congrArg Subtype.val hxy)
   apply Subtype.ext
   apply mixedEmbedding_injective K
   simpa [qp] using congrArg (qt K) htrace
 . intro v
   have hv :
       (qa K q hq).symm
           (v:mixedEmbedding.euclidean.mixedSpace K) ∈
         qk K I :=
     v.prop
   obtain ⟨x,hx,hxv⟩ :=
     vz K I hv
   refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
   change qa K q hq (qp K x)=v
   simp_all
open Classical in
noncomputable def qcm (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):↥((I:FractionalIdeal (𝓞 K)⁰ K):Submodule (𝓞 K) K) ≃ qq K I q hq:=
 Equiv.ofBijective (qc2 K I q hq)
  (qd7 K I q hq)
open Classical in
@[simp]
lemma qfg (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (x:↥((I:FractionalIdeal (𝓞 K)⁰ K):Submodule (𝓞 K) K)):((qcm K I q hq x:qq K I q hq):mixedEmbedding.euclidean.mixedSpace K) = qa K q hq (qp K (x:K)):=
 rfl
open Classical in
noncomputable def qs (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):ℂ:=
 zw (qq K I q hq) Real.pi
open Classical in
lemma qdf (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):qs K I q hq = (Real.toNNReal (ZLattice.covolume (qq K I q hq)))⁻¹ • qs K (qj K I) (fun w=>(q w)⁻¹) (fun w=>inv_ne_zero (hq w)):=by
 rw [qs,
  qg8
   (qq K I q hq) Real.pi_pos]
 have hpi:((Real.pi:ℂ)/Real.pi)=1:=by simp
 have hparam:Real.pi^2/Real.pi=Real.pi:=by grind
 rw [hpi,one_cpow,one_mul,hparam,
  qgd]
 rfl
end Z0.AbelianQuotient.T0
end
end
end
section
noncomputable section
open Classical NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
namespace Z0.AbelianQuotient.T0.GaussianSchwartz
lemma mixed_norm_sq (K:Type*) [Field K] [NumberField K] (q:InfinitePlace K->ℝ) (hq:∀ v,q v≠0) (x:K):‖qa K q hq (qp K x)‖^2 = ∑ v:InfinitePlace K,(v.mult:ℝ)*(q v)^2*(v x)^2:=by
 rw [<- real_inner_self_eq_norm_sq]
 simp [qa,qp,qt,q9,
   mixedEmbedding.euclidean.toMixed,mixedSpaceOfRealSpace_apply,
   vy,LinearEquiv.prodCongr_symm,LinearEquiv.prodCongr_apply,
   ContinuousLinearEquiv.prodCongr_symm,ContinuousLinearEquiv.prodCongr_apply]
 simp only [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
   WithLp.fst,WithLp.snd,ContinuousLinearEquiv.piCongrRight_symm_apply,qey,
   Pi.mul_apply,mixedEmbedding.mixedEmbedding_apply_isReal,
   mixedEmbedding.mixedEmbedding_apply_isComplex,_root_.norm_smul,Real.norm_eq_abs,
   mul_pow,sq_abs,Real.sq_sqrt (by norm_num:(0:ℝ)<=2)]
 rw [sum_eq_sum_add_sum]
 simp
 have hreal (w:{w:InfinitePlace K // IsReal w}) :
     (embedding_of_isReal w.2 x)^2=(w.1 x)^2:=by
   rw [<- norm_embedding_of_isReal w.2 x,Real.norm_eq_abs,sq_abs]
 simp_rw [hreal,mul_pow,sq_abs,norm_embedding_eq,mul_assoc]
end Z0.AbelianQuotient.T0.GaussianSchwartz
end
end
section
noncomputable section
open Classical NumberField
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0.GaussianSchwartz
lemma tsum_fractionalIdeal_mul_unit (K:Type*) [Field K] [NumberField K] (I:FractionalIdeal (𝓞 K)⁰ K) (u:(𝓞 K)ˣ) (f:K->ℂ):(∑' x:↥(I:Submodule (𝓞 K) K), f ((algebraMap (𝓞 K) K (u:𝓞 K))*(x:K))) = ∑' x:↥(I:Submodule (𝓞 K) K),f (x:K):=by
 let e:↥(I:Submodule (𝓞 K) K) ≃ ↥(I:Submodule (𝓞 K) K) :=
   { toFun:=fun x =>
       ⟨algebraMap (𝓞 K) K (u:𝓞 K)*(x:K),by
         rw [<- Algebra.smul_def]
         exact Submodule.smul_mem _ _ x.2⟩
     invFun:=fun x =>
       ⟨algebraMap (𝓞 K) K ((u⁻¹:(𝓞 K)ˣ):𝓞 K)*(x:K),by
         rw [<- Algebra.smul_def]
         exact Submodule.smul_mem _ _ x.2⟩
     left_inv:=fun x=>by
       apply Subtype.ext
       show algebraMap (𝓞 K) K ((u⁻¹:(𝓞 K)ˣ):𝓞 K) *
           (algebraMap (𝓞 K) K (u:𝓞 K)*(x:K))=(x:K)
       rw [<- mul_assoc,<- map_mul,Units.inv_mul,map_one,one_mul]
     right_inv:=fun x=>by
       apply Subtype.ext
       show algebraMap (𝓞 K) K (u:𝓞 K) *
           (algebraMap (𝓞 K) K ((u⁻¹:(𝓞 K)ˣ):𝓞 K)*(x:K))=(x:K)
       rw [<- mul_assoc,<- map_mul,Units.mul_inv,map_one,one_mul] }
 exact Equiv.tsum_eq e (fun x:↥(I:Submodule (𝓞 K) K)=>f (x:K))
end Z0.AbelianQuotient.T0.GaussianSchwartz
end
end
section
noncomputable section
open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Z0.T0
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open Classical in
def zf (x:K) (q:InfinitePlace K->ℝ):ℂ :=
 Complex.exp (-(Real.pi:ℂ) *
  ((∑ v:InfinitePlace K,(v.mult:ℝ)*(q v)^2*(v x)^2:ℝ):ℂ))
lemma qea (q:InfinitePlace K->ℝ) (hq:∀ v,q v≠0) (x:K):‖qa K q hq (qp K x)‖^2 = ∑ v:InfinitePlace K,(v.mult:ℝ)*(q v)^2*(v x)^2:=by
 exact GaussianSchwartz.mixed_norm_sq K q hq x
lemma qan (x:K) (q:InfinitePlace K->ℝ) (hq:∀ v,q v≠0):zf K x q = qg Real.pi (qa K q hq (qp K x)):=by
 simp only [zf,qg,<- Complex.ofReal_pow,
  qea K q hq]
lemma vi (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ v,q v≠0):qs K I q hq = ∑' x:↥((I:FractionalIdeal (𝓞 K)⁰ K):Submodule (𝓞 K) K), zf K (x:K) q:=by
 unfold qs zw
 rw [<- (qcm K I q hq).tsum_eq]
 apply tsum_congr
 intro x
 rw [qfg,qan]
lemma qhg (u:(𝓞 K)ˣ) (x:K) (q:InfinitePlace K->ℝ):zf K ((algebraMap (𝓞 K) K (u:𝓞 K))*x) q = zf K x (fun v=>v (algebraMap (𝓞 K) K (u:𝓞 K))*q v):=by
 unfold zf
 congr 3
 apply Finset.sum_congr rfl
 intro v _
 rw [map_mul]
 ring
lemma qam (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (x:realSpace K) (z:{w:InfinitePlace K // w≠Units.dirichletUnitTheorem.w₀}->ℤ):qs K I (expMapBasis (x+qn z)) (fun w=>ne_of_gt (expMapBasis_pos _ w)) = qs K I (expMapBasis x) (fun w=>ne_of_gt (expMapBasis_pos _ w)):=by
 have heq:expMapBasis (x+qn z) =
   (fun w=>w (algebraMap (𝓞 K) K
    (qb z:𝓞 K))*expMapBasis x w):=by
  funext w
  exact congrFun (qbx x z) w
 rw [vi,
  vi]
 simp_rw [heq,<- qhg]
 exact GaussianSchwartz.tsum_fractionalIdeal_mul_unit K
  (I:FractionalIdeal (𝓞 K)⁰ K) (qb z)
  (fun y=>zf K y (expMapBasis x))
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units
 dirichletUnitTheorem
namespace Z0.T0
open mixedEmbedding.fundamentalCone
variable (K:Type*) [Field K] [NumberField K]
open scoped Classical in
def z6 :
   (Fin (rank K)->ℤ) ≃
     ({w:InfinitePlace K // w≠w₀}->ℤ) where
 toFun f i:=f (equivFinRank.symm i)
 invFun z i:=z (equivFinRank i)
 left_inv f:=by
   simp
 right_inv z:=by
   simp
lemma zd (f:Fin (rank K)->ℤ):qb (z6 K f) = ∏ i,fundSystem K i^f i:=by
 classical
 exact (Fintype.prod_equiv
  (mixedEmbedding.fundamentalCone.equivFinRank (K:=K))
  (fun i=>fundSystem K i^f i)
  (fun w=>fundSystem K (equivFinRank.symm w) ^
   z6 K f w)
  (fun _=>by simp [z6])).symm
noncomputable def vx:torsion K × ({w:InfinitePlace K // w≠w₀}->ℤ) → (𝓞 K)ˣ:=
 fun p=>p.1*qb p.2
lemma qh9:Function.Bijective (vx K):=by
 classical
 constructor
 . rintro ⟨ζ,z⟩ ⟨ζ',z'⟩ h
   let f:=(z6 K).symm z
   let f':=(z6 K).symm z'
   have hfund:qb z =
       ∏ i,fundSystem K i^f i:=by
     rw [<- zd K f]
     simp [f]
   have hfund':qb z' =
       ∏ i,fundSystem K i^f' i:=by
     rw [<- zd K f']
     simp [f']
   have hu:=exist_unique_eq_mul_prod K (vx K (ζ,z))
   have h₁:vx K (ζ,z) =
       ζ*∏ i,fundSystem K i^f i:=by
     rw [vx,hfund]
   have h₂:vx K (ζ,z) =
       ζ'*∏ i,fundSystem K i^f' i:=by
     calc
       vx K (ζ,z) =
           vx K (ζ',z'):=h
       _=ζ'*∏ i,fundSystem K i^f' i:=by
         rw [vx,hfund']
   have hp:(ζ,f)=(ζ',f'):=hu.unique h₁ h₂
   apply Prod.ext
   . simp_all
   . apply (z6 K).symm.injective
     grind
 . intro u
   obtain ⟨⟨ζ,f⟩,hu,_⟩:=exist_unique_eq_mul_prod K u
   refine ⟨(ζ,z6 K f),?_⟩
   rw [vx,
     zd]
   simp_all
open scoped Classical in
def qx:torsion K × ({w:InfinitePlace K // w≠w₀}->ℤ) ≃ (𝓞 K)ˣ:=
 Equiv.ofBijective (vx K)
  (qh9 K)
@[simp]
lemma qiy (p:torsion K × ({w:InfinitePlace K // w≠w₀}->ℤ)):qx K p = p.1*qb p.2:=
 rfl
@[simp]
lemma qov:qb (K:=K) 0=1:=by
 classical
 simp [qb]
lemma qei (z z':{w:InfinitePlace K // w≠w₀}->ℤ):qb (z+z') = qb z*qb z':=by
 classical
 simp [qb,zpow_add,Finset.prod_mul_distrib]
@[simp]
lemma qja (z:{w:InfinitePlace K // w≠w₀}->ℤ):qb (-z)=(qb z)⁻¹:=by
 classical
 simp [qb,Finset.prod_inv_distrib]
@[simp]
lemma qe2 (ζ:torsion K) (z:{w:InfinitePlace K // w≠w₀}->ℤ):(qx K).symm (ζ*qb z) = (ζ,z):=by
 exact (qx K).symm_apply_apply (ζ,z)
@[simp]
lemma qhx (z:{w:InfinitePlace K // w≠w₀}->ℤ):(qx K).symm (qb z)=(1,z):=by
 simpa using qe2 K 1 z
lemma qjo (p q:torsion K × ({w:InfinitePlace K // w≠w₀}->ℤ)):qx K (p.1*q.1,p.2+q.2) = qx K p*qx K q:=by
 simp only [qiy,qei,
  Subgroup.coe_mul]
 ac_rfl
@[simp]
lemma qn3 (u v:(𝓞 K)ˣ):(qx K).symm (u*v) = (((qx K).symm u).1 * ((qx K).symm v).1, ((qx K).symm u).2 + ((qx K).symm v).2):=by
 apply (qx K).injective
 simp only [Equiv.apply_symm_apply,qjo]
end Z0.T0
end
end
section
noncomputable section
open Ideal IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
 NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors
namespace Z0.T0
open mixedEmbedding mixedEmbedding.fundamentalCone
variable (K:Type*) [Field K] [NumberField K]
def idealSetIntNorm (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):ℕ :=
 intNorm (idealSetEquiv K J a).val
noncomputable def q0 (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):K:=
 (preimageOfMemIntegerSet (idealSetEquiv K J a).val:𝓞 K)
lemma qbm (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):q0 K J a≠0:=by
 rw [q0]
 simp
lemma qgt (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):(((|Algebra.norm ℚ (q0 K J a)|:ℚ):ℝ)) = idealSetIntNorm K J a:=by
 calc
   (((|Algebra.norm ℚ (q0 K J a)|:ℚ):ℝ)) =
       mixedEmbedding.norm (mixedEmbedding K (q0 K J a)):=by simp
   _=mixedEmbedding.norm (a:mixedSpace K):=by
     rw [q0,mixedEmbedding_preimageOfMemIntegerSet,
       idealSetEquiv_apply]
   _=idealSetIntNorm K J a:=by
     rw [idealSetIntNorm,intNorm_idealSetEquiv_apply]
lemma qka (J:(Ideal (𝓞 K))⁰):Function.Injective (q0 K J):=by
 intro a b hab
 apply Subtype.ext
 calc
   (a:mixedSpace K) =
       mixedEmbedding K (q0 K J a):=by
     rw [q0,mixedEmbedding_preimageOfMemIntegerSet,
       idealSetEquiv_apply]
   _=mixedEmbedding K (q0 K J b):=congrArg _ hab
   _=(b:mixedSpace K):=by
     rw [q0,mixedEmbedding_preimageOfMemIntegerSet,
       idealSetEquiv_apply]
open Classical in
abbrev vc :=
 {w:InfinitePlace K // w≠w₀}->ℤ
open Classical in
abbrev va (J:(Ideal (𝓞 K))⁰) :=
 {x:𝓞 K // (x:𝓞 K)∈(J:Ideal (𝓞 K))/\x≠0}
open Classical in
noncomputable def qz (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):𝓞 K:=
 preimageOfMemIntegerSet (idealSetEquiv K J a).val
open Classical in
lemma qjl (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):qz K J a∈(J:Ideal (𝓞 K)):=by
 exact (idealSetEquiv K J a).prop
open Classical in
lemma qk0 (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):qz K J a≠0:=by
 exact mem_nonZeroDivisors_iff_ne_zero.mp
  (preimageOfMemIntegerSet (idealSetEquiv K J a).val).2
open Classical in
lemma qfk (J:(Ideal (𝓞 K))⁰):Function.Injective (qz K J):=by
 intro a b hab
 apply qka K J
 exact congrArg (fun x:𝓞 K=>(x:K)) hab
open Classical in
noncomputable def zm (J:(Ideal (𝓞 K))⁰):idealSet K J × vc K->va K J:=
 fun p =>
  ⟨((qb p.2)⁻¹:(𝓞 K)ˣ) *
    qz K J p.1,
   (J:Ideal (𝓞 K)).mul_mem_left _
    (qjl K J p.1),
   mul_ne_zero (Units.ne_zero _) (qk0 K J p.1)⟩
open Classical in
@[simp]
lemma qn2 (J:(Ideal (𝓞 K))⁰) (p:idealSet K J × vc K):((zm K J p:𝓞 K):K) = (((qb p.2)⁻¹:(𝓞 K)ˣ):K) * q0 K J p.1:=by
 rfl
open Classical in
lemma qep (J:(Ideal (𝓞 K))⁰):Function.Injective (zm K J):=by
 rintro ⟨a,z⟩ ⟨a',z'⟩ h
 have hval:=congrArg
   (fun t:va K J=>(t:𝓞 K)) h
 change
   ((qb z)⁻¹:(𝓞 K)ˣ) *
       qz K J a =
     ((qb z')⁻¹:(𝓞 K)ˣ) *
       qz K J a' at hval
 let v:(𝓞 K)ˣ :=
   qb z'*(qb z)⁻¹
 have haeq :
     (v:𝓞 K)*qz K J a =
       qz K J a':=by
   calc
     (v:𝓞 K)*qz K J a =
         (qb z':𝓞 K) *
           (((qb z)⁻¹:(𝓞 K)ˣ) *
             qz K J a):=by
       simp only [v,Units.val_mul]
       ring
     _=(qb z':𝓞 K) *
           (((qb z')⁻¹:(𝓞 K)ˣ) *
             qz K J a'):=congrArg _ hval
     _=qz K J a':=by simp
 have haembed :
     mixedEmbedding K ((qz K J a:𝓞 K):K) =
       (a:mixedSpace K):=by
   rw [qz,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
 have haembed' :
     mixedEmbedding K ((qz K J a':𝓞 K):K) =
       (a':mixedSpace K):=by
   rw [qz,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
 have hsmul:v • (a:mixedSpace K)=(a':mixedSpace K):=by
   rw [unitSMul_smul]
   grind
 have hv:v∈torsion K :=
   (unit_smul_mem_iff_mem_torsion a.prop.1 v).mp
     (hsmul ▸ a'.prop.1)
 have hvshift :
     v=qb (z'+-z):=by
   rw [qei,
     qja]
 have hp :
     ((⟨v,hv⟩:torsion K),(0:vc K)) =
       (1,z'+-z):=by
   apply (qx K).injective
   simp_all
 have:z'=z:=by grind
 subst z'
 apply Prod.ext
 . apply qfk K J
   exact mul_left_cancel₀ (Units.ne_zero _) hval
 . simp
open Classical in
lemma qd8 (J:(Ideal (𝓞 K))⁰):Function.Surjective (zm K J):=by
 intro x
 have hxemb :
     mixedEmbedding K ((x:𝓞 K):K)≠0:=by
   exact (map_ne_zero_iff (mixedEmbedding K)
     (mixedEmbedding_injective K)).mpr
       (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
 have hxnorm :
     mixedEmbedding.norm
         (mixedEmbedding K ((x:𝓞 K):K))≠0 :=
   (norm_eq_zero_iff'
     (Set.mem_range_self ((x:𝓞 K):K))).not.mpr hxemb
 obtain ⟨u,hu⟩ :=
   exists_unit_smul_mem hxnorm
 let a:idealSet K J :=
   ⟨u • mixedEmbedding K ((x:𝓞 K):K),
     mem_idealSet.mpr
       ⟨hu,⟨(u:𝓞 K)*x,
         (J:Ideal (𝓞 K)).mul_mem_left _ x.prop.1,by
           simp⟩⟩⟩
 have haInteger :
     qz K J a=(u:𝓞 K)*x:=by
   apply RingOfIntegers.coe_injective
   apply mixedEmbedding_injective K
   rw [qz,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
   change u • mixedEmbedding K ((x:𝓞 K):K) =
     mixedEmbedding K (((u:𝓞 K)*x:𝓞 K):K)
   simp
 let p:=(qx K).symm u
 let ζ:torsion K:=p.1
 let z:vc K:=p.2
 have huDecomp :
     (ζ:(𝓞 K)ˣ)*qb z=u:=by
   have hp:=(qx K).apply_symm_apply u
   change qx K (ζ,z)=u at hp
   simp_all
 have hζinv:((ζ:(𝓞 K)ˣ)⁻¹)∈torsion K :=
   (torsion K).inv_mem ζ.prop
 let b:idealSet K J :=
   ⟨((ζ:(𝓞 K)ˣ)⁻¹) • (a:mixedSpace K),
     mem_idealSet.mpr
       ⟨torsion_smul_mem_of_mem a.prop.1 hζinv,
         ⟨(↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
             qz K J a,
           (J:Ideal (𝓞 K)).mul_mem_left _
             (qjl K J a),by
             rw [unitSMul_smul]
             push_cast
             rw [map_mul]
             rw [qz,
               mixedEmbedding_preimageOfMemIntegerSet,
               idealSetEquiv_apply]⟩⟩⟩
 have hbInteger :
     qz K J b =
       (↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         qz K J a:=by
   apply RingOfIntegers.coe_injective
   apply mixedEmbedding_injective K
   rw [qz,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
   change ((ζ:(𝓞 K)ˣ)⁻¹) • (a:mixedSpace K) =
     mixedEmbedding K
       ((((↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         qz K J a:𝓞 K):K))
   rw [unitSMul_smul]
   push_cast
   rw [map_mul]
   rw [qz,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
 refine ⟨(b,z),?_⟩
 apply Subtype.ext
 change
   ((qb z)⁻¹:(𝓞 K)ˣ) *
       qz K J b=x
 rw [hbInteger,haInteger,<- huDecomp]
 calc
   (↑((qb z)⁻¹):𝓞 K) *
       ((↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         (((ζ:(𝓞 K)ˣ):𝓞 K) *
           (qb z:𝓞 K)*x)) =
     ((↑((qb z)⁻¹):𝓞 K) *
         (↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         ((ζ:(𝓞 K)ˣ):𝓞 K) *
         (qb z:𝓞 K))*x:=by ring
   _=x:=by simp
open Classical in
noncomputable def qa5 (J:(Ideal (𝓞 K))⁰):idealSet K J × vc K ≃ va K J:=
 Equiv.ofBijective (zm K J)
  ⟨qep K J,
   qd8 K J⟩
open Classical in
@[simp]
lemma qm3 (J:(Ideal (𝓞 K))⁰) (p:idealSet K J × vc K):qa5 K J p = zm K J p:=by
 rfl
open Classical in
def qn4:vc K ≃ vc K where
 toFun z:=-z
 invFun z:=-z
 left_inv z:=neg_neg z
 right_inv z:=neg_neg z
open Classical in
noncomputable def zk (J:(Ideal (𝓞 K))⁰):idealSet K J × vc K ≃ va K J:=
 (Equiv.prodCongr (Equiv.refl _) (qn4 K)).trans
  (qa5 K J)
open Classical in
@[simp]
lemma qbf (J:(Ideal (𝓞 K))⁰) (p:idealSet K J × vc K):(((zk K J p:va K J):𝓞 K):K) = ((qb p.2:(𝓞 K)ˣ):K) * q0 K J p.1:=by
 change
  (((qa5 K J (p.1,-p.2) :
   va K J):𝓞 K):K)=_
 simp
lemma qnu (J:(Ideal (𝓞 K))⁰):Countable (idealSet K J):=by
 have:Countable K:=Finsupp.Countable.of_moduleFinite (R:=ℚ)
 have:Countable (𝓞 K):=RingOfIntegers.coe_injective.countable
 exact (qfk K J).countable
lemma qdk (J:(Ideal (𝓞 K))⁰):Countable (va K J):=by
 have:Countable K:=Finsupp.Countable.of_moduleFinite (R:=ℚ)
 have:Countable (𝓞 K):=RingOfIntegers.coe_injective.countable
 infer_instance
end Z0.T0
end
end
section
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units Set
 dirichletUnitTheorem
namespace Z0.AbelianQuotient.T0
open Z0.T0
open mixedEmbedding
variable {K:Type*} [Field K] [NumberField K]
open Classical in
noncomputable def qlf :
   ({w:InfinitePlace K // w≠w₀}->ℤ) →+
     mixedEmbedding.realSpace K where
 toFun:=qn
 map_zero':=by
   ext w
   by_cases hw:w=w₀ <;> simp [qn,hw]
 map_add' z z':=by
   ext w
   by_cases hw:w=w₀ <;> simp [qn,hw]
open Classical in
@[simp]
lemma qou (z:{w:InfinitePlace K // w≠w₀}->ℤ):qlf (K:=K) z=qn z:=
 rfl
open Classical in
def ze (K:Type*) [Field K] [NumberField K]:Set ({w:InfinitePlace K // w≠w₀}->ℝ):=
 Set.univ.pi fun _=>Ico 0 1
open Classical in
lemma qgj:MeasurableSet (ze K):=
 MeasurableSet.univ_pi fun _=>measurableSet_Ico
open Classical in
def vn :
   mixedEmbedding.realSpace K ≃ᵐ
     (ℝ × ({w:InfinitePlace K // w≠w₀}->ℝ)) where
 toFun y:=(y w₀,fun w=>y w)
 invFun p w:=if hw:w=w₀ then p.1 else p.2 ⟨w,hw⟩
 left_inv y:=by
   ext w
   by_cases hw:w=w₀ <;> simp [hw]
 right_inv p:=by
   rcases p with ⟨a,u⟩
   apply Prod.ext
   . simp
   . funext w
     simp [w.prop]
 measurable_toFun :=
   (measurable_pi_apply w₀).prodMk (measurable_pi_lambda _ fun w=>measurable_pi_apply w.val)
 measurable_invFun:=by
   apply measurable_pi_lambda
   intro w
   change Measurable (fun p:ℝ × ({w:InfinitePlace K // w≠w₀}->ℝ) =>
     if hw:w=w₀ then p.1 else p.2 ⟨w,hw⟩)
   by_cases hw:w=w₀
   . simpa [hw] using
       (measurable_fst:Measurable (fun p:ℝ × ({w:InfinitePlace K // w≠w₀}->ℝ)=>p.1))
   . simpa only [dif_neg hw,Function.comp_def] using
       ((measurable_pi_apply (⟨w,hw⟩:{w:InfinitePlace K // w≠w₀})).comp
         (measurable_snd:Measurable (fun p:ℝ × ({w:InfinitePlace K // w≠w₀}->ℝ)=>p.2)))
open Classical in
def q3 (a:ℝ) (u:{w:InfinitePlace K // w≠w₀}->ℝ):mixedEmbedding.realSpace K:=
 (vn (K:=K)).symm (a,u)
open Classical in
@[simp] theorem unitSlabCoordinates_apply_w₀
   (a:ℝ) (u:{w:InfinitePlace K // w≠w₀}->ℝ) :
   q3 a u w₀=a:=by
 simp [q3,vn]
open Classical in
@[simp] theorem unitSlabCoordinates_apply_ne
   (a:ℝ) (u:{w:InfinitePlace K // w≠w₀}->ℝ)
   (w:{w:InfinitePlace K // w≠w₀}) :
   q3 a u w=u w:=by
 simp [q3,vn,w.prop]
open Classical in
lemma qax:MeasurePreserving (vn (K:=K)) volume
     ((volume:Measure ℝ).prod
       (volume:Measure ({w:InfinitePlace K // w≠w₀}->ℝ))):=by
 let:Fintype {w:InfinitePlace K // w=w₀}:=Unique.fintype
 let e:=MeasurableEquiv.piEquivPiSubtypeProd (fun _:InfinitePlace K=>ℝ)
   (fun w=>w=w₀)
 have he:=volume_preserving_piEquivPiSubtypeProd (fun _:InfinitePlace K=>ℝ)
   (fun w=>w=w₀)
 rw [Measure.volume_eq_prod] at he
 have hf:=(volume_preserving_funUnique {w:InfinitePlace K // w=w₀} ℝ).prod
   (MeasurePreserving.id (volume:Measure ({w:InfinitePlace K // w≠w₀}->ℝ)))
 have he':MeasurePreserving e volume
     ((volume:Measure ({w:InfinitePlace K // w=w₀}->ℝ)).prod
       (volume:Measure ({w:InfinitePlace K // w≠w₀}->ℝ))):=by
   convert he using 1 <;> congr 4;exact Subsingleton.elim _ _
 have hdefault:(default:{w:InfinitePlace K // w=w₀}).val=w₀ :=
   (default:{w:InfinitePlace K // w=w₀}).prop
 simpa [vn,e,Function.comp_def,
   MeasurableEquiv.piEquivPiSubtypeProd,MeasurableEquiv.funUnique,
   MeasurableEquiv.piUnique,Equiv.piEquivPiSubtypeProd,Prod.map,hdefault] using hf.comp he'
open Classical in
lemma qa1 (s:Set ℝ):(vn (K:=K)) ''
     (qd K∩{y | y w₀∈s}) =
       s ×ˢ ze K:=by
 rw [MeasurableEquiv.image_eq_preimage_symm]
 ext p
 simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_prod]
 change ((q3 p.1 p.2∈qd K) /\
   q3 p.1 p.2 w₀∈s)<->_
 rw [unitSlabCoordinates_apply_w₀,qcv]
 have hunit:(∀ w:InfinitePlace K,w≠w₀ →
     q3 p.1 p.2 w∈Ico (0:ℝ) 1)<->p.2∈ze K:=by
   constructor
   . intro h
     change ∀ w∈Set.univ,p.2 w∈Ico (0:ℝ) 1
     intro w _
     simpa using h w w.prop
   . intro h w hw
     have h':∀ i:{w:InfinitePlace K // w≠w₀},p.2 i∈Ico (0:ℝ) 1:=by
       simpa [ze] using h
     simpa [q3,vn,hw] using h' ⟨w,hw⟩
 rw [hunit,and_comm]
open Classical in
lemma qeh
   {E:Type*} [NormedAddCommGroup E]
   (f:mixedEmbedding.realSpace K->E) (s:Set ℝ) :
   IntegrableOn f (qd K∩{y | y w₀∈s}) <->
     IntegrableOn (fun p=>q3 (K:=K) p.1 p.2 |> f)
       (s ×ˢ ze K)
       ((volume:Measure ℝ).prod
         (volume:Measure ({w:InfinitePlace K // w≠w₀}->ℝ))):=by
 let e:=vn (K:=K)
 have he:=qax (K:=K)
 have hpre:e.symm ⁻¹' (qd K∩{y | y w₀∈s}) =
     s ×ˢ ze K:=by
   rw [<- MeasurableEquiv.image_eq_preimage_symm]
   exact qa1 s
 have h:=(he.symm e).integrableOn_comp_preimage e.symm.measurableEmbedding
   (f:=f) (s:=qd K∩{y | y w₀∈s})
 rw [hpre] at h
 exact h.symm
open Classical in
lemma qd9
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:mixedEmbedding.realSpace K->E) (s:Set ℝ)
   (hf:IntegrableOn f (qd K∩{y | y w₀∈s})) :
   (∫ y in qd K∩{y | y w₀∈s},f y) =
     ∫ a in s,∫ u in ze K,f (q3 a u):=by
 let e:=vn (K:=K)
 have he:=qax (K:=K)
 have hchange:=he.setIntegral_image_emb e.measurableEmbedding
   (fun p=>f (e.symm p)) (qd K∩{y | y w₀∈s})
 rw [qa1] at hchange
 change (∫ p in s ×ˢ ze K,f (e.symm p)
   ∂(volume:Measure ℝ).prod (volume:Measure ({w:InfinitePlace K // w≠w₀}->ℝ))) =
   (∫ y in qd K∩{y | y w₀∈s},f (e.symm (e y))) at hchange
 simp only [MeasurableEquiv.symm_apply_apply] at hchange
 rw [<- hchange]
 exact setIntegral_prod (fun p=>f (e.symm p)) ((qeh f s).mp hf)
open Classical in
lemma qbt
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:mixedEmbedding.realSpace K->E)
   (hf:IntegrableOn f (qd K)) :
   (∫ y in qd K,f y) =
     ∫ a:ℝ,∫ u in ze K,f (q3 a u):=by
 simpa using qd9 f Set.univ (by simpa using hf)
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open Classical MeasureTheory NumberField NumberField.InfinitePlace
 NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
abbrev vw:={v:InfinitePlace K // v≠w₀}->ℝ
def vk (u:vw K):mixedEmbedding.realSpace K :=
 fun v=>if h:v=w₀ then 0 else u ⟨v,h⟩
def zp (a:ℝ):mixedEmbedding.realSpace K :=
 fun v=>if v=w₀ then a else 0
def zi:Set (vw K) :=
 Set.univ.pi (fun _=>Set.Ico (0:ℝ) 1)
def qm (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):ℝ :=
 (FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K):ℝ) *
  Real.sqrt |(discr K:ℝ)|
def qe (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (u:vw K):InfinitePlace K->ℝ:=
 expMapBasis (vk K u +
  zp K ((Real.log t-Real.log (qm K I)) /
   (Module.finrank ℚ K:ℝ)))
def qi (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (u:vw K):ℂ:=
 qs K I (qe K I t u)
  (fun v=>ne_of_gt (expMapBasis_pos _ v))
def qu (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ):ℂ :=
 ∫ u in zi K,qi K I t u
def vo (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ):ℂ :=
 ∫ u in zi K,qi K I t (-u)
def qkt:ℝ :=
 (2:ℝ)^(nrRealPlaces K+nrComplexPlaces K)*regulator K /
  (torsionOrder K:ℝ)
end Z0.AbelianQuotient.T0
end
end
section
namespace Z0
lemma qn5
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] (z:E) :
   ∃ η:ℝ,0 < η/\∀ ℓ:L,z+(ℓ:E)≠0->η<=‖z+(ℓ:E)‖:=by
 have:ProperSpace E:=FiniteDimensional.proper ℝ E
 have hdisc:IsDiscrete ((L:Set E)):=DiscreteTopology.isDiscrete
 have hclosed:IsClosed ((L:Set E)) :=
   AddSubgroup.isClosed_of_discrete (H:=L.toAddSubgroup)
 have hbdd:Bornology.IsBounded (Metric.closedBall (0:E) (1+‖z‖)) :=
   Metric.isBounded_closedBall
 have hSfin:Set.Finite ({x:E | x∈(L:Set E)/\‖z+x‖<=1}):=by
   refine (Metric.finite_isBounded_inter_isClosed hdisc hbdd hclosed).subset ?_
   intro x hx
   refine ⟨?_,hx.1⟩
   rw [Metric.mem_closedBall,dist_zero_right]
   have h1:‖x‖<=‖z+x‖+‖z‖:=by
     have:=norm_sub_le (z+x) z
     simpa using this
   linarith [hx.2]
 have hfin:Set.Finite ({ℓ:L | ‖z+(ℓ:E)‖<=1}:Set L) :=
   (hSfin.preimage_embedding (Function.Embedding.subtype (·∈(L:Set E)))).subset
     (by intro ℓ hℓ;exact ⟨ℓ.2,hℓ⟩)
 rcases Set.eq_empty_or_nonempty
     ({ℓ:L | z+(ℓ:E)≠0/\‖z+(ℓ:E)‖<=1}:Set L) with hempty | hne
 ·
   refine ⟨1,one_pos,fun ℓ hℓ=>?_⟩
   by_contra hcon
   have h2:‖z+(ℓ:E)‖<=1:=le_of_lt (not_le.mp hcon)
   have hmem:ℓ∈({ℓ:L | z+(ℓ:E)≠0/\‖z+(ℓ:E)‖<=1}:Set L):=⟨hℓ,h2⟩
   rw [hempty] at hmem
   exact hmem
 . have hfin':({ℓ:L | z+(ℓ:E)≠0/\‖z+(ℓ:E)‖<=1}:Set L).Finite :=
     hfin.subset (by intro ℓ hℓ;exact hℓ.2)
   obtain ⟨b,hb,hmin⟩ :=
     Set.exists_min_image _ (fun ℓ:L=>‖z+(ℓ:E)‖) hfin' hne
   refine ⟨min 1 ‖z+(b:E)‖,lt_min one_pos (norm_pos_iff.mpr hb.1),fun ℓ hℓ=>?_⟩
   by_cases h2:‖z+(ℓ:E)‖<=1
   . have hmem:ℓ∈({ℓ:L | z+(ℓ:E)≠0/\‖z+(ℓ:E)‖<=1}:Set L) :=
       ⟨hℓ,h2⟩
     exact (min_le_right _ _).trans (hmin ℓ hmem)
   . exact (min_le_left _ _).trans (le_of_lt (not_le.mp h2))
end Z0
end
section
namespace Z0
lemma qkh
   {ι:Type*} [Countable ι]
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {H:Type*} (x:ι->E) (S:Set H) (F:ℝ->H->ι->ℂ)
   (P c p η:ℝ) (hP:0 < P) (hc:0 < c) (hp:0 < p) (hη:0 < η)
   (hgap:∀ i,η<=‖x i‖)
   (hsum:Summable (fun i=>Real.exp (-(c/2)*‖x i‖^2)))
   (hbound:∀ t:ℝ,1<=t->∀ h∈S,∀ i,
     ‖F t h i‖<=P*Real.exp (-c*t^p*‖x i‖^2)) :
   ∃ A:ℝ,0 < A/\∀ t:ℝ,1<=t->∀ h∈S,
     Summable (F t h) /\
       ‖∑' i,F t h i‖<=A*Real.exp (-(c*η^2/2)*t^p):=by
 set G:ι->ℝ:=fun i=>Real.exp (-(c/2)*‖x i‖^2) with hG
 have hGsum:Summable G:=by simpa only [hG] using hsum
 have hGnonneg:∀ i,0<=G i:=fun i=>by rw [hG];exact Real.exp_nonneg _
 have hGtsum:0<=∑' i,G i:=tsum_nonneg hGnonneg
 have hc2:0<=c/2:=by positivity
 refine ⟨P*(1+∑' i,G i),mul_pos hP (by linarith),?_⟩
 intro t ht h hh
 have htp:1<=t^p:=Real.one_le_rpow ht hp.le
 set E':ℝ:=Real.exp (-(c*η^2/2)*t^p) with hE'
 have hE'pos:0 < E':=Real.exp_pos _
 have hpoint:∀ i,‖F t h i‖<=(P*E')*G i:=by
   intro i
   have hxnonneg:0<=‖x i‖:=norm_nonneg _
   have hη2:η^2<=‖x i‖^2:=by nlinarith [hη.le,hgap i,hxnonneg]
   have hexp_eq:Real.exp (-c*t^p*‖x i‖^2)
       = Real.exp (-(c/2)*t^p*‖x i‖^2)
         * Real.exp (-(c/2)*t^p*‖x i‖^2):=by
     rw [<- Real.exp_add]
     congr 1
     ring
   have hle1:Real.exp (-(c/2)*t^p*‖x i‖^2)<=E':=by
     rw [hE',Real.exp_le_exp]
     have hmul:(c/2)*t^p*η^2<=(c/2)*t^p*‖x i‖^2 :=
       mul_le_mul_of_nonneg_left hη2 (by positivity)
     have heq:(c*η^2/2)*t^p=(c/2)*t^p*η^2:=by ring
     linarith [hmul,heq]
   have hle2:Real.exp (-(c/2)*t^p*‖x i‖^2)<=G i:=by
     rw [hG,Real.exp_le_exp]
     have hA:0<=(c/2)*‖x i‖^2:=mul_nonneg hc2 (sq_nonneg _)
     have h1:(c/2)*‖x i‖^2*(t^p-1)>=0 :=
       mul_nonneg hA (by linarith)
     nlinarith [h1]
   have hprod:Real.exp (-c*t^p*‖x i‖^2)<=E'*G i:=by
     rw [hexp_eq]
     exact mul_le_mul hle1 hle2 (Real.exp_nonneg _) hE'pos.le
   calc ‖F t h i‖<=P*Real.exp (-c*t^p*‖x i‖^2):=hbound t ht h hh i
     _<=P*(E'*G i):=mul_le_mul_of_nonneg_left hprod hP.le
     _=(P*E')*G i:=by ring
 have hsumPE:Summable (fun i=>(P*E')*G i):=hGsum.mul_left (P*E')
 have hnormsum:Summable (fun i=>‖F t h i‖) :=
   Summable.of_norm_bounded hsumPE fun i=>by simpa using hpoint i
 have hFsum:Summable (F t h):=hnormsum.of_norm
 refine ⟨hFsum,?_⟩
 have step1:‖∑' i,F t h i‖<=∑' i,‖F t h i‖:=norm_tsum_le_tsum_norm hnormsum
 have step2:∑' i,‖F t h i‖<=∑' i,(P*E')*G i :=
   hnormsum.tsum_le_tsum hpoint hsumPE
 have step3:∑' i,(P*E')*G i=(P*E')*∑' i,G i:=tsum_mul_left
 have step4:(P*E')*∑' i,G i<=(P*(1+∑' i,G i))*E':=by
   have hPE:0<=P*E':=mul_nonneg hP.le hE'pos.le
   nlinarith [hPE]
 calc ‖∑' i,F t h i‖<=∑' i,‖F t h i‖:=step1
   _<=∑' i,(P*E')*G i:=step2
   _=(P*E')*∑' i,G i:=step3
   _<=(P*(1+∑' i,G i))*E':=step4
   _=(P*(1+∑' i,G i))*Real.exp (-(c*η^2/2)*t^p):=by rw [hE']
end Z0
end
section
noncomputable section
open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
lemma qhl:Continuous (vk K):=by
 apply continuous_pi
 intro v
 by_cases h:v=NumberField.Units.dirichletUnitTheorem.w₀
 . simpa [vk,h] using (continuous_const:Continuous (fun _:vw K=>(0:ℝ)))
 . simpa [vk,h] using (continuous_apply (⟨v,h⟩:{v:InfinitePlace K // v≠NumberField.Units.dirichletUnitTheorem.w₀}))
lemma ql8:Continuous (zp K):=by
 apply continuous_pi
 intro v
 by_cases h:v=NumberField.Units.dirichletUnitTheorem.w₀
 . change Continuous (fun x:ℝ=>if v=NumberField.Units.dirichletUnitTheorem.w₀ then x else 0)
   simp only [if_pos h]
   fun_prop
 . simpa [zp,h] using (continuous_const:Continuous (fun _:ℝ=>(0:ℝ)))
lemma qj2 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):ContinuousOn (fun p:ℝ × vw K=>qe K I p.1 p.2) (Set.Ioi (0:ℝ) ×ˢ Set.univ):=by
 apply (continuous_expMapBasis K).comp_continuousOn
 apply ((qhl K).comp continuous_snd).continuousOn.add
 apply (ql8 K).comp_continuousOn
 apply ContinuousOn.div_const
 apply ContinuousOn.sub _ continuousOn_const
 apply Real.continuousOn_log.comp continuous_fst.continuousOn
 intro p hp
 exact ne_of_gt hp.1
lemma qk5:Continuous (fun p:(InfinitePlace K->ℝ) × NumberField.mixedEmbedding.euclidean.mixedSpace K => (qt K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1*qt K p.2)):=by
 apply (qt K).symm.continuous.comp
 apply Continuous.mul _ ((qt K).continuous.comp continuous_snd)
 exact (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K:=K)).continuous.comp continuous_fst
lemma qjf (T:Set (InfinitePlace K->ℝ)) (hT:IsCompact T) (hpos:∀ q∈T,∀ v,q v≠0):∃ d:ℝ,0 < d/\∀ q,∀ hq:q∈T,∀ x:NumberField.mixedEmbedding.euclidean.mixedSpace K, d*‖x‖<=‖qa K q (hpos q hq) x‖:=by
 let E:=NumberField.mixedEmbedding.euclidean.mixedSpace K
 let F:(InfinitePlace K->ℝ) × E->E:=fun p =>
   (qt K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1*qt K p.2)
 have hc:IsCompact (T ×ˢ Metric.sphere (0:E) 1):=hT.prod (isCompact_sphere _ _)
 obtain ⟨d,hd,hbound⟩:=hc.exists_forall_le' (qk5 K).norm.continuousOn (a:=0) (by
   intro p hp
   have heq:F p=qa K p.1 (hpos _ hp.1) p.2:=by
     apply (qt K).injective
     simp [F,v0]
   change 0 < ‖F p‖
   rw [heq,norm_pos_iff]
   intro hz
   have:p.2=0:=(qa K p.1 (hpos _ hp.1)).injective (by simpa using hz)
   have hs:dist p.2 0=1:=hp.2
   rw [this,dist_self] at hs
   norm_num at hs)
 refine ⟨d,hd,?_⟩
 intro q hq x
 by_cases hx:x=0
 . simp [hx]
 have hnorm:0 < ‖x‖:=norm_pos_iff.mpr hx
 have hy:‖(‖x‖⁻¹:ℝ) • x‖=1:=by
   rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hnorm.ne']
 have hb:=hbound (q,(‖x‖⁻¹:ℝ) • x) ⟨hq,by simpa [Metric.mem_sphere,dist_eq_norm] using hy⟩
 have heq:F (q,(‖x‖⁻¹:ℝ) • x)=qa K q (hpos q hq) ((‖x‖⁻¹:ℝ) • x):=by
   apply (qt K).injective
   simp [F,v0]
 change d<=‖F (q,(‖x‖⁻¹:ℝ) • x)‖ at hb
 rw [heq,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
 calc
   d*‖x‖<=(‖x‖⁻¹*‖qa K q (hpos q hq) x‖)*‖x‖:=mul_le_mul_of_nonneg_right hb (norm_nonneg _)
   _=_:=by field_simp
lemma qk7 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:InfinitePlace K->ℝ) (hq:∀ v,q v≠0):qs K I q hq = ∑' x:qk K I,qg Real.pi (qa K q hq x):=by
 let e:qk K I ≃ qq K I q hq:={
   toFun:=fun x=>⟨qa K q hq x,by
     change (qa K q hq).symm (qa K q hq x)∈qk K I
     simp [x.prop]⟩
   invFun:=fun x=>⟨(qa K q hq).symm x,x.prop⟩
   left_inv:=fun x=>by ext;simp
   right_inv:=fun x=>by ext;simp }
 exact (e.tsum_eq (fun x=>qg Real.pi (x:NumberField.mixedEmbedding.euclidean.mixedSpace K))).symm
lemma qpp (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:vw K):qe K I t u=t^(1/(Module.finrank ℚ K:ℝ)) • qe K I 1 u:=by
 let n:ℝ:=Module.finrank ℚ K
 have hshape (s:ℝ):qe K I s u =
     Real.exp ((Real.log s-Real.log (qm K I))/n) • expMapBasis (vk K u):=by
   rw [qe,expMapBasis_apply'']
   congr 1
   . simp [vk,zp,n]
   . congr 1
     funext v
     by_cases hv:v=NumberField.Units.dirichletUnitTheorem.w₀
     . simp [vk,hv]
     . simp [vk,zp,hv]
 rw [hshape t,hshape 1,smul_smul,Real.rpow_def_of_pos ht,<- Real.exp_add]
 congr 2
 simp only [Real.log_one]
 ring
set_option maxHeartbeats 800000 in
lemma qnl (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:vw K) (x:NumberField.mixedEmbedding.euclidean.mixedSpace K):qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x = t^(1/(Module.finrank ℚ K:ℝ)) • qa K (qe K I 1 u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x:=by
 apply (qt K).injective
 simp only [v0,map_smul]
 rw [qpp K I t ht u,map_smul,smul_mul_assoc]
set_option maxHeartbeats 3000000 in
lemma qdr (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (S:Set (vw K)) (hS:IsCompact S):∃ B b:ℝ,0 < B/\0 < b /\ ∀ t:ℝ,1<=t->∀ u∈S, ‖qi K I t u-1‖ <= B*Real.exp (-b*t^(2/(Module.finrank ℚ K:ℝ))):=by
 let L:=qk K I
 let E:=NumberField.mixedEmbedding.euclidean.mixedSpace K
 let X:={x:L // x≠0}
 let T:=(qe K I 1) '' S
 have hT:IsCompact T:=by
   apply hS.image_of_continuousOn
   change ContinuousOn (fun u=>expMapBasis (vk K u+zp K ((Real.log 1-Real.log (qm K I))/(Module.finrank ℚ K:ℝ)))) S
   exact ((continuous_expMapBasis K).comp ((qhl K).add continuous_const)).continuousOn
 have hn:∀ q∈T,∀ v,q v≠0:=by
   intro q hq v
   obtain ⟨u,hu,rfl⟩:=hq
   exact ne_of_gt (expMapBasis_pos _ _)
 obtain ⟨d,hd,hb⟩:=qjf K T hT hn
 obtain ⟨η,hη,hgap⟩:=Z0.qn5 L (0:E)
 let c:=Real.pi*d^2
 let p:=2/(Module.finrank ℚ K:ℝ)
 have hc:0 < c:=mul_pos Real.pi_pos (sq_pos_of_pos hd)
 have hp:0 < p:=div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K)))
 let F:ℝ->vw K->X->ℂ:=fun t u x=>qg Real.pi
   (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x.val:E))
 have hs:Summable (fun x:X=>Real.exp (-(c/2)*‖(x.val:E)‖^2)):=by
   have hh:=((v6 L (half_pos hc)).norm).subtype (fun x=>x≠0)
   change Summable (fun x:{x:L // x≠0}=>Real.exp (-(c/2)*‖(x.val:E)‖^2))
   simpa only [Function.comp_def,z1] using hh
 have hg:∀ x:X,η<=‖(x.val:E)‖:=by
   intro x
   have hxx:(x.val:E)≠0:=fun hz=>x.prop (Subtype.ext hz)
   have hgg:=hgap x.val (by simpa only [zero_add] using hxx)
   simpa only [zero_add] using hgg
 have hbound:∀ t:ℝ,1<=t->∀ u∈S,∀ x:X,
     ‖F t u x‖<=1*Real.exp (-c*t^p*‖(x.val:E)‖^2):=by
   intro t ht u hu x
   have ht0:0 < t:=lt_of_lt_of_le zero_lt_one ht
   change ‖qg Real.pi _‖<=_
   rw [z1,qnl K I t ht0 u,norm_smul,
     Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),mul_pow,one_mul]
   have hpow:(t^(1/(Module.finrank ℚ K:ℝ)))^2=t^p:=by
     rw [<- Real.rpow_natCast _ 2,<- Real.rpow_mul ht0.le]
     congr 1
     dsimp [p]
     ring
   rw [hpow]
   apply Real.exp_le_exp.mpr
   have hh:=hb _ ⟨u,hu,rfl⟩ (x.val:E)
   have hh2:d^2*‖(x.val:E)‖^2 <=
       ‖qa K (qe K I 1 u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x.val:E)‖^2:=by
     simpa only [mul_pow] using (sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _)).mpr hh
   have hmm:=mul_le_mul_of_nonneg_left hh2 (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg ht0.le p))
   dsimp [c]
   nlinarith [hmm]
 obtain ⟨B,hB,hres⟩:=Z0.qkh
   (fun x:X=>(x.val:E)) S F 1 c p η one_pos hc hp hη hg hs hbound
 refine ⟨B,c*η^2/2,hB,div_pos (mul_pos hc (sq_pos_of_pos hη)) (by norm_num),?_⟩
 intro t ht u hu
 have hres':=hres t ht u hu
 have hfull:Summable (fun x:L=>qg Real.pi
     (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x:E))):=by
   let e:L ≃ qq K I (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)):={
     toFun:=fun x=>⟨qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x,by
       change (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v))).symm (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x)∈qk K I
       rw [ContinuousLinearEquiv.symm_apply_apply]
       exact x.prop⟩
     invFun:=fun x=>⟨(qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v))).symm x,x.prop⟩
     left_inv:=fun x=>by ext;simp
     right_inv:=fun x=>by ext;simp }
   exact e.summable_iff.mpr (v6 _ Real.pi_pos)
 have heq:qi K I t u-1=∑' x:X,F t u x:=by
   rw [qi,qk7]
   have hh:=hfull.tsum_subtype_add_tsum_subtype_compl ({0}:Set L)
   have hsingle:(∑' x:↥({0}:Set L),qg Real.pi (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x.val:E)))=qg Real.pi (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (0:L)) :=
     tsum_singleton (0:L) (fun x:L=>qg Real.pi (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x:E)))
   rw [hsingle] at hh
   have hz:qg Real.pi (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (0:L))=1:=by
     simp [qg]
   rw [hz] at hh
   have he:(∑' x:↥({0}:Set L)ᶜ,qg Real.pi (qa K (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x.val:E)))=∑' x:X,F t u x:=by
     rfl
   rw [he] at hh
   exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh.symm)
 rw [heq]
 exact hres'.2
lemma qf8 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (a b':ℝ) (ha:0 < a) (_hab:a<=b') (S:Set (vw K)) (hS:IsCompact S):HasSumUniformlyOn (fun (x:↥(qk K I)) (p:ℝ × vw K) => qg Real.pi (qa K (qe K I p.1 p.2) (fun v=>ne_of_gt (expMapBasis_pos _ v)) (x:NumberField.mixedEmbedding.euclidean.mixedSpace K))) (fun p:ℝ × vw K=>qi K I p.1 p.2) (Set.Icc a b' ×ˢ S):=by
 let C:=Set.Icc a b' ×ˢ S
 have hC:IsCompact C:=isCompact_Icc.prod hS
 have hsub:C⊆Set.Ioi (0:ℝ) ×ˢ Set.univ:=fun p hp=>⟨lt_of_lt_of_le ha hp.1.1,Set.mem_univ _⟩
 have hc:=(qj2 K I).mono hsub
 let T:=(fun p:ℝ × vw K=>qe K I p.1 p.2) '' C
 have hT:IsCompact T:=hC.image_of_continuousOn hc
 have hn:∀ q∈T,∀ v,q v≠0:=by
  intro q hq v
  obtain ⟨p,hp,rfl⟩:=hq
  exact ne_of_gt (expMapBasis_pos _ _)
 obtain ⟨d,hd,hb⟩:=qjf K T hT hn
 have hs:=(v6 (qk K I) (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm
 have heq:(fun p:ℝ × vw K=>qi K I p.1 p.2) =
  (fun p=>∑' x:qk K I,qg Real.pi
   (qa K (qe K I p.1 p.2) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x)):=by
  funext p
  exact qk7 K I _ _
 rw [heq]
 apply HasSumUniformlyOn.of_norm_le_summable hs
 intro x p hp
 rw [z1,z1]
 apply Real.exp_le_exp.mpr
 have hb':=hb _ ⟨p,hp,rfl⟩ x
 have hsquare:d^2*‖(x:NumberField.mixedEmbedding.euclidean.mixedSpace K)‖^2 <=
  ‖qa K (qe K I p.1 p.2) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x‖^2:=by
  have hh:=sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg (x:NumberField.mixedEmbedding.euclidean.mixedSpace K))) (norm_nonneg (qa K (qe K I p.1 p.2) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x))
  simpa only [mul_pow] using hh.mpr hb'
 nlinarith [Real.pi_pos]
lemma qm1 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (x:qk K I):ContinuousOn (fun p:ℝ × vw K=>qg Real.pi (qa K (qe K I p.1 p.2) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x)) (Set.Ioi (0:ℝ) ×ˢ Set.univ):=by
 have heq:(fun p:ℝ × vw K=>qa K (qe K I p.1 p.2) (fun v=>ne_of_gt (expMapBasis_pos _ v)) x) =
  (fun p=>(qt K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (qe K I p.1 p.2)*qt K x)):=by
  funext p
  apply (qt K).injective
  simp [v0]
 have hgauss:Continuous (qg Real.pi (E:=NumberField.mixedEmbedding.euclidean.mixedSpace K)):=by
  unfold qg
  fun_prop
 apply hgauss.comp_continuousOn
 rw [heq]
 apply (qt K).symm.continuous.comp_continuousOn
 apply ContinuousOn.mul _ continuousOn_const
 exact NumberField.mixedEmbedding.mixedSpaceOfRealSpace.continuous.comp_continuousOn (qj2 K I)
lemma z4 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):ContinuousOn (fun p:ℝ × vw K=>qi K I p.1 p.2) (Set.Ioi (0:ℝ) ×ˢ (Set.univ:Set (vw K))):=by
 intro p hp
 have hpp:0 < p.1:=hp.1
 let a:=p.1/2
 let b:=p.1+1
 let S:=Metric.closedBall p.2 1
 have ha:0 < a:=half_pos hp.1
 have hab:a<=b:=by dsimp [a,b];linarith [hpp]
 have hc:ContinuousOn (fun p:ℝ × vw K=>qi K I p.1 p.2) (Set.Icc a b ×ˢ S):=by
  apply (qf8 K I a b ha hab S (isCompact_closedBall _ _)).tendstoUniformlyOn.continuousOn
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro n
  apply continuousOn_finsetSum
  intro x hx
  apply (qm1 K I x).mono
  intro q hq
  exact ⟨lt_of_lt_of_le ha hq.1.1,Set.mem_univ _⟩
 apply (hc.continuousAt ?_).continuousWithinAt
 rw [show p=(p.1,p.2) from rfl,nhds_prod_eq]
 exact Filter.Eventually.prod_mk (Icc_mem_nhds (by dsimp [a];linarith [hpp]) (by dsimp [b];linarith)) (Metric.closedBall_mem_nhds _ (by norm_num:(0:ℝ) < 1))
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open Classical MeasureTheory NumberField
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
def qmi:Set (vw K) :=
 Set.univ.pi (fun _=>Set.Icc (0:ℝ) 1)
lemma qd1:IsCompact (qmi K) :=
 isCompact_univ_pi (fun _=>isCompact_Icc)
lemma qgw:zi K⊆qmi K:=by
 intro u hu i hi
 exact ⟨(hu i hi).1,(hu i hi).2.le⟩
lemma qo2:MeasurableSet (zi K) :=
 MeasurableSet.univ_pi (fun _=>measurableSet_Ico)
lemma qhu:volume (zi K)=1:=by
 simp [zi,Real.volume_pi_Ico]
lemma qld (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t):Continuous (qi K I t):=by
 change Continuous ((fun p:ℝ × vw K=>qi K I p.1 p.2) ∘
  (fun u:vw K=>(t,u)))
 exact (z4 K I).comp_continuous
  (show Continuous (fun u:vw K=>(t,u)) from
   continuous_const.prodMk continuous_id) (fun _=>⟨ht,Set.mem_univ _⟩)
lemma qik (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t):IntegrableOn (fun u=>qi K I t u) (zi K):=by
 exact ((qld K I t ht).continuousOn.integrableOn_compact
  (qd1 K)).mono_set (qgw K)
lemma qgn (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t):IntegrableOn (fun u=>qi K I t (-u)) (zi K):=by
 exact (((qld K I t ht).comp continuous_neg).continuousOn.integrableOn_compact
  (qd1 K)).mono_set (qgw K)
lemma qf3:(∫ _u in zi K,(1:ℂ))=1:=by
 simp [qhu K,Measure.real]
lemma qeg (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t):qu K I t-1 = ∫ u in zi K,(qi K I t u-1):=by
 rw [integral_sub (qik K I t ht)
  (integrableOn_const (by simp [qhu K])),qf3]
 rfl
lemma qh3 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t):vo K I t-1 = ∫ u in zi K,(qi K I t (-u)-1):=by
 rw [integral_sub (qgn K I t ht)
  (integrableOn_const (by simp [qhu K])),qf3]
 rfl
lemma qix (f:ℝ × vw K->ℂ) (hf:ContinuousOn f (Set.Ioi (0:ℝ) ×ˢ Set.univ)):ContinuousOn (fun t=>∫ u in zi K,f (t,u)) (Set.Ioi (0:ℝ)):=by
 intro t ht
 change 0 < t at ht
 have hslice:∀ x:ℝ,0 < x->Continuous (fun u:vw K=>f (x,u)):=by
   intro x hx
   change Continuous (f ∘ (fun u:vw K=>(x,u)))
   exact hf.comp_continuous (continuous_const.prodMk continuous_id)
     (fun _=>⟨hx,Set.mem_univ _⟩)
 have hcp:=(isCompact_Icc:IsCompact (Set.Icc (t/2) (t+1))).prod
   (qd1 K)
 have hsub:Set.Icc (t/2) (t+1) ×ˢ qmi K⊆Set.Ioi (0:ℝ) ×ˢ Set.univ:=by
   intro p hp
   exact ⟨lt_of_lt_of_le (by linarith) hp.1.1,Set.mem_univ _⟩
 obtain ⟨M,hM⟩:=hcp.bddAbove_image (hf.mono hsub).norm
 have hnb:Set.Ioo (t/2) (t+1)∈nhds t:=Ioo_mem_nhds (by linarith) (by linarith)
 have hc:ContinuousAt (fun x=>∫ u in zi K,f (x,u)) t:=by
   apply continuousAt_of_dominated (bound:=fun _=>M)
   . filter_upwards [hnb] with x hx
     exact (hslice x (by have:=hx.1;linarith)).aestronglyMeasurable
   . filter_upwards [hnb] with x hx
     filter_upwards [ae_restrict_mem (qo2 K)] with u hu
     exact hM (Set.mem_image_of_mem _ ⟨⟨hx.1.le,hx.2.le⟩,qgw K hu⟩)
   . exact integrableOn_const (by simp [qhu K])
   . filter_upwards with u
     have hrad:ContinuousOn (fun x=>f (x,u)) (Set.Ioi (0:ℝ)):=by
       change ContinuousOn (f ∘ (fun x:ℝ=>(x,u))) _
       exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
         (fun x hx=>⟨hx,Set.mem_univ _⟩)
     exact hrad.continuousAt (isOpen_Ioi.mem_nhds ht)
 exact hc.continuousWithinAt
lemma qeb (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):LocallyIntegrableOn (qu K I) (Set.Ioi (0:ℝ)):=by
 exact (qix K _ (z4 K I)).locallyIntegrableOn
  measurableSet_Ioi
lemma qdd (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):LocallyIntegrableOn (vo K I) (Set.Ioi (0:ℝ)):=by
 have hf:ContinuousOn (fun p:ℝ × vw K=>qi K I p.1 (-p.2))
   (Set.Ioi (0:ℝ) ×ˢ Set.univ):=by
  change ContinuousOn ((fun p:ℝ × vw K=>qi K I p.1 p.2) ∘
   (fun p:ℝ × vw K=>(p.1,-p.2))) _
  exact (z4 K I).comp
   (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun p hp=>⟨hp.1,trivial⟩)
 exact (qix K _ hf).locallyIntegrableOn measurableSet_Ioi
lemma qo3 (b p r:ℝ) (hb:0 < b) (hp:0 < p):Asymptotics.IsBigO Filter.atTop (fun t:ℝ=>Real.exp (-b*t^p)) (fun t:ℝ=>t^r):=by
 have h:=((isLittleO_exp_neg_mul_rpow_atTop hb (r/p)).comp_tendsto
  (tendsto_rpow_atTop hp)).isBigO
 apply h.congr' (Filter.Eventually.of_forall (fun _=>rfl))
 filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
 change (t^p)^(r/p)=t^r
 rw [<- Real.rpow_mul ht,mul_div_cancel₀ r hp.ne']
lemma qf4 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:vw K->vw K) (hq:Continuous q) (r:ℝ):Asymptotics.IsBigO Filter.atTop (fun t:ℝ=>∫ u in zi K,(qi K I t (q u)-1)) (fun t:ℝ=>t^r):=by
 obtain ⟨B,b,hB,hb,htail⟩:=qdr K I
  (q '' qmi K) ((qd1 K).image hq)
 have hbound:Asymptotics.IsBigO Filter.atTop
   (fun t:ℝ=>∫ u in zi K,(qi K I t (q u)-1))
   (fun t:ℝ=>Real.exp (-b*t^(2/(Module.finrank ℚ K:ℝ)))):=by
  apply Asymptotics.IsBigO.of_bound B
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with t ht
  have h:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (by simp [qhu K])
   (fun u hu=>htail t ht (q u) (Set.mem_image_of_mem q (qgw K hu)))
  simpa [Measure.real,qhu K,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using h
 exact hbound.trans (qo3 b _ r hb
  (div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K)))))
lemma qhp (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (r:ℝ):Asymptotics.IsBigO Filter.atTop (fun t:ℝ=>qu K I t-1) (fun t:ℝ=>t^r):=by
 apply (qf4 K I id continuous_id r).congr'
  _ (Filter.Eventually.of_forall (fun _=>rfl))
 filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
 exact (qeg K I t ht).symm
lemma qf9 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (r:ℝ):Asymptotics.IsBigO Filter.atTop (fun t:ℝ=>vo K I t-1) (fun t:ℝ=>t^r):=by
 apply (qf4 K I (fun u=>-u) continuous_neg r).congr'
  _ (Filter.Eventually.of_forall (fun _=>rfl))
 filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
 exact (qh3 K I t ht).symm
end Z0.AbelianQuotient.T0
end
end
section
namespace Z0.AbelianQuotient
noncomputable section
def zetaGammaFactor (K:Type) [Field K] [NumberField K] (s:ℂ):ℂ :=
 (((|NumberField.discr K|:ℤ):ℂ)^(s/2)) *
  Complex.Gammaℝ s^NumberField.InfinitePlace.nrRealPlaces K *
  Complex.Gammaℂ s^NumberField.InfinitePlace.nrComplexPlaces K
end
end Z0.AbelianQuotient
end
section
open NumberField
namespace Z0.Odlyzko
lemma qlg {β E:Type*} [AddCommMonoid E] [TopologicalSpace E]
   [ContinuousAdd E] [T3Space E]
   {γ:β->Type*} (w:(Σ b,γ b)->E)
   (hfiber:∀ b,Summable (fun x:γ b=>w ⟨b,x⟩))
   (hw:Summable w) :
   (∑' x,w x)=∑' b,∑' x,w ⟨b,x⟩ :=
 Summable.tsum_sigma' hfiber hw
lemma zo
   {α:Type*} (ν:α->ℕ) [∀ n,Finite {a:α // ν a=n}]
   (hν:∀ a,ν a≠0) {s:ℂ}
   (hsum:Summable (fun a=>((ν a:ℂ)^(-s)))) :
   HasSum (fun a=>((ν a:ℂ)^(-s)))
     (LSeries (fun n=>(Nat.card {a:α // ν a=n}:ℂ)) s):=by
 let e:=Equiv.sigmaFiberEquiv ν
 apply e.hasSum_iff.mp
 have hsigma :
     Summable (fun x:Σ n,{a:α // ν a=n} =>
       ((ν x.2.1:ℂ)^(-s))) :=
   hsum.comp_injective e.injective
 have hfiber (n:ℕ) :
     Summable (fun a:{a:α // ν a=n} =>
       ((ν a.1:ℂ)^(-s))) :=
   Summable.of_finite
 have hfiberSum (n:ℕ) :
     (∑' a:{a:α // ν a=n},((ν a.1:ℂ)^(-s))) =
       LSeries.term
         (fun n=>(Nat.card {a:α // ν a=n}:ℂ)) s n:=by
   by_cases hn:n=0
   . subst n
     have:IsEmpty {a:α // ν a=0} :=
       ⟨fun a=>(hν a.1) a.2⟩
     simp
   . let:Fintype {a:α // ν a=n}:=Fintype.ofFinite _
     rw [tsum_fintype,LSeries.term_of_ne_zero hn]
     simp_rw [show ∀ a:{a:α // ν a=n},ν a.1=n from fun a=>a.2]
     rw [Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,
       Finset.card_univ,Complex.cpow_neg,div_eq_mul_inv]
 have heq :
     (∑' x:Σ n,{a:α // ν a=n},
       ((ν x.2.1:ℂ)^(-s))) =
       LSeries (fun n=>(Nat.card {a:α // ν a=n}:ℂ)) s:=by
   calc
     _=∑' n,∑' a:{a:α // ν a=n},
         ((ν a.1:ℂ)^(-s)) :=
       qlg
         (fun x:Σ n,{a:α // ν a=n} =>
           ((ν x.2.1:ℂ)^(-s))) hfiber hsigma
     _=∑' n,LSeries.term
         (fun n=>(Nat.card {a:α // ν a=n}:ℂ)) s n:=by simp_all
     _=LSeries (fun n =>
         (Nat.card {a:α // ν a=n}:ℂ)) s:=rfl
 exact heq ▸ hsigma.hasSum
lemma qb1
   {α:Type*} (ν:α->ℕ) [∀ n,Finite {a:α // ν a=n}]
   (hν:∀ a,ν a≠0) {s:ℂ}
   (hsum :
     LSeriesSummable
       (fun n=>(Nat.card {a:α // ν a=n}:ℂ)) s) :
   Summable (fun a=>((ν a:ℂ)^(-s))):=by
 rw [<- summable_norm_iff]
 let e:=Equiv.sigmaFiberEquiv ν
 apply e.summable_iff.mp
 change Summable (fun x:Σ n,{a:α // ν a=n} =>
   ‖((ν x.2.1:ℂ)^(-s))‖)
 apply (summable_sigma_of_nonneg fun _=>norm_nonneg _).mpr
 constructor
 . intro n
   exact Summable.of_finite
 . have houter :
       (fun n =>
         ∑' a:{a:α // ν a=n},
           ‖((ν a.1:ℂ)^(-s))‖) =
       (fun n =>
         ‖LSeries.term
           (fun n=>(Nat.card {a:α // ν a=n}:ℂ)) s n‖):=by
     funext n
     by_cases hn:n=0
     . subst n
       have:IsEmpty {a:α // ν a=0} :=
         ⟨fun a=>(hν a.1) a.2⟩
       simp
     . let:Fintype {a:α // ν a=n}:=Fintype.ofFinite _
       rw [tsum_fintype,LSeries.term_of_ne_zero hn]
       simp_rw [show ∀ a:{a:α // ν a=n},ν a.1=n from
         fun a=>a.2]
       rw [Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,
         Finset.card_univ,norm_div,Complex.norm_natCast,
         Complex.cpow_neg,norm_inv,div_eq_mul_inv]
   rw [houter]
   exact hsum.norm
end Z0.Odlyzko
end
section
open Ideal
open NumberField
namespace Z0.Odlyzko
variable (K:Type*) [Field K] [NumberField K]
noncomputable def zx (n:ℕ):ℕ :=
 Nat.card {I:Ideal (𝓞 K) // absNorm I=n}
lemma qeq (s:ℂ):NumberField.dedekindZeta K s=LSeries (fun n=>(zx K n:ℂ)) s:=
 rfl
end Z0.Odlyzko
end
section
noncomputable section
open Filter Ideal Set Topology
open NumberField
namespace Z0.Odlyzko
variable (K:Type*) [Field K] [NumberField K]
lemma qhy:Tendsto (fun n:ℕ=>(∑ k∈Finset.Icc 1 n,(zx K k:ℝ))/n) atTop (𝓝 (NumberField.dedekindZeta_residue K)):=by
 rw [NumberField.dedekindZeta_residue_def]
 refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
   tendsto_natCast_atTop_atTop).congr fun n=>?_
 simp only [Function.comp_apply,Nat.cast_le,<- Nat.cast_sum]
 congr 1
 norm_cast
 simp only [zx]
 rw [<- add_left_inj 1,<- Ideal.card_norm_le_eq_card_norm_le_add_one,
   show Finset.Icc 1 n=Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
   show 1=Nat.card {I:Ideal (𝓞 K) // absNorm I=0} by
     simp [Ideal.absNorm_eq_zero_iff],
   Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
   <- Finset.card_preimage_eq_sum_card_image_eq
     (fun k _=>Ideal.finite_setOfPred_absNorm_eq k)]
 simp [Set.coe_eq_subtype]
lemma qa4 {s:ℂ} (hs:1 < s.re):LSeriesSummable (fun n=>(zx K n:ℂ)) s:=by
 refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
  (fun n=>by positivity) zero_le_one hs
 exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
  (by simpa using qhy K)
end Z0.Odlyzko
end
end
section
open NumberField
namespace Z0.Odlyzko
noncomputable def qis (q:ℕ) (s:ℂ):ℂ :=
 (q:ℂ)^(-s)
lemma qlx (q:ℕ) (hq:0 < q) (s:ℂ):‖qis q s‖=(q:ℝ)^(-s.re):=by
 simp [qis,Complex.norm_natCast_cpow_of_pos hq]
end Z0.Odlyzko
end
section
noncomputable section
open Ideal IsDedekindDomain
open NumberField
namespace Z0.Odlyzko
variable (K:Type*) [Field K] [NumberField K]
lemma qi6 {σ:ℝ} (hσ:1 < σ):Summable (fun I:Ideal (𝓞 K)=>(absNorm I:ℝ)^(-σ)):=by
 let e:=Equiv.sigmaFiberEquiv (absNorm:Ideal (𝓞 K)->ℕ)
 rw [<- e.summable_iff]
 apply (summable_sigma_of_nonneg (fun x =>
   Real.rpow_nonneg (Nat.cast_nonneg (absNorm (e x))) _)).2
 constructor
 . intro n
   let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
     (Ideal.finite_setOfPred_absNorm_eq n).fintype
   exact Summable.of_finite
 . have hseries :=
     (qa4 K (s:=(σ:ℂ)) (by simpa using hσ)).norm
   convert hseries using 1
   ext n
   simp only [e,Equiv.sigmaFiberEquiv_apply,LSeries.norm_term_eq]
   split_ifs with hn
   . subst n
     have hzero :
         (fun y:{I:Ideal (𝓞 K) // absNorm I=0} =>
           (absNorm (y:Ideal (𝓞 K)):ℝ)^(-σ))=0:=by
       funext y
       rw [y.2]
       simp [ne_of_gt (zero_lt_one.trans hσ)]
     rw [hzero]
     change (∑' _:{I:Ideal (𝓞 K) // absNorm I=0},(0:ℝ))=0
     simp
   . have hconst :
         (fun y:{I:Ideal (𝓞 K) // absNorm I=n} =>
           (absNorm (y:Ideal (𝓞 K)):ℝ)^(-σ)) =
           fun _=>(n:ℝ)^(-σ):=by grind
     rw [hconst,tsum_const]
     simp only [zx,nsmul_eq_mul,norm_natCast]
     rw [Real.rpow_neg (Nat.cast_nonneg n)]
     simp [div_eq_mul_inv]
end Z0.Odlyzko
end
end
section
noncomputable section
section
open Complex Nat
open NumberField
namespace Z0.Odlyzko
variable (K:Type*) [Field K] [NumberField K]
end Z0.Odlyzko
end
section
open Ideal IsDedekindDomain
open NumberField
namespace Z0.Odlyzko
variable (K:Type*) [Field K] [NumberField K]
noncomputable def zv (s:ℂ) (I:Ideal (𝓞 K)):ℂ :=
 if I=0 then 0 else ((absNorm I:ℂ)^(-s))
lemma qaq (s:ℂ) {I:Ideal (𝓞 K)} (hI:I≠0):zv K s I=((absNorm I:ℂ)^(-s)):=by
 unfold zv
 simp_all
lemma qfq {s:ℂ} (hs:1 < s.re):Summable (fun I:Ideal (𝓞 K)=>‖zv K s I‖):=by
 apply (qi6 K hs).congr
 intro I
 by_cases hI:I=0
 . subst I
   simp [zv,ne_of_gt (zero_lt_one.trans hs)]
 . rw [qaq K s hI,
     show ((absNorm I:ℂ)^(-s)) =
       qis (absNorm I) s by rfl,
     qlx]
   exact Nat.pos_of_ne_zero (by
     simpa [Ideal.absNorm_eq_zero_iff] using hI)
lemma qc1 {s:ℂ} (hs:1 < s.re):Summable (zv K s):=
 (qfq K hs).of_norm
end Z0.Odlyzko
end
end
end
section
noncomputable section
open Ideal IsDedekindDomain NumberField NumberField.Units Submodule
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
open mixedEmbedding fundamentalCone
open Z0.Odlyzko
variable (K:Type*) [Field K] [NumberField K]
abbrev idealSetIntNorm (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):ℕ :=
 Z0.T0.idealSetIntNorm K J a
def vq (J:(Ideal (𝓞 K))⁰) (n:ℕ):ℕ :=
 Nat.card {I:(Ideal (𝓞 K))⁰ //
   (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
     absNorm (I:Ideal (𝓞 K))=n}
def vv (J:(Ideal (𝓞 K))⁰) (n:ℕ):ℕ :=
 Nat.card {a:idealSet K J //
   mixedEmbedding.norm (a:mixedSpace K)=n}
lemma qgs (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):((idealSetIntNorm K J a:ℝ))=mixedEmbedding.norm (a:mixedSpace K):=
 intNorm_idealSetEquiv_apply a
noncomputable def qfl
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   {a:idealSet K J // idealSetIntNorm K J a=n} ≃
     {a:idealSet K J //
       mixedEmbedding.norm (a:mixedSpace K)=n} :=
 Equiv.subtypeEquivRight fun a=>by
   rw [<- qgs K J a]
   exact_mod_cast Iff.rfl
lemma qdx (J:(Ideal (𝓞 K))⁰) (n:ℕ):Finite {a:idealSet K J // idealSetIntNorm K J a=n}:=by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
         absNorm (I:Ideal (𝓞 K))=n} →
       {I:Ideal (𝓞 K) // absNorm I=n} :=
   fun I=>⟨I.1.1,I.2.2.2⟩
 have hf:Function.Injective f:=fun I I' h=>by
   grind
 let:Finite
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
         absNorm (I:Ideal (𝓞 K))=n} :=
   Finite.of_injective f hf
 exact Finite.of_equiv _
   ((idealSetEquivNorm K J n).symm.trans
     (qfl K J n).symm)
lemma zt (J:(Ideal (𝓞 K))⁰) (n:ℕ):vv K J n = Nat.card {a:idealSet K J // idealSetIntNorm K J a=n}:=by
 rw [vv]
 exact (Nat.card_congr (qfl K J n)).symm
lemma qda (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):idealSetIntNorm K J a≠0:=by
 have hpos:=fundamentalCone.norm_pos_of_mem a.prop.1
 rw [<- qgs K J a] at hpos
 intro h
 rw [h] at hpos
 exact absurd hpos (by norm_num)
lemma qa3 (J:(Ideal (𝓞 K))⁰) (n:ℕ):vv K J n = vq K J n*torsionOrder K:=by
 rw [vv,vq,torsionOrder,
  <- Nat.card_prod]
 exact Nat.card_congr (idealSetEquivNorm K J n)
lemma qdp (J:(Ideal (𝓞 K))⁰) (n:ℕ):vq K J n<=zx K n:=by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 rw [vq,zx]
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
         absNorm (I:Ideal (𝓞 K))=n} →
       {I:Ideal (𝓞 K) // absNorm I=n} :=
   fun I=>⟨I.1.1,I.2.2.2⟩
 exact Nat.card_le_card_of_injective f fun I I' h=>by
   grind
def qdy (J:(Ideal (𝓞 K))⁰) (s:ℂ):ℂ :=
 LSeries (fun n=>(vq K J n:ℂ)) s
def vs (J:(Ideal (𝓞 K))⁰) (s:ℂ):ℂ :=
 LSeries (fun n=>(vv K J n:ℂ)) s
lemma qec (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):LSeriesSummable (fun n=>(vq K J n:ℂ)) s:=by
 rw [LSeriesSummable]
 refine Summable.of_norm_bounded (qa4 K hs).norm ?_
 intro n
 rcases n.eq_zero_or_pos with rfl | hn
 . simp
 simp only [LSeries.term_of_ne_zero hn.ne',norm_div,
   Complex.norm_natCast]
 exact div_le_div_of_nonneg_right
   (by exact_mod_cast qdp K J n)
   (norm_nonneg _)
lemma qd5 (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):LSeriesSummable (fun n=>(vv K J n:ℂ)) s:=by
 have hcoeff :
   (fun n=>(vv K J n:ℂ)) =
    (torsionOrder K:ℂ) •
     (fun n=>(vq K J n:ℂ)):=by
  funext n
  rw [qa3]
  simp [Pi.smul_apply,Nat.cast_mul,mul_comm]
 rw [hcoeff]
 exact (qec K J hs).smul _
lemma qb2 (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):Summable (fun a:idealSet K J => ((idealSetIntNorm K J a:ℂ)^(-s))):=by
 let (n:ℕ) :
     Finite {a:idealSet K J // idealSetIntNorm K J a=n} :=
   qdx K J n
 apply qb1
   (idealSetIntNorm K J) (qda K J)
 convert qd5 K J hs using 1
 funext n
 rw [zt]
lemma qhd (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):HasSum (fun a:idealSet K J => ((idealSetIntNorm K J a:ℂ)^(-s))) (vs K J s):=by
 let (n:ℕ) :
     Finite {a:idealSet K J // idealSetIntNorm K J a=n} :=
   qdx K J n
 have h:=zo
   (idealSetIntNorm K J) (qda K J)
   (qb2 K J hs)
 simpa only [vs,
   <- zt] using h
lemma qbi (J:(Ideal (𝓞 K))⁰) (s:ℂ):vs K J s = (torsionOrder K:ℂ)*qdy K J s:=by
 have hcoeff :
   (fun n=>(vv K J n:ℂ)) =
    (torsionOrder K:ℂ) •
     (fun n=>(vq K J n:ℂ)):=by
  funext n
  rw [qa3]
  simp [Pi.smul_apply,Nat.cast_mul,mul_comm]
 rw [vs,hcoeff,LSeries_smul,qdy]
open Classical in
def qav (C:ClassGroup (𝓞 K)) (n:ℕ):ℕ :=
 Nat.card {I:(Ideal (𝓞 K))⁰ //
   ClassGroup.mk0 I=C/\absNorm (I:Ideal (𝓞 K))=n}
open Classical in
def vh (C:ClassGroup (𝓞 K)) (s:ℂ):ℂ :=
 LSeries (fun n=>(qav K C n:ℂ)) s
open Classical in
noncomputable def qev
   {n:ℕ} (hn:n≠0) :
   {I:Ideal (𝓞 K) // absNorm I=n} ≃
     {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K))=n} where
 toFun I :=
   ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr fun hI =>
     hn <| I.2.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hI)⟩,I.2⟩
 invFun I:=⟨I.1.1,I.2⟩
 left_inv I:=by simp
 right_inv I:=by
   simp
open Classical in
lemma qkv {n:ℕ} (hn:n≠0):∑ C:ClassGroup (𝓞 K),qav K C n = zx K n:=by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let:Fintype {I:(Ideal (𝓞 K))⁰ //
     absNorm (I:Ideal (𝓞 K))=n} :=
   Fintype.ofEquiv _ (qev K hn)
 let e:=fun C:ClassGroup (𝓞 K) =>
   (Equiv.subtypeSubtypeEquivSubtypeInter
     (fun I:(Ideal (𝓞 K))⁰=>absNorm (I:Ideal (𝓞 K))=n)
     (fun I=>ClassGroup.mk0 I=C)).trans
     (Equiv.subtypeEquivRight fun _=>and_comm)
 calc
   _=∑ C:ClassGroup (𝓞 K),
       Nat.card {I:{I:(Ideal (𝓞 K))⁰ //
         absNorm (I:Ideal (𝓞 K))=n} //
           ClassGroup.mk0 I.1=C}:=by
     apply Finset.sum_congr rfl
     intro C _
     exact (Nat.card_congr (e C)).symm
   _=Nat.card
       (Σ C:ClassGroup (𝓞 K),
         {I:{I:(Ideal (𝓞 K))⁰ //
           absNorm (I:Ideal (𝓞 K))=n} //
             ClassGroup.mk0 I.1=C}):=Nat.card_sigma.symm
   _=Nat.card {I:(Ideal (𝓞 K))⁰ //
       absNorm (I:Ideal (𝓞 K))=n} :=
     Nat.card_congr
       (Equiv.sigmaFiberEquiv
         (fun I:{I:(Ideal (𝓞 K))⁰ //
           absNorm (I:Ideal (𝓞 K))=n}=>ClassGroup.mk0 I.1))
   _=zx K n:=by
     rw [zx]
     exact Nat.card_congr (qev K hn).symm
open Classical in
lemma qe9 (C:ClassGroup (𝓞 K)) (n:ℕ):qav K C n<=zx K n:=by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 rw [qav,zx]
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I=C/\absNorm (I:Ideal (𝓞 K))=n} →
       {I:Ideal (𝓞 K) // absNorm I=n} :=
   fun I=>⟨I.1.1,I.2.2⟩
 exact Nat.card_le_card_of_injective f fun I I' h=>by
   grind
open Classical in
lemma qfs (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re):LSeriesSummable (fun n=>(qav K C n:ℂ)) s:=by
 rw [LSeriesSummable]
 refine Summable.of_norm_bounded (qa4 K hs).norm ?_
 intro n
 rcases n.eq_zero_or_pos with rfl | hn
 . simp
 simp only [LSeries.term_of_ne_zero hn.ne',norm_div,
   Complex.norm_natCast]
 exact div_le_div_of_nonneg_right
   (by exact_mod_cast qe9 K C n)
   (norm_nonneg _)
open Classical in
def qf7
   (C:ClassGroup (𝓞 K)) (n:ℕ) :
   {I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C} //
     absNorm (I.1:Ideal (𝓞 K))=n} ≃
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I=C/\absNorm (I:Ideal (𝓞 K))=n} :=
 Equiv.subtypeSubtypeEquivSubtypeInter
   (fun I:(Ideal (𝓞 K))⁰=>ClassGroup.mk0 I=C)
   (fun I=>absNorm (I:Ideal (𝓞 K))=n)
noncomputable instance finite_classIdealNormFiber
   (C:ClassGroup (𝓞 K)) (n:ℕ) :
   Finite
     {I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C} //
       absNorm (I.1:Ideal (𝓞 K))=n}:=by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I=C/\absNorm (I:Ideal (𝓞 K))=n} →
       {I:Ideal (𝓞 K) // absNorm I=n} :=
   fun I=>⟨I.1.1,I.2.2⟩
 have hf:Function.Injective f:=fun I I' h=>by
   grind
 let:Finite
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I=C/\absNorm (I:Ideal (𝓞 K))=n} :=
   Finite.of_injective f hf
 exact Finite.of_equiv _
   (qf7 K C n).symm
open Classical in
lemma qc4 (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re):Summable (fun I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C} => ((absNorm (I.1:Ideal (𝓞 K)):ℂ)^(-s))):=
 by
   let f :
       {I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C} →
         Ideal (𝓞 K) :=
     fun I=>I.1.1
   have hf:Function.Injective f:=fun I I' h=>by
     grind
   have hsum :=
     (qc1 K hs).comp_injective hf
   apply hsum.congr
   intro I
   change zv K s (f I) =
     ((absNorm (I.1:Ideal (𝓞 K)):ℂ)^(-s))
   rw [qaq K s]
   change (I.1:Ideal (𝓞 K))≠0
   exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2
open Classical in
lemma qdt (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re):HasSum (fun I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C} => ((absNorm (I.1:Ideal (𝓞 K)):ℂ)^(-s))) (vh K C s):=by
 let ν :
     {I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C}->ℕ :=
   fun I=>absNorm (I.1:Ideal (𝓞 K))
 have hν (I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C}) :
     ν I≠0 :=
   absNorm_ne_zero_of_nonZeroDivisors I.1
 have h:=zo ν hν
   (qc4 K C hs)
 have hcoeff :
     (fun n =>
       (Nat.card
         {I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=C} //
           ν I=n}:ℂ)) =
       (fun n=>(qav K C n:ℂ)):=by
   funext n
   norm_cast
   exact Nat.card_congr (qf7 K C n)
 rw [hcoeff] at h
 exact h
open Classical in
lemma qku {s:ℂ} (hs:1 < s.re):∑ C:ClassGroup (𝓞 K),vh K C s = NumberField.dedekindZeta K s:=by
 simp_rw [vh]
 rw [qeq]
 rw [<- LSeries_sum (fun C _=>qfs K C hs)]
 apply LSeries_congr
 intro n hn
 simp only [Finset.sum_apply]
 exact_mod_cast qkv K hn
open Classical in
abbrev vt (J:(Ideal (𝓞 K))⁰) :=
 {I:(Ideal (𝓞 K))⁰ //
   (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K))}
open Classical in
abbrev qaw (J:(Ideal (𝓞 K))⁰) :=
 {I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I=(ClassGroup.mk0 J)⁻¹}
open Classical in
noncomputable def vu (J:(Ideal (𝓞 K))⁰):qaw K J ≃ vt K J:=by
 let e₁ :
     qaw K J ≃
       {I:{I:(Ideal (𝓞 K))⁰ // J∣I} //
         IsPrincipal (I.1:Ideal (𝓞 K))} :=
   (Equiv.dvd J).subtypeEquiv fun I=>by
     rw [<- ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
     simp only [Equiv.dvd_apply]
     change ClassGroup.mk0 I=(ClassGroup.mk0 J)⁻¹ <->
       ClassGroup.mk0 (J*I)=1
     rw [_root_.map_mul]
     constructor
     . simp_all
     . exact mul_eq_one_iff_eq_inv'.mp
 let e₂ :
     {I:{I:(Ideal (𝓞 K))⁰ // J∣I} //
         IsPrincipal (I.1:Ideal (𝓞 K))} ≃
       {I:(Ideal (𝓞 K))⁰ // J∣I /\
         IsPrincipal (I:Ideal (𝓞 K))} :=
   Equiv.subtypeSubtypeEquivSubtypeInter
     (fun I:(Ideal (𝓞 K))⁰=>J∣I)
     (fun I=>IsPrincipal (I:Ideal (𝓞 K)))
 let e₃ :
     {I:(Ideal (𝓞 K))⁰ // J∣I /\
         IsPrincipal (I:Ideal (𝓞 K))} ≃
       vt K J :=
   Equiv.subtypeEquivRight fun I=>by
     rw [nonZeroDivisors_dvd_iff_dvd_coe]
 exact e₁.trans (e₂.trans e₃)
open Classical in
lemma qb4 (J:(Ideal (𝓞 K))⁰) (I:qaw K J):absNorm (vu K J I).1.1 = absNorm (J:Ideal (𝓞 K)) * absNorm I.1.1:=by
 simp [vu,Equiv.dvd_apply,
  map_mul]
open Classical in
def qcc
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   {I:vt K J //
     absNorm I.1.1=n} ≃
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
         absNorm (I:Ideal (𝓞 K))=n}:=by
 refine (Equiv.subtypeSubtypeEquivSubtypeInter
   (fun I:(Ideal (𝓞 K))⁰ =>
     (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)))
   (fun I=>absNorm (I:Ideal (𝓞 K))=n)).trans ?_
 exact Equiv.subtypeEquivRight fun _=>by
   grind
noncomputable instance finite_principalIdealAboveNormFiber (J:(Ideal (𝓞 K))⁰) (n:ℕ):Finite {I:vt K J // absNorm I.1.1=n}:=by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I=n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
         absNorm (I:Ideal (𝓞 K))=n} →
       {I:Ideal (𝓞 K) // absNorm I=n} :=
   fun I=>⟨I.1.1,I.2.2.2⟩
 have hf:Function.Injective f:=fun I I' h=>by
   grind
 let:Finite
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K))∣I/\IsPrincipal (I:Ideal (𝓞 K)) /\
         absNorm (I:Ideal (𝓞 K))=n} :=
   Finite.of_injective f hf
 exact Finite.of_equiv _
   (qcc K J n).symm
open Classical in
lemma qcq (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):Summable (fun I:vt K J => ((absNorm I.1.1:ℂ)^(-s))):=by
 let f:vt K J->Ideal (𝓞 K):=fun I=>I.1.1
 have hf:Function.Injective f:=fun I I' h=>by
  grind
 have hsum:=(qc1 K hs).comp_injective hf
 apply hsum.congr
 intro I
 change zv K s (f I) =
  ((absNorm I.1.1:ℂ)^(-s))
 rw [qaq K s]
 change I.1.1≠0
 exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2
open Classical in
lemma qc8 (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):HasSum (fun I:vt K J => ((absNorm I.1.1:ℂ)^(-s))) (qdy K J s):=by
 let ν:vt K J->ℕ :=
   fun I=>absNorm I.1.1
 have hν (I:vt K J):ν I≠0 :=
   absNorm_ne_zero_of_nonZeroDivisors I.1
 have h:=zo ν hν
   (qcq K J hs)
 have hcoeff :
     (fun n =>
       (Nat.card {I:vt K J // ν I=n}:ℂ)) =
       (fun n=>(vq K J n:ℂ)):=by
   funext n
   norm_cast
   exact Nat.card_congr (qcc K J n)
 rw [hcoeff] at h
 exact h
open Classical in
lemma qaj (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):qdy K J s = ((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)) * vh K (ClassGroup.mk0 J)⁻¹ s:=by
 let e:=vu K J
 have hclass:=qdt K
  (ClassGroup.mk0 J)⁻¹ hs
 have hscaled :
   HasSum
    (fun I:qaw K J =>
     ((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)) *
      ((absNorm I.1.1:ℂ)^(-s)))
    (((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)) *
     vh K (ClassGroup.mk0 J)⁻¹ s) :=
  hclass.mul_left ((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s))
 have habove :
   HasSum
    (fun I:vt K J =>
     ((absNorm I.1.1:ℂ)^(-s)))
    (((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)) *
     vh K (ClassGroup.mk0 J)⁻¹ s):=by
  apply e.hasSum_iff.mp
  change HasSum
   (fun I:qaw K J =>
    ((absNorm (e I).1.1:ℂ)^(-s)))
   (((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)) *
    vh K (ClassGroup.mk0 J)⁻¹ s)
  have hfun :
    (fun I:qaw K J =>
     ((absNorm (e I).1.1:ℂ)^(-s))) =
    (fun I:qaw K J =>
     ((absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)) *
      ((absNorm I.1.1:ℂ)^(-s))):=by
   funext I
   rw [show e I=vu K J I from rfl,
    qb4]
   rw [Nat.cast_mul]
   exact Complex.mul_cpow_ofReal_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)
  simp_all
 exact (qc8 K J hs).unique habove
open Classical in
def qc (C:ClassGroup (𝓞 K)):(Ideal (𝓞 K))⁰:=
 Classical.choose
  (ClassGroup.mk0_surjective (R:=𝓞 K) C⁻¹)
open Classical in
@[simp] theorem mk0_inverseClassIdealRepresentative
  (C:ClassGroup (𝓞 K)) :
  ClassGroup.mk0 (qc K C)=C⁻¹ :=
 Classical.choose_spec
  (ClassGroup.mk0_surjective (R:=𝓞 K) C⁻¹)
open Classical in
lemma qat (C:ClassGroup (𝓞 K)) (J:(Ideal (𝓞 K))⁰) (hJ:ClassGroup.mk0 J=C⁻¹) {s:ℂ} (hs:1 < s.re):vh K C s = (torsionOrder K:ℂ)⁻¹ * (absNorm (J:Ideal (𝓞 K)):ℂ)^s * vs K J s:=by
 have hcone :=
  qbi K J s
 have hprincipal :=
  qaj K J hs
 have hclass:(ClassGroup.mk0 J)⁻¹=C:=by simp_all
 rw [hprincipal,hclass] at hcone
 have ht:(torsionOrder K:ℂ)≠0:=by
  exact_mod_cast torsionOrder_ne_zero K
 have hnNat :
   absNorm (J:Ideal (𝓞 K))≠0 :=
  absNorm_ne_zero_of_nonZeroDivisors J
 have hn:(absNorm (J:Ideal (𝓞 K)):ℂ)≠0:=by simp_all
 have hpow :
   (absNorm (J:Ideal (𝓞 K)):ℂ)^s *
    (absNorm (J:Ideal (𝓞 K)):ℂ)^(-s)=1:=by
  rw [<- Complex.cpow_add s (-s) hn]
  simp
 grind
open Classical in
lemma qbg (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re):vh K C s = (torsionOrder K:ℂ)⁻¹ * (absNorm (qc K C:Ideal (𝓞 K)):ℂ)^s * vs K (qc K C) s:=
 qat K C
  (qc K C)
  (mk0_inverseClassIdealRepresentative K C) hs
end Z0.AbelianQuotient.T0
end
end
section
namespace Z0.AbelianQuotient
open MeasureTheory
lemma qet {s:ℂ} (hs:0 < s.re)
   {r:ℝ} (hr:0 < r) :
   IntegrableOn (fun x:ℝ =>
     (x:ℂ)^(2*s-1)*Complex.exp (-((r*x^2:ℝ):ℂ)))
     (Set.Ioi 0):=by
 have hbase:MellinConvergent (fun t:ℝ=>Complex.exp (-(t:ℂ))) s:=by
   rw [MellinConvergent]
   convert Complex.GammaIntegral_convergent hs using 1
   ext t
   simp [mul_comm]
 have hscaled:MellinConvergent
     (fun t:ℝ=>Complex.exp (-((r*t:ℝ):ℂ))) s:=by
   simpa only [Complex.ofReal_mul] using
     (MellinConvergent.comp_mul_left (f :=
       fun t:ℝ=>Complex.exp (-(t:ℂ))) (s:=s) hr).2 hbase
 have hsquare:MellinConvergent
     (fun t:ℝ=>Complex.exp (-((r*t^2:ℝ):ℂ))) (2*s):=by
   have h:=(MellinConvergent.comp_rpow
     (f:=fun t:ℝ=>Complex.exp (-((r*t:ℝ):ℂ)))
     (s:=2*s) (a:=2) (by norm_num)).2
   simp_all
 simpa only [MellinConvergent,smul_eq_mul] using hsquare
lemma qf2 {s:ℂ} (hs:0 < s.re)
   {r:ℝ} (hr:0 < r) :
   (∫ x:ℝ in Set.Ioi 0,
     (x:ℂ)^(2*s-1)*Complex.exp (-((r*x^2:ℝ):ℂ))) =
     (2:ℂ)⁻¹*(1/r:ℂ)^s*Complex.Gamma s:=by
 have hsq:=mellin_comp_rpow
   (f:=fun t:ℝ=>Complex.exp (-(r*t))) (2*s) 2
 rw [show (2*s)/(2:ℝ)=s by norm_num] at hsq
 have hgamma:=Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
 rw [mellin] at hsq
 rw [mellin] at hsq
 simp only [smul_eq_mul,Complex.real_smul] at hsq
 rw [hgamma] at hsq
 have htwo:|(2:ℝ)|=2:=abs_of_pos (by norm_num)
 simpa only [htwo,Complex.ofReal_inv,Complex.ofReal_ofNat,
   Complex.ofReal_pow,Complex.ofReal_mul,one_div,Real.rpow_two,mul_assoc] using hsq
lemma qoj {r:ℝ} (hr:0 < r) (s:ℂ):(1/r:ℂ)^s=(r:ℂ)^(-s):=by
 rw [one_div,Complex.inv_cpow _ _ (by
  rw [Complex.arg_ofReal_of_nonneg hr.le]
  exact Real.pi_ne_zero.symm),Complex.cpow_neg]
lemma integrableOn_gaussian_real_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):IntegrableOn (fun q:ℝ => (q:ℂ)^(s-1)*Complex.exp (-((Real.pi*a*q^2:ℝ):ℂ))) (Set.Ioi 0):=by
 have hs':0 < (s/2).re:=by simpa using half_pos hs
 have htwo:(2:ℂ)*(s/2)=s:=by ring
 simpa only [htwo] using qet hs' (mul_pos Real.pi_pos ha)
lemma gaussian_real_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):(∫ q:ℝ in Set.Ioi 0, (q:ℂ)^(s-1)*Complex.exp (-((Real.pi*a*q^2:ℝ):ℂ))) = (2:ℂ)⁻¹*(a:ℂ)^(-s/2)*Complex.Gammaℝ s:=by
 have hs':0 < (s/2).re:=by simpa using half_pos hs
 have h:=qf2 hs' (mul_pos Real.pi_pos ha)
 simp only [mul_div_cancel₀ _ (by norm_num:(2:ℂ)≠0)] at h
 rw [h,qoj (mul_pos Real.pi_pos ha),Complex.ofReal_mul,
  Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le ha.le,Complex.Gammaℝ]
 rw [neg_div]
 ring
lemma integrableOn_gaussian_complex_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):IntegrableOn (fun q:ℝ => (q:ℂ)^(2*s-1)*Complex.exp (-((2*Real.pi*a*q^2:ℝ):ℂ))) (Set.Ioi 0):=by
 exact qet hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha)
lemma gaussian_complex_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):(∫ q:ℝ in Set.Ioi 0, (q:ℂ)^(2*s-1)*Complex.exp (-((2*Real.pi*a*q^2:ℝ):ℂ))) = (4:ℂ)⁻¹*(a:ℂ)^(-s)*Complex.Gammaℂ s:=by
 rw [qf2 hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
  qoj (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
  Complex.ofReal_mul,
  Complex.mul_cpow_ofReal_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha.le,
  Complex.Gammaℂ,Complex.ofReal_mul,Complex.ofReal_ofNat]
 ring
end Z0.AbelianQuotient
end
section
namespace Z0.AbelianQuotient.T0
open MeasureTheory
lemma qo6 (a:ℝ) (ha:0 < a) (z:ℂ):((a^2:ℝ):ℂ)^z=(a:ℂ)^(2*z):=by
 rw [pow_two,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg ha.le ha.le,
  <- Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
 congr 1
 ring
lemma integrableOn_gaussian_real_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):IntegrableOn (fun q:ℝ => (q:ℂ)^(s-1) * Complex.exp (-((Real.pi*a^2:ℝ):ℂ)*(q:ℂ)^2)) (Set.Ioi 0):=by
 simpa only [Complex.ofReal_mul,Complex.ofReal_pow,neg_mul] using
  AbelianQuotient.integrableOn_gaussian_real_place_mellin s (a^2) hs
   (sq_pos_of_pos ha)
lemma gaussian_real_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):(∫ q:ℝ in Set.Ioi 0, (q:ℂ)^(s-1) * Complex.exp (-((Real.pi*a^2:ℝ):ℂ)*(q:ℂ)^2)) = (1/2:ℂ)*(a:ℂ)^(-s)*Complex.Gammaℝ s:=by
 have h:=AbelianQuotient.gaussian_real_place_mellin s (a^2) hs
  (sq_pos_of_pos ha)
 rw [qo6 a ha,show (2:ℂ)*(-s/2)=-s by ring] at h
 simpa only [Complex.ofReal_mul,Complex.ofReal_pow,neg_mul,one_div] using h
lemma integrableOn_gaussian_complex_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):IntegrableOn (fun q:ℝ => (q:ℂ)^(2*s-1) * Complex.exp (-((2*Real.pi*a^2:ℝ):ℂ)*(q:ℂ)^2)) (Set.Ioi 0):=by
 simpa only [Complex.ofReal_mul,Complex.ofReal_pow,neg_mul] using
  AbelianQuotient.integrableOn_gaussian_complex_place_mellin s (a^2) hs
   (sq_pos_of_pos ha)
lemma gaussian_complex_place_mellin (s:ℂ) (a:ℝ) (hs:0 < s.re) (ha:0 < a):(∫ q:ℝ in Set.Ioi 0, (q:ℂ)^(2*s-1) * Complex.exp (-((2*Real.pi*a^2:ℝ):ℂ)*(q:ℂ)^2)) = (1/4:ℂ)*(a:ℂ)^(-2*s)*Complex.Gammaℂ s:=by
 have h:=AbelianQuotient.gaussian_complex_place_mellin s (a^2) hs
  (sq_pos_of_pos ha)
 rw [qo6 a ha,show (2:ℂ)*(-s)=-2*s by ring] at h
 simpa only [Complex.ofReal_mul,Complex.ofReal_pow,neg_mul,one_div] using h
end Z0.AbelianQuotient.T0
end
section
noncomputable section
open Classical NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
def qf (x:K) (s:ℂ) (q:InfinitePlace K->ℝ):ℂ :=
 ∏ v:InfinitePlace K,
  (q v:ℂ)^((v.mult:ℂ)*s-1) *
   Complex.exp (-(Real.pi:ℂ)*(v.mult:ℂ) *
    (q v:ℂ)^2*(v x:ℂ)^2)
def v3 (y:realSpace K):ℝ :=
 Real.exp ((Module.finrank ℚ K:ℝ)*y Units.dirichletUnitTheorem.w₀) *
   (∏ v:{v:InfinitePlace K // IsComplex v},expMapBasis y v.1)⁻¹ *
     (2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ)*regulator K
lemma qlj (y:realSpace K):v3 K y=(∏ v,expMapBasis y v) * ((2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ)*regulator K):=by
 have hp:Real.exp ((Module.finrank ℚ K:ℝ)*y dirichletUnitTheorem.w₀) =
     (∏ v,expMapBasis y v) *
       (∏ v:{v:InfinitePlace K // IsComplex v},expMapBasis y v.1):=by
   rw [Real.exp_nat_mul,<- prod_expMapBasis_pow,
     prod_eq_prod_mul_prod,prod_eq_prod_mul_prod (fun v=>expMapBasis y v)]
   simp only [mult_isReal,mult_isComplex,pow_one,Finset.prod_pow]
   ring
 unfold v3
 rw [hp]
 have hn:(∏ v:{v:InfinitePlace K // IsComplex v},expMapBasis y v.1)≠0 :=
   Finset.prod_ne_zero_iff.mpr fun v _=>(expMapBasis_pos y v.1).ne'
 field_simp
lemma qom (y:realSpace K):∑ v:InfinitePlace K,(v.mult:ℝ)*Real.log (expMapBasis y v) = (Module.finrank ℚ K:ℝ)*y dirichletUnitTheorem.w₀:=by
 have h:=congrArg Real.log (prod_expMapBasis_pow y)
 rw [Real.log_prod (fun v _=>pow_ne_zero _ (expMapBasis_pos y v).ne'),
  Real.log_pow,Real.log_exp] at h
 simpa only [Real.log_pow] using h
lemma qae (y:realSpace K) (x:K) (s:ℂ):(v3 K y:ℂ) * qf K x s (expMapBasis y) = (((2:ℝ)⁻¹^nrComplexPlaces K * (Module.finrank ℚ K:ℝ)*regulator K:ℝ):ℂ) * Complex.exp ((Module.finrank ℚ K:ℂ)*s * (y Units.dirichletUnitTheorem.w₀:ℂ)) * zf K x (expMapBasis y):=by
 have hp:(∏ v:InfinitePlace K,(expMapBasis y v:ℂ)) *
   (∏ v:InfinitePlace K,(expMapBasis y v:ℂ)^((v.mult:ℂ)*s-1)) =
   Complex.exp ((Module.finrank ℚ K:ℂ)*s *
    (y dirichletUnitTheorem.w₀:ℂ)):=by
  rw [<- Finset.prod_mul_distrib]
  have he:∀ v:InfinitePlace K,
    (expMapBasis y v:ℂ)*(expMapBasis y v:ℂ)^((v.mult:ℂ)*s-1) =
    Complex.exp (((v.mult:ℂ)*(Real.log (expMapBasis y v):ℂ))*s):=by
   intro v
   have hn:(expMapBasis y v:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (expMapBasis_pos y v).ne'
   rw [Complex.cpow_sub _ _ hn,Complex.cpow_one,mul_div_cancel₀ _ hn,
    Complex.cpow_def_of_ne_zero hn,<- Complex.ofReal_log (expMapBasis_pos y v).le]
   congr 1
   ring
  simp_rw [he]
  rw [<- Complex.exp_sum]
  rw [<- Finset.sum_mul]
  have hs:(∑ v:InfinitePlace K,
    (v.mult:ℂ)*(Real.log (expMapBasis y v):ℂ)) =
    (Module.finrank ℚ K:ℂ)*(y dirichletUnitTheorem.w₀:ℂ):=by
   exact_mod_cast qom K y
  rw [hs]
  congr 1
  ring
 have hg:(∏ v:InfinitePlace K,
   Complex.exp (-(Real.pi:ℂ)*(v.mult:ℂ) *
    (expMapBasis y v:ℂ)^2*(v x:ℂ)^2)) =
   zf K x (expMapBasis y):=by
  rw [<- Complex.exp_sum]
  unfold zf
  congr 1
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
   Complex.ofReal_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  ring
 rw [qlj,qf,Finset.prod_mul_distrib]
 push_cast
 rw [<- mul_assoc,mul_right_comm (∏ v:InfinitePlace K,(expMapBasis y v:ℂ)),
  mul_assoc,hp,hg]
 ring
lemma qcw (x:K) (s:ℂ) (q:InfinitePlace K->ℝ) (hq:∀ v,0 < q v):‖qf K x s q‖ = ∏ v:InfinitePlace K, (q v)^((v.mult:ℝ)*s.re-1) * Real.exp (-Real.pi*(v.mult:ℝ)*(q v)^2*(v x)^2):=by
 unfold qf
 rw [norm_prod]
 apply Finset.prod_congr rfl
 intro v hv
 rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (hq v),Complex.norm_exp]
 congr 2 <;> simp [Complex.mul_re,<- Complex.ofReal_pow]
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open Classical NumberField NumberField.InfinitePlace MeasureTheory
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
lemma qnp {ι:Type*} (t:Finset ι) (a:ι->ℝ) (ha:∀ i∈t,0<=a i) (s:ℂ):(∏ i∈t,(a i:ℂ)^s)=((∏ i∈t,a i:ℝ):ℂ)^s:=by
 classical
 induction t using Finset.induction_on with
 | empty=>simp
 | @insert i t hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi,Complex.ofReal_mul,
     Complex.mul_cpow_ofReal_nonneg (ha i (Finset.mem_insert_self _ _))
       (Finset.prod_nonneg (fun j hj=>ha j (Finset.mem_insert_of_mem hj))),
     ih (fun j hj=>ha j (Finset.mem_insert_of_mem hj))]
omit [NumberField K] in
lemma qpd (x:K) (hx:x≠0) (s:ℂ) (hs:0 < s.re) (v:InfinitePlace K):(∫ q:ℝ in Set.Ioi 0, (q:ℂ)^((v.mult:ℂ)*s-1) * Complex.exp (-(Real.pi:ℂ)*(v.mult:ℂ)*(q:ℂ)^2*(v x:ℂ)^2)) = (if IsReal v then (1/2:ℂ)*Complex.Gammaℝ s else (1/4:ℂ)*Complex.Gammaℂ s) * ((v x^v.mult:ℝ):ℂ)^(-s):=by
 classical
 have ha:0 < v x:=pos_iff.mpr hx
 have hp:((v x^v.mult:ℝ):ℂ)^(-s) =
     (v x:ℂ)^((v.mult:ℂ)*(-s)):=by
   rw [<- Real.rpow_natCast,<- Complex.cpow_mul_ofReal_nonneg ha.le]
   simp
 rw [hp]
 rcases isReal_or_isComplex v with hv | hv
 . rw [if_pos hv,hv.mult_eq_one]
   simp only [Nat.cast_one,one_mul]
   convert gaussian_real_place_mellin s (v x) hs ha using 1
   . push_cast
     congr! 2
     ring_nf
   . ring
 . rw [if_neg (not_isReal_iff_isComplex.mpr hv),hv.mult_eq_two]
   simp only [Nat.cast_ofNat]
   convert gaussian_complex_place_mellin s (v x) hs ha using 1
   . push_cast
     congr! 2
     ring_nf
   . ring_nf
lemma qh5 (x:K) (hx:x≠0) (s:ℂ) (hs:0 < s.re):Integrable (qf K x s) (Measure.pi (fun _v:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0))):=by
 classical
 unfold qf
 apply Integrable.fintype_prod (f:=fun (v:InfinitePlace K) (q:ℝ) =>
   (q:ℂ)^((v.mult:ℂ)*s-1) *
     Complex.exp (-(Real.pi:ℂ)*(v.mult:ℂ)*(q:ℂ)^2*(v x:ℂ)^2))
 intro v
 have ha:0 < v x:=pos_iff.mpr hx
 rcases isReal_or_isComplex v with hv | hv
 . convert integrableOn_gaussian_real_place_mellin s (v x) hs ha using 1
   simp only [hv.mult_eq_one,Nat.cast_one,one_mul,Complex.ofReal_mul,
     Complex.ofReal_pow,IntegrableOn]
   congr! 2
   ring_nf
 . convert integrableOn_gaussian_complex_place_mellin s (v x) hs ha using 1
   simp only [hv.mult_eq_two,Nat.cast_ofNat,Complex.ofReal_mul,
     Complex.ofReal_pow,IntegrableOn]
   congr! 2
   push_cast
   ring_nf
lemma qdw (x:K) (hx:x≠0) (s:ℂ) (hs:0 < s.re):(∫ q:InfinitePlace K->ℝ,qf K x s q ∂Measure.pi (fun _v:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0))) = (1/2:ℂ)^nrRealPlaces K * (1/4:ℂ)^nrComplexPlaces K * Complex.Gammaℝ s^nrRealPlaces K * Complex.Gammaℂ s^nrComplexPlaces K * ((|Algebra.norm ℚ x|:ℚ):ℂ)^(-s):=by
 classical
 unfold qf
 rw [integral_fintype_prod_eq_prod (fun (v:InfinitePlace K) (q:ℝ) =>
   (q:ℂ)^((v.mult:ℂ)*s-1) *
     Complex.exp (-(Real.pi:ℂ)*(v.mult:ℂ)*(q:ℂ)^2*(v x:ℂ)^2))]
 simp_rw [qpd K x hx s hs]
 rw [Finset.prod_mul_distrib,qnp]
 . rw [prod_eq_abs_norm]
   have hc:(∏ v:InfinitePlace K,
       if IsReal v then (1/2:ℂ)*Complex.Gammaℝ s
         else (1/4:ℂ)*Complex.Gammaℂ s) =
       ((1/2:ℂ)*Complex.Gammaℝ s)^nrRealPlaces K *
         ((1/4:ℂ)*Complex.Gammaℂ s)^nrComplexPlaces K:=by
     rw [prod_eq_prod_mul_prod]
     have hr (v:{v:InfinitePlace K // IsReal v}):IsReal v.val:=v.property
     have hi (v:{v:InfinitePlace K // IsComplex v}):¬IsReal v.val :=
       not_isReal_iff_isComplex.mpr v.property
     simp only [hr,hi,if_true,if_false,Finset.prod_const,Finset.card_univ,
       nrRealPlaces,nrComplexPlaces]
   rw [hc,Rat.cast_abs]
   norm_cast
   ring
 . intro v hv
   exact pow_nonneg (AbsoluteValue.nonneg _ _) _
lemma qfd (x:K) (s:ℂ) (q:InfinitePlace K->ℝ) (hq:∀ v,0 < q v):‖qf K x s q‖ = ‖qf K x (s.re:ℂ) q‖:=by
 rw [qcw K x s q hq,
  qcw K x (s.re:ℂ) q hq]
 simp
lemma qos (x:K) (σ:ℝ) (q:InfinitePlace K->ℝ) (hq:∀ v,0 < q v):qf K x (σ:ℂ) q = (‖qf K x (σ:ℂ) q‖:ℂ):=by
 rw [qcw K x (σ:ℂ) q hq]
 unfold qf
 simp only [Complex.ofReal_re,Complex.ofReal_prod,Complex.ofReal_mul,
  Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow,
  Complex.ofReal_natCast]
 apply Finset.prod_congr rfl
 intro v hv
 rw [Complex.ofReal_cpow (hq v).le]
 push_cast
 ring_nf
lemma qgq:∀ᵐ q:InfinitePlace K->ℝ ∂Measure.pi (fun _v:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0)),∀ v,0 < q v:=by
 apply Filter.eventually_all.mpr
 intro v
 exact (MeasureTheory.Measure.tendsto_eval_ae_ae (i:=v)).eventually
  (ae_restrict_mem measurableSet_Ioi)
lemma qgl (x:K) (hx:x≠0) (s:ℂ) (hs:0 < s.re):(∫ q:InfinitePlace K->ℝ,‖qf K x s q‖ ∂Measure.pi (fun _v:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0))) = (1/2:ℝ)^nrRealPlaces K * (1/4:ℝ)^nrComplexPlaces K * ‖Complex.Gammaℝ (s.re:ℂ)‖^nrRealPlaces K * ‖Complex.Gammaℂ (s.re:ℂ)‖^nrComplexPlaces K * ((|Algebra.norm ℚ x|:ℚ):ℝ)^(-s.re):=by
 let μ:=Measure.pi (fun _v:InfinitePlace K =>
  (volume:Measure ℝ).restrict (Set.Ioi 0))
 have heq:(∫ q,‖qf K x s q‖ ∂μ) =
   ∫ q,‖qf K x (s.re:ℂ) q‖ ∂μ:=by
  apply integral_congr_ae
  exact (qgq K).mono fun q hq =>
   qfd K x s q hq
 have hi:(∫ q,qf K x (s.re:ℂ) q ∂μ) =
   (((∫ q,‖qf K x (s.re:ℂ) q‖ ∂μ):ℝ):ℂ):=by
  rw [<- integral_complex_ofReal]
  apply integral_congr_ae
  exact (qgq K).mono fun q hq=>qos K x s.re q hq
 have hn:‖∫ q,qf K x (s.re:ℂ) q ∂μ‖ =
   ∫ q,‖qf K x (s.re:ℂ) q‖ ∂μ:=by
  rw [hi,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun q=>norm_nonneg _)]
 change (∫ q,‖qf K x s q‖ ∂μ)=_
 rw [heq,<- hn]
 change ‖∫ q,qf K x (s.re:ℂ) q
  ∂Measure.pi (fun _v:InfinitePlace K =>
   (volume:Measure ℝ).restrict (Set.Ioi 0))‖=_
 rw [qdw K x hx (s.re:ℂ) (by simpa using hs)]
 simp only [norm_mul,norm_pow]
 have hnorm:0 < ((|Algebra.norm ℚ x|:ℚ):ℝ):=by
  have hprod:0 < ∏ v:InfinitePlace K,v x^v.mult :=
   Finset.prod_pos fun v hv=>pow_pos (pos_iff.mpr hx) _
  rwa [prod_eq_abs_norm] at hprod
 rw [show (-(s.re:ℂ))=((-s.re:ℝ):ℂ) by simp,
  <- Complex.ofReal_ratCast,Complex.norm_cpow_eq_rpow_re_of_pos hnorm]
 norm_num
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open Z0.T0
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
lemma qbw (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):Summable (fun a:idealSet K J => ∫ q:InfinitePlace K->ℝ, ‖qf K (q0 K J a) s q‖ ∂Measure.pi (fun _v:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0))):=by
 have hbase:=(qb2 K J (s:=(s.re:ℂ)) hs).norm
 refine (hbase.mul_left ((1/2:ℝ)^nrRealPlaces K *
  (1/4:ℝ)^nrComplexPlaces K *
  ‖Complex.Gammaℝ (s.re:ℂ)‖^nrRealPlaces K *
  ‖Complex.Gammaℂ (s.re:ℂ)‖^nrComplexPlaces K)).congr fun a=>?_
 rw [qgl K (q0 K J a) (qbm K J a) s
  (lt_trans zero_lt_one hs)]
 rw [qgt K J a]
 rw [<- Complex.ofReal_natCast]
 rw [Complex.norm_cpow_eq_rpow_re_of_pos
  (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (qda K J a)))]
 simp
lemma qc0 (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):HasSum (fun a:idealSet K J => ∫ q:InfinitePlace K->ℝ, qf K (q0 K J a) s q ∂Measure.pi (fun _v:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0))) (((1/2:ℂ)^nrRealPlaces K * (1/4:ℂ)^nrComplexPlaces K * Complex.Gammaℝ s^nrRealPlaces K * Complex.Gammaℂ s^nrComplexPlaces K) * vs K J s):=by
 have h:=(qhd K J hs).mul_left
  ((1/2:ℂ)^nrRealPlaces K *
   (1/4:ℂ)^nrComplexPlaces K *
   Complex.Gammaℝ s^nrRealPlaces K *
   Complex.Gammaℂ s^nrComplexPlaces K)
 refine h.congr_fun fun a=>?_
 rw [qdw K (q0 K J a) (qbm K J a) s
  (lt_trans zero_lt_one hs)]
 congr 2
 exact_mod_cast qgt K J a
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Z0.T0
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
def ql (x:K) (s:ℂ) (y:realSpace K):ℂ :=
 (v3 K y:ℂ)*qf K x s (expMapBasis y)
lemma qao:expMapBasis '' (Set.univ:Set (realSpace K)) = Set.univ.pi (fun _:InfinitePlace K=>Set.Ioi (0:ℝ)):=by
 ext q
 constructor
 . rintro ⟨x,-,rfl⟩
   exact Set.mem_univ_pi.mpr fun w=>expMapBasis_pos x w
 . intro hq
   have htarget:q∈expMapBasis.target:=hq
   exact ⟨expMapBasis.symm q,Set.mem_univ _,expMapBasis.right_inv htarget⟩
lemma qem:Measure.pi (fun _:InfinitePlace K=>(volume:Measure ℝ).restrict (Set.Ioi 0)) = (volume:Measure (realSpace K)).restrict (Set.univ.pi (fun _:InfinitePlace K=>Set.Ioi (0:ℝ))):=by
 rw [<- Measure.restrict_pi_pi,<- MeasureTheory.volume_pi]
lemma qh4 (x:K) (s:ℂ):(∫ y:realSpace K,ql K x s y) = ∫ q:realSpace K,qf K x s q ∂Measure.pi (fun _:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0)):=by
 rw [qem,<- qao]
 symm
 convert qdi (K:=K) MeasurableSet.univ
  (qf K x s) using 1
 simp only [MeasureTheory.setIntegral_univ,ql,
  v3,Complex.real_smul,
  mul_comm (b:=(Module.finrank ℚ K:ℝ))]
lemma zq {x:K} (hx:x≠0)
   {s:ℂ} (hs:0 < s.re):Integrable (ql K x s):=by
 have h:=qh5 K x hx s hs
 rw [qem,<- qao] at h
 have h':=(qgc (K:=K) MeasurableSet.univ
   (qf K x s)).mp h
 change Integrable (fun y=>(v3 K y:ℂ) *
   qf K x s (expMapBasis y))
 simpa only [integrableOn_univ,ql,v3,
   smul_eq_mul,Complex.real_smul,mul_comm (b:=(Module.finrank ℚ K:ℝ))] using h'
lemma qft (x:K) (s:ℂ):(∫ y:realSpace K,‖ql K x s y‖) = ∫ q:realSpace K,‖qf K x s q‖ ∂Measure.pi (fun _:InfinitePlace K => (volume:Measure ℝ).restrict (Set.Ioi 0)):=by
 classical
 rw [qem,<- qao]
 symm
 convert qdi (K:=K) MeasurableSet.univ
   (fun q=>‖qf K x s q‖) using 1
 simp only [setIntegral_univ]
 apply integral_congr_ae
 filter_upwards with y
 have hprod:0 < ∏ v:{v:InfinitePlace K // IsComplex v},expMapBasis y v.1 :=
   Finset.prod_pos fun _ _=>expMapBasis_pos _ _
 have hreg:=Units.regulator_pos K
 have hpos:0<=v3 K y:=by
   unfold v3
   positivity
 rw [ql,norm_mul,Complex.norm_real,
   Real.norm_of_nonneg hpos]
 simp only [smul_eq_mul,v3,
   mul_comm (b:=(Module.finrank ℚ K:ℝ))]
lemma z8 (x:K) (s:ℂ) (y:realSpace K) (z:vc K):ql K x s (y+qn z) = ql K (((qb z:(𝓞 K)ˣ):K)*x) s y:=by
 simp only [ql,qae]
 have hrad:(y+qn z) Units.dirichletUnitTheorem.w₀ =
   y Units.dirichletUnitTheorem.w₀:=by
  simp [qn]
 rw [hrad,qbx,qhg]
 rfl
lemma zs
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J)
   {s:ℂ} (hs:0 < s.re) :
   HasSum (fun z:vc K =>
     ∫ y in qd K,
       ‖ql K
         (((qb z:(𝓞 K)ˣ):K)*q0 K J a) s y‖)
     (∫ y:realSpace K,‖ql K (q0 K J a) s y‖):=by
 classical
 let f:realSpace K->ℝ:=fun y =>
   ‖ql K (q0 K J a) s y‖
 have hf:Integrable f :=
   (zq K (qbm K J a) hs).norm
 have hp:=hasSum_integral_iUnion (f:=f)
   (fun z:vc K=>qa7 z)
   qak (by
     rw [zz]
     simpa only [integrableOn_univ] using hf)
 have hp':HasSum (fun z:vc K =>
     ∫ y in q4 z,f y) (∫ y,f y):=by
   simpa only [zz,setIntegral_univ] using hp
 refine hp'.congr_fun fun z=>?_
 rw [qbq f z]
 apply setIntegral_congr_fun vb
 intro y _
 exact congrArg norm (z8 K
   (q0 K J a) s y z).symm
lemma za (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):Summable (fun p:idealSet K J × vc K => ∫ y in qd K, ‖ql K (((qb p.2:(𝓞 K)ˣ):K)*q0 K J p.1) s y‖):=by
 classical
 apply (summable_prod_of_nonneg fun _=>integral_nonneg fun _=>norm_nonneg _).mpr
 constructor
 . intro a
   exact (zs K J a
     (lt_trans zero_lt_one hs)).summable
 . refine (qbw K J hs).congr fun a=>?_
   rw [(zs K J a
     (lt_trans zero_lt_one hs)).tsum_eq,qft]
lemma qck
   {x:K} (hx:x≠0) {s:ℂ} (hs:0 < s.re) :
   (∫ y:realSpace K,ql K x s y) =
     ∑' z:vc K,∫ y in qd K,
       ql K (((qb z:(𝓞 K)ˣ):K)*x) s y:=by
 rw [qbu _
   (zq K hx hs)]
 apply tsum_congr
 intro z
 apply setIntegral_congr_fun vb
 intro y _
 exact z8 K x s y z
open Classical in
noncomputable def qf6 (J:(Ideal (𝓞 K))⁰) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (x:↥(J:Ideal (𝓞 K))):qq K (FractionalIdeal.mk0 K J) q hq:=
 ⟨qa K q hq
  (qp K (((x:𝓞 K):K))),
  (zj
   K (FractionalIdeal.mk0 K J) q hq _).2 (by
    rw [FractionalIdeal.coe_mk0,FractionalIdeal.mem_coeIdeal]
    exact ⟨x,x.prop,rfl⟩)⟩
lemma qge (J:(Ideal (𝓞 K))⁰) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):Function.Bijective (qf6 K J q hq):=by
 constructor
 . intro x y hxy
   have htrace :
       qp K (((x:𝓞 K):K)) =
         qp K (((y:𝓞 K):K)) :=
     (qa K q hq).injective (congrArg Subtype.val hxy)
   apply Subtype.ext
   apply RingOfIntegers.coe_injective
   apply mixedEmbedding_injective K
   simpa [qp] using congrArg (qt K) htrace
 . intro v
   have hv :
       (qa K q hq).symm (v:mixedEmbedding.euclidean.mixedSpace K) ∈
         qk K (FractionalIdeal.mk0 K J) :=
     v.prop
   obtain ⟨x,hx,hxv⟩ :=
     vz
       K (FractionalIdeal.mk0 K J) hv
   rw [FractionalIdeal.coe_mk0,FractionalIdeal.mem_coeIdeal] at hx
   obtain ⟨y,hy,hyx⟩:=hx
   refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
   change qa K q hq (qp K ((y:𝓞 K):K))=v
   simp_all
noncomputable def qb6 (J:(Ideal (𝓞 K))⁰) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):↥(J:Ideal (𝓞 K)) ≃ qq K (FractionalIdeal.mk0 K J) q hq:=
 Equiv.ofBijective (qf6 K J q hq)
  (qge K J q hq)
@[simp]
lemma qc3 (J:(Ideal (𝓞 K))⁰) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0) (x:↥(J:Ideal (𝓞 K))):((qb6 K J q hq x:qq K (FractionalIdeal.mk0 K J) q hq):mixedEmbedding.euclidean.mixedSpace K) = qa K q hq (qp K (((x:𝓞 K):K))):=
 by rfl
open Classical in
def qh8
   (J:(Ideal (𝓞 K))⁰) :
   va K J ≃
     {x:↥(J:Ideal (𝓞 K)) // x ∉ ({0}:Finset ↥(J:Ideal (𝓞 K)))} where
 toFun x :=
   ⟨⟨x.1,x.2.1⟩,by
     simp only [Finset.mem_singleton]
     intro hx
     exact x.2.2 (congrArg Subtype.val hx)⟩
 invFun x :=
   ⟨x.1.1,x.1.2,by
     intro hx
     apply x.2
     simp_all⟩
 left_inv x:=by
   simp
 right_inv x:=by
   apply Subtype.ext
   simp
lemma qi2 (J:(Ideal (𝓞 K))⁰) (q:InfinitePlace K->ℝ) (hq:∀ w,q w≠0):qs K (FractionalIdeal.mk0 K J) q hq = 1+∑' x:va K J,zf K (((x:𝓞 K):K)) q:=by
 classical
 let f:↥(J:Ideal (𝓞 K))->ℂ:=fun x=>zf K (((x:𝓞 K):K)) q
 have hsL:=qlt
   (qq K (FractionalIdeal.mk0 K J) q hq) Real.pi_pos
 have hs:Summable f:=by
   have h:=(Equiv.summable_iff (qb6 K J q hq)).mpr hsL
   exact h.congr fun x=>by
     dsimp only [Function.comp_apply,f]
     rw [qc3,<- qan]
 have heq:qs K (FractionalIdeal.mk0 K J) q hq=∑' x,f x:=by
   rw [qs,zw,
     <- (qb6 K J q hq).tsum_eq]
   apply tsum_congr
   intro x
   rw [qc3,<- qan]
 rw [heq,<- hs.sum_add_tsum_subtype_compl ({0}:Finset ↥(J:Ideal (𝓞 K)))]
 simp only [Finset.sum_singleton]
 have hz:f 0=1:=by simp [f,zf]
 rw [hz,<- (qh8 K J).tsum_eq]
 rfl
lemma qez:((((2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ) * Units.regulator K):ℝ):ℂ)≠0:=by
 apply Complex.ofReal_ne_zero.mpr
 have hn:0 < (Module.finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
 exact (mul_pos (mul_pos (by positivity) hn) (Units.regulator_pos K)).ne'
lemma qhm (J:(Ideal (𝓞 K))⁰) (s:ℂ) (y:realSpace K):(∑' x:va K J,ql K (((x:𝓞 K):K)) s y) = (((2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ) * Units.regulator K:ℝ):ℂ) * (Complex.exp ((Module.finrank ℚ K:ℂ)*s * (y Units.dirichletUnitTheorem.w₀:ℂ)) * (qs K (FractionalIdeal.mk0 K J) (expMapBasis y) (fun w=>ne_of_gt (expMapBasis_pos _ w))-1)):=by
 rw [qi2]
 simp only [add_sub_cancel_left]
 rw [<- mul_assoc,<- tsum_mul_left]
 apply tsum_congr
 intro x
 exact qae K y (((x:𝓞 K):K)) s
lemma qek (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):Summable (fun x:va K J=>∫ y in qd K, ‖ql K (((x:𝓞 K):K)) s y‖):=by
 rw [<- (zk K J).summable_iff]
 convert za K J hs using 1
 funext p
 apply setIntegral_congr_fun vb
 intro y _
 rw [qbf]
lemma qm2 {α ι:Type*} [MeasurableSpace α]
   {μ:Measure α} [Countable ι] {F:ι->α->ℂ}
   (hF_int:∀ i,Integrable (F i) μ)
   (hF_sum:Summable fun i=>∫ a,‖F i a‖ ∂μ) :
   Integrable (fun a=>∑' i,F i a) μ:=by
 let G:ι->α →₁[μ] ℂ:=fun i=>(hF_int i).toL1 (F i)
 have hnorm (i:ι):‖G i‖=∫ a,‖F i a‖ ∂μ:=by
   rw [show G i=(hF_int i).toL1 (F i) by rfl,
     Integrable.norm_toL1,integral_norm_eq_lintegral_enorm
       (hF_int i).aestronglyMeasurable]
   simp only [edist_zero_right]
 have hG_norm:Summable fun i=>‖G i‖:=hF_sum.congr fun i=>(hnorm i).symm
 have hG_enorm:∑' i,‖G i‖ₑ≠⊤:=tsum_enorm_ne_top_iff_summable_norm.mpr hG_norm
 have hcoe:(⇑(∑' i,G i):α->ℂ) =ᵐ[μ] fun a=>∑' i,F i a:=by
   filter_upwards [Lp.coeFn_tsum hG_enorm,
     ae_all_iff.mpr (fun i=>(hF_int i).coeFn_toL1)] with a hsum hterm
   exact hsum.trans (tsum_congr fun i=>hterm i)
 exact (L1.integrable_coeFn (∑' i,G i)).congr hcoe
lemma qca (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):IntegrableOn (fun y:realSpace K => Complex.exp ((Module.finrank ℚ K:ℂ)*s * (y Units.dirichletUnitTheorem.w₀:ℂ)) * (qs K (FractionalIdeal.mk0 K J) (expMapBasis y) (fun w=>ne_of_gt (expMapBasis_pos _ w))-1)) (qd K):=by
 classical
 let:=qdk K J
 have hi (x:va K J):IntegrableOn
   (ql K (((x:𝓞 K):K)) s) (qd K) :=
  (zq K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
   (lt_trans zero_lt_one hs)).integrableOn
 have ht:=qm2 hi (qek K J hs)
 have hscaled:=ht.const_mul (
  ((((2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ) *
   Units.regulator K):ℝ):ℂ)⁻¹)
 apply IntegrableOn.congr_fun hscaled _ vb
 intro y _
 dsimp only
 rw [qhm,<- mul_assoc,inv_mul_cancel₀ (qez K),one_mul]
lemma qhs (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):(∫ y in qd K, ∑' x:va K J,ql K (((x:𝓞 K):K)) s y) = ((1/2:ℂ)^nrRealPlaces K*(1/4:ℂ)^nrComplexPlaces K * Complex.Gammaℝ s^nrRealPlaces K*Complex.Gammaℂ s^nrComplexPlaces K) * vs K J s:=by
 classical
 let:=qdk K J
 let:=qnu K J
 have hi (x:va K J):IntegrableOn
   (ql K (((x:𝓞 K):K)) s) (qd K) :=
  (zq K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
   (lt_trans zero_lt_one hs)).integrableOn
 rw [<- integral_tsum_of_summable_integral_norm hi (qek K J hs),
  <- (zk K J).tsum_eq]
 have hp:Summable (fun p:idealSet K J × vc K =>
   ∫ y in qd K,
    ql K
     (((qb p.2:(𝓞 K)ˣ):K)*q0 K J p.1) s y):=by
  apply Summable.of_norm_bounded
   (za K J hs)
  intro p
  exact norm_integral_le_integral_norm _
 have hrewrite:(fun p:idealSet K J × vc K =>
  ∫ y in qd K,
   ql K (((zk K J p:𝓞 K):K)) s y) =
  (fun p:idealSet K J × vc K =>
  ∫ y in qd K,
   ql K
    (((qb p.2:(𝓞 K)ˣ):K)*q0 K J p.1) s y):=by
  funext p
  apply setIntegral_congr_fun vb
  intro y _
  rw [qbf]
 rw [hrewrite,hp.tsum_prod]
 have hin:(fun a:idealSet K J=>∑' z:vc K,
   ∫ y in qd K,
    ql K
     (((qb z:(𝓞 K)ˣ):K)*q0 K J a) s y) =
   (fun a:idealSet K J=>∫ q:realSpace K,
    qf K (q0 K J a) s q
    ∂Measure.pi (fun _:InfinitePlace K =>
     (volume:Measure ℝ).restrict (Set.Ioi 0))):=by
  funext a
  rw [<- qck K
   (qbm K J a) (lt_trans zero_lt_one hs),
   qh4]
 rw [hin]
 exact (qc0 K J hs).tsum_eq
lemma qje:((((2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ) * Units.regulator K):ℝ):ℂ)⁻¹ * ((1/2:ℂ)^nrRealPlaces K*(1/4:ℂ)^nrComplexPlaces K) = (2:ℂ)^(-(↑(nrRealPlaces K+nrComplexPlaces K):ℤ)) / ((Module.finrank ℚ K:ℂ)*(Units.regulator K:ℂ)):=by
 push_cast
 rw [zpow_neg,zpow_add₀ (by norm_num:(2:ℂ)≠0)]
 simp only [zpow_natCast]
 have hfour:(1/4:ℂ)=(2:ℂ)⁻¹^2:=by norm_num
 rw [hfour,one_div,inv_pow,<- pow_mul,Nat.mul_comm 2,pow_mul]
 simp only [mul_inv_rev,inv_inv,inv_pow]
 field_simp
lemma qcj (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):(∫ y:realSpace K in qd K, Complex.exp ((Module.finrank ℚ K:ℂ)*s * (y Units.dirichletUnitTheorem.w₀:ℂ)) * (qs K (FractionalIdeal.mk0 K J) (expMapBasis y) (fun w=>ne_of_gt (expMapBasis_pos _ w))-1)) = (2:ℂ)^(-(↑(nrRealPlaces K+nrComplexPlaces K):ℤ)) / ((Module.finrank ℚ K:ℂ)*(Units.regulator K:ℂ)) * Complex.Gammaℝ s^nrRealPlaces K * Complex.Gammaℂ s^nrComplexPlaces K * vs K J s:=by
 have hi:=qhs K J hs
 simp_rw [qhm] at hi
 rw [integral_const_mul] at hi
 have hi':=congrArg
   (fun z:ℂ =>
     ((((2:ℝ)⁻¹^nrComplexPlaces K*(Module.finrank ℚ K:ℝ) *
       Units.regulator K):ℝ):ℂ)⁻¹*z) hi
 rw [<- mul_assoc,inv_mul_cancel₀ (qez K),one_mul] at hi'
 calc
   _=_:=hi'
   _=_:=by
     rw [<- mul_assoc,<- mul_assoc,<- mul_assoc,
       qje]
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
lemma qp2 (s:ℂ) (x:ℝ):(Real.exp x:ℂ)*(Real.exp x:ℂ)^(s-1)=Complex.exp (s*x):=by
 rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
  <- Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp,Complex.ofReal_exp,
  <- Complex.exp_add]
 congr 1
 ring
lemma qp1 (f:ℝ->ℂ) (s:ℂ) {c n:ℝ} (hc:0 < c) (hn:0 < n) (hi:Integrable (fun a:ℝ=>Complex.exp ((n:ℂ)*s*a)*f (c*Real.exp (n*a)))):HasMellin f s ((n:ℂ)*(c:ℂ)^s * ∫ a:ℝ,Complex.exp ((n:ℂ)*s*a)*f (c*Real.exp (n*a))):=by
 let h:=fun a:ℝ=>Complex.exp ((n:ℂ)*s*a)*f (c*Real.exp (n*a))
 let g:=fun t:ℝ=>(t:ℂ)^(s-1)*f t
 have heq (x:ℝ):Real.exp x • g (Real.exp x) =
     (c:ℂ)^s*h ((x-Real.log c)/n):=by
   have ha:n*((x-Real.log c)/n)=x-Real.log c:=by field_simp
   have ht:c*Real.exp (n*((x-Real.log c)/n))=Real.exp x:=by
     rw [ha,Real.exp_sub,Real.exp_log hc]
     field_simp
   dsimp [g,h]
   rw [ht,<- mul_assoc,qp2,
     Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
     <- Complex.ofReal_log hc.le,<- mul_assoc,<- Complex.exp_add]
   congr 2
   push_cast
   field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
   ring
 have hj:Integrable (fun x:ℝ=>h ((x-Real.log c)/n)) :=
   (hi.comp_div hn.ne').comp_sub_right (Real.log c)
 have hr:Real.exp '' Set.univ=Set.Ioi 0:=by rw [Set.image_univ,Real.range_exp]
 have habs (x:ℝ):|Real.exp x|=Real.exp x:=abs_of_pos (Real.exp_pos x)
 constructor
 . change IntegrableOn g (Set.Ioi 0)
   rw [<- hr,integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
     (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
     integrableOn_univ]
   simpa only [habs,heq] using hj.const_mul ((c:ℂ)^s)
 change (∫ t in Set.Ioi 0,g t)=_
 rw [<- hr,integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
   (fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,setIntegral_univ]
 simp_rw [habs,heq]
 rw [integral_const_mul,integral_sub_right_eq_self (fun x:ℝ=>h (x/n))]
 rw [Measure.integral_comp_div]
 simp only [abs_of_pos hn,Complex.real_smul]
 dsimp [h]
 ring
lemma qpt (K:Type*) [Field K] [NumberField K] (a:ℝ) (u:vw K):q3 (K:=K) a u=vk K u+zp K a:=by
 classical
 ext w
 by_cases hw:w=w₀ <;> simp [q3,vn,
  vk,zp,hw]
lemma qp8 (K:Type*) [Field K] [NumberField K] (J:(Ideal (𝓞 K))⁰):0 < qm K (FractionalIdeal.mk0 K J):=by
 unfold qm
 rw [FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm]
 have hJ:=Ideal.absNorm_ne_zero_of_nonZeroDivisors J
 have hd:(discr K:ℝ)≠0:=by exact_mod_cast discr_ne_zero K
 positivity
lemma ql9 (K:Type) [Field K] [NumberField K] (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re):HasMellin (fun t:ℝ=>qu K (FractionalIdeal.mk0 K J) t-1) s ((Module.finrank ℚ K:ℂ) * (qm K (FractionalIdeal.mk0 K J):ℂ)^s * ((2:ℂ)^(-(↑(nrRealPlaces K+nrComplexPlaces K):ℤ)) / ((Module.finrank ℚ K:ℂ)*(Units.regulator K:ℂ)) * Complex.Gammaℝ s^nrRealPlaces K*Complex.Gammaℂ s^nrComplexPlaces K * vs K J s)):=by
 classical
 let I:=FractionalIdeal.mk0 K J
 let n:ℝ:=Module.finrank ℚ K
 let c:=qm K I
 let F:=fun y:realSpace K=>Complex.exp ((n:ℂ)*s*(y w₀:ℂ)) *
  (qs K I (NumberField.mixedEmbedding.fundamentalCone.expMapBasis y)
   (fun w=>ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w))-1)
 have hn:0 < n:=by dsimp [n];exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K))
 have hc:0 < c:=qp8 K J
 have hi:IntegrableOn F (Z0.T0.qd K) :=
  qca K J hs
 have hip:Integrable (fun p:ℝ × vw K=>F (q3 p.1 p.2))
   ((volume:Measure ℝ).prod ((volume:Measure (vw K)).restrict (zi K))):=by
  have h:=(qeh F Set.univ).mp (by simpa using hi)
  unfold IntegrableOn at h
  rw [<- Measure.prod_restrict,Measure.restrict_univ] at h
  exact h
 have hcoord (a:ℝ) (u:vw K) :
   qs K I
    (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (q3 a u))
    (fun w=>ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) =
    qi K I (c*Real.exp (n*a)) u:=by
  have ht:(Real.log (c*Real.exp (n*a))-Real.log c)/n=a:=by
   rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp]
   field_simp
   ring
  unfold qi
  congr 1
  unfold qe
  change _=NumberField.mixedEmbedding.fundamentalCone.expMapBasis
   (vk K u+zp K ((Real.log (c*Real.exp (n*a))-Real.log c)/n))
  rw [ht,qpt]
 have hinner (a:ℝ):(∫ u in zi K,F (q3 a u)) =
   Complex.exp ((n:ℂ)*s*a)*(qu K I (c*Real.exp (n*a))-1):=by
  have ht:0 < c*Real.exp (n*a):=mul_pos hc (Real.exp_pos _)
  rw [qeg K I _ ht,<- integral_const_mul]
  apply setIntegral_congr_fun (qgj (K:=K))
  intro u hu
  dsimp [F]
  rw [unitSlabCoordinates_apply_w₀,hcoord]
 have havg:=hip.integral_prod_left
 have hi':Integrable (fun a:ℝ=>Complex.exp ((n:ℂ)*s*a) *
   (qu K I (c*Real.exp (n*a))-1)):=by
  simpa only [hinner] using havg
 have hm:=qp1 (fun t=>qu K I t-1) s hc hn hi'
 have hint:=qbt F hi
 change (∫ y in Z0.T0.qd K,F y) =
  ∫ a:ℝ,∫ u in zi K,F (q3 a u) at hint
 simp only [hinner] at hint
 rw [<- hint] at hm
 have hcone:=qcj K J hs
 change (∫ y in Z0.T0.qd K,F y)=_ at hcone
 rw [hcone] at hm
 exact hm
lemma qp5 (K:Type) [Field K] [NumberField K] (J:(Ideal (𝓞 K))⁰) (s:ℂ):(qm K (FractionalIdeal.mk0 K J):ℂ)^s = (Ideal.absNorm (J:Ideal (𝓞 K)):ℂ)^s * (((|discr K|:ℤ):ℂ)^(s/2)):=by
 have hN:0 < (Ideal.absNorm (J:Ideal (𝓞 K)):ℝ):=by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
 have hD:0 < |(discr K:ℝ)|:=abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
 unfold qm
 rw [FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm]
 rw [Complex.ofReal_mul,Rat.cast_natCast]
 change (((Ideal.absNorm (J:Ideal (𝓞 K)):ℝ):ℂ) *
  (Real.sqrt |(discr K:ℝ)|:ℂ))^s=_
 rw [Complex.mul_cpow_ofReal_nonneg hN.le (Real.sqrt_nonneg _)]
 congr 1
 rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'),
  <- Complex.ofReal_log (Real.sqrt_nonneg _),Real.log_sqrt hD.le]
 have hd:((|discr K|:ℤ):ℂ)=Complex.ofReal |(discr K:ℝ)|:=by norm_cast
 rw [hd,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
  <- Complex.ofReal_log hD.le]
 congr 1
 push_cast
 ring
lemma qlm (K:Type) [Field K] [NumberField K] (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re):(qkt K:ℂ) * ((Module.finrank ℚ K:ℂ) * (qm K (FractionalIdeal.mk0 K (qc K C)):ℂ)^s * ((2:ℂ)^(-(↑(nrRealPlaces K+nrComplexPlaces K):ℤ)) / ((Module.finrank ℚ K:ℂ)*(Units.regulator K:ℂ)) * Complex.Gammaℝ s^nrRealPlaces K*Complex.Gammaℂ s^nrComplexPlaces K * vs K (qc K C) s)) = zetaGammaFactor K s*vh K C s:=by
 have hn:(Module.finrank ℚ K:ℂ)≠0:=by
  exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
 have hr:(Units.regulator K:ℂ)≠0:=by
  exact_mod_cast (Units.regulator_pos K).ne'
 have hw:(Units.torsionOrder K:ℂ)≠0:=by
  exact_mod_cast Units.torsionOrder_ne_zero K
 rw [qbg K C hs,
  qp5 K _ s]
 unfold qkt zetaGammaFactor
 push_cast
 rw [<- Nat.cast_add (R:=ℤ),zpow_neg,zpow_natCast]
 field_simp [hn,hr,hw]
lemma qmx (K:Type) [Field K] [NumberField K] (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re):HasMellin (fun t:ℝ=>(qkt K:ℂ) * (qu K (FractionalIdeal.mk0 K (qc K C)) t-1)) s (zetaGammaFactor K s*vh K C s):=by
 have hm:=ql9 K (qc K C) hs
 have hscalar:=hasMellin_const_smul hm.1 (qkt K:ℂ)
 change HasMellin _ s ((qkt K:ℂ)*_) at hscalar
 rw [hm.2,qlm K C hs] at hscalar
 exact hscalar
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open Classical MeasureTheory NumberField
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
variable (K:Type*) [Field K] [NumberField K]
open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
lemma qfb (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):0 < qm K I:=by
 have hI:0 < FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K) :=
  lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
   (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
 have hd:0 < |(discr K:ℝ)|:=abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
 exact mul_pos (by exact_mod_cast hI) (Real.sqrt_pos.mpr hd)
lemma qnv (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:vw K):(∏ w:{w:InfinitePlace K // IsReal w},qe K I t u w.1) * ∏ w:{w:InfinitePlace K // IsComplex w},(qe K I t u w.1)^2 = t/qm K I:=by
 have hn:(Module.finrank ℚ K:ℝ)≠0:=by
  exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
 have hp:=prod_expMapBasis_pow (vk K u +
  zp K ((Real.log t-Real.log (qm K I)) /
   (Module.finrank ℚ K:ℝ)))
 rw [prod_eq_prod_mul_prod] at hp
 simp only [mult_isReal,mult_isComplex,pow_one] at hp
 change _=_ at hp
 rw [show (vk K u+zp K
   ((Real.log t-Real.log (qm K I)) /
    (Module.finrank ℚ K:ℝ))) w₀ =
   (Real.log t-Real.log (qm K I)) /
    (Module.finrank ℚ K:ℝ) by simp [vk,zp]] at hp
 rw [<- Real.exp_nat_mul,mul_div_cancel₀ _ hn,Real.exp_sub,
  Real.exp_log ht,Real.exp_log (qfb K I)] at hp
 exact hp
lemma qdh (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:vw K):ZLattice.covolume (qq K I (qe K I t u) (fun v=>ne_of_gt (expMapBasis_pos _ v))) volume=t:=by
 rw [qjx,qnv K I t ht u,
  abs_of_pos (div_pos ht (qfb K I))]
 exact div_mul_cancel₀ t (ne_of_gt (qfb K I))
lemma qmb (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):qm K (qj K I)=(qm K I)⁻¹:=by
 have hI:(FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K):ℝ)≠0:=by
  exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
 have hd:|(discr K:ℝ)|≠0:=abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
 have hs:=Real.sq_sqrt (abs_nonneg (discr K:ℝ))
 have hs0:Real.sqrt |(discr K:ℝ)|≠0:=by
  exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)))
 unfold qm
 rw [qjy,qmd]
 push_cast
 rw [mul_inv_rev]
 field_simp
 nlinarith [hs]
lemma qma (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (u:vw K):(fun w=>(qe K I (1/t) u w)⁻¹) = qe K (qj K I) t (-u):=by
 have hx:vk K (-u)+zp K
   ((Real.log t-Real.log (qm K (qj K I))) /
    (Module.finrank ℚ K:ℝ)) =
   -(vk K u+zp K
    ((Real.log (1/t)-Real.log (qm K I)) /
     (Module.finrank ℚ K:ℝ))):=by
  rw [qmb,one_div,Real.log_inv,Real.log_inv]
  ext w
  simp only [Pi.add_apply,Pi.neg_apply,vk,zp]
  split_ifs <;> simp;ring
 unfold qe
 rw [hx,expMapBasis_apply,expMapBasis_apply,map_neg]
 ext w
 simp [expMap_apply,Real.exp_neg]
lemma qkl (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:vw K):qi K I (1/t) u = (t:ℂ)*qi K (qj K I) t (-u):=by
 unfold qi
 rw [qdf,
  qdh K I (1/t) (one_div_pos.mpr ht) u]
 have hq:=qma K I t u
 simp_rw [hq]
 simp [NNReal.smul_def,max_eq_left (le_of_lt (inv_pos.mpr ht))]
lemma qi9 (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t):qu K I (1/t) = (t:ℂ)*vo K (qj K I) t:=by
 unfold qu vo
 simp_rw [qkl K I t ht]
 exact integral_const_mul _ _
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open Classical NumberField
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
lemma qg6 (K:Type) [Field K] [NumberField K]:MeasureTheory.LocallyIntegrableOn (fun t=>(qkt K:ℂ) * ∑ C:ClassGroup (𝓞 K),qu K (FractionalIdeal.mk0 K (qc K C)) t) (Set.Ioi 0):=by
 apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
 intro s hs hsc
 apply MeasureTheory.Integrable.const_mul
 apply MeasureTheory.integrable_finsetSum
 intro C _
 exact (qeb K
  (FractionalIdeal.mk0 K (qc K C))).integrableOn_compact_subset
   hs hsc
lemma qh2 (K:Type) [Field K] [NumberField K]:MeasureTheory.LocallyIntegrableOn (fun t=>(qkt K:ℂ) * ∑ C:ClassGroup (𝓞 K),vo K (qj K (FractionalIdeal.mk0 K (qc K C))) t) (Set.Ioi 0):=by
 apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
 intro s hs hsc
 apply MeasureTheory.Integrable.const_mul
 apply MeasureTheory.integrable_finsetSum
 intro C _
 exact (qdd K
  (qj K
   (FractionalIdeal.mk0 K (qc K C)))).integrableOn_compact_subset
    hs hsc
def ve (K:Type) [Field K] [NumberField K]:WeakFEPair ℂ where
 f:=fun t=>(qkt K:ℂ) *
  ∑ C:ClassGroup (𝓞 K),
   qu K
    (FractionalIdeal.mk0 K (qc K C)) t
 g:=fun t=>(qkt K:ℂ) *
  ∑ C:ClassGroup (𝓞 K),
   vo K
    (qj K
     (FractionalIdeal.mk0 K (qc K C))) t
 k:=1
 ε:=1
 f₀:=(qkt K:ℂ)*(Fintype.card (ClassGroup (𝓞 K)):ℂ)
 g₀:=(qkt K:ℂ)*(Fintype.card (ClassGroup (𝓞 K)):ℂ)
 hk:=by norm_num
 hε:=by norm_num
 hf_int:=qg6 K
 hg_int:=qh2 K
 h_feq:=by
  intro x hx
  simp only [Real.rpow_one,one_mul,smul_eq_mul]
  simp_rw [qi9 K _ x hx]
  rw [<- Finset.mul_sum]
  ring
 hf_top:=by
  intro r
  have h:=(Asymptotics.IsBigO.sum (s:=Finset.univ)
   (fun C _=>qhp K
    (FractionalIdeal.mk0 K (qc K C)) r)).const_mul_left
     (qkt K:ℂ)
  simpa only [Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_const,
   Finset.card_univ,nsmul_eq_mul,mul_one,mul_sub] using h
 hg_top:=by
  intro r
  have h:=(Asymptotics.IsBigO.sum (s:=Finset.univ)
   (fun C _=>qf9 K
    (qj K
     (FractionalIdeal.mk0 K (qc K C))) r)).const_mul_left
      (qkt K:ℂ)
  simpa only [Finset.sum_apply,Finset.sum_sub_distrib,Finset.sum_const,
   Finset.card_univ,nsmul_eq_mul,mul_one,mul_sub] using h
@[simp] theorem mixedThetaPair_k (K:Type) [Field K] [NumberField K] :
 (ve K).k=1:=rfl
end Z0.AbelianQuotient.T0
end
end
section
noncomputable section
open Classical NumberField
open scoped nonZeroDivisors
namespace Z0.AbelianQuotient.T0
lemma qop (K:Type) [Field K] [NumberField K]:(ve K).f=fun t=>(qkt K:ℂ) * ∑ C:ClassGroup (𝓞 K), qu K (FractionalIdeal.mk0 K (qc K C)) t:=rfl
lemma qoa (K:Type) [Field K] [NumberField K]:(ve K).f₀=(qkt K:ℂ)*(Fintype.card (ClassGroup (𝓞 K)):ℂ):=rfl
lemma qmw {s:ℂ} {ι:Type*} (t:Finset ι) (f:ι->ℝ->ℂ) (m:ι->ℂ) (h:∀ i∈t,HasMellin (f i) s (m i)):HasMellin (fun x=>∑ i∈t,f i x) s (∑ i∈t,m i):=by
 classical
 induction t using Finset.induction with
 | empty =>
     constructor
     . show MeasureTheory.IntegrableOn (fun t:ℝ=>(t:ℂ)^(s-1) • (0:ℂ)) (Set.Ioi 0)
       simp
     . simp [mellin]
 | insert a t ha ih =>
     have hfa:=h a (Finset.mem_insert_self a t)
     have hft:∀ i∈t,HasMellin (f i) s (m i):=fun i hi=>h i (Finset.mem_insert_of_mem hi)
     have ih':=ih hft
     have hadd:=hasMellin_add hfa.1 ih'.1
     rw [hfa.2,ih'.2] at hadd
     convert hadd using 2
     . exact Finset.sum_insert ha
     . exact Finset.sum_insert ha
lemma qko (K:Type) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re) :
   HasMellin (fun t:ℝ=>(ve K).f t-(ve K).f₀)
     s (zetaGammaFactor K s*NumberField.dedekindZeta K s):=by
 have hfun:(fun t:ℝ=>(ve K).f t-(ve K).f₀) =
     (fun t=>∑ C:ClassGroup (𝓞 K),(qkt K:ℂ) *
       (qu K
         (FractionalIdeal.mk0 K (qc K C)) t-1)):=by
   rw [qop,qoa]
   funext t
   conv_rhs=>rw [<- Finset.mul_sum,Finset.sum_sub_distrib]
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
   ring
 rw [hfun]
 have h:=qmw (Finset.univ:Finset (ClassGroup (𝓞 K)))
   (fun C t=>(qkt K:ℂ) *
     (qu K
       (FractionalIdeal.mk0 K (qc K C)) t-1))
   (fun C=>zetaGammaFactor K s*vh K C s)
   (fun C _=>qmx K C hs)
 rw [show (∑ C:ClassGroup (𝓞 K),zetaGammaFactor K s*vh K C s)
     = zetaGammaFactor K s*NumberField.dedekindZeta K s by
   rw [<- Finset.mul_sum,qku K hs]] at h
 exact h
end Z0.AbelianQuotient.T0
end
end
section
open MeasureTheory
namespace Z0.Hecke
lemma qg3 {ι:Type*} [Fintype ι] (f:(ι->ℝ)->ℂ) (_hf:Continuous f) (hperiodic:∀ (z:ι->ℤ) (u:ι->ℝ), f (u+fun i=>(z i:ℝ))=f u):∀ d:ι->ℝ, (∫ u in Set.univ.pi (fun _:ι=>Set.Ico (0:ℝ) 1),f (u+d)) = ∫ u in Set.univ.pi (fun _:ι=>Set.Ico (0:ℝ) 1),f u:=by
 intro d
 classical
 let L:=Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
 let Q:=Set.univ.pi (fun _:ι=>Set.Ico (0:ℝ) 1)
 have hQ:IsAddFundamentalDomain L Q volume:=by
   simpa [L,Q,ZSpan.fundamentalDomain_pi_basisFun] using
     ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume:Measure (ι->ℝ))
 let:VAddInvariantMeasure L (ι->ℝ) volume:=⟨fun g s hs =>
   (measurePreserving_add_left volume (g:ι->ℝ)).measure_preimage hs.nullMeasurableSet⟩
 have hf:∀ (g:L) u,f (g +ᵥ u)=f u:=by
   intro g u
   have hg:=((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
   choose z hz using hg
   have heq:(g:ι->ℝ)=fun i=>(z i:ℝ):=by
     ext i
     simpa using (hz i).symm
   change f ((g:ι->ℝ)+u)=f u
   rw [heq,add_comm]
   exact hperiodic z u
 let e:(ι->ℝ) ≃ᵐ (ι->ℝ):=MeasurableEquiv.addRight d
 have he:MeasurePreserving e volume volume :=
   ⟨e.measurable,by simpa [e] using map_add_right_eq_self volume d⟩
 have hT:IsAddFundamentalDomain L (e '' Q) volume:=by
   apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.refl L) ?_
   . exact (measurePreserving_add_right volume (-d)).quasiMeasurePreserving
   . intro g x
     change ((g:ι->ℝ)+x)+d=(g:ι->ℝ)+(x+d)
     exact add_assoc _ _ _
 calc
   _=∫ u in e '' Q,f u:=(he.setIntegral_image_emb e.measurableEmbedding f Q).symm
   _=∫ u in Q,f u:=hT.setIntegral_eq hQ hf
lemma qig {ι:Type*} [Fintype ι] (f:(ι->ℝ)->ℂ) (_hf:Continuous f) (hperiodic:∀ (z:ι->ℤ) (u:ι->ℝ), f (u+fun i=>(z i:ℝ))=f u):(∫ u in Set.univ.pi (fun _:ι=>Set.Ico (0:ℝ) 1),f (-u)) = ∫ u in Set.univ.pi (fun _:ι=>Set.Ico (0:ℝ) 1),f u:=by
 classical
 let L:=Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
 let Q:=Set.univ.pi (fun _:ι=>Set.Ico (0:ℝ) 1)
 have hQ:IsAddFundamentalDomain L Q volume:=by
   simpa [L,Q,ZSpan.fundamentalDomain_pi_basisFun] using
     ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume:Measure (ι->ℝ))
 let:VAddInvariantMeasure L (ι->ℝ) volume:=⟨fun g s hs =>
   (measurePreserving_add_left volume (g:ι->ℝ)).measure_preimage hs.nullMeasurableSet⟩
 have hf:∀ (g:L) u,f (g +ᵥ u)=f u:=by
   intro g u
   have hg:=((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
   choose z hz using hg
   have heq:(g:ι->ℝ)=fun i=>(z i:ℝ):=by
     ext i
     simpa using (hz i).symm
   change f ((g:ι->ℝ)+u)=f u
   rw [heq,add_comm]
   exact hperiodic z u
 let e:(ι->ℝ) ≃ᵐ (ι->ℝ):=MeasurableEquiv.neg (ι->ℝ)
 have he:MeasurePreserving e volume volume:=Measure.measurePreserving_neg volume
 have hT:IsAddFundamentalDomain L (e '' Q) volume:=by
   apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.neg L) ?_
   . exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving
   . intro g x
     change -(-(g:ι->ℝ)+x)=(g:ι->ℝ)+-x
     simp [add_comm]
 calc
   _=∫ u in e '' Q,f u:=(he.setIntegral_image_emb e.measurableEmbedding f Q).symm
   _=∫ u in Q,f u:=hT.setIntegral_eq hQ hf
end Z0.Hecke
end
section
open NumberField
open scoped nonZeroDivisors
namespace Z0.Hecke
open Classical NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open Z0.AbelianQuotient.T0
lemma qnt {F:Type} [Field F] [NumberField F] (x y:mixedEmbedding.realSpace F):expMapBasis (x+y)=expMapBasis x*expMapBasis y:=by
 simp only [expMapBasis_apply,map_add,expMap_add]
lemma qk3 {F:Type} [Field F] [NumberField F] (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ):0 < qm F I:=by
 apply mul_pos
 . exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
     (Ne.symm (fun h=>Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)))
 . apply Real.sqrt_pos.mpr
   exact abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
lemma qns {F:Type} [Field F] [NumberField F] (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (a:Fˣ) (hJ:(J:FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F)*(I:FractionalIdeal (𝓞 F)⁰ F)) (f:F->ℂ):(∑' x:↥((J:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F),f (x:F)) = ∑' x:↥((I:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F),f ((a:F)*x):=by
 have h:=FractionalIdeal.eq_spanSingleton_mul.mp hJ
 let m:↥((I:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F) →
     ↥((J:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F) :=
   fun x=>⟨(a:F)*x,h.2 x x.2⟩
 have hm:Function.Bijective m:=by
   constructor
   . intro x y hxy
     apply Subtype.ext
     exact mul_left_cancel₀ (Units.ne_zero a) (congrArg Subtype.val hxy)
   . intro y
     obtain ⟨x,hx,he⟩:=h.1 y y.2
     exact ⟨⟨x,hx⟩,Subtype.ext he⟩
 exact ((Equiv.ofBijective m hm).tsum_eq (fun x=>f (x:F))).symm
lemma qg2 (F:Type) [Field F] [NumberField F] (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (a:Fˣ) (hJ:(J:FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F) * (I:FractionalIdeal (𝓞 F)⁰ F)):∃ d:Z0.AbelianQuotient.T0.vw F, ∀ t:ℝ,0 < t → ∀ u:Z0.AbelianQuotient.T0.vw F, Z0.AbelianQuotient.T0.qi F J t u = Z0.AbelianQuotient.T0.qi F I t (u+d):=by
 classical
 let A:mixedEmbedding.realSpace F:=fun v=>v (a:F)
 let L:mixedEmbedding.realSpace F:=expMapBasis.symm A
 have hA:∀ v,0 < A v:=by
   intro v
   exact InfinitePlace.pos_iff.mpr (Units.ne_zero a)
 have hL:expMapBasis L=A:=by
   apply expMapBasis.right_inv
   change A∈expMap.target
   rw [expMap_target]
   exact Set.mem_univ_pi.mpr hA
 let N:ℝ:=(|(Algebra.norm ℚ) (a:F)|:ℚ)
 have hN:0 < N:=by
   dsimp [N]
   exact_mod_cast (abs_pos.mpr
     (show (Algebra.norm ℚ) (a:F)≠0 from Algebra.norm_ne_zero_iff.mpr (Units.ne_zero a)))
 have hrad:L w₀=Real.log N/(Module.finrank ℚ F:ℝ):=by
   have hp:=prod_expMapBasis_pow L
   rw [hL,prod_eq_abs_norm] at hp
   have hl:=congrArg Real.log hp
   rw [Real.log_pow,Real.log_exp] at hl
   dsimp [N]
   exact (eq_div_iff (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=F)).ne')).mpr
     (by linarith)
 have hc:qm F J=N*qm F I:=by
   unfold qm
   rw [hJ,map_mul,FractionalIdeal.absNorm_span_singleton]
   dsimp [N]
   push_cast
   ring
 let d:vw F:=fun v=>L v
 refine ⟨d,?_⟩
 intro t ht u
 have hcoords :
     vk F (u+d)+zp F
         ((Real.log t-Real.log (qm F I))/(Module.finrank ℚ F:ℝ)) =
     (vk F u+zp F
         ((Real.log t-Real.log (qm F J))/(Module.finrank ℚ F:ℝ)))+L:=by
   have hlog:Real.log (qm F J) =
       Real.log N+Real.log (qm F I):=by
     rw [hc,Real.log_mul hN.ne' (qk3 I).ne']
   funext v
   by_cases hv:v=w₀
   . subst v
     simp only [Pi.add_apply,vk,zp,dite_true,ite_true]
     rw [hlog,hrad]
     ring
   . simp only [Pi.add_apply,vk,zp,dif_neg hv,if_neg hv,
       add_zero,d]
 have hs:qe F I t (u+d) =
     (fun v=>qe F J t u v*v (a:F)):=by
   unfold qe
   rw [hcoords,qnt,hL]
   rfl
 unfold qi
 rw [vi,
   vi]
 rw [qns I J a hJ (fun x=>zf F x (qe F J t u))]
 apply tsum_congr
 intro x
 unfold zf
 congr 3
 apply Finset.sum_congr rfl
 intro v _
 rw [map_mul,hs]
 ring
end Z0.Hecke
end
section
open NumberField
open scoped nonZeroDivisors
namespace Z0.Hecke
open Z0.AbelianQuotient.T0
lemma qhk (F:Type) [Field F] [NumberField F] (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (t:ℝ) (ht:0 < t):Continuous (qi F I t):=by
 change Continuous ((fun p:ℝ × vw F=>qi F I p.1 p.2) ∘
  (fun u:vw F=>(t,u)))
 exact (z4 F I).comp_continuous
  (continuous_const.prodMk continuous_id) (fun _=>⟨ht,Set.mem_univ _⟩)
lemma qm4 (F:Type) [Field F] [NumberField F] (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (t:ℝ) (z:{v:InfinitePlace F // v≠Units.dirichletUnitTheorem.w₀}->ℤ) (u:vw F):qi F I t (u+fun i=>(z i:ℝ))=qi F I t u:=by
 classical
 have h:vk F (u+fun i=>(z i:ℝ)) =
   vk F u+Z0.T0.qn z:=by
  ext v
  by_cases hv:v=Units.dirichletUnitTheorem.w₀ <;>
   simp [vk,Z0.T0.qn,hv]
 simpa only [qi,qe,h,add_right_comm] using
  qam F I
   (vk F u+zp F ((Real.log t-Real.log (qm F I)) /
    (Module.finrank ℚ F:ℝ))) z
lemma qnn (F:Type) [Field F] [NumberField F] (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (hclass:ClassGroup.mk F I=ClassGroup.mk F J):∃ a:Fˣ,(J:FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F)*(I:FractionalIdeal (𝓞 F)⁰ F):=by
 have hq:=congrArg (ClassGroup.equiv F) hclass
 simp only [ClassGroup.equiv_mk,FractionalIdeal.canonicalEquiv_self] at hq
 have hq':QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range I =
   QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range J:=hq
 rw [QuotientGroup.mk'_eq_mk'] at hq'
 rcases hq' with ⟨a,⟨b,rfl⟩,ha⟩
 refine ⟨b,?_⟩
 simpa only [Units.val_mul,coe_toPrincipalIdeal,mul_comm] using
  (congrArg (fun U:(FractionalIdeal (𝓞 F)⁰ F)ˣ=>(U:FractionalIdeal (𝓞 F)⁰ F)) ha).symm
lemma qfr (F:Type) [Field F] [NumberField F] (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (hclass:ClassGroup.mk F I=ClassGroup.mk F J) (t:ℝ) (ht:0 < t):Z0.AbelianQuotient.T0.qu F I t = Z0.AbelianQuotient.T0.qu F J t:=by
 classical
 obtain ⟨a,ha⟩:=qnn F I J hclass
 obtain ⟨d,hd⟩:=qg2 F I J a ha
 unfold qu
 simp_rw [hd t ht]
 exact (qg3 (qi F I t)
  (qhk F I t ht) (qm4 F I t) d).symm
lemma qcr (F:Type) [Field F] [NumberField F] (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (t:ℝ) (ht:0 < t):Z0.AbelianQuotient.T0.vo F I t = Z0.AbelianQuotient.T0.qu F I t:=by
 classical
 exact qig (qi F I t)
  (qhk F I t ht) (qm4 F I t)
end Z0.Hecke
end
section
noncomputable section
open scoped NumberField nonZeroDivisors
namespace Z0.Hecke
def qbl (F:Type) [Field F] [NumberField F]:ClassGroup (𝓞 F) :=
 ClassGroup.mk F (Z0.AbelianQuotient.T0.qj F 1)
lemma qly (F:Type) [Field F] [NumberField F] (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ):ClassGroup.mk F (Z0.AbelianQuotient.T0.qj F I) = qbl F*(ClassGroup.mk F I)⁻¹:=by
 have h:Z0.AbelianQuotient.T0.qj F I =
   Z0.AbelianQuotient.T0.qj F 1*I⁻¹:=by
  apply Units.ext
  simpa using
   Z0.AbelianQuotient.T0.qal F I
 rw [h,map_mul,map_inv]
 rfl
def qad (F:Type) [Field F] [NumberField F] :
   ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) where
 toFun C:=(qbl F)⁻¹*C⁻¹
 invFun C:=(qbl F)⁻¹*C⁻¹
 left_inv:=by
   intro C
   simp [mul_inv_rev,mul_comm]
 right_inv:=by
   intro C
   simp [mul_inv_rev,mul_comm]
@[simp] theorem principalTraceDualClassEquiv_apply (F:Type) [Field F] [NumberField F]
 (C:ClassGroup (𝓞 F)) :
 qad F C=(qbl F)⁻¹*C⁻¹:=rfl
lemma qcz (F:Type) [Field F] [NumberField F] (C:ClassGroup (𝓞 F)):ClassGroup.mk F (Z0.AbelianQuotient.T0.qj F (FractionalIdeal.mk0 F (Z0.AbelianQuotient.T0.qc F C))) = ClassGroup.mk F (FractionalIdeal.mk0 F (Z0.AbelianQuotient.T0.qc F (qad F C))):=by
 rw [qly,ClassGroup.mk_mk0,ClassGroup.mk_mk0]
 simp [Z0.AbelianQuotient.T0.mk0_inverseClassIdealRepresentative,
  mul_inv_rev,mul_comm]
end Z0.Hecke
end
end
section
namespace Z0.Hecke
lemma qky (F:Type) [Field F] [NumberField F]:∀ t:ℝ,0 < t → (Z0.AbelianQuotient.T0.ve F).f t = (Z0.AbelianQuotient.T0.ve F).g t:=by
 intro t ht
 change (_:ℂ)*∑ C:ClassGroup (NumberField.RingOfIntegers F),
     Z0.AbelianQuotient.T0.qu F
       (FractionalIdeal.mk0 F
         (Z0.AbelianQuotient.T0.qc F C)) t =
   (_:ℂ)*∑ C:ClassGroup (NumberField.RingOfIntegers F),
     Z0.AbelianQuotient.T0.vo F
       (Z0.AbelianQuotient.T0.qj F
         (FractionalIdeal.mk0 F
           (Z0.AbelianQuotient.T0.qc F C))) t
 congr 1
 symm
 calc
   _=∑ C:ClassGroup (NumberField.RingOfIntegers F),
       Z0.AbelianQuotient.T0.qu F
         (FractionalIdeal.mk0 F
           (Z0.AbelianQuotient.T0.qc F
             (qad F C))) t:=by
     apply Finset.sum_congr rfl
     intro C _
     rw [qcr F _ t ht]
     exact qfr F _ _
       (qcz F C) t ht
   _=_:=(qad F).sum_comp
     (fun C=>Z0.AbelianQuotient.T0.qu F
       (FractionalIdeal.mk0 F
         (Z0.AbelianQuotient.T0.qc F C)) t)
end Z0.Hecke
end
section
namespace Z0.Hecke
lemma qh1 (F:Type) [Field F] [NumberField F]:(Z0.AbelianQuotient.T0.ve F).g = (Z0.AbelianQuotient.T0.ve F).f:=by
 funext t
 calc
   (Z0.AbelianQuotient.T0.ve F).g t =
       (Z0.AbelianQuotient.T0.ve F).g
         (Real.exp (Real.log t)):=by
     simp only [Z0.AbelianQuotient.T0.ve,
       Z0.AbelianQuotient.T0.vo,
       Z0.AbelianQuotient.T0.qi,
       Z0.AbelianQuotient.T0.qe,Real.log_exp]
   _=(Z0.AbelianQuotient.T0.ve F).f
         (Real.exp (Real.log t)) :=
     (qky F _ (Real.exp_pos _)).symm
   _=(Z0.AbelianQuotient.T0.ve F).f t:=by
     simp only [Z0.AbelianQuotient.T0.ve,
       Z0.AbelianQuotient.T0.qu,
       Z0.AbelianQuotient.T0.qi,
       Z0.AbelianQuotient.T0.qe,Real.log_exp]
end Z0.Hecke
end
namespace OMA.R0
open Complex Filter NumberField NumberField.InfinitePlace Set MeasureTheory Asymptotics
open scoped Topology NumberField
variable (K:Type*) [Field K] [NumberField K]
noncomputable def vm (s:ℂ):ℂ :=
 exp (s*(Real.log (discr K).natAbs/2:ℝ)) *
  Gammaℝ s^nrRealPlaces K*Gammaℂ s^nrComplexPlaces K
lemma qce {s:ℂ} (hs:0 < s.re):vm K s≠0:=by
 have hR:=Gammaℝ_ne_zero_of_re_pos hs
 have hC:Gammaℂ s≠0:=by
  rw [<- Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero hR (Gammaℝ_ne_zero_of_re_pos (by simp;linarith))
 exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hR)) (pow_ne_zero _ hC)
lemma qdj:Differentiable ℂ (fun s=>(vm K s)⁻¹):=by
 simp only [vm,mul_inv,<- inv_pow,<- Complex.exp_neg]
 exact ((by fun_prop:Differentiable ℂ
  (fun s:ℂ=>exp (-(s*(Real.log (discr K).natAbs/2:ℝ))))).mul
   (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
structure EntireCompletion where
 xi:ℂ->ℂ
 entire:Differentiable ℂ xi
 reflect (s:ℂ):xi (1-s)=xi s
 series (s:ℂ) (hs:1 < s.re) :
  xi s=s*(s-1)*(vm K s*dedekindZeta K s)
lemma EntireCompletion.agrees (X:EntireCompletion K) {Z:ℂ->ℂ} (hZ:ERH.IsDedekindZeta K Z):EqOn (fun s=>s*(s-1)*Z s) (fun s=>(vm K s)⁻¹*X.xi s) {1}ᶜ:=by
 have hL:AnalyticOnNhd ℂ (fun s=>s*(s-1)*Z s) ({1}ᶜ:Set ℂ) :=
   (analyticOnNhd_id.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul
     (hZ.1.analyticOnNhd isOpen_compl_singleton)
 have hR:=((qdj K).mul X.entire).differentiableOn
     (s:=({1}ᶜ:Set ℂ)) |>.analyticOnNhd isOpen_compl_singleton
 apply hL.eqOn_of_preconnected_of_eventuallyEq hR
   (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
   (show (2:ℂ)∈({1}ᶜ:Set ℂ) by norm_num)
 filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
   (show 1 < (2:ℂ).re by norm_num)] with s hs
 change _=(vm K s)⁻¹*X.xi s
 rw [X.series s hs,hZ.2 s hs]
 field_simp [qce K (zero_lt_one.trans hs)]
lemma EntireCompletion.eq_completed (X:EntireCompletion K) {Z:ℂ->ℂ} (hZ:ERH.IsDedekindZeta K Z) {s:ℂ} (hpos:0 < s.re) (hs:s≠1):X.xi s=s*(s-1)*vm K s*Z s:=by
 have he:=X.agrees K hZ (show s∈({1}ᶜ:Set ℂ) from hs)
 dsimp only at he
 field_simp [qce K hpos] at he
 linear_combination -he
lemma EntireCompletion.functional_equation (X:EntireCompletion K) {Z:ℂ->ℂ} (hZ:ERH.IsDedekindZeta K Z) {s:ℂ} (hs:0 < s.re) (hs':s.re < 1):vm K (1-s)*Z (1-s)=vm K s*Z s:=by
 have ht:0 < (1-s).re:=by simp;linarith
 have ht':(1-s).re < 1:=by simp;linarith
 have hs1:s≠1:=fun h=>by simp [h] at hs'
 have ht1:1-s≠1:=fun h=>by simp [h] at ht'
 have he:=X.reflect s
 rw [X.eq_completed K hZ ht ht1,X.eq_completed K hZ hs hs1] at he
 apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_re_pos hs) (sub_ne_zero.mpr hs1) :
  s*(s-1)≠0)
 linear_combination he
end OMA.R0
namespace OMA.R0
open Complex MeasureTheory NumberField NumberField.InfinitePlace Set
open scoped Topology NumberField nonZeroDivisors
open Z0.AbelianQuotient Z0.AbelianQuotient.T0
variable (K:Type) [Field K] [NumberField K]
lemma qpe (s:ℂ):zetaGammaFactor K s=vm K s:=by
 have hD:0 < ((discr K).natAbs:ℝ):=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hd:((|discr K|:ℤ):ℂ)=(((discr K).natAbs:ℝ):ℂ):=by
   calc
     ((|discr K|:ℤ):ℂ)=(((discr K).natAbs:ℤ):ℂ) :=
       congrArg (fun n:ℤ=>(n:ℂ)) (Int.natCast_natAbs _).symm
     _=_:=by simp only [Int.cast_natCast,Complex.ofReal_natCast]
 rw [zetaGammaFactor,vm,hd,
   Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),<- Complex.ofReal_log hD.le]
 push_cast
 ring_nf
noncomputable def v8:EntireCompletion K:=by
 let P:=ve K
 have hg:P.g=P.f:=Z0.Hecke.qh1 K
 have hsym (s:ℂ):P.symm.Λ₀ s=P.Λ₀ s:=by
   simp only [WeakFEPair.Λ₀,WeakFEPair.f_modif,WeakFEPair.symm,hg,
     show P.ε=1 from rfl,show P.g₀=P.f₀ from rfl,inv_one]
 refine ⟨fun s=>s*(s-1)*P.Λ₀ s+P.f₀,
   ((differentiable_id.mul (differentiable_id.sub_const _)).mul P.differentiable_Λ₀).add_const _,?_,?_⟩
 . intro s
   have he:P.Λ₀ (1-s)=P.Λ₀ s:=by
     simpa only [show P.k=1 from rfl,show P.ε=1 from rfl,ofReal_one,one_smul,hsym]
       using P.functional_equation₀ s
   rw [he]
   ring
 . intro s hs
   have hΛ:P.Λ s=vm K s*dedekindZeta K s:=by
     rw [<- qpe]
     exact (P.hasMellin (s:=s) (by simpa [P] using hs)).2.symm.trans
       (qko K hs).2
   have h₀:s≠0:=ne_zero_of_re_pos (zero_lt_one.trans hs)
   have h₁:1-s≠0:=sub_ne_zero.mpr (fun e=>by simp [<- e] at hs)
   have he:P.Λ₀ s=vm K s*dedekindZeta K s +
       (1/s)*P.f₀+(1/(1-s))*P.f₀:=by
     simpa only [hΛ,show P.k=1 from rfl,show P.ε=1 from rfl,
       show P.g₀=P.f₀ from rfl,ofReal_one,smul_eq_mul] using P.Λ₀_eq s
   rw [he]
   field_simp [h₀,h₁]
   ring
end OMA.R0
noncomputable section
namespace L0
open Polynomial Filter
open scoped Topology Classical
section AnalyticContinuation
open Asymptotics MeasureTheory Complex
lemma qk2 {a:ℝ} (ha₀:0<=a) (ha₁:a < 1) {z:ℂ} (hz:‖z‖=1):0<=3*(-log (1-a)).re+4*(-log (1-a*z)).re+(-log (1-a*z^2)).re:=by
 have hac₀:‖(a:ℂ)‖ < 1:=by
   simpa only [Complex.norm_of_nonneg ha₀] using ha₁
 have hac₁:‖a*z‖ < 1:=by rwa [norm_mul,hz,mul_one]
 have hac₂:‖a*z^2‖ < 1:=by rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
 rw [<- ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
   ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
   (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
 refine tsum_nonneg fun n=>?_
 simp only [<- ofReal_pow,div_natCast_re,ofReal_re,mul_pow,mul_re,ofReal_im,zero_mul,
   sub_zero]
 rcases n.eq_zero_or_pos with rfl | hn
 . simp
 . simp only [<- mul_div_assoc,<- add_div]
   refine div_nonneg ?_ n.cast_nonneg
   rw [<- pow_mul,pow_mul',sq,mul_re,<- sq,<- sq,<- sq_norm_sub_sq_re,norm_pow,hz]
   convert! (show 0<=2*a^n*((z^n).re+1)^2 by positivity) using 1
   ring
lemma qkd {ι:Type*} (a:ι->ℝ) (z:ι->ℂ) (ha:∀ i,0<=a i) (ha':∀ i,a i < 1) (hz:∀ i,‖z i‖=1) (hs₀:Summable (fun i=>-log (1-(a i:ℂ)))) (hs₁:Summable (fun i=>-log (1-(a i:ℂ)*z i))) (hs₂:Summable (fun i=>-log (1-(a i:ℂ)*z i^2))):1<=‖exp (∑' i,-log (1-(a i:ℂ)))^3 * exp (∑' i,-log (1-(a i:ℂ)*z i))^4 * exp (∑' i,-log (1-(a i:ℂ)*z i^2))‖:=by
 have h₀:=(hasSum_re hs₀.hasSum).summable.mul_left 3
 have h₁:=(hasSum_re hs₁.hasSum).summable.mul_left 4
 have h₂:=(hasSum_re hs₂.hasSum).summable
 simp only [<- exp_nat_mul,Nat.cast_ofNat,<- exp_add,norm_exp,add_re,mul_re,
  re_ofNat,im_ofNat,zero_mul,sub_zero,Real.one_le_exp_iff]
 rw [re_tsum hs₀,re_tsum hs₁,re_tsum hs₂,<- tsum_mul_left,<- tsum_mul_left,
  <- h₀.tsum_add h₁,<- (h₀.add h₁).tsum_add h₂]
 exact tsum_nonneg fun i=>qk2 (ha i) (ha' i) (hz i)
lemma qmc (Z:ℂ->ℂ) (t:ℝ) (hpole:(fun x:ℝ=>Z (1+x)) =O[𝓝[>] 0] fun x=>(1:ℂ)/x) (hd:DifferentiableAt ℂ Z (1+I*t)) (hc:ContinuousAt Z (1+2*I*t)) (hprod:∀ x:ℝ,0 < x → 1<=‖Z (1+x)^3*Z (1+x+I*t)^4*Z (1+x+2*I*t)‖):Z (1+I*t)≠0:=by
 intro hz
 have hzero:(fun x:ℝ=>Z (1+x+I*t)) =O[𝓝[>] 0] fun x=>(x:ℂ):=by
   simp_rw [add_comm (1:ℂ),add_assoc]
   have h:=hd.hasDerivAt
   rw [<- zero_add (1+_)] at h
   simpa only [zero_add,hz,sub_zero] using
     (Complex.isBigO_comp_ofReal_nhds
       (h.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds
 have hreg:(fun x:ℝ=>Z (1+x+2*I*t)) =O[𝓝[>] 0] fun _=>(1:ℂ):=by
   apply IsBigO.mono _ nhdsWithin_le_nhds
   simp_rw [add_comm (1:ℂ),add_assoc]
   rw [<- zero_add (1+_)] at hc
   exact (hc.comp (f:=fun x:ℝ=>x+(1+2*I*t)) (x:=0) (by fun_prop)).tendsto.isBigO_one ℂ
 have hcancel (x:ℝ):((1/x)^3*x^4*1:ℂ)=x:=by
   rcases eq_or_ne x 0 with rfl | hx
   . norm_num
   . have hx':(x:ℂ)≠0:=ofReal_ne_zero.mpr hx
     field_simp
 have hlo:(fun _:ℝ=>(1:ℝ)) =O[𝓝[>] 0]
     fun x:ℝ=>Z (1+x)^3*Z (1+x+I*t)^4*Z (1+x+2*I*t) :=
   IsBigO.of_bound' (eventually_nhdsWithin_of_forall fun x hx =>
     (norm_one (α:=ℝ)).symm ▸ hprod x hx)
 have h:=((hpole.pow 3).mul (hzero.pow 4)).mul hreg
 simp only [hcancel] at h
 have hh:=(hlo.trans h).norm_right
 simp only [norm_real] at hh
 exact isLittleO_irrefl (.of_forall fun _=>one_ne_zero)
   (hh.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds))
end AnalyticContinuation
end L0
noncomputable section
open NumberField
open scoped Topology nonZeroDivisors
namespace C0
section E0
variable (L:Type*) [Field L] [NumberField L]
abbrev qv:Type _:={I:Ideal (𝓞 L) // I≠⊥}
noncomputable def q2 (n:ℕ):ℕ :=
 Nat.card {I:qv L // Ideal.absNorm I.1=n}
lemma qeu:q2 L 0=0:=by
 unfold q2
 rw [Nat.card_eq_zero]
 exact Or.inl ⟨fun ⟨⟨I,hI⟩,hnorm⟩=>hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩
lemma qdg {s:ℂ} (hs:1 < s.re):NumberField.dedekindZeta L s = ∑' n:ℕ,(q2 L n:ℂ)*(n:ℂ)^(-s):=by
 unfold NumberField.dedekindZeta LSeries
 refine tsum_congr fun n=>?_
 unfold LSeries.term
 rcases Nat.eq_zero_or_pos n with rfl | hn
 . have hs0:s≠0:=by rintro rfl;norm_num at hs
   simp [qeu,Complex.zero_cpow (neg_ne_zero.mpr hs0)]
 . simp only [hn.ne',↓reduceIte]
   rw [Complex.cpow_neg,div_eq_mul_inv]
   congr 1
   unfold q2
   have hequiv:{I:Ideal (𝓞 L) // Ideal.absNorm I=n} ≃
       {I:qv L // Ideal.absNorm I.1=n}:=by
     refine {
       toFun:=fun ⟨I,hI⟩=>⟨⟨I,?_⟩,hI⟩
       invFun:=fun ⟨⟨I,_⟩,hI⟩=>⟨I,hI⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
     intro h
     rw [h,Ideal.absNorm_bot] at hI
     lia
   exact_mod_cast Nat.card_congr hequiv
lemma qgz:(fun n:ℕ=>∑ k∈Finset.Icc 1 n,(q2 L k:ℝ)) =O[Filter.atTop] (fun n:ℕ=>(n:ℝ)^(1:ℝ)):=by
 classical
 have h_finite:∀ (b:ℕ),{I:qv L | Ideal.absNorm I.1=b}.Finite:=fun b =>
   Set.Finite.preimage (f:=fun I:qv L=>I.1) (fun _ _ _ _=>Subtype.ext)
     (Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 L) b)
 have h_sum_card:∀ n:ℕ,∑ k∈Finset.Icc 1 n,q2 L k =
     Nat.card {I:qv L // Ideal.absNorm I.1<=n}:=fun n=>by
   have key:=Finset.card_preimage_eq_sum_card_image_eq (f:=fun I:qv L =>
     Ideal.absNorm I.1) (s:=Finset.Icc 1 n) (fun b _=>h_finite b)
   rw [show ((fun I:qv L=>Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
       {I:qv L | Ideal.absNorm I.1<=n} by
     ext ⟨I,hI⟩
     simp only [Set.mem_preimage,Finset.coe_Icc,Set.mem_Icc,Set.mem_ofPred_eq]
     exact ⟨fun h=>h.2,fun h =>
       ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI),h⟩⟩] at key
   exact key.symm
 have h_card_bridge:∀ n:ℕ,
     Nat.card {I:qv L // Ideal.absNorm I.1<=n} =
     Nat.card {I:(Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1:ℕ):ℝ)<=(n:ℝ)} :=
   fun n=>Nat.card_congr
     { toFun:=fun ⟨⟨I,hI⟩,hn⟩ =>
         ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩,by exact_mod_cast hn⟩
       invFun:=fun ⟨⟨I,hI⟩,hn⟩ =>
         ⟨⟨I,mem_nonZeroDivisors_iff_ne_zero.mp hI⟩,by exact_mod_cast hn⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
 refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
   (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
     tendsto_natCast_atTop_atTop).congr' ?_)
 filter_upwards with n
 simp only [Function.comp_apply,Real.rpow_one]
 rw [<- Nat.cast_sum,h_sum_card n,h_card_bridge n]
 push_cast
 rfl
lemma qc5 {s:ℂ} (hs:1 < s.re):Summable fun n:ℕ=>‖(q2 L n:ℂ)*(n:ℂ)^(-s)‖:=by
 classical
 have h_lss:LSeriesSummable (fun n:ℕ=>((q2 L n:ℝ):ℂ)) s :=
   LSeriesSummable_of_sum_norm_bigO_and_nonneg
     (f:=fun n=>(q2 L n:ℝ))
     (qgz L) (fun _=>Nat.cast_nonneg _) zero_le_one
     (by exact_mod_cast hs)
 have h_term_eq:LSeries.term (fun n:ℕ=>((q2 L n:ℝ):ℂ)) s =
     fun n=>(q2 L n:ℂ)*(n:ℂ)^(-s):=by
   funext n
   simp only [LSeries.term]
   split_ifs with hn
   . subst hn
     simp [qeu]
   . simp [Complex.cpow_neg,div_eq_mul_inv]
 exact (h_term_eq ▸ h_lss :
   Summable fun n=>(q2 L n:ℂ)*(n:ℂ)^(-s)).norm
noncomputable def qbo {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι) (ha:a ∉ s):({i // i∈insert a s}->ℕ) ≃ ℕ × ({i // i∈s}->ℕ):=
 ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd
@[simp] private lemma insertPiEquiv_fst {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
 (ha:a ∉ s) (e:{i // i∈insert a s}->ℕ) :
 (qbo a s ha e).1=e ⟨a,Finset.mem_insert_self a s⟩:=rfl
@[simp] private lemma insertPiEquiv_snd {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
 (ha:a ∉ s) (e:{i // i∈insert a s}->ℕ) (i:{i // i∈s}) :
 (qbo a s ha e).2 i=e ⟨i.1,Finset.mem_insert_of_mem i.2⟩:=rfl
lemma qk9 {ι:Type*} [DecidableEq ι] (g:ι->ℂ) (a:ι) (s:Finset ι) (ha:a ∉ s) (e:{i // i∈insert a s}->ℕ):∏ i∈(insert a s).attach,g i.1^e i = g a^(qbo a s ha e).1 * ∏ i∈s.attach,g i.1^(qbo a s ha e).2 i:=by
 rw [insertPiEquiv_fst]
 conv_rhs=>rw [show (∏ i∈s.attach,g i.1^(qbo a s ha e).2 i)
   = ∏ i∈s.attach,g i.1^e ⟨i.1,Finset.mem_insert_of_mem i.2⟩ from
   Finset.prod_congr rfl fun i _=>by rw [insertPiEquiv_snd]]
 rw [Finset.attach_insert,Finset.prod_insert,Finset.prod_image]
 . exact fun x _ y _ h=>Subtype.ext (Subtype.mk.inj h)
 . simpa only [Finset.mem_image,Finset.mem_attach,Subtype.mk.injEq,true_and,
     Subtype.exists,exists_prop,exists_eq_right] using ha
lemma qed {ι:Type*} (g:ι->ℂ) (hg:∀ i,‖g i‖ < 1) (s:Finset ι):(Summable fun e:{i // i∈s}->ℕ=>‖∏ i∈s.attach,g i.1^e i‖) /\ HasSum (fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) (∏ i∈s,(1-g i)⁻¹):=by
 classical
 induction s using Finset.induction with
 | empty =>
   rw [Finset.prod_empty]
   refine ⟨?_,?_⟩
   . have h1:(fun e:{i // i∈(∅:Finset ι)}->ℕ=>‖∏ i∈Finset.attach ∅,g i.1^e i‖)
         = fun _=>(1:ℝ):=by
       funext e
       simp [Finset.attach_empty]
     rw [h1]
     exact (hasSum_unique (fun _:{i // i∈(∅:Finset ι)}->ℕ=>(1:ℝ))).summable
   . have h1:(fun e:{i // i∈(∅:Finset ι)}->ℕ=>∏ i∈Finset.attach ∅,g i.1^e i)
         = fun _=>(1:ℂ):=by
       funext e
       simp [Finset.attach_empty]
     rw [h1]
     exact hasSum_unique (fun _:{i // i∈(∅:Finset ι)}->ℕ=>(1:ℂ))
 | insert a s ha ih =>
   obtain ⟨ihsum,ihhas⟩:=ih
   rw [Finset.prod_insert ha]
   have hgeo:HasSum (fun n:ℕ=>g a^n) (1-g a)⁻¹ :=
     hasSum_geometric_of_norm_lt_one (hg a)
   have hgeosum:Summable (fun n:ℕ=>‖g a^n‖):=by
     simp_rw [norm_pow]
     exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
   have hprodsum:Summable (fun x:ℕ × ({i // i∈s}->ℕ) =>
       g a^x.1*∏ i∈s.attach,g i.1^x.2 i) :=
     summable_mul_of_summable_norm (f:=fun n:ℕ=>g a^n)
       (g:=fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) hgeosum ihsum
   have hHsum:Summable (fun x:ℕ × ({i // i∈s}->ℕ) =>
       ‖g a^x.1*∏ i∈s.attach,g i.1^x.2 i‖) :=
     Summable.mul_norm (f:=fun n:ℕ=>g a^n)
       (g:=fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) hgeosum ihsum
   have hHhas:HasSum (fun x:ℕ × ({i // i∈s}->ℕ) =>
       g a^x.1*∏ i∈s.attach,g i.1^x.2 i) ((1-g a)⁻¹*∏ i∈s,(1-g i)⁻¹) :=
     HasSum.mul (f:=fun n:ℕ=>g a^n)
       (g:=fun e:{i // i∈s}->ℕ=>∏ i∈s.attach,g i.1^e i) hgeo ihhas hprodsum
   refine ⟨?_,?_⟩
   . have heq:(fun e:{i // i∈insert a s}->ℕ=>‖∏ i∈(insert a s).attach,g i.1^e i‖)
         = (fun x:ℕ × ({i // i∈s}->ℕ) =>
             ‖g a^x.1*∏ i∈s.attach,g i.1^x.2 i‖) ∘ qbo a s ha:=by
       funext e
       rw [Function.comp_apply,qk9 g a s ha e]
     rw [heq]
     exact (qbo a s ha).summable_iff.mpr hHsum
   . have heq:(fun e:{i // i∈insert a s}->ℕ=>∏ i∈(insert a s).attach,g i.1^e i)
         = (fun x:ℕ × ({i // i∈s}->ℕ) =>
             g a^x.1*∏ i∈s.attach,g i.1^x.2 i) ∘ qbo a s ha:=by
       funext e
       rw [Function.comp_apply,qk9 g a s ha e]
     rw [heq]
     exact (qbo a s ha).hasSum_iff.mpr hHhas
lemma qn9 {ι:Type*} (S:Finset ι) (m:ι->ℕ) (z:ℂ):(∏ i∈S,(m i:ℂ)^z)=((∏ i∈S,m i:ℕ):ℂ)^z:=by
 classical
 induction S using Finset.induction with
 | empty=>simp
 | insert a s ha ih =>
   rw [Finset.prod_insert ha,Finset.prod_insert ha,ih,Nat.cast_mul,
     Complex.natCast_mul_natCast_cpow]
lemma qbj {s:ℂ} (hs:1 < s.re) (p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}):‖(Ideal.absNorm p_.1:ℂ)^(-s)‖ < 1:=by
 have hne0:Ideal.absNorm p_.1≠0:=fun h=>p_.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
 have hne1:Ideal.absNorm p_.1≠1:=fun h=>p_.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
 have h2:2<=Ideal.absNorm p_.1:=by lia
 rw [Complex.norm_natCast_cpow_of_pos (by lia),Complex.neg_re]
 exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)
lemma qia (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:S->ℕ):Ideal.absNorm (∏ p_∈S.attach,p_.1.1^e p_) = ∏ p_∈S.attach,Ideal.absNorm p_.1.1^e p_:=by
 rw [map_prod]
 exact Finset.prod_congr rfl fun p_ _=>map_pow Ideal.absNorm p_.1.1 (e p_)
lemma qdc {s:ℂ} (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:S->ℕ):(∏ p_∈S.attach,(Ideal.absNorm p_.1.1:ℂ)^(-(e p_:ℂ)*s)) = (Ideal.absNorm (∏ p_∈S.attach,p_.1.1^e p_):ℂ)^(-s):=by
 have hinner:∀ p_∈S.attach,
   (Ideal.absNorm p_.1.1:ℂ)^(-(e p_:ℂ)*s) =
    ((Ideal.absNorm p_.1.1^e p_:ℕ):ℂ)^(-s):=fun p_ _=>by
  rw [Nat.cast_pow,<- Complex.natCast_cpow_natCast_mul]
  ring_nf
 rw [Finset.prod_congr rfl hinner,qn9,qia]
private instance instFiniteAbsNormFiber (n:ℕ):Finite {I:qv L // Ideal.absNorm I.1=n}:=
 Set.Finite.to_subtype <| Set.Finite.of_finite_image (f:=fun I:qv L=>I.1)
  ((Ideal.finite_setOfPred_absNorm_eq (S:=𝓞 L) n).subset (by rintro _ ⟨⟨I,_⟩,rfl,rfl⟩;rfl))
  (fun _ _ _ _=>Subtype.ext)
lemma qkq {M:Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M] [IsTopologicalAddGroup M] (n:ℕ) (g:ℕ->M):(∑' y:{I:qv L // Ideal.absNorm I.1=n},g (Ideal.absNorm y.1.1)) = q2 L n • g n:=
 (tsum_congr fun y:{I:qv L // Ideal.absNorm I.1=n}=>by rw [y.2]).trans
   (tsum_const (g n))
lemma zr {s:ℂ} (hs:1 < s.re):HasSum (fun I:qv L=>(Ideal.absNorm I.1:ℂ)^(-s)) (NumberField.dedekindZeta L s):=by
 classical
 set e:=Equiv.sigmaFiberEquiv (fun I:qv L=>Ideal.absNorm I.1)
 have hval:∀ n:ℕ,(∑' y:{I:qv L // Ideal.absNorm I.1=n},
     (Ideal.absNorm (y.1).1:ℂ)^(-s))=(q2 L n:ℂ)*(n:ℂ)^(-s) :=
   fun n=>by rw [qkq L n fun k=>(k:ℂ)^(-s),nsmul_eq_mul]
 have hnorm:∀ n:ℕ,(∑' y:{I:qv L // Ideal.absNorm I.1=n},
     ‖(Ideal.absNorm (y.1).1:ℂ)^(-s)‖)=‖(q2 L n:ℂ)*(n:ℂ)^(-s)‖ :=
   fun n=>by
     rw [qkq L n fun k=>‖(k:ℂ)^(-s)‖,nsmul_eq_mul,norm_mul,
       Complex.norm_natCast]
 have hsummable:Summable fun I:qv L=>‖(Ideal.absNorm I.1:ℂ)^(-s)‖:=by
   rw [<- e.summable_iff]
   refine (summable_sigma_of_nonneg (fun _=>norm_nonneg _)).mpr ⟨fun _=>Summable.of_finite,?_⟩
   exact (qc5 L hs).congr fun n=>(hnorm n).symm
 have hsummable_sigma:Summable fun p:Σ n,{I:qv L // Ideal.absNorm I.1=n} =>
     (Ideal.absNorm (e p).1:ℂ)^(-s) :=
   (e.summable_iff (f:=fun I:qv L=>(Ideal.absNorm I.1:ℂ)^(-s))).mpr
     hsummable.of_norm
 have hval_sum:(∑' I:qv L,(Ideal.absNorm I.1:ℂ)^(-s))
     = NumberField.dedekindZeta L s:=by
   rw [qdg L hs,
     <- e.tsum_eq (fun I=>(Ideal.absNorm I.1:ℂ)^(-s)),hsummable_sigma.tsum_sigma]
   exact tsum_congr hval
 exact hval_sum ▸ hsummable.of_norm.hasSum
open UniqueFactorizationMonoid in
lemma qi0 (p_ q_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (n:ℕ):factorization (p_.1^n) q_.1=if q_=p_ then n else 0:=by
 rw [factorization_pow,Finsupp.smul_apply,smul_eq_mul,factorization_eq_count,
  normalizedFactors_irreducible (Ideal.prime_of_isPrime p_.2.2 p_.2.1).irreducible,
  normalize_eq,Multiset.count_singleton]
 split_ifs <;> simp_all [Subtype.ext_iff]
open UniqueFactorizationMonoid in
lemma qgo (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}->ℕ) (q_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}):factorization (∏ p_∈S.attach,p_.1.1^e p_.1) q_.1 = ∑ p_∈S.attach,factorization (p_.1.1^e p_.1) q_.1:=by
 classical
 induction S using Finset.induction with
 | empty=>rw [Finset.attach_empty,Finset.prod_empty,Finset.sum_empty,factorization_one,
     Finsupp.coe_zero,Pi.zero_apply]
 | insert a s ha ih =>
   rw [Finset.attach_insert,Finset.prod_insert,Finset.sum_insert,
     factorization_mul (pow_ne_zero _ a.2.2)
       (Finset.prod_ne_zero_iff.mpr (fun p_ _=>pow_ne_zero _ p_.1.2.2)),Finsupp.add_apply,
     Finset.prod_image (fun x _ y _ h=>Subtype.ext (by simpa using h)),
     Finset.sum_image (fun x _ y _ h=>Subtype.ext (by simpa using h)),ih] <;>
   . rw [Finset.mem_image]
     rintro ⟨x,-,hx⟩
     exact ha ((Subtype.mk.inj hx) ▸ x.2)
open UniqueFactorizationMonoid in
lemma qh6 (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}->ℕ) (q_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}):factorization (∏ p_∈S.attach,p_.1.1^e p_.1) q_.1=if q_∈S then e q_ else 0:=by
 classical
 rw [qgo L S e q_]
 simp_rw [qi0 L]
 by_cases hq_:q_∈S
 . rw [if_pos hq_,Finset.sum_eq_single (⟨q_,hq_⟩:{x // x∈S})]
   . rw [if_pos rfl]
   . rintro b _ hb
     rw [if_neg (fun h=>hb (Subtype.ext h.symm))]
   . exact fun h=>absurd (Finset.mem_attach S _) h
 . rw [if_neg hq_,Finset.sum_eq_zero]
   rintro ⟨b,hb⟩ -
   rw [if_neg (fun h:q_=b=>hq_ (h.symm ▸ hb))]
open UniqueFactorizationMonoid in
noncomputable def qkf (a_:qv L):Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}:=
 (normalizedFactors a_.1).toFinset.attach.map
   (⟨fun p:{x // x∈(normalizedFactors a_.1).toFinset}=>(⟨p.1,by
       have hp:=p.2
       rw [Multiset.mem_toFinset] at hp
       exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
         (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
       {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}),
     fun a b h=>Subtype.ext (congrArg
       (fun x:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}=>(x:Ideal (𝓞 L))) h)⟩ :
     {x // x∈(normalizedFactors a_.1).toFinset} ↪ {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥})
open UniqueFactorizationMonoid in
lemma qnq (a_:qv L) (p:Ideal (𝓞 L)) (hp:p∈normalizedFactors a_.1):∃ p_∈qkf L a_,p_.1=p:=by
 refine ⟨⟨p,⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
  (prime_of_normalized_factor p hp).ne_zero⟩⟩,?_,rfl⟩
 rw [qkf,Finset.mem_map]
 exact ⟨⟨p,by rwa [Multiset.mem_toFinset]⟩,Finset.mem_attach _ _,rfl⟩
open UniqueFactorizationMonoid in
lemma qej (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (f:S →₀ ℕ) (q_:S):factorization (∏ p_∈S.attach,p_.1.1^f p_) q_.1.1=f q_:=by
 classical
 have hprod:(∏ p_∈S.attach,p_.1.1^(fun q=>if h:q∈S then f ⟨q,h⟩ else 0) p_.1)
   = ∏ p_∈S.attach,p_.1.1^f p_ :=
  Finset.prod_congr rfl fun p_ _=>by simp only [dif_pos p_.2]
 rw [<- hprod,qh6 L S
  (fun q=>if h:q∈S then f ⟨q,h⟩ else 0) q_.1,if_pos q_.2,dif_pos q_.2]
open UniqueFactorizationMonoid in
lemma qll (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (a_:qv L) (hsupp:∀ p∈normalizedFactors a_.1,∃ p_∈S,p_.1=p):(∏ p_∈S.attach,p_.1.1^(normalizedFactors a_.1).count p_.1.1)=a_.1:=by
 classical
 rw [show (∏ p_∈S.attach,p_.1.1^(normalizedFactors a_.1).count p_.1.1)
   = ∏ p∈S.image (fun p_=>p_.1),p^(normalizedFactors a_.1).count p by
  rw [Finset.prod_image (fun x _ y _ h=>Subtype.ext h),<- Finset.prod_attach S
   (fun p=>p.1^(normalizedFactors a_.1).count p.1)]]
 rw [<- Finset.prod_subset (s₁:=(normalizedFactors a_.1).toFinset)
  (s₂:=S.image (fun p_=>p_.1))
  (fun p hp=>by
   rw [Multiset.mem_toFinset] at hp
   obtain ⟨p_,hp_S,rfl⟩:=hsupp p hp
   exact Finset.mem_image.mpr ⟨p_,hp_S,rfl⟩)
  (fun p _ hp=>by
   rw [Multiset.mem_toFinset] at hp
   rw [Multiset.count_eq_zero_of_notMem hp,pow_zero])]
 conv_rhs=>rw [<- finprod_pow_count_eq_of_subsingleton_units a_.2]
 exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
  intro p hp
  simp only [Function.mem_mulSupport] at hp
  rw [Finset.mem_coe,Multiset.mem_toFinset]
  by_contra hc
  rw [Multiset.count_eq_zero_of_notMem hc,pow_zero] at hp
  exact hp rfl)).symm
omit [NumberField L] in
lemma qml (w:Ideal (𝓞 L)->ℂ) (qol:w ⊤=1) (hw_mul:∀ {a_ b_:Ideal (𝓞 L)},a_≠⊥->b_≠⊥->w (a_*b_)=w a_*w b_) (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (e:S->ℕ):w (∏ p_∈S.attach,p_.1.1^e p_)=∏ p_∈S.attach,(w p_.1.1)^e p_:=by
 classical
 have wpow:∀ (p_:Ideal (𝓞 L)) (_:p_≠⊥) (k:ℕ),w (p_^k)=(w p_)^k:=by
   intro p_ hp_ k
   induction k with
   | zero=>simpa using qol
   | succ n ih=>rw [pow_succ,hw_mul (pow_ne_zero _ hp_) hp_,ih,pow_succ]
 have key:∀ T:Finset S,w (∏ p_∈T,p_.1.1^e p_)=∏ p_∈T,(w p_.1.1)^e p_:=by
   intro T
   induction T using Finset.induction with
   | empty=>simpa using qol
   | insert a t ha ih =>
     rw [Finset.prod_insert ha,Finset.prod_insert ha,
       hw_mul (pow_ne_zero _ a.1.2.2)
         (Finset.prod_ne_zero_iff.mpr (fun p_ _=>pow_ne_zero _ p_.1.2.2)),
       wpow a.1.1 a.1.2.2,ih]
 exact key S.attach
lemma qgf {s:ℂ} (hs:1 < s.re) (w:Ideal (𝓞 L)->ℂ) (qol:w ⊤=1) (hw_mul:∀ {a_ b_:Ideal (𝓞 L)},a_≠⊥->b_≠⊥->w (a_*b_)=w a_*w b_) (hw_norm:∀ a_,‖w a_‖<=1) (S:Finset {p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}) (idealOfExp:(S →₀ ℕ)->qv L) (hidealOfExp:∀ e:S →₀ ℕ, (idealOfExp e).1=∏ p_∈S.attach,p_.1.1^e p_) (hinj:Function.Injective idealOfExp):(∏ p_∈S,(1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹) = ∑' a_:Set.range idealOfExp, w a_.1.1*(Ideal.absNorm a_.1.1:ℂ)^(-s):=by
 classical
 have hg:∀ p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥},
     ‖w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s)‖ < 1:=fun p_ =>
   ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
     (qbj L hs p_)
 have hHS:=(qed
   (fun p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥} =>
     w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s)) hg S).2
 have hsummand:∀ e:S →₀ ℕ,
     (∏ p_∈S.attach,(w p_.1.1*(Ideal.absNorm p_.1.1:ℂ)^(-s))^e p_)
       = w (idealOfExp e).1*(Ideal.absNorm (idealOfExp e).1:ℂ)^(-s):=fun e=>by
   simp_rw [mul_pow]
   rw [Finset.prod_mul_distrib,
     show (∏ p_∈S.attach,((Ideal.absNorm p_.1.1:ℂ)^(-s))^e p_)
       = ∏ p_∈S.attach,(Ideal.absNorm p_.1.1:ℂ)^(-(e p_:ℂ)*s) from
     Finset.prod_congr rfl fun p_ _=>by
       rw [<- Complex.cpow_nat_mul]
       ring_nf,
     qdc L S (fun p_=>e p_),
     <- qml L w qol hw_mul S (fun p_=>e p_),hidealOfExp e]
 have hHS':HasSum
     (fun e:S →₀ ℕ=>w (idealOfExp e).1*(Ideal.absNorm (idealOfExp e).1:ℂ)^(-s))
     (∏ p_∈S,(1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹):=by
   have hbase:=(Finsupp.equivFunOnFinite (α:=S) (M:=ℕ)).hasSum_iff.mpr hHS
   refine hbase.congr_fun fun e=>?_
   simp only [Function.comp_apply,Finsupp.equivFunOnFinite_apply]
   exact (hsummand e).symm
 rw [<- hHS'.tsum_eq]
 exact (tsum_range
   (fun a_:qv L=>w a_.1*(Ideal.absNorm a_.1:ℂ)^(-s)) hinj).symm
open UniqueFactorizationMonoid in
lemma qid {s:ℂ} (hs:1 < s.re) (w:Ideal (𝓞 L)->ℂ) (qol:w ⊤=1) (hw_mul:∀ {a_ b_:Ideal (𝓞 L)},a_≠⊥->b_≠⊥->w (a_*b_)=w a_*w b_) (hw_norm:∀ a_,‖w a_‖<=1):(∏' p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}, (1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹) = ∑' a_:qv L,w a_.1*(Ideal.absNorm a_.1:ℂ)^(-s):=by
 classical
 set P:={p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}
 set Dw:qv L->ℂ:=fun a_=>w a_.1*(Ideal.absNorm a_.1:ℂ)^(-s) with hDw
 set idealOfExp:(S:Finset P)->(S →₀ ℕ)->qv L :=
   fun S e=>⟨∏ p_∈S.attach,p_.1.1^e p_,
     Finset.prod_ne_zero_iff.mpr (fun p_ _=>pow_ne_zero _ p_.1.2.2)⟩ with hidealOfExp
 have hnormD:Summable fun a_:qv L=>‖Dw a_‖:=by
   refine ((zr L hs).summable.norm).of_nonneg_of_le
     (fun _=>norm_nonneg _) (fun a_=>?_)
   rw [hDw]
   exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
 have hinj:∀ S:Finset P,Function.Injective (idealOfExp S):=by
   intro S e e' h
   rw [hidealOfExp,Subtype.mk.injEq] at h
   ext q_
   rw [<- qej L S e q_,<- qej L S e' q_,h]
 have hmem:∀ (S:Finset P) (a_:qv L),
     (∀ p∈normalizedFactors a_.1,∃ p_∈S,p_.1=p) →
     a_∈Set.range (idealOfExp S):=by
   intro S a_ hsupp
   refine ⟨Finsupp.onFinset S.attach
     (fun p_=>(normalizedFactors a_.1).count p_.1.1) (by simp),?_⟩
   rw [hidealOfExp,Subtype.ext_iff]
   simpa only [Finsupp.onFinset_apply] using qll L S a_ hsupp
 have hpartial:∀ S:Finset P,
     (∏ p_∈S,(1-w p_.1*(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹)
       = ∑' a_:Set.range (idealOfExp S),Dw a_.1:=by
   intro S
   exact qgf L hs w qol hw_mul hw_norm S (idealOfExp S)
     (fun e=>rfl) (hinj S)
 refine HasProd.tprod_eq ?_
 rw [HasProd,SummationFilter.unconditional,Metric.tendsto_atTop]
 intro ε hε
 obtain ⟨F,hF⟩:=((tendsto_tsum_compl_atTop_zero (fun a_=>‖Dw a_‖)).eventually
   (gt_mem_nhds hε)).exists
 refine ⟨F.biUnion (qkf L),fun S hS=>?_⟩
 have hF_sub:∀ a_∈F,a_∈Set.range (idealOfExp S):=by
   intro a_ ha_F
   refine hmem S a_ fun p hp=>?_
   obtain ⟨p_,hp_,rfl⟩:=qnq L a_ p hp
   exact ⟨p_,hS (Finset.mem_biUnion.mpr ⟨a_,ha_F,hp_⟩),rfl⟩
 rw [dist_eq_norm,hpartial S]
 have hsplit:∑' a_:qv L,Dw a_ =
     (∑' a_:Set.range (idealOfExp S),Dw a_.1) +
       ∑' a_:↥(Set.range (idealOfExp S))ᶜ,Dw a_.1 :=
   (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
 rw [hsplit,sub_add_cancel_left,norm_neg]
 refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
 refine lt_of_le_of_lt ?_ hF
 refine (hnormD.subtype _).tsum_le_tsum_of_inj
   (fun a_:↥(Set.range (idealOfExp S))ᶜ =>
     (⟨a_.1,fun h=>a_.2 (hF_sub a_.1 h)⟩:{x // x ∉ F}))
   (fun x y h=>Subtype.ext (congrArg (fun z:{x // x ∉ F}=>(z:qv L)) h))
   (fun _ _=>norm_nonneg _) (fun _=>le_rfl) (hnormD.subtype _)
open UniqueFactorizationMonoid in
lemma qar {s:ℂ} (hs:1 < s.re):NumberField.dedekindZeta L s = ∏' p_:{p_:Ideal (𝓞 L) // p_.IsPrime/\p_≠⊥}, (1-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹:=by
 have hw:=qid L hs (fun _=>1) (by simp) (by simp) (by simp)
 simp only [one_mul] at hw
 exact (hw.trans (zr L hs).tsum_eq).symm
end E0
end C0
namespace L0
open NumberField Complex
open scoped Topology
abbrev q8 (K:Type*) [Field K] [NumberField K] :=
 {P:Ideal (𝓞 K) // P.IsPrime/\P≠⊥}
lemma qbk (K:Type*) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re):Summable (fun P:q8 K =>
     -log (1-(Ideal.absNorm P.1:ℂ)^(-s))):=by
 let inc (P:q8 K):C0.qv K:=⟨P.val,P.property.2⟩
 have hi:Function.Injective inc:=fun _ _ h=>Subtype.ext (congrArg (fun J:C0.qv K=>J.val) h)
 exact ((C0.zr K hs).summable.comp_injective hi).clog_one_sub.neg
lemma zb (K:Type*) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re):dedekindZeta K s =
     exp (∑' P:q8 K,-log (1-(Ideal.absNorm P.1:ℂ)^(-s))):=by
 have hn (P:q8 K):1-(Ideal.absNorm P.1:ℂ)^(-s)≠0:=by
   intro h
   have hh:=C0.qbj K hs P
   rw [<- sub_eq_zero.mp h,norm_one] at hh
   exact hh.false
 have H:=(qbk K hs).hasSum.cexp.tprod_eq
 simpa only [C0.qar K hs,
   Function.comp_apply,exp_neg,exp_log (hn _)] using H
lemma qfp (K:Type*) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re):dedekindZeta K s≠0:=by
 rw [zb K hs]
 exact exp_ne_zero _
lemma qlq (K:Type*) [Field K] [NumberField K] (σ t:ℝ) (hσ:1 < σ):1<=‖dedekindZeta K σ^3*dedekindZeta K (σ+I*t)^4 * dedekindZeta K (σ+2*I*t)‖:=by
 let n (P:q8 K):=Ideal.absNorm P.val
 let a (P:q8 K):=(n P:ℝ)^(-σ)
 let z (P:q8 K):=(n P:ℂ)^(-(I*t))
 have hn (P:q8 K):n P≠0:=fun h=>P.property.2 (Ideal.absNorm_eq_zero_iff.mp h)
 have ha₀ (P:q8 K):0<=a P:=Real.rpow_nonneg (Nat.cast_nonneg _) _
 have hA (P:q8 K):(a P:ℂ)=(n P:ℂ)^(-(σ:ℂ)):=by
  simp only [a,ofReal_cpow (Nat.cast_nonneg _),ofReal_neg,ofReal_natCast]
 have hB (P:q8 K):(a P:ℂ)*z P=(n P:ℂ)^(-(σ+I*t)):=by
  rw [hA,neg_add,cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P))]
 have hC (P:q8 K):(a P:ℂ)*z P^2=(n P:ℂ)^(-(σ+2*I*t)):=by
  rw [hA,neg_add,cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P)),
   show -(2*I*t)=(2:ℕ)*-(I*t) by ring,cpow_nat_mul]
 have ha₁ (P:q8 K):a P < 1:=by
  rw [<- Complex.norm_of_nonneg (ha₀ P),hA]
  exact C0.qbj K hσ P
 have hz (P:q8 K):‖z P‖=1:=by
  change ‖(n P:ℂ)^(-(I*t))‖=1
  rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hn P))]
  simp
 have hs₁:1 < ((σ:ℂ)+I*t).re:=by simpa using hσ
 have hs₂:1 < ((σ:ℂ)+2*I*t).re:=by simpa [mul_re] using hσ
 rw [zb K hσ,zb K hs₁,
  zb K hs₂]
 have hh:=qkd a z ha₀ ha₁ hz
  (by simpa only [hA,n] using qbk K (s:=(σ:ℂ)) hσ)
  (by simpa only [hB,n] using qbk K hs₁)
  (by simpa only [hC,n] using qbk K hs₂)
 simp only [hB,hC] at hh
 simpa only [hA,n] using hh
end L0
namespace D0
open MeasureTheory Complex NumberField
open scoped ENNReal NNReal
variable (K:Type*) [Field K] [NumberField K]
lemma v9 {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:Ideal.absNorm p_.1≠0:=
 fun h=>p_.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
lemma qk6 {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:Ideal.absNorm p_.1≠1:=
 fun h=>p_.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
lemma qag {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:2<=Ideal.absNorm p_.1:=by
 have h0:Ideal.absNorm p_.1≠0:=v9 K
 have h1:Ideal.absNorm p_.1≠1:=qk6 K
 omega
lemma zl {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}}:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
 exact_mod_cast qag (K:=K) (p_:=p_)
lemma qc9 {p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}} {σ:ℝ} (hσ:1 < σ):2*(Ideal.absNorm p_.1:ℝ)^(-σ) < 1:=by
 have hN2:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=zl K
 have hmono:2*(Ideal.absNorm p_.1:ℝ)^(-σ)<=2*(2:ℝ)^(-σ):=by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Real.rpow_neg (by linarith),Real.rpow_neg (by norm_num)]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
   (Real.rpow_pos_of_pos (by norm_num) _)).mpr
    (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
 have h2s:(2:ℝ)*(2:ℝ)^(-σ) < 1:=by
  have hs2:(2:ℝ)^(-σ) < (2:ℝ)^(-(1:ℝ)) :=
   Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_neg_one] at hs2
  norm_num at hs2
  linarith
 linarith
lemma qfy {σ:ℝ} (hσ:1 < σ):Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} => (Ideal.absNorm p_.1:ℝ)^(-σ)):=by
 have hσsum:Summable (fun I:C0.qv K =>
     (Ideal.absNorm I.1:ℝ)^(-σ)):=by
   have h1:=(C0.zr K
     (s:=((σ:ℝ):ℂ)) (by simpa using hσ)).summable
   have h1':Summable (fun I:C0.qv K =>
       (((Ideal.absNorm I.1:ℝ)^(-σ):ℝ):ℂ)):=by
     refine h1.congr (fun I=>?_)
     rw [show ((Ideal.absNorm I.1:ℕ):ℂ)=(((Ideal.absNorm I.1:ℝ)):ℂ) by
         push_cast;ring,
       show -(((σ:ℝ)):ℂ)=(((-σ:ℝ)):ℂ) by push_cast;ring,
       <- Complex.ofReal_cpow (Nat.cast_nonneg _)]
   exact Complex.summable_ofReal.mp h1'
 have hinj:Function.Injective
     (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
       (⟨p_.1,p_.2.2⟩:C0.qv K)):=by
   intro p_ q_ h
   have h':(⟨p_.1,p_.2.2⟩:C0.qv K)=⟨q_.1,q_.2.2⟩:=h
   exact Subtype.ext (Subtype.mk_eq_mk.mp h')
 exact (hσsum.comp_injective hinj).congr (fun p_=>rfl)
lemma qdv {σ:ℝ} (hσ:1 < σ):Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} => Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-σ)):=by
 set δ:ℝ:=(σ - 1)/2 with hδ
 have hδpos:0 < δ:=by rw [hδ];linarith
 have hexp:1 < σ - δ:=by rw [hδ];linarith
 refine Summable.of_nonneg_of_le (fun p_=>?_) (fun p_=>?_)
   ((qfy K hexp).mul_left (1/δ))
 . have hN:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (v9 K)
   have:=Real.log_nonneg hN
   positivity
 . have hN:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (v9 K)
   have hNpos:(0:ℝ) < (Ideal.absNorm p_.1:ℝ):=by linarith
   have hlog:Real.log (Ideal.absNorm p_.1)<=(Ideal.absNorm p_.1:ℝ)^δ/δ:=by
     have h1:Real.log ((Ideal.absNorm p_.1:ℝ)^δ)
         <= (Ideal.absNorm p_.1:ℝ)^δ - 1 :=
       Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
     rw [Real.log_rpow hNpos] at h1
     refine (le_div_iff₀ hδpos).mpr ?_
     have h3:(0:ℝ)<=(Ideal.absNorm p_.1:ℝ)^δ:=(Real.rpow_pos_of_pos hNpos δ).le
     nlinarith
   calc Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-σ)
       <= ((Ideal.absNorm p_.1:ℝ)^δ/δ)*(Ideal.absNorm p_.1:ℝ)^(-σ) :=
         mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hNpos.le _)
     _=(1/δ)*((Ideal.absNorm p_.1:ℝ)^δ*(Ideal.absNorm p_.1:ℝ)^(-σ)):=by
         ring
     _=(1/δ)*(Ideal.absNorm p_.1:ℝ)^(-(σ - δ)):=by
         rw [<- Real.rpow_add hNpos,show δ+-σ=-(σ - δ) by ring]
lemma qlz {c:ℂ} (hc:c≠0) (z:ℂ):logDeriv (fun w=>(1-c^(-w))⁻¹) z = -(Complex.log c*c^(-z)/(1-c^(-z))):=by
 have hinner_deriv:HasDerivAt (fun w:ℂ=>1-c^(-w))
   (Complex.log c*c^(-z)) z:=by
  have h1:HasDerivAt (fun w:ℂ=>-w) (-1:ℂ) z:=(hasDerivAt_id z).neg
  have h2:=h1.const_cpow (c:=c) (Or.inl hc)
  have h3:=h2.const_sub 1
  rw [show -(c^(-z)*Complex.log c*(-1))=Complex.log c*c^(-z) by ring] at h3
  exact h3
 have hinner_diff:DifferentiableAt ℂ (fun w:ℂ=>1-c^(-w)) z :=
  hinner_deriv.differentiableAt
 have hfun:(fun w:ℂ=>(1-c^(-w))⁻¹)
   = fun w:ℂ=>(fun v:ℂ=>1-c^(-v)) w^(-1:ℤ):=by
  funext w
  rw [zpow_neg_one]
 rw [hfun,logDeriv_fun_zpow hinner_diff]
 have hld:logDeriv (fun w:ℂ=>1-c^(-w)) z
   = Complex.log c*c^(-z)/(1-c^(-z)):=by
  rw [logDeriv_apply,hinner_deriv.deriv]
 rw [hld]
 push_cast
 ring
lemma qju {S:Set ℂ} (hS:IsCompact S) (hne:S.Nonempty) (hsub:S⊆{z:ℂ | 1 < z.re}):∃ σ₀:ℝ,1 < σ₀/\∀ x∈S,σ₀<=x.re:=by
 obtain ⟨z₀,hz₀S,hz₀min⟩:=hS.exists_isMinOn hne
  (Complex.continuous_re.continuousOn)
 exact ⟨z₀.re,hsub hz₀S,fun x hx=>hz₀min hx⟩
lemma qi4 (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) {x:ℂ} {σ₀:ℝ} (h1:1 < σ₀) (h2:σ₀<=x.re):‖(1-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹ - 1‖ <= 2*(Ideal.absNorm p_.1:ℝ)^(-σ₀):=by
 have hne0:Ideal.absNorm p_.1≠0:=v9 K
 have hN2:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=zl K
 have hnorm:‖(Ideal.absNorm p_.1:ℂ)^(-x)‖=(Ideal.absNorm p_.1:ℝ)^(-x.re):=by
   rw [Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
 have hle:‖(Ideal.absNorm p_.1:ℂ)^(-x)‖<=(Ideal.absNorm p_.1:ℝ)^(-σ₀):=by
   rw [hnorm]
   exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
 have hhalf:‖(Ideal.absNorm p_.1:ℂ)^(-x)‖<=1/2:=by
   refine le_trans hle ?_
   have hstep1:(Ideal.absNorm p_.1:ℝ)^(-σ₀)<=(2:ℝ)^(-σ₀):=by
     rw [Real.rpow_neg (by linarith),Real.rpow_neg (by norm_num)]
     refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
       (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
     exact Real.rpow_le_rpow (by norm_num) hN2 (by linarith)
   have hstep2:(2:ℝ)^(-σ₀)<=(2:ℝ)^(-(1:ℝ)) :=
     Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
   have hstep3:(2:ℝ)^(-(1:ℝ))=1/2:=by
     rw [Real.rpow_neg_one]
     norm_num
   calc (Ideal.absNorm p_.1:ℝ)^(-σ₀)<=(2:ℝ)^(-σ₀):=hstep1
     _<=(2:ℝ)^(-(1:ℝ)):=hstep2
     _=1/2:=hstep3
 set w:ℂ:=(Ideal.absNorm p_.1:ℂ)^(-x) with hwdef
 have hfac_ne:(1:ℂ)-w≠0:=by
   intro h0
   have h1':w=1:=by linear_combination -h0
   rw [h1'] at hhalf
   norm_num at hhalf
 have hid:(1-w)⁻¹ - 1=w*(1-w)⁻¹:=by
   field_simp
   ring
 rw [hid,norm_mul]
 have hlow:(1:ℝ)/2<=‖1-w‖:=by
   have h1':‖(1:ℂ)‖ - ‖w‖<=‖1-w‖:=norm_sub_norm_le _ _
   rw [norm_one] at h1'
   linarith
 have hinv:‖(1-w)⁻¹‖<=2:=by
   rw [norm_inv]
   rw [show (2:ℝ)=(1/2)⁻¹ by norm_num]
   refine (inv_le_inv₀ ?_ (by norm_num)).mpr hlow
   linarith
 calc ‖w‖*‖(1-w)⁻¹‖<=(Ideal.absNorm p_.1:ℝ)^(-σ₀)*2 :=
       mul_le_mul hle hinv (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
   _=2*(Ideal.absNorm p_.1:ℝ)^(-σ₀):=by ring
lemma qc6 :
   MultipliableLocallyUniformlyOn
     (fun (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (z:ℂ) =>
       (1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹)
     {z:ℂ | 1 < z.re}:=by
 have hfun:(fun (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (z:ℂ) =>
     (1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹)
     = fun p_ z=>1+((1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹ - 1):=by
   funext p_ z
   ring
 rw [hfun]
 refine ⟨fun z=>∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
   (1+((1-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹ - 1)),?_⟩
 refine hasProdLocallyUniformlyOn_of_forall_compact
   (isOpen_lt continuous_const Complex.continuous_re) ?_
 intro S hsub hcS
 rcases S.eq_empty_or_nonempty with hN | hN
 . simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn,hN] using tendstoUniformlyOn_empty
 obtain ⟨σ₀,hσ₀,hσ₀min⟩:=qju hcS hN hsub
 have hnonvan:∀ (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}),∀ x∈S,
     (1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x)≠0:=by
   intro p_ x hx h0
   have hb:=qi4 K p_ hσ₀ (hσ₀min x hx)
   rw [h0] at hb
   simp only [inv_zero,zero_sub,norm_neg,norm_one] at hb
   linarith [qc9 K (p_:=p_) hσ₀]
 have hsum_u:Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
     2*(Ideal.absNorm p_.1:ℝ)^(-σ₀)) :=
   (qfy K hσ₀).mul_left 2
 refine hsum_u.hasProdUniformlyOn_one_add hcS ?_ ?_
 . refine Filter.Eventually.of_forall (fun p_ x hx=>?_)
   exact qi4 K p_ hσ₀ (hσ₀min x hx)
 . intro p_
   refine ContinuousOn.sub ?_ continuousOn_const
   refine ContinuousOn.inv₀ ?_ (fun x hx=>hnonvan p_ x hx)
   refine ContinuousOn.sub continuousOn_const ?_
   refine Continuous.continuousOn ?_
   refine Continuous.const_cpow continuous_neg ?_
   left
   intro h0
   have hne0:Ideal.absNorm p_.1≠0:=v9 K
   rw [show ((Ideal.absNorm p_.1:ℕ):ℂ)=0<->Ideal.absNorm p_.1=0 from
     Nat.cast_eq_zero] at h0
   exact hne0 h0
lemma qiw (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) {x:ℂ} (hx:1 < x.re):(1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x)≠0:=by
 intro h0
 have hb:=qi4 K p_ hx (le_refl x.re)
 rw [h0] at hb
 simp only [inv_zero,zero_sub,norm_neg,norm_one] at hb
 linarith [qc9 K (p_:=p_) hx]
lemma ql7 (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) {x:ℂ} (hx:1 < x.re):‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹‖<=2:=by
 have hb:=qi4 K p_ hx (le_refl x.re)
 have hsmall:2*(Ideal.absNorm p_.1:ℝ)^(-x.re)<=1 :=
   (qc9 K (p_:=p_) hx).le
 calc ‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹‖
     <= ‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-x))⁻¹ - 1‖+‖(1:ℂ)‖ :=
       norm_le_norm_sub_add _ _
   _<=2*(Ideal.absNorm p_.1:ℝ)^(-x.re)+1:=by
       rw [norm_one]
       linarith [hb]
   _<=2:=by linarith
lemma qgi {s:ℂ} (hs:1 < s.re):-(logDeriv (NumberField.dedekindZeta K) s) = ∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}, Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s) / (1-(Ideal.absNorm p_.1:ℂ)^(-s)):=by
 have hUo:IsOpen {z:ℂ | 1 < z.re}:=isOpen_lt continuous_const Complex.continuous_re
 have hsU:s∈{z:ℂ | 1 < z.re}:=hs
 have hNcast:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ((Ideal.absNorm p_.1:ℕ):ℂ)≠0:=by
   intro p_ h0
   have hne0:Ideal.absNorm p_.1≠0:=v9 K
   exact hne0 (Nat.cast_eq_zero.mp h0)
 have hf_ne:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹≠0 :=
   fun p_=>inv_ne_zero (qiw K p_ hs)
 have hd:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     DifferentiableOn ℂ (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹)
       {z:ℂ | 1 < z.re}:=by
   intro p_ z hz
   refine DifferentiableAt.differentiableWithinAt ?_
   refine DifferentiableAt.inv ?_ (qiw K p_ hz)
   refine DifferentiableAt.const_sub ?_ 1
   exact (differentiable_neg.differentiableAt).const_cpow (Or.inl (hNcast p_))
 have hclosed_bound:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ‖-(Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
       / (1-(Ideal.absNorm p_.1:ℂ)^(-s)))‖
     <= 2*(Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)):=by
   intro p_
   have hne0:Ideal.absNorm p_.1≠0:=v9 K
   have hN1:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
   have hlogeq:‖Complex.log (Ideal.absNorm p_.1:ℂ)‖=Real.log (Ideal.absNorm p_.1):=by
     rw [show ((Ideal.absNorm p_.1:ℕ):ℂ)=(((Ideal.absNorm p_.1:ℝ)):ℂ) by
         push_cast;ring,
       <- Complex.ofReal_log (by linarith),Complex.norm_real,Real.norm_eq_abs,
       abs_of_nonneg (Real.log_nonneg hN1)]
   have hweq:‖(Ideal.absNorm p_.1:ℂ)^(-s)‖=(Ideal.absNorm p_.1:ℝ)^(-s.re):=by
     rw [Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
   rw [norm_neg,norm_div,norm_mul,hlogeq,hweq]
   rw [div_eq_mul_inv,<- norm_inv]
   calc Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)
       * ‖((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹‖
       <= Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)*2:=by
         refine mul_le_mul_of_nonneg_left (ql7 K p_ hs) ?_
         have:=Real.log_nonneg hN1
         positivity
     _=2*(Real.log (Ideal.absNorm p_.1)*(Ideal.absNorm p_.1:ℝ)^(-s.re)):=by
         ring
 have hclosed_sum:Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
     -(Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
       / (1-(Ideal.absNorm p_.1:ℂ)^(-s)))):=by
   refine Summable.of_norm_bounded ?_ hclosed_bound
   exact (qdv K hs).mul_left 2
 have hld_eq:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s
       = -(Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
           / (1-(Ideal.absNorm p_.1:ℂ)^(-s))) :=
   fun p_=>qlz (hNcast p_) s
 have hm:Summable (fun p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} =>
     logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s) :=
   hclosed_sum.congr (fun p_=>(hld_eq p_).symm)
 have hnez:(∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-s))⁻¹)≠0:=by
   rw [<- C0.qar K hs]
   exact L0.qfp K hs
 have hkey:=logDeriv_tprod_eq_tsum hUo hsU hf_ne hd hm
   (qc6 K) hnez
 have hev:NumberField.dedekindZeta K =ᶠ[nhds s]
     (fun z=>∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
       ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹):=by
   filter_upwards [hUo.mem_nhds hsU] with z hz
   exact C0.qar K hz
 have hζld:logDeriv (NumberField.dedekindZeta K) s
     = logDeriv (fun z=>∏' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         ((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s:=by
   rw [logDeriv_apply,logDeriv_apply,hev.deriv_eq,hev.eq_of_nhds]
 calc -(logDeriv (NumberField.dedekindZeta K) s)
     = -(∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s):=by
       rw [hζld,hkey]
   _=∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         -(logDeriv (fun z=>((1:ℂ)-(Ideal.absNorm p_.1:ℂ)^(-z))⁻¹) s) :=
       tsum_neg.symm
   _=∑' p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
         Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
           / (1-(Ideal.absNorm p_.1:ℂ)^(-s)):=by
       refine tsum_congr (fun p_=>?_)
       rw [hld_eq p_,neg_neg]
lemma qcl {σ:ℝ} (hσ:1 < σ):Summable (fun pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ => Real.log (Ideal.absNorm pk.1.1) * (Ideal.absNorm pk.1.1:ℝ)^(-(((pk.2+1:ℕ)):ℝ)*σ)):=by
 have hfacts:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     (2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=fun p_=>zl K
 have hr:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     (0:ℝ)<=(Ideal.absNorm p_.1:ℝ)^(-σ)/\(Ideal.absNorm p_.1:ℝ)^(-σ) < 1:=by
   intro p_
   constructor
   . positivity
   . rw [Real.rpow_neg (by linarith [hfacts p_]),inv_lt_one_iff₀]
     right
     exact Real.one_lt_rpow_iff_of_pos (by linarith [hfacts p_]) |>.mpr
       (Or.inl ⟨by linarith [hfacts p_],by linarith⟩)
 have hnn:∀ pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ,
     0<=Real.log (Ideal.absNorm pk.1.1)
       * (Ideal.absNorm pk.1.1:ℝ)^(-(((pk.2+1:ℕ)):ℝ)*σ):=by
   intro pk
   have h1:(1:ℝ)<=(Ideal.absNorm pk.1.1:ℝ):=by linarith [hfacts pk.1]
   have:=Real.log_nonneg h1
   positivity
 have hexp:∀ (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (k:ℕ),
     (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ)
       = ((Ideal.absNorm p_.1:ℝ)^(-σ))^(k+1):=by
   intro p_ k
   rw [<- Real.rpow_natCast ((Ideal.absNorm p_.1:ℝ)^(-σ)) (k+1),
     <- Real.rpow_mul (by linarith [hfacts p_])]
   congr 1
   push_cast
   ring
 refine (summable_prod_of_nonneg hnn).mpr ⟨?_,?_⟩
 . intro p_
   exact (((summable_geometric_of_lt_one (hr p_).1 (hr p_).2).mul_left
       ((Ideal.absNorm p_.1:ℝ)^(-σ))).mul_left (Real.log (Ideal.absNorm p_.1))).congr
     (fun k=>by rw [hexp p_ k,pow_succ'])
 . -- the p_-sums are dominated by a constant multiple of log(Np_)·Np_^{-σ}
   have hval:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
       (∑' k:ℕ,Real.log (Ideal.absNorm p_.1)
         * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ))
       <= (1-(2:ℝ)^(-σ))⁻¹*(Real.log (Ideal.absNorm p_.1)
           * (Ideal.absNorm p_.1:ℝ)^(-σ)):=by
     intro p_
     have h2σ:(2:ℝ)^(-σ) < 1:=by
       rw [Real.rpow_neg (by norm_num),inv_lt_one_iff₀]
       right
       exact Real.one_lt_rpow_iff_of_pos (by norm_num) |>.mpr
         (Or.inl ⟨by norm_num,by linarith⟩)
     have hmono:(Ideal.absNorm p_.1:ℝ)^(-σ)<=(2:ℝ)^(-σ):=by
       rw [Real.rpow_neg (by linarith [hfacts p_]),Real.rpow_neg (by norm_num)]
       refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [hfacts p_]) _)
         (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
       exact Real.rpow_le_rpow (by norm_num) (hfacts p_) (by linarith)
     have hsum:(∑' k:ℕ,Real.log (Ideal.absNorm p_.1)
         * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ))
         = Real.log (Ideal.absNorm p_.1)*((Ideal.absNorm p_.1:ℝ)^(-σ)
           * (1-(Ideal.absNorm p_.1:ℝ)^(-σ))⁻¹):=by
       rw [show (fun k:ℕ=>Real.log (Ideal.absNorm p_.1)
           * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*σ))
           = fun k:ℕ=>Real.log (Ideal.absNorm p_.1)
             * ((Ideal.absNorm p_.1:ℝ)^(-σ)
               * ((Ideal.absNorm p_.1:ℝ)^(-σ))^k) from
         funext (fun k=>by rw [hexp p_ k,pow_succ'])]
       rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one (hr p_).1 (hr p_).2]
     rw [hsum]
     have hlognn:0<=Real.log (Ideal.absNorm p_.1) :=
       Real.log_nonneg (by linarith [hfacts p_])
     have hinv:(1-(Ideal.absNorm p_.1:ℝ)^(-σ))⁻¹<=(1-(2:ℝ)^(-σ))⁻¹:=by
       refine (inv_le_inv₀ (by linarith [(hr p_).2]) (by linarith [h2σ,hmono])).mpr ?_
       linarith
     calc Real.log (Ideal.absNorm p_.1)*((Ideal.absNorm p_.1:ℝ)^(-σ)
           * (1-(Ideal.absNorm p_.1:ℝ)^(-σ))⁻¹)
         <= Real.log (Ideal.absNorm p_.1)*((Ideal.absNorm p_.1:ℝ)^(-σ)
           * (1-(2:ℝ)^(-σ))⁻¹):=by
           refine mul_le_mul_of_nonneg_left ?_ hlognn
           refine mul_le_mul_of_nonneg_left hinv (by positivity)
       _=(1-(2:ℝ)^(-σ))⁻¹*(Real.log (Ideal.absNorm p_.1)
           * (Ideal.absNorm p_.1:ℝ)^(-σ)):=by ring
   refine Summable.of_nonneg_of_le (fun p_=>?_) hval
     ((qdv K hσ).mul_left _)
   exact tsum_nonneg (fun k=>hnn (p_,k))
lemma qcu (s:ℂ) (hs:1 < s.re):Summable (fun pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ => Complex.log (Ideal.absNorm pk.1.1:ℂ) * (Ideal.absNorm pk.1.1:ℂ)^(-(((pk.2+1:ℕ)):ℂ)*s)):=by
 have hfacts:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     2<=Ideal.absNorm p_.1:=fun p_=>qag K
 have hnorm:∀ (p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥}) (k:ℕ),
     ‖Complex.log (Ideal.absNorm p_.1:ℂ)
       * (Ideal.absNorm p_.1:ℂ)^(-(((k+1:ℕ)):ℂ)*s)‖
     = Real.log (Ideal.absNorm p_.1)
       * (Ideal.absNorm p_.1:ℝ)^(-(((k+1:ℕ)):ℝ)*s.re):=by
   intro p_ k
   have h2:=hfacts p_
   have hN1:(1:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by
     exact_mod_cast (by omega:1<=Ideal.absNorm p_.1)
   have hlogeq:‖Complex.log (Ideal.absNorm p_.1:ℂ)‖=Real.log (Ideal.absNorm p_.1):=by
     rw [show ((Ideal.absNorm p_.1:ℕ):ℂ)=(((Ideal.absNorm p_.1:ℝ)):ℂ) by
         push_cast;ring,
       <- Complex.ofReal_log (by linarith),Complex.norm_real,Real.norm_eq_abs,
       abs_of_nonneg (Real.log_nonneg hN1)]
   rw [norm_mul,hlogeq,Complex.norm_natCast_cpow_of_pos (by omega)]
   congr 2
   rw [show (-(((k+1:ℕ)):ℂ)*s)=-((((k+1:ℕ)):ℝ):ℂ)*s by push_cast;ring]
   rw [neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
   ring
 have hsummable:Summable (fun pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ =>
     Complex.log (Ideal.absNorm pk.1.1:ℂ)
       * (Ideal.absNorm pk.1.1:ℂ)^(-(((pk.2+1:ℕ)):ℂ)*s)):=by
   refine Summable.of_norm ?_
   refine (qcl K hs).congr (fun pk=>?_)
   exact (hnorm pk.1 pk.2).symm
 exact hsummable
lemma qeo {s:ℂ} (hs:1 < s.re):-(logDeriv (NumberField.dedekindZeta K) s) = ∑' pk:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥} × ℕ, Complex.log (Ideal.absNorm pk.1.1:ℂ) * (Ideal.absNorm pk.1.1:ℂ)^(-(((pk.2+1:ℕ)):ℂ)*s):=by
 have hfacts:∀ p_:{p_:Ideal (𝓞 K) // p_.IsPrime/\p_≠⊥},
     2<=Ideal.absNorm p_.1:=fun p_=>qag K
 have hsummable:=qcu K s hs
 have hslice:=fun P=>hsummable.prod_factor P
 rw [qgi K hs,hsummable.tsum_prod' hslice]
 refine tsum_congr (fun p_=>?_)
 set w:ℂ:=(Ideal.absNorm p_.1:ℂ)^(-s) with hw
 have hwlt:‖w‖ < 1:=by
   rw [hw,Complex.norm_natCast_cpow_of_pos (by have:=hfacts p_;omega),Complex.neg_re]
   have hN2:(2:ℝ)<=(Ideal.absNorm p_.1:ℝ):=by exact_mod_cast hfacts p_
   rw [Real.rpow_neg (by linarith),inv_lt_one_iff₀]
   right
   exact Real.one_lt_rpow_iff_of_pos (by linarith) |>.mpr
     (Or.inl ⟨by linarith,by linarith⟩)
 have hgeom:(∑' k:ℕ,w^(k+1))=w/(1-w):=by
   rw [show (fun k:ℕ=>w^(k+1))=fun k:ℕ=>w*w^k from
     funext (fun k=>pow_succ' w k),tsum_mul_left,
     tsum_geometric_of_norm_lt_one hwlt,div_eq_mul_inv]
 have hcpow:∀ k:ℕ,(Ideal.absNorm p_.1:ℂ)^(-(((k+1:ℕ)):ℂ)*s)=w^(k+1):=by
   intro k
   rw [hw,show (-(((k+1:ℕ)):ℂ)*s)=(((k+1:ℕ)):ℂ)*(-s) by ring,
     Complex.cpow_nat_mul]
 calc Complex.log (Ideal.absNorm p_.1:ℂ)*(Ideal.absNorm p_.1:ℂ)^(-s)
       / (1-(Ideal.absNorm p_.1:ℂ)^(-s))
     = Complex.log (Ideal.absNorm p_.1:ℂ)*(w/(1-w)):=by
       rw [hw,mul_div_assoc]
   _=Complex.log (Ideal.absNorm p_.1:ℂ)*∑' k:ℕ,w^(k+1):=by rw [hgeom]
   _=∑' k:ℕ,Complex.log (Ideal.absNorm p_.1:ℂ)*w^(k+1):=tsum_mul_left.symm
   _=∑' k:ℕ,Complex.log (Ideal.absNorm p_.1:ℂ)
         * (Ideal.absNorm p_.1:ℂ)^(-(((k+1:ℕ)):ℂ)*s):=by
       refine tsum_congr (fun k=>?_)
       rw [hcpow k]
end D0
namespace L0
open Ideal NumberField Filter
open scoped ArithmeticFunction.vonMangoldt Topology
def vd (K:Type*) [Field K] [NumberField K] (u:q8 K × ℕ):ℕ :=
 absNorm u.1.val^(u.2+1)
def qh (K:Type*) [Field K] [NumberField K] (n:ℕ):ℝ :=
 ∑' u:{u:q8 K × ℕ // vd K u=n},Real.log (absNorm u.val.1.val)
lemma v5 (K:Type*) [Field K] [NumberField K] (n:ℕ):0<=qh K n:=tsum_nonneg fun u =>
 Real.log_nonneg (by exact_mod_cast (D0.qag (K:=K)
  (p_:=u.val.1)).trans' (by decide:1<=2))
lemma qel (K:Type*) [Field K] [NumberField K] (u:q8 K × ℕ):(vd K u).minFac=absNorm (under ℤ u.1.val):=by
 have:u.1.val.IsPrime:=u.1.property.1
 have:NeZero u.1.val:=⟨u.1.property.2⟩
 have hp:=Nat.absNorm_under_prime u.1.val
 rw [vd,Nat.pow_minFac (by omega),
  <- Ideal.pow_inertiaDeg (absNorm (under ℤ u.1.val)) u.1.val,
  hp.pow_minFac (u.1.val.inertiaDeg_pos ℤ).ne']
lemma qdl (K:Type*) [Field K] [NumberField K] (n:ℕ):qh K n<=Module.finrank ℚ K*ArithmeticFunction.vonMangoldt n:=by
 classical
 let T:={u:q8 K × ℕ // vd K u=n}
 by_cases ht:Nonempty T
 swap
 . have:IsEmpty {u:q8 K × ℕ // vd K u=n}:=not_nonempty_iff.mp ht
   rw [qh,tsum_empty]
   exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
 let u₀:T:=Classical.choice ht
 let p:=n.minFac
 let p_:=Ideal.span {(p:ℤ)}
 have hp (u:T):p=absNorm (under ℤ u.val.1.val):=by
   simpa only [u.property] using qel K u.val
 have hp':p.Prime:=by
   have:u₀.val.1.val.IsPrime:=u₀.val.1.property.1
   have:NeZero u₀.val.1.val:=⟨u₀.val.1.property.2⟩
   rw [hp u₀]
   exact Nat.absNorm_under_prime _
 have:Fact p.Prime:=⟨hp'⟩
 have:p_.IsMaximal:=Int.ideal_span_isMaximal_of_prime p
 let inc (u:T):p_.primesOver (𝓞 K) :=
   ⟨u.val.1.val,u.val.1.property.1,by
     change u.val.1.val.LiesOver (Ideal.span {(p:ℤ)})
     rw [hp u]
     infer_instance⟩
 have hi:Function.Injective inc:=by
   rintro ⟨⟨P,i⟩,hi⟩ ⟨⟨Q,j⟩,hj⟩ e
   obtain rfl:P=Q:=Subtype.ext (congrArg (fun J:p_.primesOver (𝓞 K)=>J.val) e)
   have hpow:absNorm P.val^(i+1)=absNorm P.val^(j+1):=hi.trans hj.symm
   have:=Nat.pow_right_injective (D0.qag (K:=K) (p_:=P)) hpow
   congr 2
   omega
 have:Finite T:=Finite.of_injective inc hi
 have hpw (u:T):p^u.val.1.val.inertiaDeg ℤ=absNorm u.val.1.val:=by
   have:u.val.1.val.IsPrime:=u.val.1.property.1
   rw [hp u]
   exact Ideal.pow_inertiaDeg _ _
 have hv:ArithmeticFunction.vonMangoldt n=Real.log p:=by
   have:u₀.val.1.val.IsPrime:=u₀.val.1.property.1
   rw [<- u₀.property,vd,ArithmeticFunction.vonMangoldt_apply_pow (by omega),
     <- hpw u₀,ArithmeticFunction.vonMangoldt_apply_pow (u₀.val.1.val.inertiaDeg_pos ℤ).ne',
     ArithmeticFunction.vonMangoldt_apply_prime hp']
 let W (q:p_.primesOver (𝓞 K)):ℝ:=((q.val.ramificationIdx ℤ*q.val.inertiaDeg ℤ:ℕ):ℝ)*Real.log p
 have hlog:0<=Real.log p:=Real.log_nonneg (by exact_mod_cast hp'.one_le)
 have hsum:∑' q,W q=(Module.finrank ℚ K:ℝ)*Real.log p:=by
   rw [tsum_fintype]
   simp only [W,<- Finset.sum_mul,<- Nat.cast_sum,sum_ramification_inertia_eq_finrank,
     RingOfIntegers.rank]
 rw [hv,<- hsum]
 apply Summable.tsum_le_tsum_of_inj (ι:=T) inc hi _ _ Summable.of_finite Summable.of_finite
 . intro q _
   dsimp [W]
   positivity
 . intro u
   change Real.log (absNorm u.val.1.val:ℝ) <=
     ((u.val.1.val.ramificationIdx ℤ*u.val.1.val.inertiaDeg ℤ:ℕ):ℝ)*Real.log p
   rw [<- hpw u,Nat.cast_pow,Real.log_pow]
   have:u.val.1.val.IsPrime:=u.val.1.property.1
   apply mul_le_mul_of_nonneg_right _ hlog
   exact_mod_cast Nat.le_mul_of_pos_left _ (u.val.1.val.ramificationIdx_pos ℤ)
end L0
namespace L0
open Complex Ideal NumberField
lemma qmv (K:Type*) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re):LSeries (fun n=>(qh K n:ℂ)) s=-logDeriv (dedekindZeta K) s:=by
 let qic (u:q8 K × ℕ):ℂ:=log (absNorm u.1.val:ℂ) *
   (absNorm u.1.val:ℂ)^(-((u.2+1:ℕ):ℂ)*s)
 have hsum:HasSum qic (-logDeriv (dedekindZeta K) s):=by
   rw [D0.qeo K hs]
   exact (D0.qcu K s hs).hasSum
 have group:=hsum.tsum_fiberwise (vd K)
 rw [<- group.tsum_eq]
 apply tsum_congr
 intro n
 have hterm:∀ u:{u:q8 K × ℕ // vd K u=n},
     qic u.val=(Real.log (absNorm u.val.1.val):ℂ)*(n:ℂ)^(-s):=by
   rintro ⟨u,hu⟩
   subst n
   dsimp only [qic,vd]
   rw [Nat.cast_pow,<- natCast_cpow_natCast_mul,ofReal_log (Nat.cast_nonneg _),ofReal_natCast]
   congr 2
   ring
 change LSeries.term _ s n=∑' u:{u:q8 K × ℕ // vd K u=n},qic u.val
 rw [show (fun u:{u:q8 K × ℕ // vd K u=n}=>qic u.val) =
     fun u=>(Real.log (absNorm u.val.1.val):ℂ)*(n:ℂ)^(-s) from funext hterm,
   tsum_mul_right,<- ofReal_tsum]
 by_cases hn:n=0
 . subst n
   simp [LSeries.term,zero_cpow (neg_ne_zero.mpr (ne_zero_of_one_lt_re hs))]
 . simp [LSeries.term,hn,qh,cpow_neg,div_eq_mul_inv]
end L0
end
end
noncomputable section
namespace OMA.H0
open Complex NumberField NumberField.InfinitePlace Set Filter Asymptotics
open OMA.R0
open Z0.AbelianQuotient.T0
open scoped Topology NumberField
variable (K:Type) [Field K] [NumberField K]
lemma qpr:vm K 0=0:=by
 have h:=Fintype.card_pos (α:=InfinitePlace K)
 rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at h
 have hr:Gammaℝ 0=0:=by simp [Gammaℝ_def]
 have hc:Gammaℂ 0=0:=by simp [Gammaℂ_def]
 by_cases he:nrRealPlaces K=0
 . have hn:nrComplexPlaces K≠0:=by omega
   simp [vm,hr,hc,he,hn]
 . simp [vm,hr,he]
def qbn:ℂ->ℂ:=dslope (fun s=>(vm K s)⁻¹) 0
lemma qms:Differentiable ℂ (qbn K):=by
 apply differentiableOn_univ.mp
 exact (Complex.differentiableOn_dslope univ_mem).mpr (qdj K).differentiableOn
lemma qer (s:ℂ):s*qbn K s=(vm K s)⁻¹:=by
 simpa [qbn,qpr,smul_eq_mul] using
  sub_smul_dslope (fun z=>(vm K z)⁻¹) 0 s
def q5 (s:ℂ):=qbn K s*(v8 K).xi s
lemma qba:Differentiable ℂ (q5 K) :=
 (qms K).mul (v8 K).entire
def qes (s:ℂ):=q5 K s/(s-1)
lemma qhw {s:ℂ} (hs:s≠1):q5 K s=(s-1)*qes K s:=by
 unfold qes
 field_simp [sub_ne_zero.mpr hs]
lemma qd0:ERH.IsDedekindZeta K (qes K):=by
 constructor
 . exact (qba K).differentiableOn.div
     (differentiable_id.sub_const _).differentiableOn (fun s hs=>sub_ne_zero.mpr hs)
 . intro s hs
   have hs':s≠1:=fun e=>by simp [e] at hs
   rw [qes,q5,(v8 K).series s hs,
     div_eq_iff (sub_ne_zero.mpr hs')]
   calc
     _=(s*qbn K s)*vm K s*((s-1)*dedekindZeta K s):=by ring
     _=_:=by rw [qer,inv_mul_cancel₀ (qce K (by linarith))];ring
lemma qnm:q5 K 1≠0:=by
 have h:=qer K 1
 rw [one_mul] at h
 rw [q5,h]
 apply mul_ne_zero (inv_ne_zero (qce K (by norm_num)))
 change (1:ℂ)*(1-1)*(ve K).Λ₀ 1 +
  (qkt K:ℂ)*(Fintype.card (ClassGroup (𝓞 K)):ℂ)≠0
 have hr:=Units.regulator_pos K
 have ht:=Units.torsionOrder_pos K
 have ha:0 < qkt K:=by unfold qkt;positivity
 simpa only [sub_self,mul_zero,zero_mul,zero_add] using
  mul_ne_zero (ofReal_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
lemma qbz (hRH:ERH.ExtendedRiemannHypothesis K) {s:ℂ} (hs:1/2 < s.re):q5 K s≠0:=by
 by_cases he:s=1
 . exact he ▸ qnm K
 rw [qhw K he]
 apply mul_ne_zero (sub_ne_zero.mpr he)
 have spec:=qd0 K
 rcases lt_trichotomy s.re 1 with h | h | h
 . intro hz
   exact hs.ne' (hRH _ spec s (by linarith) h hz)
 . have es:s=1+I*s.im:=by
     conv_lhs=>rw [<- re_add_im s,h,ofReal_one,mul_comm]
   have ht:s.im≠0:=fun hz=>he (by simpa [hz] using es)
   rw [es]
   apply L0.qmc
   . have hv:Tendsto (fun x:ℝ=>q5 K (1+x)) (𝓝[>] 0) (𝓝 (q5 K 1)):=by
       apply ((qba K 1).continuousAt.tendsto).comp
       exact (by simpa [Pi.add_def] using ((continuous_const.add Complex.continuous_ofReal).tendsto (0:ℝ)) :
         Tendsto (fun x:ℝ=>(1:ℂ)+x) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
     have hxne:∀ᶠ x:ℝ in 𝓝[>] 0,(x:ℂ)≠0 :=
       eventually_nhdsWithin_of_forall fun x hx=>ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
     apply (isBigO_mul_iff_isBigO_div hxne).mp
     apply (hv.isBigO_one ℂ).congr' _ EventuallyEq.rfl
     filter_upwards [hxne] with x hx
     rw [qhw K (by simpa using hx:(1:ℂ)+x≠1)]
     simp
   . exact spec.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [ht]))
   . exact (spec.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [ht]))).continuousAt
   . intro x hx
     have hh:=L0.qlq K (1+x) s.im (by linarith)
     push_cast at hh
     simpa only [spec.2 _ (by simp [hx]:1 < (1+(x:ℂ)).re),
       spec.2 _ (by simpa using hx:1 < (1+(x:ℂ)+I*s.im).re),
       spec.2 _ (by simpa [mul_re] using hx:1 < (1+(x:ℂ)+2*I*s.im).re)] using hh
 . rw [spec.2 s h]
   exact L0.qfp K h
end OMA.H0
end
namespace OMA.H0
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology
lemma qkz (P:WeakFEPair ℂ) (a b:ℝ):∃ C:ℝ,∀ s:ℂ,a<=s.re->s.re<=b->‖P.Λ₀ s‖<=C:=by
 let k (s:ℂ) (t:ℝ):=(t:ℂ)^(s-1) • P.f_modif t
 have hi (s:ℂ):IntegrableOn (k s) (Ioi 0) :=
   (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
 refine ⟨∫ t in Ioi (0:ℝ),‖k a t‖+‖k b t‖,?_⟩
 intro s ha hb
 apply (norm_integral_le_integral_norm (k s)).trans
 apply integral_mono_ae (hi s).norm ((hi a).norm.add (hi b).norm)
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':0 < t:=ht
 change ‖k s t‖<=‖k a t‖+‖k b t‖
 simp only [k,norm_smul,norm_cpow_eq_rpow_re_of_pos ht',sub_re,one_re,ofReal_re]
 rcases le_total t 1 with h | h
 . exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht' h (sub_le_sub_right ha 1))
     (norm_nonneg (P.f_modif t))).trans (le_add_of_nonneg_right (by positivity))
 . exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_right hb 1))
     (norm_nonneg (P.f_modif t))).trans (le_add_of_nonneg_left (by positivity))
lemma qjj (s:ℂ):‖Gammaℝ (conj s)‖=‖Gammaℝ s‖:=by
 simp only [Gammaℝ_def,norm_mul,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
 rw [show conj s/2=conj (s/2) by rw [map_div₀,map_ofNat],Gamma_conj,norm_conj]
 simp
lemma qln (s:ℂ):‖Gammaℂ (conj s)‖=‖Gammaℂ s‖:=by
 rw [<- Gammaℝ_mul_Gammaℝ_add_one,<- Gammaℝ_mul_Gammaℝ_add_one]
 rw [show conj s+1=conj (s+1) by simp]
 simp only [norm_mul,qjj]
lemma ql5 {s:ℂ} (hs:s.re=-(1/2:ℝ)):‖Gammaℝ (1-s)‖=‖Gammaℝ s‖*(‖s‖/(2*Real.pi)) /\ ‖Gammaℂ (1-s)‖=‖Gammaℂ s‖*(‖s‖/(2*Real.pi)) * (‖s+1‖/(2*Real.pi)):=by
 have he:1-s=conj (s+2):=by apply Complex.ext <;> simp [hs];ring
 have h0:s≠0:=by intro h;simp [h] at hs
 have h1:s+1≠0:=by
  intro h
  have:=congrArg re h
  norm_num [hs] at this
 rw [he,qjj,qln,Gammaℝ_add_two h0,
  show s+2=s+1+1 by ring,Gammaℂ_add_one h1,Gammaℂ_add_one h0]
 simp only [norm_mul,norm_div,norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le]
 constructor <;> ring
end OMA.H0
noncomputable section
namespace OMA.H0
open Complex NumberField L0
open scoped Topology
private def σ₀:ℝ:=3/2
lemma qpy:1 < σ₀:=by norm_num [σ₀]
def qic (n:ℕ):=(n:ℝ)^(-σ₀)
private lemma basic_sum:Summable (fun n:ℕ=>ArithmeticFunction.vonMangoldt n*qic n):=by
 have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(σ₀:ℂ)) qpy).norm
 apply h.congr
 intro n
 by_cases hn:n=0
 . simp [hn,LSeries.term]
 . rw [LSeries.term,if_neg hn,norm_div]
   change ‖((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)‖/_=_
   rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
     norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),ofReal_re,qic,
     Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
def qhv (K:Type) [Field K] [NumberField K] (u:q8 K × ℕ) :=
 Real.log (Ideal.absNorm u.1.1)*qic (vd K u)
lemma qmf (K:Type) [Field K] [NumberField K]:Summable (qhv K):=by
 apply (D0.qcl K qpy).congr
 intro u
 simp only [qhv,qic,vd,Nat.cast_pow,<- Real.rpow_natCast_mul (Nat.cast_nonneg _)]
 congr 2
 ring
lemma qo9 (K:Type) [Field K] [NumberField K]:(∑' u,qhv K u)<=(Module.finrank ℚ K:ℝ)*∑' n,ArithmeticFunction.vonMangoldt n*qic n:=by
 have h:=(qmf K).hasSum.tsum_fiberwise (vd K)
 rw [<- h.tsum_eq,<- tsum_mul_left]
 apply h.summable.tsum_le_tsum _ (basic_sum.mul_left _)
 intro n
 change (∑' u:{v:q8 K × ℕ // vd K v=n},
   Real.log (Ideal.absNorm u.1.1.1)*qic (vd K u.1))<=_
 let T:={v:q8 K × ℕ // vd K v=n}
 have eqn (u:T):vd K u.1=n:=u.2
 simp_rw [eqn,tsum_mul_right]
 rw [<- mul_assoc]
 exact mul_le_mul_of_nonneg_right (qdl K n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
def vf:ℝ :=
 (2/Real.log 2)*∑' n,ArithmeticFunction.vonMangoldt n*qic n
lemma qpf (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:3/2<=s.re):‖∑' P:q8 K,-log (1-(Ideal.absNorm P.1:ℂ)^(-s))‖ <= vf*Module.finrank ℚ K:=by
 let f (P:q8 K):=-log (1-(Ideal.absNorm P.1:ℂ)^(-s))
 let g (u:q8 K × ℕ):=(2/Real.log 2)*qhv K u
 let inc (P:q8 K):q8 K × ℕ:=(P,0)
 have hg:Summable g:=(qmf K).mul_left _
 have pos2:0 < Real.log 2:=Real.log_pos (by norm_num)
 have hnon (u:q8 K × ℕ):0<=g u:=by
   have hN:=D0.zl K (p_:=u.1)
   have hl:0<=Real.log (Ideal.absNorm u.1.1):=Real.log_nonneg (by linarith)
   dsimp [g,qhv,qic]
   positivity
 have hinj:Function.Injective inc:=fun _ _ h=>congrArg Prod.fst h
 have hle (P:q8 K):‖f P‖<=g (inc P):=by
   let N:=Ideal.absNorm P.val
   have hN:(2:ℝ)<=N:=D0.zl K
   have hN':0 < (N:ℝ):=by linarith
   have hz:‖(N:ℂ)^(-s)‖<=qic N:=by
     rw [norm_natCast_cpow_of_pos (by exact_mod_cast hN'),neg_re]
     exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
   have hsmall:qic N<=1/2:=by
     calc
       _<=(N:ℝ)^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [σ₀])
       _<=_:=by rw [Real.rpow_neg_one,one_div];exact (inv_le_inv₀ hN' (by norm_num)).mpr hN
   have hh:=norm_log_one_add_half_le_self (z:=-((N:ℂ)^(-s))) (by simpa using hz.trans hsmall)
   have hlog:=Real.log_le_log (by norm_num:0 < (2:ℝ)) hN
   have hfac:(3/2:ℝ)<=2/Real.log 2*Real.log N:=by
     rw [div_mul_eq_mul_div,le_div_iff₀ pos2]
     linarith
   change ‖-log (1-(N:ℂ)^(-s))‖<=2/Real.log 2*(Real.log N*qic (N^(0+1)))
   rw [norm_neg,pow_one,<- mul_assoc]
   apply le_trans _ (mul_le_mul hfac hz (norm_nonneg _) (by linarith))
   simpa [sub_eq_add_neg] using hh
 have hf:=(hg.comp_injective hinj).of_nonneg_of_le (fun P=>norm_nonneg (f P)) hle
 apply (norm_tsum_le_tsum_norm hf).trans
 apply (hf.tsum_le_tsum_of_inj inc hinj (fun u _=>hnon u) hle hg).trans
 rw [show (∑' u,g u)=(2/Real.log 2)*∑' u,qhv K u by exact tsum_mul_left]
 unfold vf
 calc
   _<=_:=mul_le_mul_of_nonneg_left (qo9 K) (by positivity)
   _=_:=by ring
lemma qgr (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:3/2<=s.re) :
  |Real.log ‖dedekindZeta K s‖|<=vf*Module.finrank ℚ K:=by
 rw [zb K (by linarith),norm_exp,Real.log_exp]
 exact (Complex.abs_re_le_norm _).trans (qpf K hs)
end OMA.H0
end
namespace OMA.H0
open Finset
lemma ql1 (a:ℤ) (ha:1 < a.natAbs) (M:ℕ) (S:Finset ℕ) (hS:∀ p∈S,p.Prime/\∃ m∈Icc 1 M,(a:ZMod p)^m=1):2^S.card<=(2*a.natAbs)^(M*M):=by
 classical
 let N:=∏ m∈Icc 1 M,(a^m-1).natAbs
 have hNz:0 < N:=by
   apply Finset.prod_pos
   intro m hm
   apply Int.natAbs_pos.mpr
   intro he
   have hh:=congrArg Int.natAbs (sub_eq_zero.mp he)
   rw [Int.natAbs_pow] at hh
   exact (one_lt_pow₀ ha (by have:=(mem_Icc.mp hm).1;omega)).ne' hh
 have hs:S⊆N.primeFactors:=by
   intro p hp
   obtain ⟨hpp,m,hm,hpow⟩:=hS p hp
   apply Nat.mem_primeFactors.mpr
   refine ⟨hpp,?_,hNz.ne'⟩
   apply dvd_trans _ (Finset.dvd_prod_of_mem _ hm)
   have hz:((a^m-1:ℤ):ZMod p)=0:=by push_cast;rw [hpow,sub_self]
   exact_mod_cast (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
 calc
   2^S.card=∏ _∈S,2:=by simp
   _<=∏ p∈S,p:=Finset.prod_le_prod' (fun p hp=>(hS p hp).1.two_le)
   _<=∏ p∈N.primeFactors,p:=Finset.prod_le_prod_of_subset_of_one_le' hs
     (fun p hp _=>(Nat.mem_primeFactors.mp hp).1.one_le)
   _<=N:=Nat.le_of_dvd hNz (Nat.prod_primeFactors_dvd N)
   _<=∏ _∈Icc 1 M,(2*a.natAbs)^M:=by
     apply Finset.prod_le_prod'
     intro m hm
     obtain ⟨hm1,hmM⟩:=mem_Icc.mp hm
     have ham:1<=a.natAbs^m:=Nat.one_le_pow _ _ (by omega)
     calc
       _<=a.natAbs^m+1:=by simpa [Int.natAbs_pow] using Int.natAbs_sub_le (a^m) 1
       _<=2^m*a.natAbs^m:=by
         have ht:2<=(2:ℕ)^m:=by simpa using (Nat.pow_le_pow_right (by decide:0 < 2) hm1)
         nlinarith
       _=(2*a.natAbs)^m:=(mul_pow ..).symm
       _<=_:=Nat.pow_le_pow_right (by omega) hmM
   _=_:=by simp [<- pow_mul]
open Filter Real
open scoped Topology
noncomputable def qdo (a:ℤ) (x:ℕ):Finset ℕ:=by
 classical
 exact x.primesLE.filter fun p=>∃ q:Nat.Primes,
  √(x:ℝ)*(log x)^2 < q.val/\q.val∣p-1/\(a:ZMod p)^((p-1)/q.val)=1
lemma qoq (a:ℤ) (ha:1 < a.natAbs) {x:ℕ} (hx:1 < x):((qdo a x).card:ℝ)*log 2 <= (x:ℝ)/(log x)^4*log (2*(a.natAbs:ℝ)):=by
 let M:=⌊√(x:ℝ)/(log x)^2⌋₊
 have hx':1 < (x:ℝ):=by exact_mod_cast hx
 have hl:=log_pos hx'
 have hroot:=Real.sqrt_pos.mpr (zero_lt_one.trans hx')
 have hf:=ql1 a ha M (qdo a x) (by
   intro p hp
   classical
   obtain ⟨hp,q,hq,hd,he⟩:=Finset.mem_filter.mp hp
   obtain ⟨hle,hprime⟩:=Nat.mem_primesLE.mp hp
   have hm:0 < p-1:=Nat.sub_pos_of_lt hprime.one_lt
   have hq':(0:ℝ) < q.val:=by exact_mod_cast q.property.pos
   let m:=(p-1)/q.val
   refine ⟨hprime,m,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) q.property.pos,?_⟩,he⟩
   apply Nat.le_floor
   have hmx:(m:ℝ)*q.val<=x:=by
     exact_mod_cast (Nat.div_mul_cancel hd).le.trans (Nat.sub_le _ _ |>.trans hle)
   have hm0:(0:ℝ)<=m:=Nat.cast_nonneg _
   have hmt:=(mul_le_mul_of_nonneg_left hq.le hm0).trans hmx
   apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
   apply (le_of_mul_le_mul_right (a:=√(x:ℝ)) (by
     calc
       (m:ℝ)*(log x)^2*√(x:ℝ)=(m:ℝ)*(√(x:ℝ)*(log x)^2):=by ring
       _<=_:=hmt
       _=√(x:ℝ)*√(x:ℝ):=(Real.mul_self_sqrt (by positivity)).symm) hroot))
 have hf':(2:ℝ)^(qdo a x).card<=(2*(a.natAbs:ℝ))^(M*M):=by exact_mod_cast hf
 have hh:=Real.log_le_log (by positivity) hf'
 rw [Real.log_pow,Real.log_pow] at hh
 apply hh.trans
 have ha':1 < (a.natAbs:ℝ):=by exact_mod_cast ha
 apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
 rw [Nat.cast_mul]
 have hM:(M:ℝ)<=√(x:ℝ)/(log x)^2:=Nat.floor_le (by positivity)
 calc
   _<=(√(x:ℝ)/(log x)^2)*(√(x:ℝ)/(log x)^2) :=
     mul_self_le_mul_self (Nat.cast_nonneg _) hM
   _=_:=by rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity)];ring
lemma qiu:∀ᶠ x:ℕ in atTop, (x:ℝ)*(log 2/2)<=(x.primeCounting:ℝ)*log x:=by
 have hc:0 < log 2/4:=by positivity
 have ht:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
 filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hc),eventually_gt_atTop 1] with x hb hx
 have hx':1 < (x:ℝ):=by exact_mod_cast hx
 have h:=(div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge x)
 change ‖log ((x:ℝ)+1)‖<=(log 2/4)*‖(x:ℝ)+1‖ at hb
 rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0<=(x:ℝ)+1 by positivity)] at hb
 have hh:=(le_abs_self _).trans hb
 nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (Real.log_nonneg (by norm_num:1<=(2:ℝ)))]
lemma qnb (a:ℤ) (ha:1 < a.natAbs) (ε:ℝ) (hε:0 < ε):∀ᶠ x:ℕ in atTop,((qdo a x).card:ℝ)/x.primeCounting < ε:=by
 let A:=log (2*(a.natAbs:ℝ))
 let c:=log 2/2
 have hc:0 < c:=by dsimp [c];positivity
 have hL:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
 have hlim:Tendsto (fun n:ℕ=>A/(log (n:ℝ))^3) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide:3≠0)).comp hL)
 filter_upwards [qiu,eventually_gt_atTop 1,
  hlim.eventually_lt_const (mul_pos (mul_pos hε hc) (Real.log_pos (by norm_num:1 < (2:ℝ))))] with x hp hx ht
 have hx':1 < (x:ℝ):=by exact_mod_cast hx
 have hl:=Real.log_pos hx'
 have hpc:0 < (x.primeCounting:ℝ):=by
  by_contra! hn
  exact (mul_pos (zero_lt_one.trans hx') hc).not_ge (hp.trans (mul_nonpos_of_nonpos_of_nonneg hn hl.le))
 rw [div_lt_iff₀ hpc]
 apply (mul_lt_mul_iff_left₀ (mul_pos hl (Real.log_pos (by norm_num:1 < (2:ℝ))))).mp
 have h3:=(div_lt_iff₀ (pow_pos hl 3)).mp ht
 have h4:=(le_div_iff₀ (pow_pos hl 4)).mp (show ((qdo a x).card:ℝ)*log 2 <=
  ((x:ℝ)*A)/(log x)^4 by simpa only [div_mul_eq_mul_div] using qoq a ha hx)
 have ht':=mul_lt_mul_of_pos_left h3 (zero_lt_one.trans hx')
 have hscaled:((qdo a x).card:ℝ)*log 2*log x < (x:ℝ)*c*ε*log 2:=by
  apply (mul_lt_mul_iff_left₀ (pow_pos hl 3)).mp
  nlinarith only [h4,ht']
 have hp':=mul_le_mul_of_nonneg_right hp (show 0<=ε*log 2 by positivity)
 dsimp [c] at hscaled
 nlinarith only [hscaled,hp']
end OMA.H0
namespace OMA.H0
open Complex MeasureTheory Set Filter Topology Metric
lemma qi3 {f:ℂ->ℂ} {z₀ z:ℂ} {M R r:ℝ} (hR:0 < R) (hrR:r < R) (hf:DifferentiableOn ℂ f (Metric.ball z₀ R)) (hre:∀ w∈Metric.ball z₀ R,(f w).re<=M) (hz:‖z-z₀‖<=r):‖f z-f z₀‖<=(2*r/(R-r))*(M-(f z₀).re):=by
 have hz_ball:z-z₀∈Metric.ball (0:ℂ) R:=by
   rw [Metric.mem_ball,dist_zero_right]
   exact lt_of_le_of_lt hz hrR
 have hz₀_mem:z₀∈Metric.ball z₀ R:=Metric.mem_ball_self hR
 have hA_nonneg:0<=M-(f z₀).re:=sub_nonneg.mpr (hre z₀ hz₀_mem)
 set g:ℂ->ℂ:=fun w=>f (z₀+w)-f z₀
 have hg_diff:DifferentiableOn ℂ g (Metric.ball (0:ℂ) R):=by
   refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
     (differentiableOn_const (f z₀))
   intro w hw
   simpa [Metric.mem_ball,dist_eq_norm] using hw
 have hg0:g 0=0:=by simp [g]
 have hε:∀ ε:ℝ,0 < ε →
     ‖f z-f z₀‖<=(2*r/(R-r))*(M-(f z₀).re+ε):=by
   intro ε hε0
   have hM':0 < M-(f z₀).re+ε:=by linarith
   have hmaps:Set.MapsTo g (Metric.ball (0:ℂ) R) {w:ℂ | w.re<=M-(f z₀).re+ε}:=by
     intro w hw
     have hw':z₀+w∈Metric.ball z₀ R:=by
       rw [Metric.mem_ball,dist_zero_right] at hw
       rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
       exact hw
     show (f (z₀+w)-f z₀).re<=M-(f z₀).re+ε
     rw [Complex.sub_re]
     linarith [hre (z₀+w) hw']
   have hbc:=Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
   have hgz:g (z-z₀)=f z-f z₀:=by simp [g]
   rw [hgz] at hbc
   have hmono:2*(M-(f z₀).re+ε)*‖z-z₀‖/(R - ‖z-z₀‖) <=
       (2*r/(R-r))*(M-(f z₀).re+ε):=by
     have hden1:0 < R - ‖z-z₀‖:=by linarith
     have hden2:0 < R-r:=by linarith
     have h1:‖z-z₀‖/(R - ‖z-z₀‖)<=r/(R-r):=by
       rw [div_le_div_iff₀ hden1 hden2]
       nlinarith [norm_nonneg (z-z₀)]
     have h2:=mul_le_mul_of_nonneg_left h1 (by linarith:0<=2*(M-(f z₀).re+ε))
     linarith [show 2*(M-(f z₀).re+ε)*(‖z-z₀‖/(R - ‖z-z₀‖)) =
         2*(M-(f z₀).re+ε)*‖z-z₀‖/(R - ‖z-z₀‖) by ring,
       show 2*(M-(f z₀).re+ε)*(r/(R-r)) =
         (2*r/(R-r))*(M-(f z₀).re+ε) by ring]
   exact hbc.trans hmono
 by_contra hlt
 push Not at hlt
 set gap:ℝ:=‖f z-f z₀‖ - (2*r/(R-r))*(M-(f z₀).re)
 have hgap:0 < gap:=sub_pos.mpr hlt
 have hr_nonneg:0<=r:=le_trans (norm_nonneg (z-z₀)) hz
 have hcoeff_nonneg:0<=2*r/(R-r):=div_nonneg (by linarith) (by linarith)
 set ε:ℝ:=gap/(2*(2*r/(R-r)+1))
 have hε0:0 < ε:=by positivity
 have hbd:=hε ε hε0
 have hmul:(2*r/(R-r))*ε<=gap/2:=by
   dsimp only [ε]
   have hden:0 < 2*(2*r/(R-r)+1):=by positivity
   rw [mul_div_assoc',div_le_div_iff₀ hden two_pos]
   nlinarith
 linarith [show (2*r/(R-r))*(M-(f z₀).re+ε) =
     (2*r/(R-r))*(M-(f z₀).re)+(2*r/(R-r))*ε by ring]
lemma qjc {h:ℂ->ℂ} {s₀:ℂ} {r:ℝ} (hr:0 < r) (hh:DifferentiableOn ℂ h (Metric.ball s₀ r)) (hnz:∀ z∈Metric.ball s₀ r,h z≠0):∃ L:ℂ->ℂ,L s₀=0 /\ (∀ z∈Metric.ball s₀ r,HasDerivAt L (deriv h z/h z) z) /\ (∀ z∈Metric.ball s₀ r,cexp (L z)=h z/h s₀):=by
 set H:ℂ->ℂ:=fun z=>deriv h z/h z
 have hH_diff:DifferentiableOn ℂ H (Metric.ball s₀ r) :=
   (hh.deriv Metric.isOpen_ball).div hh hnz
 obtain ⟨L,hL0,hL_deriv⟩:=hH_diff.isExactOn_ball.with_val_at s₀ 0
 refine ⟨L,hL0,hL_deriv,fun z hz=>?_⟩
 set q:ℂ->ℂ:=fun w=>h w*cexp (-L w)
 have hq_deriv:∀ w∈Metric.ball s₀ r,HasDerivAt q 0 w:=by
   intro w hw
   have hh_at:HasDerivAt h (deriv h w) w :=
     (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
   have hL_at:HasDerivAt L (deriv h w/h w) w:=hL_deriv w hw
   have hexp:HasDerivAt (fun x=>cexp (-L x)) (cexp (-L w)*-(deriv h w/h w)) w :=
     hL_at.neg.cexp
   refine (hh_at.mul hexp).congr_deriv ?_
   have hne:=hnz w hw
   field_simp [hne]
   ring
 have hq_const:q z=q s₀:=by
   have hconv:Convex ℝ (Metric.ball s₀ r):=convex_ball s₀ r
   refine hconv.is_const_of_fderivWithin_eq_zero
     (fun w hw=>((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
     hz (Metric.mem_ball_self hr)
   intro w hw
   rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
     ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
   simp
 have hqs₀:q s₀=h s₀:=by simp [q,hL0]
 have hhz₀:h s₀≠0:=hnz s₀ (Metric.mem_ball_self hr)
 rw [hqs₀] at hq_const
 dsimp only [q] at hq_const
 have hmul:h z=h s₀*cexp (L z):=by
   calc h z=(h z*cexp (-L z))*cexp (L z):=by
         rw [mul_assoc,<- Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
     _=h s₀*cexp (L z):=by rw [hq_const]
 rw [hmul,mul_div_cancel_left₀ _ hhz₀]
lemma qkm {h:ℂ->ℂ} {c z:ℂ} {M R e:ℝ} (he:0 < e) (hR:0 < R) (hz:dist z c<=R-2*e) (hd:DifferentiableOn ℂ h (ball c R)) (hn:∀ w∈ball c R,h w≠0) (hM:∀ w∈ball c R,Real.log ‖h w/h c‖<=M):‖deriv h z/h z‖<=2*R*M/e^2:=by
 obtain ⟨L,h0,hL,heq⟩:=qjc hR hd hn
 have hLd:DifferentiableOn ℂ L (ball c R) :=
  fun w hw=>(hL w hw).differentiableAt.differentiableWithinAt
 have hre (w:ℂ) (hw:w∈ball c R):(L w).re<=M:=by
  simpa only [<- heq w hw,Complex.norm_exp,Real.log_exp] using hM w hw
 have hM0:0<=M:=by simpa only [h0,zero_re] using hre c (mem_ball_self hR)
 have hsub:closedBall z e⊆ball c R:=by
  intro w hw
  rw [mem_ball]
  linarith [dist_triangle w z c,mem_closedBall.mp hw]
 have hbound (w:ℂ) (hw:w∈sphere z e):‖L w‖<=2*R*M/e:=by
  have hw':‖w-c‖<=R-e:=by
   rw [<- dist_eq_norm]
   linarith [dist_triangle w z c,mem_sphere.mp hw]
  have hh:=qi3 hR (by linarith:R-e < R) hLd hre hw'
  rw [h0,sub_zero,zero_re,sub_zero,sub_sub_cancel] at hh
  apply hh.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM0) he.le
 have hh:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he (hLd.diffContOnCl_ball hsub) hbound
 rw [(hL _ (hsub (mem_closedBall_self he.le))).deriv] at hh
 simpa only [div_div,pow_two] using hh
end OMA.H0
namespace OMA.H0
open Complex Set MeasureTheory Filter
open scoped Topology
noncomputable def z7 (x:ℝ):ℂ:=(Ioc 0 1).indicator (fun t:ℝ=>(1-(t:ℂ))^2) x
noncomputable def vp (s:ℂ):=2/(s*(s+1)*(s+2))
lemma qoh {s:ℂ} (hs:0 < s.re):HasMellin z7 s (vp s):=by
 have h0:=hasMellin_one_Ioc hs
 have h1:=hasMellin_cpow_Ioc 1 (s:=s) (by simp;linarith)
 have h2:=hasMellin_cpow_Ioc 2 (s:=s) (by norm_num;linarith)
 have hsm:=hasMellin_const_smul h1.1 (2:ℂ)
 have hsub:=hasMellin_sub h0.1 hsm.1
 have h:=hasMellin_add hsub.1 h2.1
 rw [hsub.2,h0.2,hsm.2,h1.2,h2.2] at h
 convert h using 1 <;> first | rfl | skip
 . funext t
   by_cases ht:t∈Ioc (0:ℝ) 1
   . simp [z7,ht,smul_eq_mul];ring
   . simp [z7,ht]
 . have ha:s≠0:=ne_zero_of_re_pos hs
   have hb:s+1≠0:=ne_zero_of_re_pos (by simp;linarith)
   have hc:s+2≠0:=ne_zero_of_re_pos (by simp;linarith)
   simp only [vp,smul_eq_mul]
   field_simp
   ring
lemma rieszKernel_integrable:VerticalIntegrable vp 2:=by
 let z (y:ℝ):=(2:ℂ)+(y:ℂ)*I
 have hz (y:ℝ):(z y).re=2:=by simp [z]
 have hn (y:ℝ) (k:ℕ):z y+k≠0 :=
   ne_zero_of_re_pos (by simp [hz];positivity)
 apply integrable_inv_one_add_sq.mono'
 . apply Continuous.aestronglyMeasurable
   unfold vp
   apply Continuous.div continuous_const (by fun_prop)
   intro y
   exact mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (by simp)) (by simpa [z] using hn y 1))
     (by simpa [z] using hn y 2)
 . apply Filter.Eventually.of_forall
   intro t
   change ‖2/(z t*(z t+1)*(z t+2))‖<=_
   have hs (k:ℕ):‖z t+k‖^2=(2+(k:ℝ))^2+t^2:=by
     simp [Complex.sq_norm,Complex.normSq_apply,z]
     ring
   have hs0:‖z t‖^2=4+t^2:=by convert hs 0 using 1 <;> norm_num
   have e1:=hs 1
   have e2:=hs 2
   norm_num at e1 e2
   have hs1:‖z t‖<=‖z t+1‖:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
   have hs2:2<=‖z t+2‖:=(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by nlinarith [sq_nonneg t])
   have hp:0 < ‖z t‖:=norm_pos_iff.mpr (ne_zero_of_re_pos (by rw [hz];norm_num))
   have hp1:=hp.trans_le hs1
   have hp2:0 < ‖z t+2‖:=lt_of_lt_of_le (by norm_num:(0:ℝ)<2) hs2
   rw [norm_div,norm_ofNat,norm_mul,norm_mul,<- one_div,
     div_le_div_iff₀ (by positivity) (by positivity),one_mul]
   calc
     _<=(‖z t‖*‖z t‖)*2:=by nlinarith
     _<=_:=mul_le_mul (mul_le_mul_of_nonneg_left hs1 hp.le) hs2 (by norm_num) (by positivity)
lemma qoy {x:ℝ} (hx:0 < x):mellinInv 2 vp x=z7 x:=by
 have hd (t:ℝ):mellin z7 ((2:ℝ)+(t:ℂ)*I)=vp ((2:ℝ)+(t:ℂ)*I) :=
   (qoh (by simp)).2
 have hi:VerticalIntegrable (mellin z7) 2:=by
   exact rieszKernel_integrable.congr (.of_forall fun t=>(hd t).symm)
 have hct:ContinuousAt z7 x:=by
   have H:Continuous (fun t:ℝ=>((max (1-t) 0:ℝ):ℂ)^2):=by fun_prop
   apply H.continuousAt.congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with t ht
   by_cases h:t<=1
   . simp [z7,ht,h]
   . simp [z7,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
 simpa only [mellinInv,hd] using mellinInv_mellin_eq 2 z7 hx
   (qoh (by norm_num:0 < ((2:ℝ):ℂ).re)).1 hi hct
end OMA.H0
namespace OMA.H0
open Finset
noncomputable def qah (f:ℕ->ℝ) (N:ℕ) :=
 ∑ n∈Icc 1 N,f n*(1-(n:ℝ)/N)^2
lemma qn6 (f:ℕ->ℝ) (hf:∀ n,0<=f n) {x:ℕ} (hx:0 < x):∑ n∈Icc 1 x,f n<=4*qah f (2*x):=by
 have hx':0 < (x:ℝ):=by exact_mod_cast hx
 calc
   _<=∑ n∈Icc 1 x,4*(f n*(1-(n:ℝ)/(2*x))^2):=by
     apply sum_le_sum
     intro n hn
     have hn':(n:ℝ)<=x:=by exact_mod_cast (mem_Icc.mp hn).2
     have hfrac:(n:ℝ)/(2*x)<=1/2:=(div_le_iff₀ (by positivity)).mpr (by linarith)
     have hsq:=(sq_le_sq₀ (by norm_num:(0:ℝ)<=1/2) (by linarith:0<=1-(n:ℝ)/(2*x))).mpr
       (by linarith:1/2<=1-(n:ℝ)/(2*x))
     nlinarith [mul_le_mul_of_nonneg_left hsq (hf n)]
   _<=∑ n∈Icc 1 (2*x),4*(f n*(1-(n:ℝ)/(2*x))^2):=by
     exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun n _ _=>by
       have:=hf n
       positivity)
   _=_:=by simp [qah,mul_sum]
end OMA.H0
noncomputable section
namespace OMA.H0
open Complex NumberField NumberField.InfinitePlace OMA.R0
open scoped NumberField
variable (K:Type) [Field K] [NumberField K]
lemma qm5 {s:ℂ} (hs:s.re=-(1/2:ℝ)):‖vm K (1-s)‖=‖vm K s‖*(discr K).natAbs * (‖s‖/(2*Real.pi))^nrRealPlaces K * (‖s‖/(2*Real.pi)*(‖s+1‖/(2*Real.pi)))^nrComplexPlaces K:=by
 obtain ⟨hr,hc⟩:=ql5 hs
 simp only [vm,norm_mul,norm_pow,hr,hc,mul_pow,norm_exp,mul_re,ofReal_re,
  ofReal_im,mul_zero,sub_zero,sub_re,one_re,hs]
 have hD:0 < ((discr K).natAbs:ℝ):=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 rw [show (1 - -(1/2:ℝ))*(Real.log (discr K).natAbs/2) =
  (-(1/2:ℝ))*(Real.log (discr K).natAbs/2)+Real.log (discr K).natAbs by ring,
  Real.exp_add,Real.exp_log hD]
 ring
lemma qoo {s:ℂ} (hs:s.re=-(1/2:ℝ)):‖q5 K s‖=‖s-1‖*‖dedekindZeta K (1-s)‖*(discr K).natAbs * (‖s‖/(2*Real.pi))^nrRealPlaces K * (‖s‖/(2*Real.pi)*(‖s+1‖/(2*Real.pi)))^nrComplexPlaces K:=by
 have hp:1 < (1-s).re:=by rw [sub_re,one_re,hs];norm_num
 have hA:vm K s≠0:=by
  intro hz
  have H:=qm5 K hs
  rw [hz,norm_zero,zero_mul,zero_mul,zero_mul,norm_eq_zero] at H
  exact qce K (zero_lt_one.trans hp) H
 have he:=(v8 K).reflect s
 rw [(v8 K).series _ hp] at he
 have h0:s≠0:=fun e=>by simp [e] at hs
 have hf:q5 K s=(s-1)*dedekindZeta K (1-s)*vm K (1-s)/(vm K s):=by
  rw [q5,<- he]
  have h:=qer K s
  field_simp [hA] at h ⊢
  linear_combination (s-1)*dedekindZeta K (1-s)*vm K (1-s)*h
 rw [hf,norm_div,norm_mul,norm_mul,qm5 K hs]
 field_simp [norm_ne_zero_iff.mpr hA]
end OMA.H0
namespace OMA.H0
open Complex NumberField NumberField.InfinitePlace OMA.R0
open scoped NumberField
lemma qmo (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:s.re=-(1/2:ℝ)\/s.re=7/2):‖q5 K s‖<=Real.exp (vf*Module.finrank ℚ K) * (discr K).natAbs*‖s+2‖^(Module.finrank ℚ K+1):=by
 let B:=Real.exp (vf*Module.finrank ℚ K)
 have hz {w:ℂ} (hw:3/2<=w.re):‖dedekindZeta K w‖<=B:=by
   have h:=(le_abs_self _).trans (qgr K hw)
   exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (L0.qfp K (by linarith)))).mp h
 let d:=‖s+2‖
 have hD:1<=((discr K).natAbs:ℝ):=by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K))
 have hnorm (a:ℝ):‖s+(a:ℂ)‖^2=(s.re+a)^2+s.im^2:=by
   rw [Complex.sq_norm,Complex.normSq_apply]
   simp [pow_two]
 have hd:1<=d:=by
   have h:=Complex.abs_re_le_norm (s+2)
   simp only [add_re,re_ofNat] at h
   rcases hs with h' | h' <;> dsimp [d] <;> linarith [(le_abs_self _).trans h]
 have hsd:‖s-1‖<=d:=by
   apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   have h:=hnorm (-1)
   simp only [ofReal_neg,ofReal_one,<- sub_eq_add_neg] at h
   have h':=hnorm 2
   norm_num only [ofReal_ofNat] at h'
   change ‖s-1‖^2<=‖s+2‖^2
   rw [h,h']
   rcases hs with e | e <;> norm_num [e]
 rcases hs with h | h
 . have hdiv (a:ℝ) (ha:a=0\/a=1):‖s+(a:ℂ)‖/(2*Real.pi)<=d:=by
     have h':‖s+(a:ℂ)‖<=d:=by
       apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
       have h0:=hnorm a
       have h2:=hnorm 2
       norm_num only [ofReal_ofNat] at h2
       change ‖s+(a:ℂ)‖^2<=‖s+2‖^2
       rw [h0,h2,h]
       rcases ha with rfl | rfl <;> norm_num
     exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans h'
   have h0:‖s‖/(2*Real.pi)<=d:=by simpa using hdiv 0 (Or.inl rfl)
   have h1:‖s+1‖/(2*Real.pi)<=d:=by simpa using hdiv 1 (Or.inr rfl)
   rw [qoo K h]
   change _<=B*_*d^_
   rw [<- card_add_two_mul_card_eq_rank,pow_succ,pow_add,pow_mul,pow_two]
   calc
     _<=d*B*(discr K).natAbs*d^nrRealPlaces K *
         ((d*d)^nrComplexPlaces K):=by
           gcongr
           exact hz (by simp [h];norm_num)
     _=_:=by ring
 . have hne:s≠1:=fun e=>by norm_num [e] at h
   rw [qhw K hne,(qd0 K).2 s (by linarith),norm_mul]
   change _<=B*_*d^_
   have hp:d<=d^(Module.finrank ℚ K+1):=by
     simpa using (pow_le_pow_right₀ hd (show 1<=Module.finrank ℚ K+1 by omega))
   calc
     _<=d^(Module.finrank ℚ K+1)*B:=by
       exact mul_le_mul (hsd.trans hp) (hz (by linarith)) (norm_nonneg _) (by positivity)
     _<=_:=by
       have:=mul_le_mul_of_nonneg_left hD (Real.exp_pos (vf*Module.finrank ℚ K)).le
       dsimp [B] at *
       nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg (s+2)) (Module.finrank ℚ K+1))]
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]
lemma ql0 {s:ℂ} (hs:s≠1) (hn:q5 K s≠0):-logDeriv (qes K) s=1/(s-1)-logDeriv (q5 K) s:=by
 have hd:=qba K s
 change -logDeriv (fun w:ℂ=>q5 K w/(w-1)) s=_
 rw [logDeriv_div (g:=fun w:ℂ=>w-1) s hn (sub_ne_zero.mpr hs) hd (differentiableAt_id.sub_const 1)]
 have hl:logDeriv (fun w:ℂ=>w-1) s=1/(s-1) :=
  congrArg (fun v:ℂ=>v/(s-1)) ((hasDerivAt_id s).sub_const 1).deriv
 rw [hl]
 ring
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex MeasureTheory Set
open scoped Real
lemma qnd {z:ℂ} (hz:0 < z.re):‖Gamma z‖<=Real.Gamma z.re:=by
 rw [Gamma_eq_integral hz,GammaIntegral,Real.Gamma_eq_integral hz]
 apply (norm_integral_le_integral_norm _).trans
 apply le_of_eq
 apply setIntegral_congr_fun measurableSet_Ioi
 intro x hx
 dsimp only
 rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,
  norm_cpow_eq_rpow_re_of_pos hx]
 simp
lemma qnk (z:ℂ):‖sin z‖<=Real.exp |z.im|:=by
 rw [Complex.sin,norm_div,norm_mul,norm_I,mul_one,Complex.norm_ofNat]
 apply (div_le_iff₀ (by norm_num:(0:ℝ) < 2)).mpr
 apply (norm_sub_le ..).trans
 simp only [norm_exp,mul_I_re,neg_im,neg_neg]
 linarith [Real.exp_le_exp.mpr (le_abs_self z.im),
  Real.exp_le_exp.mpr (neg_le_abs z.im)]
lemma qlw:∃ C:ℝ,1<=C/\∀ z:ℂ,-(1/2:ℝ)<=z.re->z.re<=7/2 → 1<=|z.im|->‖(Gamma z)⁻¹‖<=C*Real.exp (Real.pi*|z.im|):=by
 obtain ⟨B,hB⟩:=(isCompact_Icc (a:=(1:ℝ)) (b:=6)).exists_bound_of_continuousOn
  (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx;exact lt_of_lt_of_le zero_lt_one hx.1))
 refine ⟨max 1 B,le_max_left ..,?_⟩
 intro z ha hb ht
 have hstep (k:ℕ):‖Gamma ((k:ℂ)-z)‖<=‖Gamma ((k+1:ℂ)-z)‖:=by
  have hk:1<=‖(k:ℂ)-z‖:=ht.trans (by simpa using abs_im_le_norm ((k:ℂ)-z))
  have hn:(k:ℂ)-z≠0:=norm_ne_zero_iff.mp (by linarith)
  rw [show (k+1:ℂ)-z=((k:ℂ)-z)+1 by ring,Gamma_add_one _ hn,norm_mul]
  simpa using mul_le_mul_of_nonneg_right hk (norm_nonneg (Gamma ((k:ℂ)-z)))
 have hj:‖Gamma (1-z)‖<=‖Gamma (5-z)‖:=by
  have h1:=hstep 1
  have h2:=hstep 2
  have h3:=hstep 3
  have h4:=hstep 4
  norm_num at h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans h4))
 have hr:(5-z).re∈Icc (1:ℝ) 6:=by simp only [sub_re,re_ofNat,mem_Icc];constructor <;> linarith
 have hg:=(qnd (z:=5-z) (by linarith [hr.1])).trans
  ((le_abs_self _).trans (hB _ hr))
 have hπ:(Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
 have hs:sin (Real.pi*z)≠0:=by
  rw [Complex.sin_ne_zero_iff]
  intro k he
  have hi:=congrArg Complex.im he
  simp at hi
  norm_num [hi] at ht
 have he:=Complex.Gamma_mul_Gamma_one_sub z
 have hn:=(mul_ne_zero_iff.mp (he ▸ div_ne_zero hπ hs)).1
 have hi:(Gamma z)⁻¹=Gamma (1-z)*sin (Real.pi*z)/Real.pi:=by
  have he':=(eq_div_iff hs).mp he
  field_simp [hπ,hn]
  rw [mul_comm (Real.pi:ℂ) z] at he'
  linear_combination -he'
 have hsin:=qnk (Real.pi*z)
 simp [abs_mul,abs_of_pos Real.pi_pos] at hsin
 rw [hi,norm_div,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
 exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
  (mul_le_mul (hj.trans (hg.trans (le_max_right ..))) hsin (norm_nonneg _) (by positivity))
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Filter Asymptotics Set NumberField NumberField.InfinitePlace
open OMA.R0 Z0.AbelianQuotient.T0
open scoped Topology
private def StripGrowth (f:ℂ->ℂ):Prop :=
 ∃ A:ℝ,0<=A/\∀ z:ℂ,-(1/2:ℝ)<=z.re->z.re<=7/2->2<=|z.im| →
  ‖f z‖<=Real.exp (A*(1+|z.im|))
private lemma StripGrowth.bounded {f:ℂ->ℂ} (C:ℝ) (h:∀ z:ℂ,-(1/2:ℝ)<=z.re->z.re<=7/2->2<=|z.im|->‖f z‖<=C):StripGrowth f:=by
 refine ⟨|C|,abs_nonneg _,fun z ha hb ht=>(h _ ha hb ht).trans ?_⟩
 linarith [Real.add_one_le_exp (|C| *(1+|z.im|)),le_abs_self C,mul_nonneg (abs_nonneg C) (abs_nonneg z.im)]
private lemma StripGrowth.mul {f g:ℂ->ℂ} (hf:StripGrowth f) (hg:StripGrowth g):StripGrowth (fun z=>f z*g z):=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 refine ⟨A+B,by positivity,fun z ha hb ht=>?_⟩
 rw [norm_mul,add_mul,Real.exp_add]
 exact mul_le_mul (hf _ ha hb ht) (hg _ ha hb ht) (norm_nonneg _) (Real.exp_pos _).le
private lemma StripGrowth.add {f g:ℂ->ℂ} (hf:StripGrowth f) (hg:StripGrowth g):StripGrowth (fun z=>f z+g z):=by
 obtain ⟨A,hA,hf⟩:=hf
 obtain ⟨B,hB,hg⟩:=hg
 refine ⟨max A B+1,by positivity,fun z ha hb ht=>?_⟩
 let u:=1+|z.im|
 have hu:1<=u:=by dsimp [u];linarith
 have he:2<=Real.exp u:=by linarith [Real.add_one_le_exp u]
 change _<=Real.exp ((max A B+1)*u)
 rw [add_mul,one_mul,Real.exp_add]
 apply (norm_add_le ..).trans
 have h1:=(hf _ ha hb ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
  (le_max_left A B) (by linarith:0<=u)))
 have h2:=(hg _ ha hb ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
  (le_max_right A B) (by linarith:0<=u)))
 linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (max A B*u)).le]
private lemma StripGrowth.pow {f:ℂ->ℂ} (hf:StripGrowth f) (n:ℕ):StripGrowth (fun z=>f z^n):=by
 induction n with
 | zero=>apply StripGrowth.bounded 1;simp
 | succ n ih=>simpa only [pow_succ] using ih.mul hf
lemma qlb (j:ℝ) (hj:j∈Icc (0:ℝ) 1):StripGrowth (fun z=>(Gammaℝ (z+j))⁻¹):=by
 obtain ⟨C,hC,h⟩:=qlw
 let D:=Real.pi^(3:ℝ)*C
 have hD:0<=D:=by dsimp [D];positivity
 refine ⟨D+Real.pi,by positivity,fun z ha hb ht=>?_⟩
 let w:=z+(j:ℂ)
 have hr:-(1/2:ℝ)<=w.re/\w.re<=9/2:=by
   simp only [w,add_re,ofReal_re];constructor <;> linarith [hj.1,hj.2]
 have hi:w.im=z.im:=by simp [w]
 have hh:=h (w/2) (by rw [div_ofNat_re];linarith [hr.1])
   (by rw [div_ofNat_re];linarith [hr.2])
   (by rw [div_ofNat_im,hi,abs_div,abs_of_pos (by norm_num:0 < (2:ℝ))];linarith)
 change ‖(Gammaℝ w)⁻¹‖<=_
 rw [Gammaℝ_def,mul_inv_rev,norm_mul,norm_inv,norm_inv,
   norm_cpow_eq_rpow_re_of_pos Real.pi_pos,div_ofNat_re,neg_re,
   neg_div,Real.rpow_neg Real.pi_pos.le,inv_inv]
 rw [norm_inv,div_ofNat_im,hi,abs_div,abs_of_pos (by norm_num:0 < (2:ℝ))] at hh
 calc
   _<=(C*Real.exp (Real.pi*(|z.im|/2)))*Real.pi^(3:ℝ):=by
     gcongr
     . linarith [Real.pi_gt_three]
     . linarith [hr.2]
   _=D*Real.exp (Real.pi*(|z.im|/2)):=by ring
   _<=Real.exp (D*(1+|z.im|))*Real.exp (Real.pi*(1+|z.im|)):=by
     gcongr
     . linarith [Real.add_one_le_exp (D*(1+|z.im|)),mul_nonneg hD (abs_nonneg z.im)]
     . linarith
   _=_:=by rw [<- Real.exp_add,add_mul]
lemma qkk (K:Type) [Field K] [NumberField K]:StripGrowth (q5 K):=by
 let P:=ve K
 obtain ⟨M,hM⟩:=qkz P (-(1/2)) (7/2)
 have hL:StripGrowth P.Λ₀:=StripGrowth.bounded M (fun z ha hb _=>hM z ha hb)
 have hconst (a:ℂ):StripGrowth (fun _=>a):=StripGrowth.bounded ‖a‖ (by simp)
 have hid:StripGrowth (fun z=>z):=by
  refine ⟨4,by norm_num,fun z ha hb ht=>(norm_le_abs_re_add_abs_im _).trans ?_⟩
  have h:|z.re|<=4:=abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [Real.add_one_le_exp (4*(1+|z.im|))]
 have hxi:StripGrowth (v8 K).xi:=by
  change StripGrowth (fun s=>s*(s-1)*P.Λ₀ s+P.f₀)
  simpa only [sub_eq_add_neg] using ((hid.mul (hid.add (hconst (-1)))).mul hL).add (hconst P.f₀)
 let d:=Real.log (discr K).natAbs/2
 have hdisc:StripGrowth (fun z:ℂ=>(Complex.exp (z*(d:ℂ)))⁻¹):=by
  refine StripGrowth.bounded (Real.exp (4*|d|)) (fun z ha hb ht=>?_)
  rw [<- Complex.exp_neg,norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  exact (neg_le_abs _).trans (by rw [abs_mul];gcongr;exact abs_le.mpr ⟨by linarith,by linarith⟩)
 have hR:StripGrowth (fun z=>(Gammaℝ z)⁻¹):=by
  simpa using qlb 0 (by norm_num)
 have hC:StripGrowth (fun z=>(Gammaℂ z)⁻¹):=by
  simpa only [ofReal_one,Gammaℝ_mul_Gammaℝ_add_one,<- mul_inv] using
   hR.mul (qlb 1 (by norm_num))
 have harch:StripGrowth (fun z=>(vm K z)⁻¹):=by
  simpa only [vm,mul_inv,inv_pow,d] using
   (hdisc.mul (hR.pow (nrRealPlaces K))).mul (hC.pow (nrComplexPlaces K))
 obtain ⟨A,hA,h⟩:=harch
 apply StripGrowth.mul (f:=qbn K) (g:=(v8 K).xi) _ hxi
 refine ⟨A,hA,fun z ha hb ht=>?_⟩
 have h1:1<=‖z‖:=by linarith [abs_im_le_norm z]
 have he:=congrArg norm (qer K z)
 rw [norm_mul] at he
 exact (show ‖qbn K z‖<=‖z‖*‖qbn K z‖ by
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (qbn K z))).trans
  (he ▸ h z ha hb ht)
lemma qmn (K:Type) [Field K] [NumberField K] {s:ℂ} (ha:-(1/2:ℝ)<=s.re) (hb:s.re<=7/2):‖q5 K s‖<=Real.exp (vf*Module.finrank ℚ K) * (discr K).natAbs*‖s+2‖^(Module.finrank ℚ K+1):=by
 let n:=Module.finrank ℚ K+1
 let F:=fun z:ℂ=>q5 K z/(z+2)^n
 have hn (z:ℂ) (hz:-(1/2:ℝ)<=z.re):1<=‖z+2‖:=by
   have h:=(le_abs_self _).trans (abs_re_le_norm (z+2))
   simp only [add_re,re_ofNat] at h
   linarith
 have hd (z:ℂ) (hz:-(1/2:ℝ)<=z.re):DifferentiableAt ℂ F z:=by
   exact (qba K z).div (by fun_prop) (pow_ne_zero n (norm_ne_zero_iff.mp (by linarith [hn z hz])))
 have hF:DiffContOnCl ℂ F (re ⁻¹' Ioo (-(1/2:ℝ)) (7/2)):=by
   constructor
   . exact fun z hz=>(hd z hz.1.le).differentiableWithinAt
   . rw [closure_preimage_re,closure_Ioo (by norm_num)]
     exact fun z hz=>(hd z hz.1).continuousAt.continuousWithinAt
 obtain ⟨A,hA,hg⟩:=qkk K
 have hbd (z:ℂ) (hz:z.re=-(1/2:ℝ)\/z.re=7/2) :
     ‖F z‖<=Real.exp (vf*Module.finrank ℚ K)*(discr K).natAbs:=by
   have hza:-(1/2:ℝ)<=z.re:=by rcases hz with h|h <;> norm_num [h]
   rw [show ‖F z‖=‖q5 K z‖/‖z+2‖^n by simp [F],div_le_iff₀ (pow_pos (by linarith [hn z hza]) _)]
   exact qmo K hz
 have h:=PhragmenLindelof.vertical_strip hF (C:=Real.exp (vf*Module.finrank ℚ K)*(discr K).natAbs)
   (by
     refine ⟨1/2,by linarith [Real.pi_gt_three],3*A,Asymptotics.IsBigO.of_bound 1 ?_⟩
     rw [eventually_inf_principal,eventually_comap]
     filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht z he hz
     change |z.im|=t at he
     subst t
     have hlow:=hn z hz.1.le
     change ‖q5 K z/(z+2)^n‖<=1*‖Real.exp _‖
     rw [norm_div,norm_pow,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
     apply (div_le_self (norm_nonneg _) (one_le_pow₀ hlow)).trans
     apply (hg z hz.1.le hz.2.le ht).trans
     apply Real.exp_le_exp.mpr
     have h':=Real.add_one_le_exp (1/2*|z.im|)
     nlinarith [mul_le_mul_of_nonneg_left h' hA,mul_nonneg hA (abs_nonneg z.im)]
   ) (fun z h=>hbd z (Or.inl h)) (fun z h=>hbd z (Or.inr h)) ha hb
 change ‖q5 K s/(s+2)^n‖<=_ at h
 rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (by linarith [hn s ha]) _)] at h
 exact h
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]
def qj4 (t:ℝ):=2*vf*Module.finrank ℚ K +
 Real.log (discr K).natAbs+(Module.finrank ℚ K+1:ℝ)*Real.log (|t|+6)
lemma qli (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (t:ℝ):∀ w∈ball (2+(t:ℂ)*I) (3/2-δ/2), Real.log ‖q5 K w/q5 K (2+(t:ℂ)*I)‖<=qj4 K t:=by
 let c:ℂ:=2+(t:ℂ)*I
 have hc:c.re=2:=by simp [c]
 have hcim:c.im=t:=by simp [c]
 intro w hw
 have hh:‖w-c‖ < 3/2-δ/2:=by simpa only [c,<- dist_eq_norm] using mem_ball.mp hw
 have hre:=abs_re_le_norm (w-c)
 rw [sub_re,hc] at hre
 have hw1:1/2 < w.re:=by linarith [(abs_le.mp hre).1]
 have hw2:w.re<=7/2:=by linarith [(abs_le.mp hre).2]
 have hwb:=qmn K (s:=w) (by linarith) hw2
 have hwpos:=norm_pos_iff.mpr (qbz K hRH hw1)
 have hcpos:=norm_pos_iff.mpr (qbz K hRH (s:=c) (by rw [hc];norm_num))
 have hn:‖w+2‖<=|t|+6:=by
  have h1:=norm_add_le (w-c) (c+2)
  rw [show w-c+(c+2)=w+2 by ring] at h1
  have h2:=norm_le_abs_re_add_abs_im (c+2)
  simp only [add_re,re_ofNat,hc,add_im,im_ofNat,add_zero,hcim] at h2
  norm_num at h2
  linarith
 have hD:(0:ℝ) < (discr K).natAbs:=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hlog:=Real.log_le_log hwpos (hwb.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity)))
 have ht:0 < |t|+6:=by positivity
 rw [Real.log_mul (mul_pos (Real.exp_pos _) hD).ne' (pow_pos ht _).ne',
  Real.log_mul (Real.exp_pos _).ne' hD.ne',Real.log_exp,Real.log_pow] at hlog
 have hc1:1<=‖c-1‖:=by
  have h:=abs_re_le_norm (c-1)
  norm_num [sub_re,hc] at h
  exact h
 have hcZ:=qgr K (s:=c) (by rw [hc];norm_num)
 have hlow:-(vf*Module.finrank ℚ K)<=Real.log ‖q5 K c‖:=by
  rw [qhw K (by intro he;simp [he] at hc),
   (qd0 K).2 c (by rw [hc];norm_num),norm_mul,
   Real.log_mul (by linarith) (norm_ne_zero_iff.mpr (L0.qfp K (by rw [hc];norm_num)))]
  linarith [(abs_le.mp hcZ).1,Real.log_nonneg hc1]
 change Real.log ‖q5 K w/q5 K c‖<=_
 rw [norm_div,Real.log_div hwpos.ne' hcpos.ne']
 simp only [Nat.cast_add,Nat.cast_one] at hlog
 dsimp [qj4]
 linarith
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex NumberField Metric Set Filter
open scoped Topology
lemma qlh (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4) (s:ℂ) (hl:1/2+δ<=s.re) (hr:s.re<=2):‖logDeriv (q5 K) s‖<=48*qj4 K s.im/δ^2:=by
 let c:ℂ:=2+(s.im:ℂ)*I
 have hc:c.re=2:=by simp [c]
 have ht:c.im=s.im:=by simp [c]
 have hR:0 < 3/2-δ/2:=by linarith
 have hz:dist s c<=(3/2-δ/2)-2*(δ/4):=by
  rw [dist_eq_norm,show s-c=((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp [hc,ht],norm_real,Real.norm_eq_abs,
   abs_of_nonpos (by linarith)]
  linarith
 have hn (w:ℂ) (hw:w∈ball c (3/2-δ/2)):q5 K w≠0:=by
  apply qbz K hRH
  have hh:=abs_re_le_norm (w-c)
  rw [sub_re,hc,<- dist_eq_norm] at hh
  linarith [mem_ball.mp hw,(abs_le.mp hh).1]
 have hm:=qli K hRH hδ s.im
 have h0:=hm c (mem_ball_self hR)
 change Real.log ‖q5 K c/q5 K c‖<=_ at h0
 rw [div_self (hn c (mem_ball_self hR)),norm_one,Real.log_one] at h0
 apply (qkm (by linarith:0 < δ/4) hR hz (qba K).differentiableOn hn hm).trans
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg δ)) h0]
lemma qne (K:Type) [Field K] [NumberField K] (t:ℝ):qj4 K t<=(2*|vf|+12) * (Real.log (discr K).natAbs+Module.finrank ℚ K)*(1+|t|):=by
 have hn:(1:ℝ)<=Module.finrank ℚ K:=by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
 have hD:0<=Real.log (discr K).natAbs:=Real.log_nonneg
   (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hlog:=Real.log_le_sub_one_of_pos (show 0 < |t|+6 by positivity)
 let n:ℝ:=Module.finrank ℚ K
 let D:=Real.log (discr K).natAbs
 change 2*vf*n+D+(n+1)*Real.log (|t|+6)<=(2*|vf|+12)*(D+n)*(1+|t|)
 have hn':1<=n:=hn
 have hD':0<=D:=hD
 calc
   _<=2*|vf| *n+D+(2*n)*(|t|+6):=by
     have hp:0<=Real.log (|t|+6):=Real.log_nonneg (by linarith [abs_nonneg t])
     gcongr <;> first | exact le_abs_self _ | linarith
   _<=(2*|vf|+12)*(D+n)*(1+|t|):=by
     nlinarith only [hD',abs_nonneg vf,mul_nonneg (abs_nonneg vf) hD',
       mul_nonneg hD' (abs_nonneg t),mul_nonneg (by linarith:0<=n) (abs_nonneg t),
       mul_nonneg (mul_nonneg (abs_nonneg vf) (by linarith:0<=D+n)) (abs_nonneg t)]
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set MeasureTheory Filter
open scoped Topology
def qab (x:ℝ):ℂ :=
 (Ioc 0 1).indicator (fun t:ℝ=>(1-(t:ℂ))^3/(3*t)) x
lemma qo7 {s:ℂ} (hs:1 < s.re):HasMellin qab s (vp s/(s-1)):=by
 have hm:=hasMellin_cpow_Ioc (-1) (s:=s) (by simp;linarith)
 have h0:=hasMellin_one_Ioc (zero_lt_one.trans hs)
 have h1:=hasMellin_cpow_Ioc 1 (s:=s) (by simp;linarith)
 have h2:=hasMellin_cpow_Ioc 2 (s:=s) (by norm_num;linarith)
 have hA:=hasMellin_const_smul hm.1 (1/3:ℂ)
 have hB:=hasMellin_sub hA.1 h0.1
 have hC:=hasMellin_add hB.1 h1.1
 have hD:=hasMellin_const_smul h2.1 (1/3:ℂ)
 have h:=hasMellin_sub hC.1 hD.1
 rw [hC.2,hB.2,hA.2,hm.2,h0.2,h1.2,hD.2,h2.2] at h
 convert h using 1 <;> first | rfl | skip
 . funext x
   by_cases hx:x∈Ioc (0:ℝ) 1
   . have hx0:(x:ℂ)≠0:=ofReal_ne_zero.mpr hx.1.ne'
     simp [qab,hx,smul_eq_mul,cpow_neg]
     field_simp
     ring
   . simp [qab,hx]
 . have h0':s≠0:=ne_zero_of_re_pos (by linarith)
   have h1':s+1≠0:=ne_zero_of_re_pos (by simp;linarith)
   have h2':s+2≠0:=ne_zero_of_re_pos (by simp;linarith)
   have hm':s-1≠0:=ne_zero_of_re_pos (by simp;linarith)
   simp only [vp,smul_eq_mul,<- sub_eq_add_neg]
   field_simp
   ring
lemma qmt {x:ℝ} (hx:0 < x):mellinInv 2 (fun s=>vp s/(s-1)) x=qab x:=by
 let z (t:ℝ):=(2:ℂ)+(t:ℂ)*I
 have hz (t:ℝ):(z t).re=2:=by simp [z]
 have he (t:ℝ):mellin qab (z t)=vp (z t)/(z t-1) :=
   (qo7 (by rw [hz];norm_num)).2
 have hi:VerticalIntegrable (mellin qab) 2:=by
   apply rieszKernel_integrable.norm.mono'
   . apply AEStronglyMeasurable.congr _ (Filter.Eventually.of_forall fun t=>(he t).symm)
     simp only [div_eq_mul_inv]
     exact rieszKernel_integrable.1.mul (show AEStronglyMeasurable (fun t:ℝ=>(z t-1)⁻¹) from (by dsimp [z];fun_prop:Measurable _).aestronglyMeasurable)
   . filter_upwards with t
     change ‖mellin qab (z t)‖<=‖vp (z t)‖
     rw [he,norm_div]
     apply div_le_self (norm_nonneg _)
     have h:=abs_re_le_norm (z t-1)
     norm_num [hz] at h
     exact h
 have hct:ContinuousAt qab x:=by
   have h:ContinuousAt (fun t:ℝ=>((max (1-t) 0:ℝ):ℂ)^3/(3*t)) x:=by
     apply ContinuousAt.div (by fun_prop) (by fun_prop)
     exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hx.ne')
   apply h.congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with t ht
   by_cases h:t<=1
   . simp [qab,ht,h]
   . simp [qab,h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
 have hd (t:ℝ):mellin qab ((2:ℂ)+(t:ℂ)*I)=_:=he t
 simpa only [mellinInv,hd,z,ofReal_ofNat] using mellinInv_mellin_eq 2 qab hx
   (qo7 (by norm_num:1 < ((2:ℝ):ℂ).re)).1 hi hct
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex MeasureTheory Set Finset NumberField
open scoped Real
lemma qlv (f:ℕ->ℝ) (hf:LSeriesSummable (fun n=>(f n:ℂ)) 2)
   {N:ℕ} (hN:0 < N) :
   (qah f N:ℂ)=(1/(2*Real.pi):ℝ) • ∫ t:ℝ,
     let s:=(2:ℂ)+(t:ℂ)*I
     LSeries (fun n=>(f n:ℂ)) s*((N:ℂ)^s*vp s):=by
 let z (t:ℝ):=(2:ℂ)+(t:ℂ)*I
 let g (n:ℕ):=(f n:ℂ)
 let K (t:ℝ):=(N:ℂ)^(z t)*vp (z t)
 have hN':(0:ℝ) < N:=by exact_mod_cast hN
 have hre (t:ℝ):(z t).re=2:=by simp [z]
 have hzct:Continuous z:=by dsimp [z];fun_prop
 have hK:Integrable K:=by
   apply (rieszKernel_integrable.norm.const_mul ((N:ℝ)^2)).mono'
   . apply Continuous.aestronglyMeasurable
     dsimp only [K,vp]
     apply Continuous.mul
     . exact hzct.const_cpow (.inl (by exact_mod_cast hN.ne':(N:ℂ)≠0))
     . apply Continuous.div continuous_const (by dsimp [z];fun_prop)
       intro t
       apply mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (by rw [hre];norm_num)) _) _
       all_goals apply ne_zero_of_re_pos;norm_num [hre]
   . apply Filter.Eventually.of_forall
     intro t
     change ‖(N:ℂ)^(z t)*vp (z t)‖<=(N:ℝ)^2*‖vp (z t)‖
     rw [norm_mul,norm_natCast_cpow_of_pos hN,hre,Real.rpow_two]
 let F (n:ℕ) (t:ℝ):=LSeries.term g (z t) n*K t
 have hnorm (n:ℕ) (t:ℝ):‖F n t‖=‖LSeries.term g 2 n‖*‖K t‖:=by
   simp only [F,norm_mul,LSeries.norm_term_eq,hre,re_ofNat]
 have hi (n:ℕ):Integrable (F n):=by
   apply (hK.norm.const_mul ‖LSeries.term g 2 n‖).mono'
   . apply AEStronglyMeasurable.mul _ hK.1
     by_cases hn:n=0
     . simp [hn];exact aestronglyMeasurable_const
     . apply Continuous.aestronglyMeasurable
       simp only [LSeries.term_of_ne_zero hn]
       apply Continuous.div continuous_const
       . exact hzct.const_cpow (.inl (by exact_mod_cast hn:(n:ℂ)≠0))
       . intro t
         exact cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
   . exact Filter.Eventually.of_forall fun t=>(hnorm n t).le
 have hs:Summable (fun n=>∫ t,‖F n t‖):=by
   simp_rw [hnorm,integral_const_mul]
   exact hf.norm.mul_right _
 let A:=(1/(2*Real.pi):ℝ)
 have e (n:ℕ):A • (∫ t,F n t)=g n*z7 ((n:ℝ)/N):=by
   by_cases hn:n=0
   . subst n;simp [F,z7]
   have hn':(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn
   rw [<- qoy (div_pos hn' hN'),mellinInv,mul_smul_comm]
   change A • _=A • (g n*_)
   rw [<- integral_const_mul]
   congr 1
   apply integral_congr_ae
   filter_upwards with t
   change LSeries.term g (z t) n*((N:ℂ)^z t*_)=g n*(((((n:ℝ)/N:ℝ):ℂ)^(-z t))*_)
   rw [LSeries.term_of_ne_zero hn,ofReal_div,div_cpow_ofReal_nonneg hn'.le hN'.le]
   simp only [ofReal_natCast,cpow_neg,div_eq_mul_inv,inv_inv,z,ofReal_ofNat]
   ring
 have hswap:=integral_tsum_of_summable_integral_norm hi hs
 have ht (t:ℝ):∑' n,F n t=LSeries g (z t)*K t:=tsum_mul_right
 simp_rw [ht] at hswap
 change _=A • ∫ t,LSeries g (z t)*K t
 simp only [Complex.real_smul] at e ⊢
 rw [<- hswap,<- tsum_mul_left,show (fun n=>(A:ℂ)*∫ t,F n t) =
   (fun n=>g n*z7 ((n:ℝ)/N)) from funext e]
 rw [tsum_eq_sum (s:=Finset.Icc 1 N)]
 . simp only [qah,ofReal_sum,ofReal_mul,ofReal_pow,ofReal_sub,
     ofReal_one,ofReal_div,ofReal_natCast]
   apply Finset.sum_congr rfl
   intro n hn
   have hn':=Finset.mem_Icc.mp hn
   have hpos:(0:ℝ) < n:=by exact_mod_cast (show 0 < n by omega)
   have hle:(n:ℝ)<=N:=by exact_mod_cast hn'.2
   simp [g,z7,div_pos hpos hN',(div_le_one hN').mpr hle]
 . intro n hn
   have hmem:(n:ℝ)/N ∉ Set.Ioc 0 1:=by
     intro h
     exact hn (Finset.mem_Icc.mpr ⟨by
       have:(0:ℝ)<n:=(div_pos_iff_of_pos_right hN').mp h.1
       exact_mod_cast this,by exact_mod_cast (div_le_one hN').mp h.2⟩)
   simp [z7,hmem]
end OMA.H0
end

noncomputable section
namespace OMA.H0
open Complex MeasureTheory Set Filter
open scoped Topology
lemma qmq {f:ℂ->ℂ} {a b C:ℝ} (hab:a<=b) (hd:∀ z:ℂ,a<=z.re->z.re<=b->DifferentiableAt ℂ f z) (hbound:∀ z:ℂ,a<=z.re->z.re<=b->‖f z‖<=C*(1+z.im^2)⁻¹):(∫ t:ℝ,f ((b:ℂ)+(t:ℂ)*I))=∫ t:ℝ,f ((a:ℂ)+(t:ℂ)*I):=by
 let H (t:ℝ):=∫ u in a..b,f ((u:ℂ)+(t:ℂ)*I)
 let V (u T:ℝ):=∫ t in -T..T,f ((u:ℂ)+(t:ℂ)*I)
 have hrect (T:ℝ):H (-T)-H T+I*V b T-I*V a T=0:=by
   let z:ℂ:=(a:ℂ)+((-T:ℝ):ℂ)*I
   let w:ℂ:=(b:ℂ)+(T:ℂ)*I
   have he:=integral_boundary_rect_eq_zero_of_differentiableOn f z w (fun v hv =>
     (hd v (by simpa [z,w,inf_eq_left.mpr hab,sup_eq_right.mpr hab] using hv.1.1)
       (by simpa [z,w,inf_eq_left.mpr hab,sup_eq_right.mpr hab] using hv.1.2)).differentiableWithinAt)
   simpa [z,w,H,V,smul_eq_mul] using he
 have hi (u:ℝ) (hu:u∈Icc a b):Integrable (fun t:ℝ=>f ((u:ℂ)+(t:ℂ)*I)):=by
   apply (integrable_inv_one_add_sq.const_mul C).mono'
   . apply Continuous.aestronglyMeasurable
     apply continuous_iff_continuousAt.mpr
     intro t
     exact (hd _ (by simpa using hu.1) (by simpa using hu.2)).continuousAt.comp (by fun_prop)
   . exact Eventually.of_forall fun t=>by simpa using hbound ((u:ℂ)+(t:ℂ)*I) (by simpa using hu.1) (by simpa using hu.2)
 have hH (T:ℝ):‖H T‖<=C*(1+T^2)⁻¹*|b-a|:=by
   apply intervalIntegral.norm_integral_le_of_norm_le_const
   intro u hu
   rw [uIoc_of_le hab] at hu
   simpa using hbound ((u:ℂ)+(T:ℂ)*I) (by simpa using hu.1.le) (by simpa using hu.2)
 have ht:Tendsto (fun T:ℝ=>C*(1+T^2)⁻¹*|b-a|) atTop (𝓝 0):=by
   have he:Tendsto (fun T:ℝ=>(1+T^2)⁻¹) atTop (𝓝 0) :=
     tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun T:ℝ=>by linarith:∀ T:ℝ,T^2<=1+T^2) (tendsto_pow_atTop (by decide:2≠0)))
   simpa using (he.const_mul C).mul_const |b-a|
 have hp:Tendsto H atTop (𝓝 0):=squeeze_zero_norm hH ht
 have hm:Tendsto (fun T:ℝ=>H (-T)) atTop (𝓝 0) :=
   squeeze_zero_norm (fun T=>by simpa using hH (-T)) ht
 have hv (u:ℝ) (hu:u∈Icc a b):Tendsto (V u) atTop (𝓝 (∫ t:ℝ,f ((u:ℂ)+(t:ℂ)*I))) :=
   intervalIntegral_tendsto_integral (hi u hu) tendsto_neg_atTop_atBot tendsto_id
 have he:=(((hm.sub hp).add ((hv b ⟨hab,le_rfl⟩).const_mul I)).sub ((hv a ⟨le_rfl,hab⟩).const_mul I))
 have hz:=tendsto_nhds_unique (he.congr hrect) tendsto_const_nhds
 simpa [sub_eq_zero,I_ne_zero] using hz
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex NumberField Set Filter MeasureTheory
open scoped Topology
lemma qn8 (s:ℂ) (hs:1/2<=s.re):‖vp s‖<=54/(1+|s.im|)^3:=by
 have hb (k:ℕ):1+|s.im|<=3*‖s+k‖:=by
  have hr:=(le_abs_self _).trans (abs_re_le_norm (s+k))
  have hi:=abs_im_le_norm (s+k)
  simp only [add_re,natCast_re,add_im,natCast_im,add_zero] at *
  linarith [Nat.cast_nonneg (α:=ℝ) k]
 have h0:=hb 0
 have h1:=hb 1
 have h2:=hb 2
 norm_num at h0 h1 h2
 rw [vp,norm_div,norm_ofNat,norm_mul,norm_mul,
  div_le_div_iff₀ (by
   have h:=abs_nonneg s.im
   exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)]
 have he:=mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
 nlinarith only [he]
def v4 (K:Type) [Field K] [NumberField K] (δ:ℝ) :=
 2592*(2*|vf|+12)*(Real.log (discr K).natAbs+Module.finrank ℚ K)/δ^2
def qb7 (K:Type) [Field K] [NumberField K] (y:ℝ) (s:ℂ) :=
 -logDeriv (q5 K) s*((y:ℂ)^s*vp s)
lemma qhe (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K) {δ y:ℝ} (hδ:0 < δ) (hδ':δ<=1/4) (hy:0 < y) (s:ℂ) (hl:1/2+δ<=s.re) (hr:s.re<=2):‖qb7 K y s‖<=(y^s.re*v4 K δ)*(1+s.im^2)⁻¹:=by
 let B:=(2*|vf|+12)*(Real.log (discr K).natAbs+Module.finrank ℚ K)
 have hD:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hB:0<=B:=by dsimp [B];positivity
 have hlb:=(qlh K hRH hδ hδ' s hl hr).trans
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (qne K s.im) (by norm_num:(0:ℝ)<=48)) (sq_nonneg δ))
 have ht:=qn8 s (by linarith)
 have hpos:0 < 1+|s.im|:=by positivity
 rw [qb7,norm_mul,norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos hy]
 calc
   _<=(48*(B*(1+|s.im|))/δ^2)*(y^s.re*(54/(1+|s.im|)^3)):=by
     exact mul_le_mul hlb (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hy.le _)) (by positivity) (by positivity)
   _=y^s.re*v4 K δ/(1+|s.im|)^2:=by
     dsimp [B,v4];field_simp;ring
   _<=_:=by
     rw [<- div_eq_mul_inv]
     apply div_le_div_of_nonneg_left (by dsimp [v4];positivity) (by positivity)
     nlinarith [sq_abs s.im,abs_nonneg s.im]
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Complex Set Filter MeasureTheory NumberField
open scoped Real Topology
lemma ql3 (K:Type) [Field K] [NumberField K]:LSeriesSummable (fun n=>(L0.qh K n:ℂ)) 2:=by
 let d:ℝ:=Module.finrank ℚ K
 have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(2:ℂ)) (by norm_num)).norm.mul_left d
 apply h.of_norm_bounded
 intro n
 rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
 split_ifs
 . simp
 . simp only [Complex.norm_of_nonneg (L0.v5 K n),
     Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
   rw [<- mul_div_assoc]
   exact div_le_div_of_nonneg_right (L0.qdl K n) (by positivity)
lemma qpo (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K) {y:ℝ} (hy:0 < y) {s:ℂ} (hs:1/2 < s.re):DifferentiableAt ℂ (qb7 K y) s:=by
 have hd:=qba K
 have hl:=(hd.deriv s).div (hd s) (qbz K hRH hs)
 unfold qb7 vp logDeriv
 apply hl.neg.mul
 apply DifferentiableAt.mul
 . apply DifferentiableAt.const_cpow differentiableAt_id
   exact Or.inl (ofReal_ne_zero.mpr hy.ne')
 . apply DifferentiableAt.div (by fun_prop) (by fun_prop)
   apply mul_ne_zero (mul_ne_zero _ _) _
   all_goals apply ne_zero_of_re_pos
   . linarith
   . simp only [add_re,one_re];linarith
   . simp only [add_re,re_ofNat];linarith
lemma qhf (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4)
   {N:ℕ} (hN:1<=N) :
   (N:ℝ)/3-1-(N:ℝ)^(1/2+δ)*v4 K δ<=qah (L0.qh K) N /\
   qah (L0.qh K) N<=(N:ℝ)/3 +
     (N:ℝ)^(1/2+δ)*v4 K δ:=by
 let y:ℝ:=N
 have hy:1<=y:=by dsimp [y];exact_mod_cast hN
 have hy':0 < y:=by linarith
 let σ:=1/2+δ
 let z (u t:ℝ):ℂ:=(u:ℂ)+(t:ℂ)*I
 have hre (u t:ℝ):(z u t).re=u:=by simp [z]
 have him (u t:ℝ):(z u t).im=t:=by simp [z]
 let F:=qb7 K y
 have hert:0<=v4 K δ:=by
   have hd:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   dsimp [v4];positivity
 have hdiff (s:ℂ) (h:σ<=s.re):DifferentiableAt ℂ F s :=
   qpo K hRH hy' (by dsimp [σ] at h;linarith)
 have hbd (u t:ℝ) (hu:u∈Icc σ 2) :
     ‖F (z u t)‖<=y^u*v4 K δ*(1+t^2)⁻¹:=by
   simpa only [hre,him] using qhe K hRH hδ hδ' hy' (z u t)
     (by rw [hre];exact hu.1) (by rw [hre];exact hu.2)
 have hσ:σ<=2:=by dsimp [σ];linarith
 have hint (u:ℝ) (hu:u∈Icc σ 2):Integrable (fun t=>F (z u t)):=by
   apply (integrable_inv_one_add_sq.const_mul (y^u*v4 K δ)).mono' _ (.of_forall fun t=>hbd u t hu)
   apply Continuous.aestronglyMeasurable
   apply continuous_iff_continuousAt.mpr
   intro t
   exact (hdiff _ (by rw [hre];exact hu.1)).continuousAt.comp (by dsimp [z];fun_prop)
 have hshift:(∫ t,F (z 2 t))=∫ t,F (z σ t):=by
   apply qmq (C:=y^(2:ℝ)*v4 K δ) hσ (fun s hl _=>hdiff s hl)
   intro s hl hr
   apply (qhe K hRH hδ hδ' hy' s hl hr).trans
   gcongr
 let P (t:ℝ):=(y:ℂ)^(z 2 t)*(vp (z 2 t)/(z 2 t-1))
 have hP:Integrable P:=by
   apply (rieszKernel_integrable.norm.const_mul (y^2)).mono'
   . apply AEStronglyMeasurable.mul
     . apply Continuous.aestronglyMeasurable
       exact (show Continuous (z 2) by dsimp [z];fun_prop).const_cpow (.inl (ofReal_ne_zero.mpr hy'.ne'))
     . simp only [div_eq_mul_inv]
       exact rieszKernel_integrable.1.mul (show Measurable (fun t=>(z 2 t-1)⁻¹) by dsimp [z];fun_prop).aestronglyMeasurable
   . filter_upwards with t
     have hn:=abs_re_le_norm (z 2 t-1)
     norm_num [hre] at hn
     change ‖(y:ℂ)^z 2 t*(vp (z 2 t)/(z 2 t-1))‖<=y^2*‖vp (z 2 t)‖
     rw [norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos hy',hre,Real.rpow_two]
     exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hn) (sq_nonneg _)
 let A:=(1/(2*Real.pi):ℝ)
 have hPval:A • (∫ t,P t)=qab y⁻¹:=by
   have h:=qmt (inv_pos.mpr hy')
   simpa only [mellinInv,ofReal_inv,inv_cpow_ofReal_nonneg hy'.le,cpow_neg,inv_inv,ofReal_ofNat,smul_eq_mul,P,z,A] using h
 have hid (t:ℝ):LSeries (fun n=>(L0.qh K n:ℂ)) (z 2 t) *
     ((y:ℂ)^z 2 t*vp (z 2 t))=P t+F (z 2 t):=by
   let s:=z 2 t
   have hs:1 < s.re:=by change 1 < (z 2 t).re;rw [hre];norm_num
   have he:qes K =ᶠ[𝓝 s] dedekindZeta K :=
     Filter.mem_of_superset ((isOpen_Ioi.preimage continuous_re).mem_nhds hs) (fun w hw=>(qd0 K).2 w hw)
   rw [L0.qmv K hs,<- (logDeriv_congr_nhds he).eq_of_nhds,
     ql0 K (by intro h;change s=1 at h;simp [h] at hs)
       (qbz K hRH (by linarith))]
   dsimp [P,F,qb7];ring
 have he:=qlv (L0.qh K) (ql3 K) hN
 change _=A • ∫ t,LSeries _ (z 2 t)*((y:ℂ)^z 2 t*vp (z 2 t)) at he
 simp_rw [hid] at he
 rw [integral_add hP (hint 2 ⟨hσ,le_rfl⟩),smul_add,hPval,hshift] at he
 have hm:=congrArg Complex.re he
 rw [add_re,ofReal_re] at hm
 have hv:0 < y⁻¹:=inv_pos.mpr hy'
 have hv':y⁻¹<=1:=inv_le_one_of_one_le₀ hy
 have hi:y⁻¹∈Ioc 0 1:=⟨hv,hv'⟩
 have heq:qab y⁻¹=((((1-y⁻¹)^3*y/3:ℝ)):ℂ):=by
   simp [qab,hi,div_eq_mul_inv,inv_inv];ring
 have hp:(qab y⁻¹).re<=y/3:=by
   rw [heq,ofReal_re]
   have hpow:(1-y⁻¹)^3<=1:=pow_le_one₀ (by linarith) (by linarith)
   linarith [mul_le_mul_of_nonneg_right hpow hy'.le]
 have hp_lo:y/3-1<=(qab y⁻¹).re:=by
   rw [heq,ofReal_re]
   have h1:(1-y⁻¹)^3*y/3-(y/3-1)=y⁻¹*(1-y⁻¹/3):=by
     field_simp [hy'.ne'];ring
   have h2:0<=y⁻¹*(1-y⁻¹/3):=mul_nonneg hv.le (by linarith)
   linarith
 have hb:‖∫ t,F (z σ t)‖<=y^σ*v4 K δ*Real.pi:=by
   apply (norm_integral_le_integral_norm _).trans
   rw [<- integral_univ_inv_one_add_sq,<- integral_const_mul]
   exact integral_mono (hint σ ⟨le_rfl,hσ⟩).norm (integrable_inv_one_add_sq.const_mul _)
     (fun t=>hbd σ t ⟨le_rfl,hσ⟩)
 have hh:=abs_re_le_norm (A • (∫ t,F (z σ t)))
 rw [norm_smul,Real.norm_of_nonneg (by dsimp [A];positivity)] at hh
 have hA:0<=A:=by dsimp [A];positivity
 have hh':=hh.trans (mul_le_mul_of_nonneg_left hb hA)
 have e:A*(y^σ*v4 K δ*Real.pi)=y^σ*v4 K δ/2:=by
   dsimp [A];field_simp
 have habs:|(A • ∫ t,F (z σ t)).re|<=y^σ*v4 K δ:=by
   have hnn:0<=y^σ*v4 K δ:=by positivity
   linarith
 rw [abs_le] at habs
 change y/3-1-y^σ*v4 K δ<=_/\_<=y/3+y^σ*v4 K δ
 constructor <;> linarith
lemma qlu (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ<=1/4)
   {N:ℕ} (hN:1<=N) :
   qah (L0.qh K) N<=(N:ℝ)/3 +
     (N:ℝ)^(1/2+δ)*v4 K δ :=
 (qhf K hRH hδ hδ' hN).2
end OMA.H0
end
noncomputable section
namespace OMA.H0
open NumberField Finset
lemma qkg:∃ C:ℝ,0 < C /\ ∀ (K:Type) [Field K] [NumberField K],ERH.ExtendedRiemannHypothesis K → ∀ x:ℕ,4<=Real.log x → ∑ n∈Icc 1 x,L0.qh K n<=(8/3:ℝ)*x + C*Real.sqrt x*(Real.log x)^2 * (Real.log (discr K).natAbs+Module.finrank ℚ K):=by
 let B:=2592*(2*|vf|+12)
 refine ⟨32*Real.exp 1*B,by dsimp [B];positivity,?_⟩
 intro K _ _ hRH x hx
 have hx0:0 < x:=by
  by_contra! h
  have he:x=0:=by omega
  norm_num [he] at hx
 have hx':(0:ℝ)<x:=by exact_mod_cast hx0
 let y:ℝ:=2*x
 have hy:0 < y:=by dsimp [y];positivity
 have hylog:Real.log y=Real.log 2+Real.log x:=Real.log_mul (by norm_num) hx'.ne'
 have hlog:4<=Real.log y:=by linarith [Real.log_nonneg (by norm_num:(1:ℝ)<=2)]
 have hlog':0 < Real.log y:=by linarith
 let δ:=1/Real.log y
 have hδ:0 < δ:=by dsimp [δ];positivity
 have hδ':δ<=1/4:=by dsimp [δ];rw [div_le_div_iff₀ hlog' (by norm_num)];linarith
 have ha:=qlu K hRH hδ hδ' (N:=2*x) (by omega)
 have hb:=qn6 _ (L0.v5 K) hx0
 push_cast at ha
 change _<=y/3+y^(1/2+δ)*v4 K δ at ha
 have hpow:y^(1/2+δ)=Real.sqrt y*Real.exp 1:=by
  rw [Real.rpow_add hy,<- Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy]
  dsimp [δ];rw [mul_one_div_cancel hlog'.ne']
 have hd:0<=Real.log (discr K).natAbs+Module.finrank ℚ K:=by
  have:=Real.log_nonneg (show 1<=((discr K).natAbs:ℝ) by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
  positivity
 have hE:v4 K δ=B*(Real.log (discr K).natAbs+Module.finrank ℚ K)*(Real.log y)^2:=by
  dsimp [v4,B,δ];simp only [div_eq_mul_inv,one_mul,<- inv_pow,inv_inv]
 have hyroot:Real.sqrt y<=2*Real.sqrt x:=by
  rw [show y=2*(x:ℝ) from rfl,Real.sqrt_mul (by norm_num:0<=(2:ℝ))]
  gcongr;exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
 have hlogsq:(Real.log y)^2<=(2*Real.log x)^2:=by
  gcongr
  linarith [Real.log_le_sub_one_of_pos (by norm_num:0 < (2:ℝ))]
 rw [hpow,hE] at ha
 have hB:0<=B:=by dsimp [B];positivity
 have hprod:=mul_le_mul (mul_le_mul_of_nonneg_right hyroot (Real.exp_pos 1).le)
  (mul_le_mul_of_nonneg_left hlogsq (mul_nonneg hB hd))
  (by positivity) (by positivity)
 dsimp [y] at ha hprod
 linarith only [hb,ha,hprod]
end OMA.H0
end

noncomputable section
namespace OMA.A0
open Filter Finset Real NumberField Polynomial Ideal
open scoped Classical Topology NumberField
def qd2 (f:ℕ->ℝ) (N:ℕ):ℝ :=
 ∑ n∈Icc 1 N,f n*((N:ℝ)-n)^2
lemma qpu (f:ℕ->ℝ) {N:ℕ} (hN:1<=N):qd2 f N=(N:ℝ)^2*OMA.H0.qah f N:=by
 have hN0:(N:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 simp only [qd2,OMA.H0.qah,mul_sum]
 refine sum_congr rfl fun n _=>?_
 field_simp [hN0]
lemma qit (f:ℕ->ℝ) (hf:∀ n,0<=f n) (N H:ℕ):2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n) <= qd2 f (N+2*H)-2*qd2 f (N+H)+qd2 f N /\ qd2 f (N+2*H)-2*qd2 f (N+H)+qd2 f N <= 2*(H:ℝ)^2*(∑ n∈Icc 1 (N+2*H),f n):=by
 let w (M n:ℕ):ℝ:=if n<=M then ((M:ℝ)-n)^2 else 0
 have hT (M:ℕ) (hM:M<=N+2*H) :
     qd2 f M=∑ n∈Icc 1 (N+2*H),f n*w M n:=by
   rw [qd2,<- sum_subset (Icc_subset_Icc_right hM)]
   . refine sum_congr rfl fun n hn=>?_
     simp [w,(mem_Icc.mp hn).2]
   . intro n hn hnm
     have hgt:¬ n<=M:=fun h=>hnm (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,h⟩)
     simp [w,hgt]
 have hdiff:qd2 f (N+2*H)-2*qd2 f (N+H)+qd2 f N =
     ∑ n∈Icc 1 (N+2*H),f n*(w (N+2*H) n-2*w (N+H) n+w N n):=by
   rw [hT (N+2*H) le_rfl,hT (N+H) (by omega),hT N (by omega),mul_sum,<- sum_sub_distrib,
     <- sum_add_distrib]
   refine sum_congr rfl fun n _=>by ring
 let Δ (n:ℕ):ℝ:=w (N+2*H) n-2*w (N+H) n+w N n
 have hΔ_eq (n:ℕ) (hn:n<=N):Δ n=2*(H:ℝ)^2:=by
   have h1:n<=N+H:=by omega
   have h2:n<=N+2*H:=by omega
   simp only [Δ,w,hn,h1,h2,↓reduceIte]
   push_cast;ring
 have hΔ_bounds (n:ℕ) (hn:n<=N+2*H):0<=Δ n/\Δ n<=2*(H:ℝ)^2:=by
   by_cases h1:n<=N
   . rw [hΔ_eq n h1];exact ⟨by positivity,le_rfl⟩
   . by_cases h2:n<=N+H
     . simp only [Δ,w,hn,h2,h1,↓reduceIte,add_zero]
       have hval:(((N+2*H:ℕ):ℝ)-n)^2-2*(((N+H:ℕ):ℝ)-n)^2 =
           2*(H:ℝ)^2-((n:ℝ)-N)^2:=by push_cast;ring
       rw [hval]
       have hle:((n:ℝ)-N)<=H:=by
         have:(n:ℝ)<=(N:ℝ)+H:=by exact_mod_cast h2
         linarith
       have hnn:0<=((n:ℝ)-N):=by
         have:(N:ℝ)<=n:=by exact_mod_cast (show N<=n by omega)
         linarith
       have hsq:((n:ℝ)-N)^2<=(H:ℝ)^2:=by nlinarith
       exact ⟨by nlinarith,by nlinarith [sq_nonneg ((n:ℝ)-N)]⟩
     . simp only [Δ,w,hn,h2,h1,↓reduceIte,mul_zero,sub_zero,add_zero]
       have hnn:0<=(((N+2*H:ℕ):ℝ)-n):=by
         have:(n:ℝ)<=(N+2*H:ℕ):=by exact_mod_cast hn
         linarith
       have hle:(((N+2*H:ℕ):ℝ)-n)<=H:=by
         have:(N+H:ℕ)<=n:=by omega
         have:(N:ℝ)+H<=n:=by exact_mod_cast this
         push_cast;linarith
       have hsq:(((N+2*H:ℕ):ℝ)-n)^2<=(H:ℝ)^2:=by nlinarith
       exact ⟨sq_nonneg _,by nlinarith⟩
 rw [hdiff]
 constructor
 . calc 2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n)
       = ∑ n∈Icc 1 N,f n*Δ n:=by
         rw [mul_sum]
         refine sum_congr rfl fun n hn=>by rw [hΔ_eq n (mem_Icc.mp hn).2];ring
     _<=∑ n∈Icc 1 (N+2*H),f n*Δ n :=
         sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun n hn _ =>
           mul_nonneg (hf n) (hΔ_bounds n (mem_Icc.mp hn).2).1
 . calc ∑ n∈Icc 1 (N+2*H),f n*Δ n
       <= ∑ n∈Icc 1 (N+2*H),f n*(2*(H:ℝ)^2) :=
         sum_le_sum fun n hn=>mul_le_mul_of_nonneg_left (hΔ_bounds n (mem_Icc.mp hn).2).2 (hf n)
     _=2*(H:ℝ)^2*(∑ n∈Icc 1 (N+2*H),f n):=by rw [<- sum_mul,mul_comm]
lemma qkb (K:Type) [Field K] [NumberField K] (hRH:ERH.ExtendedRiemannHypothesis K):Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,L0.qh K n)/N) atTop (𝓝 1):=by
 let f:=L0.qh K
 let E:=OMA.H0.v4 K (1/4)
 have hE:0<=E:=by
   have hd:0<=Real.log (discr K).natAbs:=Real.log_nonneg (by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   dsimp [E,OMA.H0.v4];positivity
 let Err (M:ℕ):ℝ:=(M:ℝ)^2+(M:ℝ)^2*(M:ℝ)^(3/4:ℝ)*E
 have hErr_mono {a b:ℕ} (hab:a<=b):Err a<=Err b:=by
   have h:(a:ℝ)<=b:=Nat.cast_le.mpr hab
   dsimp [Err]
   gcongr
 have hT_abs {M:ℕ} (hM:1<=M):|qd2 f M-(M:ℝ)^3/3|<=Err M:=by
   have hbd:=OMA.H0.qhf K hRH (δ:=1/4) (by norm_num) le_rfl hM
   rw [show (1/2+1/4:ℝ)=3/4 by norm_num] at hbd
   have hM0:0<=(M:ℝ)^2:=sq_nonneg _
   have h1:=mul_le_mul_of_nonneg_left hbd.1 hM0
   have h2:=mul_le_mul_of_nonneg_left hbd.2 hM0
   rw [<- qpu f hM] at h1 h2
   rw [abs_le]
   dsimp [Err]
   constructor <;> nlinarith only [h1,h2,hM0]
 have hcube (a b:ℝ):(a+2*b)^3/3-2*(a+b)^3/3+a^3/3 =
     2*b^2*(a+b):=by ring
 rw [Metric.tendsto_nhds]
 intro ε hε
 let η:ℝ:=min (ε/4) (1/4)
 have hη_pos:0 < η:=lt_min (by positivity) (by norm_num)
 have hη_le_eps:η<=ε/4:=min_le_left _ _
 have hη_le_qtr:η<=1/4:=min_le_right _ _
 have hNat:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have h_inv:Tendsto (fun N:ℕ=>(32/η^2)/(N:ℝ)) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop hNat
 have h_rpow:Tendsto (fun N:ℕ=>(32*(2:ℝ)^(3/4:ℝ)*E/η^2)/(N:ℝ)^(1/4:ℝ))
     atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 1/4)).comp hNat)
 have h_sum_lim:=h_inv.add h_rpow
 rw [add_zero] at h_sum_lim
 filter_upwards [eventually_ge_atTop (⌈4/η⌉₊+4),
   h_sum_lim.eventually_lt_const (show 0 < ε/4 by positivity)] with N hN hsmall
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hηN:4<=η*N:=by
   have h1:4/η<=(N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4/η⌉₊<=N by omega))
   rw [mul_comm]
   exact (div_le_iff₀ hη_pos).mp h1
 let H:ℕ:=⌊η*N⌋₊
 have hH_le:(H:ℝ)<=η*N:=Nat.floor_le (by positivity)
 have hH_ge:η*N/2<=H:=by
   have:=Nat.lt_floor_add_one (η*N)
   linarith only [this,hηN]
 have hH_pos:0 < (H:ℝ):=by linarith only [hH_ge,hηN]
 have hH_nat_pos:1<=H:=by
   by_contra! h0
   have:H=0:=by omega
   simp [this] at hH_pos
 have h2H_lt:2*H < N:=by
   have:(2*H:ℝ) < N:=by nlinarith only [hH_le,hη_le_qtr,hNpos]
   exact_mod_cast this
 have hN2H_le:N+2*H<=2*N:=by omega
 have hErr_2N:2*Err (2*N)/((H:ℝ)^2*N) < ε/4:=by
   have hH2:(η*N/2)^2<=(H:ℝ)^2:=by nlinarith only [hH_ge,hH_pos,hηN]
   have hErr_nn:0<=Err (2*N):=by dsimp [Err];positivity
   have h1:2*Err (2*N)/((H:ℝ)^2*N) <=
       2*Err (2*N)/((η*N/2)^2*N):=by
     gcongr
   have h2:2*Err (2*N)/((η*N/2)^2*N) =
       (32/η^2)/(N:ℝ)+(32*(2:ℝ)^(3/4:ℝ)*E/η^2)/(N:ℝ)^(1/4:ℝ):=by
     dsimp [Err]
     push_cast
     rw [Real.mul_rpow (by norm_num:(0:ℝ)<=2) hNpos.le]
     have hN14:(N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ)=(N:ℝ):=by
       rw [<- Real.rpow_add hNpos];norm_num
     have hN14_pos:(0:ℝ) < (N:ℝ)^(1/4:ℝ):=Real.rpow_pos_of_pos hNpos _
     field_simp [hη_pos.ne',hNpos.ne',hN14_pos.ne']
     calc (2:ℝ)^5*(1+(2:ℝ)^(3/4:ℝ)*(N:ℝ)^(3/4:ℝ)*E)*(N:ℝ)^(1/4:ℝ)
         = 32*((N:ℝ)^(1/4:ℝ) +
             ((N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ))*(2:ℝ)^(3/4:ℝ)*E):=by ring
       _=32*((N:ℝ)^(1/4:ℝ)+(N:ℝ)*(2:ℝ)^(3/4:ℝ)*E):=by rw [hN14]
   linarith only [h1,h2,hsmall]
 have hUp:(∑ n∈Icc 1 N,f n)/N < 1+ε:=by
   have hsand:=(qit f (L0.v5 K) N H).1
   have hA:=(abs_le.mp (hT_abs (M:=N+2*H) (by omega))).2
   have hB:=(abs_le.mp (hT_abs (M:=N+H) (by omega))).1
   have hC:=(abs_le.mp (hT_abs (M:=N) (by omega))).2
   have hE1:Err N<=Err (2*N):=hErr_mono (by omega)
   have hE2:Err (N+H)<=Err (2*N):=hErr_mono (by omega)
   have hE3:Err (N+2*H)<=Err (2*N):=hErr_mono hN2H_le
   have hmain:(((N+2*H:ℕ):ℝ)^3/3-2*((N+H:ℕ):ℝ)^3/3+(N:ℝ)^3/3) =
       2*(H:ℝ)^2*((N:ℝ)+H):=by push_cast;exact hcube N H
   have hcomb:2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n) <=
       2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N):=by
     linarith only [hsand,hA,hB,hC,hE1,hE2,hE3,hmain]
   have hden:0 < 2*(H:ℝ)^2*N:=by positivity
   have hdiv:(∑ n∈Icc 1 N,f n)/N<=((N:ℝ)+H)/N+2*Err (2*N)/((H:ℝ)^2*N):=by
     have hmul:=mul_le_mul_of_nonneg_right hcomb hNpos.le
     have hstep:(∑ n∈Icc 1 N,f n)/N <=
         (2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N))/(2*(H:ℝ)^2*N):=by
       rw [div_le_div_iff₀ hNpos hden]
       linarith only [hmul]
     have hsimp:(2*(H:ℝ)^2*((N:ℝ)+H)+4*Err (2*N))/(2*(H:ℝ)^2*N) =
         ((N:ℝ)+H)/N+2*Err (2*N)/((H:ℝ)^2*N):=by
       field_simp [hH_pos.ne',hNpos.ne'];ring
     linarith only [hstep,hsimp]
   have hNH:((N:ℝ)+H)/N<=1+η:=by
     rw [div_le_iff₀ hNpos];linarith only [hH_le]
   linarith only [hdiv,hNH,hErr_2N,hη_le_eps,hε]
 have hLo:1 - ε < (∑ n∈Icc 1 N,f n)/N:=by
   let N':ℕ:=N-2*H
   have hN'_add:N'+2*H=N:=by omega
   have hsand:=(qit f (L0.v5 K) N' H).2
   rw [hN'_add] at hsand
   have hA:=(abs_le.mp (hT_abs (M:=N) (by omega))).1
   have hB:=(abs_le.mp (hT_abs (M:=N'+H) (by omega))).2
   have hC:=(abs_le.mp (hT_abs (M:=N') (by omega))).1
   have hE1:Err N'<=Err (2*N):=hErr_mono (by omega)
   have hE2:Err (N'+H)<=Err (2*N):=hErr_mono (by omega)
   have hE3:Err N<=Err (2*N):=hErr_mono (by omega)
   have hmain:((N:ℝ)^3/3-2*((N'+H:ℕ):ℝ)^3/3+(N':ℝ)^3/3) =
       2*(H:ℝ)^2*((N':ℝ)+H):=by
     have hNeq:(N:ℝ)=(N':ℝ)+2*H:=by exact_mod_cast hN'_add.symm
     rw [hNeq];push_cast;exact hcube N' H
   have hcomb:2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N) <=
       2*(H:ℝ)^2*(∑ n∈Icc 1 N,f n):=by
     linarith only [hsand,hA,hB,hC,hE1,hE2,hE3,hmain]
   have hden:0 < 2*(H:ℝ)^2*N:=by positivity
   have hstep:(2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N))/(2*(H:ℝ)^2*N) <=
       (∑ n∈Icc 1 N,f n)/N:=by
     have hmul:=mul_le_mul_of_nonneg_right hcomb hNpos.le
     rw [div_le_div_iff₀ hden hNpos]
     linarith only [hmul]
   have hsimp:(2*(H:ℝ)^2*((N':ℝ)+H)-4*Err (2*N))/(2*(H:ℝ)^2*N) =
       ((N':ℝ)+H)/N-2*Err (2*N)/((H:ℝ)^2*N):=by
     field_simp [hH_pos.ne',hNpos.ne'];ring
   have hNH:1 - η<=((N':ℝ)+H)/N:=by
     rw [le_div_iff₀ hNpos]
     have hNeq:(N':ℝ)+2*H=N:=by exact_mod_cast hN'_add
     linarith only [hNeq,hH_le]
   linarith only [hstep,hsimp,hNH,hErr_2N,hη_le_eps,hε]
 rw [Real.dist_eq,abs_lt]
 constructor <;> linarith only [hUp,hLo]

end OMA.A0
end

theorem OMA.solution : OMA.R_mo_504015_R3_H2_R1.H1 :=
  ⟨OMA.H0.qkg, OMA.A0.qkb⟩
