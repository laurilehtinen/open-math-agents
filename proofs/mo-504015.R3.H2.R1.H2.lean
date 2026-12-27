import OMAReductions.R_mo_504015_R3_H2_R1
import Mathlib

/-!
Proves `OMA.R_mo_504015_R3_H2_R1.H2`: Hooley's Kummer-degree, Selberg-sieve, and density argument
plus bridge from positive prime density to `mo-504015`. Adapted under Apache-2.0 from
`open-math-agents` `proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i.lean`
and `openai/math` (`ExtendedRiemannHypothesis/FormalConjectures.lean`).
-/

section ArtinCompatDefs
open Filter Polynomial
open scoped Topology

namespace Set
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)
end Set

namespace ERH
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2
end ERH

namespace ArtinPrimitiveRootsConjecture
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ERH.ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p - 1 : ℕ)}
end ArtinPrimitiveRootsConjecture

namespace L0
open NumberField
abbrev q8 (K : Type*) [Field K] [NumberField K] := {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}
end L0

namespace D0
open NumberField
lemma qag {K : Type*} [Field K] [NumberField K] {p_ : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}} :
    2 ≤ Ideal.absNorm p_.1 := by
  have : p_.1.IsPrime := p_.2.1
  have h0 : Ideal.absNorm p_.1 ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact p_.2.2
  have h1 : Ideal.absNorm p_.1 ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact p_.2.1.ne_top
  omega
end D0

end ArtinCompatDefs

noncomputable section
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

end

noncomputable section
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

end

noncomputable section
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

end

noncomputable section
namespace Artin
open Polynomial
noncomputable def qw (a:ℤ) (k:ℕ):ℕ :=
 Module.finrank ℚ (X^k-C (a:ℚ)).SplittingField
end Artin
section
namespace Artin.K0
open Polynomial IntermediateField
abbrev zh (a:ℤ) (k:ℕ):=(X^k-C (a:ℚ)).SplittingField
instance kfIsSplittingField (a:ℤ) (k:ℕ):IsSplittingField ℚ (zh a k) (X^k-C (a:ℚ)) :=
 Polynomial.IsSplittingField.splittingField _
variable {a:ℤ} {k:ℕ}
lemma qoi (hk:k≠0):(X^k-C (a:ℚ))≠0 :=
 Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk) _
lemma qen (hk:k≠0) {x:zh a k}:x∈(X^k-C (a:ℚ)).rootSet (zh a k)<->x^k=a:=by
 rw [mem_rootSet_of_ne (qoi hk)]
 simp [sub_eq_zero]
lemma qok (ha:a≠0) (hk:k≠0):Fintype.card ((X^k-C (a:ℚ)).rootSet (zh a k))=k:=by
 rw [card_rootSet_eq_natDegree (separable_X_pow_sub_C _ (by exact_mod_cast hk)
  (by exact_mod_cast ha)) (IsSplittingField.splits (zh a k) _),natDegree_X_pow_sub_C]
lemma qjn (ha:a≠0) (hk:k≠0):∃ α:zh a k,α^k=a:=by
 have:Nonempty ((X^k-C (a:ℚ)).rootSet (zh a k)):=by
  rw [<- Fintype.card_pos_iff,qok ha hk];exact Nat.pos_of_ne_zero hk
 obtain ⟨⟨α,hα⟩⟩:=this
 exact ⟨α,(qen hk).1 hα⟩
lemma qb0 (ha:a≠0) (hk:k≠0):∃ ζ:zh a k,IsPrimitiveRoot ζ k:=by
 have:NeZero k:=⟨hk⟩
 obtain ⟨α,hα⟩:=qjn ha hk
 have hα0:α≠0:=by
  rintro rfl;rw [zero_pow hk] at hα;exact ha (by exact_mod_cast hα.symm)
 let f:(X^k-C (a:ℚ)).rootSet (zh a k)->rootsOfUnity k (zh a k) :=
  fun r=>⟨Units.mk0 (r.1/α) (div_ne_zero (by
   intro h0;have:=(qen hk).1 r.2;rw [h0,zero_pow hk] at this
   exact ha (by exact_mod_cast this.symm)) hα0),by
   rw [mem_rootsOfUnity']
   simp [div_pow,(qen hk).1 r.2,hα,ha]⟩
 have hf:Function.Injective f:=by
  intro r s hrs
  have:=congrArg (fun u:rootsOfUnity k (zh a k)=>((u:(zh a k)ˣ):zh a k)) hrs
  simp only [f,Units.val_mk0] at this
  exact Subtype.ext ((div_left_inj' hα0).1 this)
 have hcard:k<=Nat.card (rootsOfUnity k (zh a k)):=by
  have:=Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card,qok ha hk] at this
 exact (HasEnoughRootsOfUnity.of_card_le hcard).prim
section Tower
variable {ζ α:zh a k}
lemma qjm (hk:k≠0) (hζ:IsPrimitiveRoot ζ k):Module.finrank ℚ ℚ⟮ζ⟯=k.totient:=by
 have:NeZero k:=⟨hk⟩
 have:IsCyclotomicExtension {k} ℚ ℚ⟮ζ⟯:=hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
 exact IsCyclotomicExtension.finrank ℚ⟮ζ⟯
   (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk))
lemma qfx (hk:k≠0) (hζ:IsPrimitiveRoot ζ k) {x y:zh a k} (hy:y≠0) (h:x^k=y^k):x/y∈ℚ⟮ζ⟯:=by
 have:NeZero k:=⟨hk⟩
 obtain ⟨i,-,hi⟩:=hζ.eq_pow_of_pow_eq_one (ξ:=x/y) (by
  rw [div_pow,h,div_self (pow_ne_zero _ hy)])
 rw [<- hi]
 exact pow_mem (mem_adjoin_simple_self ℚ ζ) _
lemma qj3 (ha:a≠0) (hk:k≠0) (hζ:IsPrimitiveRoot ζ k) (hα:α^k=a):ℚ⟮ζ⟯⟮α⟯=⊤:=by
 have hα0:α≠0:=by
  rintro rfl;rw [zero_pow hk] at hα;exact ha (by exact_mod_cast hα.symm)
 rw [<- restrictScalars_eq_top_iff (K:=ℚ),eq_top_iff]
 have hsplit:=(isSplittingField_iff_intermediateField (K:=ℚ) (L:=zh a k)
  (p:=X^k-C (a:ℚ))).1 inferInstance
 rw [<- hsplit.2,adjoin_le_iff]
 intro r hr
 rw [qen hk] at hr
 have hmem:r/α∈ℚ⟮ζ⟯:=qfx hk hζ hα0 (by rw [hr,hα])
 have:r=(r/α)*α:=by field_simp
 rw [this]
 refine mul_mem ?_ (mem_adjoin_simple_self _ α)
 exact IntermediateField.algebraMap_mem (ℚ⟮ζ⟯⟮α⟯) (⟨r/α,hmem⟩:ℚ⟮ζ⟯)
lemma qcx:IsIntegral ℚ⟮ζ⟯ α:=Algebra.IsIntegral.isIntegral α
lemma qby (ha:a≠0) (hk:k≠0) (hζ:IsPrimitiveRoot ζ k) (hα:α^k=a):qw a k=k.totient*(minpoly ℚ⟮ζ⟯ α).natDegree:=by
 unfold qw
 rw [<- Module.finrank_mul_finrank ℚ ℚ⟮ζ⟯ (zh a k),qjm hk hζ,
  <- finrank_top',<- qj3 ha hk hζ hα,adjoin.finrank (qcx (ζ:=ζ) (α:=α))]
lemma qfa {e:ℕ} (he:0 < e) (h:α^e∈ℚ⟮ζ⟯):(minpoly ℚ⟮ζ⟯ α).natDegree<=e:=by
 have hne:(X^e-C (⟨α^e,h⟩:ℚ⟮ζ⟯))≠0:=X_pow_sub_C_ne_zero he _
 have:=minpoly.degree_le_of_ne_zero ℚ⟮ζ⟯ α hne (by simp)
 rw [degree_X_pow_sub_C he,degree_eq_natDegree (minpoly.ne_zero (qcx (ζ:=ζ) (α:=α)))] at this
 exact_mod_cast this
set_option synthInstance.maxHeartbeats 80000 in
lemma qfj (ha:a≠0) (hk:k≠0) (hζ:IsPrimitiveRoot ζ k) (hα:α^k=a):α^(minpoly ℚ⟮ζ⟯ α).natDegree∈ℚ⟮ζ⟯:=by
 set F:=ℚ⟮ζ⟯
 set f:=minpoly F α with hf
 set d:=f.natDegree with hd
 have hα0:α≠0:=by
   rintro rfl;rw [zero_pow hk] at hα;exact ha (by exact_mod_cast hα.symm)
 have hmon:(f.map (algebraMap F (zh a k))).Monic:=(minpoly.monic (qcx (ζ:=ζ) (α:=α))).map _
 have hdvd:f∣(X^k-C (a:ℚ)).map (algebraMap ℚ F) :=
   minpoly.dvd F α (by simp [hα])
 have hsplitP:((X^k-C (a:ℚ)).map (algebraMap ℚ F)).map (algebraMap F (zh a k))
     |>.Splits:=by
   rw [Polynomial.map_map,<- IsScalarTower.algebraMap_eq];exact SplittingField.splits _
 have hsplit:(f.map (algebraMap F (zh a k))).Splits :=
   hsplitP.of_dvd (Polynomial.map_ne_zero (Polynomial.map_ne_zero (qoi hk)))
     (Polynomial.map_dvd _ hdvd)
 set P:=(f.map (algebraMap F (zh a k))).roots.prod with hP
 have hroot:∀ r∈(f.map (algebraMap F (zh a k))).roots,r^k=a:=by
   intro r hr
   have h1:(f.map (algebraMap F (zh a k))).IsRoot r:=(mem_roots hmon.ne_zero).1 hr
   have h2:((X^k-C (a:ℚ)).map (algebraMap ℚ F)).map (algebraMap F (zh a k))
       |>.IsRoot r:=by
     obtain ⟨g,hg⟩:=hdvd
     rw [hg,Polynomial.map_mul]
     exact root_mul_right_of_isRoot _ h1
   simpa [sub_eq_zero] using h2
 have hcard:Multiset.card (f.map (algebraMap F (zh a k))).roots=d:=by
   rw [<- hsplit.natDegree_eq_card_roots,natDegree_map]
 have hPk:P^k=(α^d)^k:=by
   have hP':P^k=((f.map (algebraMap F (zh a k))).roots.map (fun r=>r^k)).prod:=by
     rw [Multiset.prod_map_pow,Multiset.map_id']
   rw [hP',Multiset.map_congr rfl hroot,Multiset.map_const',
     Multiset.prod_replicate,hcard,<- pow_mul,mul_comm,pow_mul,hα]
 have hPmem:P∈F:=by
   have h0:=hsplit.coeff_zero_eq_prod_roots_of_monic hmon
   rw [<- hP,natDegree_map,coeff_map] at h0
   have:P=algebraMap F (zh a k) ((-1)^d*f.coeff 0):=by
     rw [map_mul,h0,map_pow,map_neg,map_one,<- mul_assoc,<- mul_pow,neg_one_mul,neg_neg,
       one_pow,one_mul]
   rw [this];exact ((-1)^d*f.coeff 0:F).2
 have hq:P/α^d∈F:=qfx hk hζ (pow_ne_zero _ hα0) hPk
 have hP0:P/α^d≠0:=by
   intro h0
   rw [div_eq_zero_iff] at h0
   rcases h0 with h0 | h0
   . rw [h0,zero_pow hk] at hPk
     exact pow_ne_zero _ (pow_ne_zero _ hα0) hPk.symm
   . exact pow_ne_zero _ hα0 h0
 have:α^d=P/(P/α^d):=by
   have hPne:P≠0:=left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at hP0)
   rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hPne]
 rw [this]
 exact div_mem hPmem hq
lemma qib (ha:a≠0) (hk:k≠0) (hζ:IsPrimitiveRoot ζ k) (hα:α^k=a):(minpoly ℚ⟮ζ⟯ α).natDegree∣k:=by
 set d:=(minpoly ℚ⟮ζ⟯ α).natDegree with hd
 have hd0:0 < d:=minpoly.natDegree_pos qcx
 have hα0:α≠0:=by
  rintro rfl;rw [zero_pow hk] at hα;exact ha (by exact_mod_cast hα.symm)
 set g:=Nat.gcd d k with hg
 have hg0:0 < g:=Nat.gcd_pos_of_pos_left _ hd0
 have hmem:α^g∈ℚ⟮ζ⟯:=by
  have h1:α^(g:ℤ)=(α^d)^(Nat.gcdA d k)*(α^k)^(Nat.gcdB d k):=by
   rw [hg,Nat.gcd_eq_gcd_ab,zpow_add₀ hα0,zpow_mul,zpow_mul];simp
  rw [<- zpow_natCast,h1]
  refine mul_mem (zpow_mem (qfj ha hk hζ hα) _) (zpow_mem ?_ _)
  rw [hα];exact intCast_mem _ a
 have hgd:g=d:=le_antisymm (Nat.gcd_le_left _ hd0) (qfa hg0 hmem)
 rw [<- hgd];exact Nat.gcd_dvd_right _ _
end Tower
lemma qfm {q:ℕ} (hq:q≠0) {b:ℚ} (h:b^q=(a:ℚ)):∃ c:ℤ,c^q=a:=by
 have hden:b.den=1:=by
  have:=congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at this
  exact (Nat.pow_eq_one.1 this).resolve_right hq
 refine ⟨b.num,?_⟩
 have:(b.num:ℚ)=b:=Rat.coe_int_num_of_den_eq_one hden
 exact_mod_cast (this ▸ h)
lemma qm9 {q:ℕ} (hq:q.Prime) (ha:a≠0) (hn:∀ d:ℤ,a≠d^q):qw a q=q*(q-1):=by
 obtain ⟨α,hα⟩:=qjn ha hq.ne_zero
 obtain ⟨ζ,hζ⟩:=qb0 ha hq.ne_zero
 have hab:=qby ha hq.ne_zero hζ hα
 rw [Nat.totient_prime hq] at hab
 have hirr:=X_pow_sub_C_irreducible_of_prime hq (fun b (hb:b^q=(a:ℚ))=>by
  obtain ⟨d,hd⟩:=qfm hq.ne_zero hb
  exact hn d hd.symm)
 have hmin:minpoly ℚ α=X^q-C (a:ℚ) :=
  (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (monic_X_pow_sub_C _ hq.ne_zero)).symm
 have hdiv:=minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R:=ℚ) α)
 rw [hmin,natDegree_X_pow_sub_C] at hdiv
 change q∣qw a q at hdiv
 rw [hab] at hdiv
 have hd:=(hq.dvd_mul.mp hdiv).resolve_left (by
  intro e
  have:=Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) e
  have:=hq.two_le
  omega)
 have hle:=qfa (ζ:=ζ) (α:=α) hq.pos (by rw [hα];exact intCast_mem _ a)
 have he:=le_antisymm hle (Nat.le_of_dvd (minpoly.natDegree_pos (qcx (ζ:=ζ) (α:=α))) hd)
 rw [hab,he,Nat.mul_comm]
lemma qgp {E:Type*} [Field E] [Algebra ℚ E] [IsAbelianGalois ℚ E] {q:ℕ} (hq:q.Prime) (hq2:q≠2) {β:E} (hβ:β^q=(a:E)):∃ c:ℤ,c^q=a:=by
 by_contra hno
 push Not at hno
 have ha0:a≠0:=by rintro rfl;exact hno 0 (zero_pow hq.ne_zero)
 have hrat:∀ b:ℚ,b^q≠(a:ℚ):=fun b hb=>by
   obtain ⟨c,hc⟩:=qfm hq.ne_zero hb
   exact hno c hc
 have hirr:=X_pow_sub_C_irreducible_of_prime hq hrat
 have hmon:(X^q-C (a:ℚ)).Monic:=monic_X_pow_sub_C _ hq.ne_zero
 have hβ':aeval β (X^q-C (a:ℚ))=0:=by simp [hβ]
 have hint:IsIntegral ℚ β:=⟨_,hmon,by rwa [<- aeval_def]⟩
 have hmin:minpoly ℚ β=X^q-C (a:ℚ) :=
   (minpoly.eq_of_irreducible_of_monic hirr hβ' hmon).symm
 have hfin:Module.finrank ℚ ℚ⟮β⟯=q:=by
   rw [adjoin.finrank hint,hmin,natDegree_X_pow_sub_C]
 let x:ℚ⟮β⟯:=⟨β,mem_adjoin_simple_self ℚ β⟩
 have hab:IsAbelianGalois ℚ ℚ⟮β⟯:=IsAbelianGalois.tower_bot ℚ ℚ⟮β⟯ E
 have hsplit:=hab.toIsGalois.to_normal.splits x
 have hminx:minpoly ℚ x=X^q-C (a:ℚ):=by
   refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmon).symm
   apply Subtype.ext
   simp [x,hβ]
 rw [hminx] at hsplit
 have hsep:(X^q-C (a:ℚ)).Separable :=
   separable_X_pow_sub_C _ (by exact_mod_cast hq.ne_zero) (by exact_mod_cast ha0)
 have hcard:=card_rootSet_eq_natDegree hsep hsplit
 rw [natDegree_X_pow_sub_C] at hcard
 obtain ⟨⟨r₁,h₁⟩,⟨r₂,h₂⟩,hne⟩:=Fintype.one_lt_card_iff.1 (hcard ▸ hq.one_lt)
 rw [mem_rootSet_of_ne hmon.ne_zero] at h₁ h₂
 simp only [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at h₁ h₂
 have hr₂:r₂≠0:=by
   rintro rfl;rw [zero_pow hq.ne_zero] at h₂
   exact ha0 (by simpa using h₂.symm)
 have hξ:IsPrimitiveRoot (r₁/r₂) q:=by
   refine isPrimitiveRoot_of_mem_nthRootsFinset hq ?_ ?_
   . rw [mem_nthRootsFinset hq.pos,div_pow,h₁,h₂,div_self]
     rw [<- h₂];exact pow_ne_zero _ hr₂
   . intro h1
     exact hne (Subtype.ext ((div_eq_one_iff_eq hr₂).1 h1))
 have hdvd:=minpoly.degree_dvd ((hξ.isIntegral hq.pos).tower_top (A:=ℚ))
 rw [<- cyclotomic_eq_minpoly_rat hξ hq.pos,natDegree_cyclotomic,Nat.totient_prime hq] at hdvd
 replace hdvd:q-1∣q:=by
   convert hdvd using 1;rw [<- hfin];congr 1;exact Subsingleton.elim _ _
 have h1:q-1∣1:=by
   have:q=(q-1)+1:=(Nat.sub_add_cancel hq.one_lt.le).symm
   conv_rhs at hdvd=>rw [this]
   exact (Nat.dvd_add_right (dvd_refl _)).1 hdvd
 have:=Nat.dvd_one.1 h1
 omega
lemma qfw {q:ℕ} (c:ℤ) (h:c^q=a) (ha0:a≠0) (ha1:a≠1) (ha2:a≠-1):q<=a.natAbs:=by
 have hc0:c.natAbs≠0:=by
   intro h0;rw [Int.natAbs_eq_zero] at h0;subst h0
   rcases Nat.eq_zero_or_pos q with rfl | hq
   . exact ha1 (by simpa using h.symm)
   . exact ha0 (by rw [<- h,zero_pow hq.ne'])
 have hca:a.natAbs=c.natAbs^q:=by rw [<- h,Int.natAbs_pow]
 have hc1:c.natAbs≠1:=by
   intro h1
   rw [h1,one_pow] at hca
   rcases Int.natAbs_eq_iff.1 hca with h' | h'
   . exact ha1 (by simpa using h')
   . exact ha2 (by simpa using h')
 rw [hca]
 calc q<=2^q:=(Nat.lt_two_pow_self).le
   _<=c.natAbs^q:=Nat.pow_le_pow_left (by omega) _
lemma qlc (ha:a≠0) (hk:k≠0):∃ (ζ α:zh a k) (d:ℕ),IsPrimitiveRoot ζ k/\α^k=a/\d∣k/\0 < d /\ qw a k=k.totient*d/\α^d∈ℚ⟮ζ⟯ /\ ∀ e,0 < e->α^e∈ℚ⟮ζ⟯->d<=e:=by
 obtain ⟨ζ,hζ⟩:=qb0 ha hk
 obtain ⟨α,hα⟩:=qjn ha hk
 exact ⟨ζ,α,_,hζ,hα,qib ha hk hζ hα,
  minpoly.natDegree_pos qcx,qby ha hk hζ hα,
  qfj ha hk hζ hα,fun e he h=>qfa he h⟩
lemma qcd (hk:k≠0) {ζ:zh a k} (hζ:IsPrimitiveRoot ζ k) {q:ℕ} (hq:q.Prime) (hq2:q≠2) {β:zh a k} (hβ:β∈ℚ⟮ζ⟯) (hβq:β^q=a):∃ c:ℤ,c^q=a:=by
 have:NeZero k:=⟨hk⟩
 have:IsCyclotomicExtension {k} ℚ ℚ⟮ζ⟯:=hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
 have:=IsCyclotomicExtension.isAbelianGalois {k} ℚ ℚ⟮ζ⟯
 refine qgp (E:=ℚ⟮ζ⟯) hq hq2 (β:=⟨β,hβ⟩) ?_
 apply Subtype.ext
 simp [hβq]
lemma qjb (hk:k≠0) {ζ α:zh a k} {d:ℕ}
   (hζ:IsPrimitiveRoot ζ k) (hα:α^k=a) (hdk:d∣k) (hmem:α^d∈ℚ⟮ζ⟯)
   {q:ℕ} (hq:q.Prime) (hq2:q≠2) (hqm:q∣k/d):∃ c:ℤ,c^q=a:=by
 obtain ⟨m,hm⟩:=hdk
 have hd0:d≠0:=by rintro rfl;simp at hm;exact hk hm
 rw [hm,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)] at hqm
 obtain ⟨j,rfl⟩:=hqm
 refine qcd hk hζ hq hq2 (β:=(α^d)^j)
   (pow_mem hmem _) ?_
 rw [<- pow_mul,<- pow_mul,<- hα];congr 1;rw [hm];ring
lemma qj8 {m N:ℕ} (hm:Squarefree m) (h:∀ q,q.Prime->q∣m->q<=N):m<=4^N:=by
 have hm0:m≠0:=hm.ne_zero
 refine le_trans (Nat.le_of_dvd (primorial_pos N) ?_) (primorial_le_four_pow N)
 rw [<- Nat.prod_primeFactors_of_squarefree hm,primorial]
 apply Finset.prod_dvd_prod_of_subset
 intro q hq
 have hq':=Nat.mem_primeFactors.1 hq
 simp only [Finset.mem_filter,Finset.mem_range]
 exact ⟨Nat.lt_succ_of_le (h q hq'.1 hq'.2.1),hq'.1⟩
lemma qi8 (ha0:a≠0) (ha1:a≠1) (ha2:a≠-1) {k:ℕ} (hk:Squarefree k):k*k.totient<=4^a.natAbs*qw a k:=by
 have hk0:k≠0:=hk.ne_zero
 obtain ⟨ζ,α,d,hζ,hα,hdk,hd0,hdeg,hmem,-⟩:=qlc ha0 hk0
 obtain ⟨m,hm⟩:=hdk
 have hmk:m=k/d:=by rw [hm,Nat.mul_div_cancel_left _ hd0]
 have hmsq:Squarefree m:=hk.squarefree_of_dvd ⟨d,by rw [hm,mul_comm]⟩
 have hmle:m<=4^a.natAbs:=by
   refine qj8 hmsq fun q hq hqm=>?_
   by_cases hq2:q=2
   . subst hq2
     by_contra hlt
     push Not at hlt
     have:a.natAbs<=1:=by omega
     rcases Int.natAbs_eq a with h | h <;> interval_cases (a.natAbs) <;> simp_all
   . obtain ⟨c,hc⟩:=qjb hk0 hζ hα ⟨m,hm⟩ hmem hq hq2
       (hmk ▸ hqm)
     exact qfw c hc ha0 ha1 ha2
 rw [hdeg]
 calc k*k.totient=m*(k.totient*d):=by rw [hm];ring
   _<=4^a.natAbs*(k.totient*d):=Nat.mul_le_mul_right _ hmle
open Classical in
noncomputable def qgy (a:ℤ) (k:ℕ):ℕ :=
 if 2∣k/\∃ β:CyclotomicField k ℚ,β^2=a then 2 else 1
lemma qla (hk:¬ 2∣k):qgy a k=1:=by
 simp [qgy,hk]
lemma qnz (hk:k≠0) {ζ:zh a k} (hζ:IsPrimitiveRoot ζ k):(∃ β∈ℚ⟮ζ⟯,β^2=(a:zh a k))<->∃ β:CyclotomicField k ℚ,β^2=a:=by
 have:NeZero k:=⟨hk⟩
 have:IsCyclotomicExtension {k} ℚ ℚ⟮ζ⟯:=hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
 let _:Algebra ℚ (CyclotomicField k ℚ):=CyclotomicField.algebra k ℚ
 let e:=IsCyclotomicExtension.algEquiv {k} ℚ ℚ⟮ζ⟯ (CyclotomicField k ℚ)
 constructor
 . rintro ⟨β,hβ,h⟩
   refine ⟨e ⟨β,hβ⟩,?_⟩
   rw [<- map_pow,show (⟨β,hβ⟩:ℚ⟮ζ⟯)^2=(a:ℚ⟮ζ⟯) from Subtype.ext (by simp [h])]
   simp
 . rintro ⟨γ,h⟩
   refine ⟨(e.symm γ:zh a k),(e.symm γ).2,?_⟩
   have:(e.symm γ)^2=(a:ℚ⟮ζ⟯):=by rw [<- map_pow,h];simp
   simpa using congrArg (fun x:ℚ⟮ζ⟯=>(x:zh a k)) this
open Classical in
noncomputable def qmg (a:ℤ) (k:ℕ):ℕ :=
 ∏ q∈k.primeFactors.filter (fun q =>
  if q=2 then ∃ β:CyclotomicField k ℚ,β^2=a else ∃ c:ℤ,c^q=a),q
section General
variable {ζ α:zh a k}
lemma qpv (ha:a≠0) (hk:k≠0) (hα:α^k=a) {i j:ℕ} (hi:α^i∈ℚ⟮ζ⟯) (hj:α^j∈ℚ⟮ζ⟯):α^Nat.gcd i j∈ℚ⟮ζ⟯:=by
 have hα0:α≠0:=by
  rintro rfl;rw [zero_pow hk] at hα;exact ha (by exact_mod_cast hα.symm)
 have h1:α^(Nat.gcd i j:ℤ)=(α^i)^(Nat.gcdA i j)*(α^j)^(Nat.gcdB i j):=by
  rw [Nat.gcd_eq_gcd_ab,zpow_add₀ hα0,zpow_mul,zpow_mul];simp
 rw [<- zpow_natCast,h1]
 exact mul_mem (zpow_mem hi _) (zpow_mem hj _)
lemma qo0 (ha:a≠0) (hk:k≠0) (hζ:IsPrimitiveRoot ζ k) (hα:α^k=a)
   {q:ℕ} (hqk:q∣k) (hq0:q≠0) :
   α^(k/q)∈ℚ⟮ζ⟯<->∃ γ∈ℚ⟮ζ⟯,γ^q=a:=by
 constructor
 . intro h
   refine ⟨_,h,?_⟩
   rw [<- pow_mul,Nat.div_mul_cancel hqk,hα]
 . rintro ⟨γ,hγ,hγq⟩
   have hγ0:γ≠0:=by
     rintro rfl;rw [zero_pow hq0] at hγq;exact ha (by exact_mod_cast hγq.symm)
   have e1:(α^(k/q))^q=γ^q:=by rw [<- pow_mul,Nat.div_mul_cancel hqk,hα,hγq]
   have hpow:(α^(k/q))^k=γ^k:=by
     obtain ⟨t,ht⟩:=hqk
     calc (α^(k/q))^k=((α^(k/q))^q)^t:=by rw [<- pow_mul (α^(k/q)) q t,<- ht]
       _=(γ^q)^t:=by rw [e1]
       _=γ^k:=by rw [<- pow_mul γ q t,<- ht]
   have:=qfx hk hζ hγ0 hpow
   have heq:α^(k/q)=(α^(k/q)/γ)*γ:=by field_simp
   rw [heq];exact mul_mem this hγ
lemma qkn (ha:a≠0) (hk:Squarefree k):qw a k*qmg a k=k*k.totient:=by
 classical
 have hk0:k≠0:=hk.ne_zero
 obtain ⟨ζ,α,d,hζ,hα,⟨m,hm⟩,hd0,hdeg,hmem,hmin⟩:=qlc ha hk0
 have hm0:m≠0:=by rintro rfl;simp at hm;exact hk0 hm
 have hmsq:Squarefree m:=hk.squarefree_of_dvd ⟨d,by rw [hm,mul_comm]⟩
 have hdvd_of:∀ i,0 < i->α^i∈ℚ⟮ζ⟯->d∣i:=by
   intro i hi h
   have hg:=qpv ha hk0 hα hmem h
   have:=hmin _ (Nat.gcd_pos_of_pos_left _ hd0) hg
   have hle:=Nat.gcd_le_left i hd0
   have:Nat.gcd d i=d:=le_antisymm hle this
   rw [<- this];exact Nat.gcd_dvd_right _ _
 have key:∀ q∈k.primeFactors,q∣m<->∃ γ∈ℚ⟮ζ⟯,γ^q=a:=by
   intro q hq
   have hq':=Nat.mem_primeFactors.1 hq
   rw [<- qo0 ha hk0 hζ hα hq'.2.1 hq'.1.ne_zero]
   constructor
   . rintro ⟨t,rfl⟩
     have:k/q=d*t:=by
       rw [hm,show d*(q*t)=q*(d*t) by ring,
         Nat.mul_div_cancel_left _ hq'.1.pos]
     rw [this,pow_mul];exact pow_mem hmem _
   . intro h
     obtain ⟨t,ht⟩:=hdvd_of _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hq'.2.1)
       hq'.1.pos) h
     refine ⟨t,?_⟩
     have h1:k=q*(d*t):=by rw [<- ht,Nat.mul_div_cancel' hq'.2.1]
     have:d*m=d*(q*t):=by rw [<- hm,h1];ring
     exact Nat.eq_of_mul_eq_mul_left hd0 this
 have hM:qmg a k=m:=by
   rw [<- Nat.prod_primeFactors_of_squarefree hmsq]
   unfold qmg
   congr 1
   ext q
   rw [Finset.mem_filter,Nat.mem_primeFactors,Nat.mem_primeFactors]
   constructor
   . rintro ⟨⟨hq,hqk,-⟩,hP⟩
     refine ⟨hq,(key q (Nat.mem_primeFactors.2 ⟨hq,hqk,hk0⟩)).2 ?_,hm0⟩
     by_cases h2:q=2
     . subst h2
       simp only [↓reduceIte] at hP
       exact (qnz hk0 hζ).2 hP
     . simp only [h2,↓reduceIte] at hP
       obtain ⟨c,hc⟩:=hP
       exact ⟨c,intCast_mem _ c,by rw [<- hc];push_cast;ring⟩
   . rintro ⟨hq,hqm,-⟩
     have hqk:q∣k:=hqm.trans ⟨d,by rw [hm,mul_comm]⟩
     have hmem':=(key q (Nat.mem_primeFactors.2 ⟨hq,hqk,hk0⟩)).1 hqm
     refine ⟨⟨hq,hqk,hk0⟩,?_⟩
     by_cases h2:q=2
     . subst h2
       simp only [↓reduceIte]
       exact (qnz hk0 hζ).1 hmem'
     . simp only [h2,↓reduceIte]
       obtain ⟨γ,hγ,hγq⟩:=hmem'
       exact qcd hk0 hζ hq h2 hγ hγq
 rw [hdeg,hM,hm];ring
end General
end Artin.K0
end
section
namespace Artin.K0
open Polynomial IntermediateField
lemma qlr {L:Type*} [Field L] [CharZero L] {n:ℕ} [NeZero n] {ζ:L} (hζ:IsPrimitiveRoot ζ n):IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯:=by
 change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
 rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
   ((hζ.isIntegral (NeZero.pos n)).tower_top (A:=ℚ)).isAlgebraic]
 exact hζ.adjoin_isCyclotomicExtension ℚ
lemma qpx (n:ℕ):ArithmeticFunction.cardDistinctFactors n=n.primeFactors.card:=by
 rw [ArithmeticFunction.cardDistinctFactors_apply,Nat.primeFactors,List.card_toFinset]
section Unramified
variable {n:ℕ} [NeZero n] {L:Type*} [Field L] [CharZero L]
 [hL:IsCyclotomicExtension {n} ℚ L]
lemma qex {ζ:L} (hζ:IsPrimitiveRoot ζ n) {x:L} (hx:IsIntegral ℤ x):∃ h:ℤ[X],aeval ζ h=x:=by
 have:=IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ
 obtain ⟨y,hy⟩:=(IsIntegralClosure.isIntegral_iff (A:=Algebra.adjoin ℤ {ζ})).1 hx
 have hy2:(y:L)∈(aeval (R:=ℤ) ζ).range:=by
   rw [<- Algebra.adjoin_singleton_eq_range_aeval];exact y.2
 obtain ⟨h,hh⟩:=hy2
 exact ⟨h,by rw [<- hy];exact hh⟩
omit [CharZero L] hL in
lemma qot {ζ:L} (hζ:IsPrimitiveRoot ζ n) (h:ℤ[X]):IsIntegral ℤ (aeval ζ h):=by
 have hint:IsIntegral ℤ ζ:=hζ.isIntegral (NeZero.pos n)
 have:aeval ζ h∈Algebra.adjoin ℤ {ζ}:=by
   rw [Algebra.adjoin_singleton_eq_range_aeval];exact ⟨h,rfl⟩
 exact adjoin_le_integralClosure hint this
lemma qew {ζ:L} (hζ:IsPrimitiveRoot ζ n) {p:ℕ} (hp:p.Prime) (hpn:¬ p∣n) {x y:L} (hx:IsIntegral ℤ x) (hy:IsIntegral ℤ y) (hxy:x^2=p*y):∃ z:L,IsIntegral ℤ z/\x=p*z:=by
 obtain ⟨h,rfl⟩:=qex hζ hx
 obtain ⟨g,rfl⟩:=qex hζ hy
 have hint:IsIntegral ℤ ζ:=hζ.isIntegral (NeZero.pos n)
 have hmin:minpoly ℤ ζ=cyclotomic n ℤ:=(cyclotomic_eq_minpoly hζ (NeZero.pos n)).symm
 have hdvd:cyclotomic n ℤ∣h^2-C (p:ℤ)*g:=by
  rw [<- hmin];apply minpoly.isIntegrallyClosed_dvd hint;simp [hxy]
 have:=Fact.mk hp
 have hdvd':cyclotomic n (ZMod p)∣(h.map (Int.castRingHom (ZMod p)))^2:=by
  have:=Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdvd
  simpa [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_cyclotomic] using this
 have hn0:(n:ZMod p)≠0:=by
  rw [Ne,ZMod.natCast_eq_zero_iff];exact hpn
 have hsq:Squarefree (cyclotomic n (ZMod p)) :=
  ((X_pow_sub_one_separable_iff.2 hn0).of_dvd (cyclotomic.dvd_X_pow_sub_one n _)).squarefree
 obtain ⟨q,hq⟩:=(hsq.dvd_pow_iff_dvd two_ne_zero).1 hdvd'
 obtain ⟨q',rfl⟩:=Polynomial.map_surjective (Int.castRingHom (ZMod p))
  (ZMod.ringHom_surjective _) q
 have hker:(h-cyclotomic n ℤ*q').map (Int.castRingHom (ZMod p))=0:=by
  simp [hq,map_cyclotomic]
 have hcoeff:∀ i,(p:ℤ)∣(h-cyclotomic n ℤ*q').coeff i:=fun i=>by
  have:=congrArg (fun f=>f.coeff i) hker
  simp only [Polynomial.coeff_map,coeff_zero,eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
 obtain ⟨r,hr⟩:=(Polynomial.C_dvd_iff_dvd_coeff _ _).2 hcoeff
 refine ⟨aeval ζ r,qot hζ r,?_⟩
 have:=congrArg (aeval ζ) hr
 have hcyc:aeval ζ (cyclotomic n ℤ)=0:=by rw [<- hmin];exact minpoly.aeval ℤ ζ
 simp only [map_sub,map_mul,hcyc,zero_mul,sub_zero,map_natCast] at this
 exact this
omit [NeZero n] hL in
lemma qf5 {c m:ℤ} (hm:m≠0) {z:L} (hz:IsIntegral ℤ z) (h:(c:L)=m*z):m∣c:=by
 have hzq:z=algebraMap ℚ L ((c:ℚ)/m):=by
  have hm':(m:L)≠0:=by exact_mod_cast hm
  rw [map_div₀,map_intCast,map_intCast,h];field_simp
 rw [hzq] at hz
 have hq:IsIntegral ℤ ((c:ℚ)/m) :=
  (isIntegral_algHom_iff ((Algebra.ofId ℚ L).restrictScalars ℤ)
   (algebraMap ℚ L).injective).1 hz
 obtain ⟨y,hy⟩:=IsIntegrallyClosed.isIntegral_iff.1 hq
 refine ⟨y,?_⟩
 have hm':(m:ℚ)≠0:=by exact_mod_cast hm
 have:(c:ℚ)=m*y:=by rw [algebraMap_int_eq,eq_intCast] at hy;rw [hy];field_simp
 exact_mod_cast this
lemma mod_four_and_dvd_of_sq_eq {ζ:L} (hζ:IsPrimitiveRoot ζ n) (hn:Odd n) {a₀:ℤ} (h₀:Squarefree a₀) {β:L} (hβ:β^2=a₀):a₀ % 4=1/\a₀.natAbs∣n:=by
 have hβi:IsIntegral ℤ β :=
   ⟨X^2-C a₀,monic_X_pow_sub_C _ two_ne_zero,by rw [<- aeval_def];simp [hβ]⟩
 have hprime:∀ p:ℕ,p.Prime->(p:ℤ)∣a₀->p∣n:=by
   intro p hp hpa
   by_contra hpn
   obtain ⟨e,he⟩:=hpa
   obtain ⟨z,hz,hβz⟩:=qew hζ hp hpn hβi
     (y:=(e:L)) (by simpa using (isIntegral_algebraMap:IsIntegral ℤ (algebraMap ℤ L e)))
     (by rw [hβ,he];push_cast;ring)
   have h2:((p:ℤ)*p)∣a₀:=by
     refine qf5
       (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)) (hz.pow 2) ?_
     rw [<- hβ,hβz];push_cast;ring
   have:=h₀ p h2
   rw [Int.isUnit_iff] at this
   have:=hp.two_le
   omega
 have hodd:¬ (2:ℤ)∣a₀:=fun h2 =>
   (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 (hprime 2 Nat.prime_two (by exact_mod_cast h2)))
 refine ⟨?_,?_⟩
 . obtain ⟨t,ht⟩:∃ t,a₀=2*t+1:=⟨a₀/2,by omega⟩
   have h2n:¬ 2∣n:=fun h=>(Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h)
   have hti:IsIntegral ℤ (((t+1:ℤ):L)):=by
     simpa using (isIntegral_algebraMap:IsIntegral ℤ (algebraMap ℤ L (t+1)))
   obtain ⟨z,hz,h1z⟩:=qew hζ Nat.prime_two h2n
     (isIntegral_one.add hβi) (hti.add hβi)
     (x:=1+β) (y:=((t+1:ℤ):L)+β) (by
       rw [add_sq,hβ,ht];push_cast;ring)
   have h4:(4:ℤ)∣a₀ - 1:=by
     refine qf5 (by norm_num) ((hz.pow 2).sub hz) ?_
     have hβ':β=2*z-1:=by push_cast at h1z;linear_combination h1z
     have:(a₀:L)=(2*z-1)^2:=by rw [<- hβ,hβ']
     push_cast;rw [this];ring
   omega
 . have hsq:Squarefree a₀.natAbs:=Int.squarefree_natAbs.2 h₀
   rw [<- Nat.prod_primeFactors_of_squarefree hsq]
   refine Finset.prod_primes_dvd _ (fun p hp=>(Nat.prime_of_mem_primeFactors hp).prime)
     fun p hp=>hprime p (Nat.prime_of_mem_primeFactors hp) ?_
   exact Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
end Unramified
section GaussSum
open ZMod in
lemma qkc {L:Type*} [Field L] [CharZero L] {p:ℕ} (hp:p.Prime) (hp2:p≠2)
   {ζ:L} (hζ:IsPrimitiveRoot ζ p) :
   ∃ g:L,g^2=((χ₄ (p:ZMod 4)*p:ℤ):L):=by
 have:=Fact.mk hp
 have hF:ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n];exact hp2
 have hL:ringChar L≠2:=by rw [ringChar.eq_zero];norm_num
 let χ:=(quadraticChar (ZMod p)).ringHomComp (Int.castRingHom L)
 have hχ₁:χ≠1:=by
   obtain ⟨a,ha⟩:=quadraticChar_exists_neg_one' hF
   refine MulChar.ne_one_iff.mpr ⟨a,?_⟩
   simpa only [MulChar.ringHomComp_apply,ha,eq_intCast,Int.cast_neg,Int.cast_one,χ] using
     Ring.neg_one_ne_one_of_char_ne_two hL
 refine ⟨gaussSum χ (AddChar.zmodChar p ((IsPrimitiveRoot.iff_def ζ p).mp hζ).left),?_⟩
 rw [gaussSum_sq hχ₁ ((quadraticChar_isQuadratic _).comp _)
   (AddChar.zmodChar_primitive_of_primitive_root p hζ)]
 simp [χ,quadraticChar_neg_one hF,ZMod.card]
end GaussSum
section CyclotomicField
variable {k:ℕ}
lemma mod_four_and_dvd_of_sq_eq' {L:Type*} [Field L] [CharZero L] (hk:Squarefree k) [hL:IsCyclotomicExtension {k} ℚ L] {a₀:ℤ} (h₀:Squarefree a₀) {β:L} (hβ:β^2=a₀):a₀ % 4=1/\a₀.natAbs∣k:=by
 have:NeZero k:=⟨hk.ne_zero⟩
 have hζ:=IsCyclotomicExtension.zeta_spec k ℚ L
 set ζ:=IsCyclotomicExtension.zeta k ℚ L
 obtain ⟨n,e,hn,he,hkne⟩:∃ n e,Odd n/\(e=1\/e=2)/\k=e*n:=by
   by_cases h2:2∣k
   . obtain ⟨n,rfl⟩:=h2
     refine ⟨n,2,Nat.not_even_iff_odd.1 fun ⟨m,hm⟩=>?_,Or.inr rfl,rfl⟩
     have:=hk 2 ⟨m,by rw [hm];ring⟩
     exact absurd this (by decide)
   . exact ⟨k,1,Nat.not_even_iff_odd.1 (fun h=>h2 (even_iff_two_dvd.1 h)),Or.inl rfl,
       (one_mul k).symm⟩
 have hn0:n≠0:=by rintro rfl;simp at hn
 have hη:IsPrimitiveRoot (ζ^e) n:=hζ.pow (NeZero.pos k) hkne
 have hζmem:ζ∈ℚ⟮ζ^e⟯:=by
   rcases he with rfl | rfl
   . simpa using mem_adjoin_simple_self ℚ ζ
   . have hneg:ζ^n=-1:=by
       have h1:(ζ^n)^2=1:=by rw [<- pow_mul,mul_comm,<- hkne];exact hζ.pow_eq_one
       have h2:ζ^n≠1:=hζ.pow_ne_one_of_pos_of_lt hn0 (by omega)
       have:(ζ^n-1)*(ζ^n+1)=0:=by linear_combination h1
       rcases mul_eq_zero.1 this with h | h
       . exact absurd (sub_eq_zero.1 h) h2
       . exact eq_neg_of_add_eq_zero_left h
     have:ζ=-((ζ^2)^((n+1)/2)):=by
       rw [<- pow_mul,Nat.mul_div_cancel' (even_iff_two_dvd.1 (hn.add_one)),pow_succ,hneg]
       ring
     have hmem:-((ζ^2)^((n+1)/2))∈ℚ⟮ζ^2⟯ :=
       neg_mem (pow_mem (mem_adjoin_simple_self ℚ (ζ^2)) _)
     exact Eq.mpr (congrArg (fun x=>x∈ℚ⟮ζ^2⟯) this) hmem
 have hβmem:β∈ℚ⟮ζ^e⟯:=by
   have htop:=IsCyclotomicExtension.adjoin_primitive_root_eq_top (A:=ℚ) hζ
   have:β∈Algebra.adjoin ℚ {ζ}:=htop ▸ Algebra.mem_top
   exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hζmem) :
     Algebra.adjoin ℚ {ζ}<=(ℚ⟮ζ^e⟯).toSubalgebra) this
 have:NeZero n:=⟨hn0⟩
 have hcyc:=qlr hη
 have hη':IsPrimitiveRoot (AdjoinSimple.gen ℚ (ζ^e)) n :=
   IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
 obtain ⟨h1,h2⟩:=mod_four_and_dvd_of_sq_eq (hL:=by convert hcyc) hη' hn h₀
   (β:=⟨β,hβmem⟩) (Subtype.ext (by simpa using hβ))
 exact ⟨h1,h2.trans ⟨e,by rw [hkne,mul_comm]⟩⟩
lemma qii (hk:Squarefree k) {a₀:ℤ} (h₀:Squarefree a₀)
   {β:CyclotomicField k ℚ} (hβ:β^2=a₀):a₀ % 4=1/\a₀.natAbs∣k:=by
 have:NeZero k:=⟨hk.ne_zero⟩
 exact mod_four_and_dvd_of_sq_eq' hk
   (hL:=CyclotomicField.isCyclotomicExtension k ℚ) h₀ hβ
open ZMod in
lemma ql6 (hk:k≠0) {a₀:ℤ} (h₀:Squarefree a₀) (h4:a₀ % 4=1) (hdvd:a₀.natAbs∣k):∃ β:CyclotomicField k ℚ,β^2=a₀:=by
 have:NeZero k:=⟨hk⟩
 let _:Algebra ℚ (CyclotomicField k ℚ):=CyclotomicField.algebra k ℚ
 set F:=CyclotomicField k ℚ
 have hζ:=IsCyclotomicExtension.zeta_spec k ℚ F
 set ζ:=IsCyclotomicExtension.zeta k ℚ F
 set s:=a₀.natAbs.primeFactors
 have hg:∀ p∈s,∃ g:F,g^2=((χ₄ (p:ZMod 4)*p:ℤ):F):=by
   intro p hp
   have hp':=Nat.prime_of_mem_primeFactors hp
   have hpk:p∣k:=(Nat.dvd_of_mem_primeFactors hp).trans hdvd
   have hp2:p≠2:=by
     rintro rfl
     have:(2:ℤ)∣a₀:=Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
     omega
   obtain ⟨m,hm⟩:=hpk
   exact qkc hp' hp2 (hζ.pow (NeZero.pos k) (by rw [hm,mul_comm]))
 choose! g hg' using hg
 refine ⟨∏ p∈s,g p,?_⟩
 rw [<- Finset.prod_pow,Finset.prod_congr rfl hg',<- Int.cast_prod]
 congr 1
 have hsq:Squarefree a₀.natAbs:=Int.squarefree_natAbs.2 h₀
 rw [Finset.prod_mul_distrib,<- map_prod,<- Nat.cast_prod,<- Nat.cast_prod,
   Nat.prod_primeFactors_of_squarefree hsq,χ₄_nat_eq_if_mod_four]
 have habs:=Int.natAbs_eq a₀
 generalize a₀.natAbs=m at habs ⊢
 rcases habs with h | h
 . have:m % 4=1:=by omega
   have h2:m % 2=1:=by omega
   simp only [h2,this]
   norm_num
   omega
 . have:m % 4=3:=by omega
   have h2:m % 2=1:=by omega
   simp only [h2,this]
   norm_num
   omega
end CyclotomicField
end Artin.K0
end
section
namespace Artin.K0
open ArithmeticFunction Finset
noncomputable def qaa (k:ℕ):ℝ :=
 if Squarefree k then ∏ p∈k.primeFactors,((p:ℝ)*((p:ℝ)-1))⁻¹ else 0
lemma qau {p:ℕ} (hp:1<=p):0<=((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 have:(1:ℝ)<=p:=by exact_mod_cast hp
 exact inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
lemma qfv (k:ℕ):0<=qaa k:=by
 unfold qaa
 split_ifs
 . exact prod_nonneg fun p hp=>qau (Nat.prime_of_mem_primeFactors hp).one_le
 . exact le_rfl
lemma qme {k:ℕ} (hk:Squarefree k):qaa k=((k:ℝ)*k.totient)⁻¹:=by
 have hk0:k≠0:=hk.ne_zero
 have hprod:=Nat.prod_primeFactors_of_squarefree hk
 have htot:k.totient=∏ p∈k.primeFactors,(p-1):=by
  have h:=Nat.totient_mul_prod_primeFactors k
  rw [hprod] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk0) (by rw [h,mul_comm])
 have e1:(k:ℝ)=∏ p∈k.primeFactors,(p:ℝ):=by rw [<- Nat.cast_prod,hprod]
 have e2:(k.totient:ℝ)=∏ p∈k.primeFactors,((p:ℝ)-1):=by
  rw [htot,Nat.cast_prod]
  refine prod_congr rfl fun p hp=>?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
 simp only [qaa,hk,↓reduceIte]
 rw [e1,e2,<- prod_mul_distrib,prod_inv_distrib]
lemma qfz {s P:Finset ℕ} {x:ℕ->ℝ} (hx:∀ p,0<=x p) (hs:∀ k∈s,Squarefree k/\k.primeFactors⊆P):∑ k∈s,∏ p∈k.primeFactors,x p<=∏ p∈P,(1+x p):=by
 rw [prod_one_add]
 have hinj:Set.InjOn Nat.primeFactors s:=by
  intro k hk l hl hkl
  rw [<- Nat.prod_primeFactors_of_squarefree (hs k hk).1,
   <- Nat.prod_primeFactors_of_squarefree (hs l hl).1,hkl]
 rw [<- sum_image (f:=fun t=>∏ p∈t,x p) hinj]
 refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _=>prod_nonneg fun p _=>hx p
 intro t ht
 obtain ⟨k,hk,rfl⟩:=mem_image.1 ht
 exact mem_powerset.2 (hs k hk).2
lemma qji {P:Finset ℕ} {x:ℕ->ℝ} (hx:∀ p,0<=x p):∏ p∈P,(1+x p)<=Real.exp (∑ p∈P,x p):=by
 rw [Real.exp_sum]
 exact Finset.prod_le_prod (fun p _=>by linarith [hx p])
  fun p _=>by have:=Real.add_one_le_exp (x p);linarith
lemma qmm {m:ℕ} (hm:2<=m) (j:ℕ):∑ n∈Ico m (m+j),((n:ℝ)*((n:ℝ)-1))⁻¹ = ((m:ℝ)-1)⁻¹ - ((m+j:ℕ)-1:ℝ)⁻¹:=by
 induction j with
 | zero=>simp
 | succ j ih =>
   rw [<- add_assoc,sum_Ico_succ_top (by omega),ih]
   have h1:(2:ℝ)<=(m+j:ℕ):=by exact_mod_cast (show 2<=m+j by omega)
   have h2:((m+j:ℕ):ℝ)-1≠0:=by linarith
   have h3:((m+j:ℕ):ℝ)≠0:=by linarith
   have key:(((m+j:ℕ):ℝ)*(((m+j:ℕ):ℝ)-1))⁻¹
       = (((m+j:ℕ):ℝ)-1)⁻¹ - (((m+j:ℕ):ℝ))⁻¹:=by
     field_simp;ring
   rw [key]
   push_cast
   ring
lemma qjg {P:Finset ℕ} {m:ℕ} (hm:2<=m) (hP:∀ p∈P,m<=p):∑ p∈P,((p:ℝ)*((p:ℝ)-1))⁻¹<=((m:ℝ)-1)⁻¹:=by
 set j:=P.sup id+1
 have hsub:P⊆Ico m (m+j):=by
   intro p hp
   have:p<=P.sup id:=le_sup (f:=id) hp
   exact mem_Ico.2 ⟨hP p hp,by omega⟩
 calc ∑ p∈P,((p:ℝ)*((p:ℝ)-1))⁻¹
     <= ∑ n∈Ico m (m+j),((n:ℝ)*((n:ℝ)-1))⁻¹ :=
       sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
         qau (by have:=(mem_Ico.1 hn).1;omega)
   _=((m:ℝ)-1)⁻¹ - ((m+j:ℕ)-1:ℝ)⁻¹:=qmm hm j
   _<=((m:ℝ)-1)⁻¹:=by
       have:(1:ℝ)<=((m+j:ℕ):ℝ)-1:=by
         have:(2:ℝ)<=((m+j:ℕ):ℝ):=by exact_mod_cast (show 2<=m+j by omega)
         linarith
       linarith [inv_nonneg.2 (show (0:ℝ)<=((m+j:ℕ):ℝ)-1 by linarith)]
lemma qm7 (s:Finset ℕ):∑ k∈s,qaa k<=Real.exp 1:=by
 set P:=(range (s.sup id+1)).filter Nat.Prime
 have hP:∀ p∈P,2<=p:=fun p hp=>(mem_filter.1 hp).2.two_le
 calc ∑ k∈s,qaa k
     = ∑ k∈s.filter Squarefree,∏ p∈k.primeFactors,((p:ℝ)*((p:ℝ)-1))⁻¹:=by
       rw [sum_filter];rfl
   _<=∏ p∈P,(1+((p:ℝ)*((p:ℝ)-1))⁻¹):=by
       refine qfz (fun p=>?_) fun k hk=>⟨(mem_filter.1 hk).2,?_⟩
       . rcases Nat.eq_zero_or_pos p with rfl | hp
         . simp
         . exact qau hp
       . intro p hp
         have hp':=Nat.mem_primeFactors.1 hp
         have hks:k<=s.sup id:=le_sup (f:=id) (mem_filter.1 hk).1
         exact mem_filter.2 ⟨mem_range.2 (by
           have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1;omega),hp'.1⟩
   _<=Real.exp (∑ p∈P,((p:ℝ)*((p:ℝ)-1))⁻¹):=by
       refine qji fun p=>?_
       rcases Nat.eq_zero_or_pos p with rfl | hp
       . simp
       . exact qau hp
   _<=Real.exp 1:=by
       refine Real.exp_le_exp.2 ((qjg le_rfl hP).trans ?_)
       norm_num
noncomputable def qdm (k:ℕ):ℝ:=if Odd k/\k≠1 then qaa k else 0
lemma qir (k:ℕ):0<=qdm k:=by
 unfold qdm;split_ifs
 . exact qfv k
 . exact le_rfl
lemma qk8 (s:Finset ℕ):∑ k∈s,qdm k<=Real.exp (1/2)-1:=by
 set s':=s.filter fun k=>Squarefree k/\Odd k/\k≠1
 set P:=(range (s.sup id+1)).filter fun p=>Nat.Prime p/\3<=p
 set x:ℕ->ℝ:=fun p=>((p:ℝ)*((p:ℝ)-1))⁻¹
 have hx:∀ p,0<=x p:=fun p=>by
   rcases Nat.eq_zero_or_pos p with rfl | hp
   . simp [x]
   . exact qau hp
 have h1:(1:ℕ) ∉ s':=by simp [s']
 have heq:∑ k∈s,qdm k=∑ k∈s',∏ p∈k.primeFactors,x p:=by
   rw [sum_filter]
   refine sum_congr rfl fun k _=>?_
   simp only [qdm,qaa,x]
   by_cases hsq:Squarefree k <;> by_cases ho:Odd k <;> by_cases h1:k=1 <;>
     simp [hsq,ho,h1]
 have hle:∑ k∈insert 1 s',∏ p∈k.primeFactors,x p<=∏ p∈P,(1+x p):=by
   refine qfz hx fun k hk=>?_
   rcases mem_insert.1 hk with rfl | hk
   . exact ⟨squarefree_one,by simp⟩
   . have hk':=mem_filter.1 hk
     refine ⟨hk'.2.1,fun p hp=>?_⟩
     have hp':=Nat.mem_primeFactors.1 hp
     have hks:k<=s.sup id:=le_sup (f:=id) hk'.1
     have hp3:3<=p:=by
       rcases hp'.1.eq_two_or_odd' with h2 | hodd
       . subst h2
         exact absurd (even_iff_two_dvd.2 hp'.2.1) (Nat.not_even_iff_odd.2 hk'.2.2.1)
       . have:=hp'.1.two_le
         rcases Nat.lt_or_ge p 3 with h | h
         . interval_cases p;exact absurd hodd (by decide)
         . exact h
     exact mem_filter.2 ⟨mem_range.2 (by
       have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1;omega),hp'.1,hp3⟩
 rw [sum_insert h1,Nat.primeFactors_one,prod_empty] at hle
 have hexp:∏ p∈P,(1+x p)<=Real.exp (1/2):=by
   refine (qji hx).trans (Real.exp_le_exp.2 ?_)
   refine (qjg (m:=3) (by norm_num)
     fun p hp=>(mem_filter.1 hp).2.2).trans ?_
   norm_num
 rw [heq]
 linarith
lemma qo4:Real.exp (1/2) < 2:=by
 have h:=Real.exp_one_lt_d9
 have hsq:Real.exp (1/2)*Real.exp (1/2)=Real.exp 1:=by
  rw [<- Real.exp_add];norm_num
 nlinarith [Real.exp_pos (1/2)]
lemma summable_sqfreeWeight:Summable qaa :=
 summable_of_sum_le qfv qm7
lemma qj1:Summable qdm :=
 summable_of_sum_le qir qk8
lemma qls:∑' k,qdm k < 1:=by
 have:=Real.tsum_le_of_sum_le qir qk8
 linarith [qo4]
noncomputable def qgx (a:ℤ):ℝ :=
 ∑' k:ℕ,(moebius k:ℝ)/qw a k
variable {a:ℤ}
lemma zg {k:ℕ} (hk:¬ Squarefree k):(moebius k:ℝ)/qw a k=0:=by
 simp [moebius_eq_zero_of_not_squarefree hk]
lemma qhz {j:ℕ} (hj:Even j):¬ Squarefree (2*j):=by
 obtain ⟨i,rfl⟩:=hj
 intro h
 have:=h 2 ⟨i,by ring⟩
 exact absurd this (by decide)
lemma qnj {j:ℕ} (hj:Odd j) (hsq:Squarefree j):Squarefree (2*j) :=
 Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_two_left.2 hj),Nat.squarefree_two,hsq⟩
lemma qa2 (ha0:a≠0) (ha1:a≠1) (ha2:a≠-1):Summable fun k:ℕ=>(moebius k:ℝ)/qw a k:=by
 refine Summable.of_norm_bounded (summable_sqfreeWeight.mul_left ((4:ℝ)^a.natAbs)) fun k=>?_
 rw [Real.norm_eq_abs]
 by_cases hk:Squarefree k
 . have hle:(k*k.totient:ℝ)<=4^a.natAbs*qw a k:=by
     exact_mod_cast qi8 ha0 ha1 ha2 hk
   have hpos:(0:ℝ) < k*k.totient:=by
     have:=Nat.pos_of_ne_zero hk.ne_zero
     have:=Nat.totient_pos.2 this
     positivity
   have hdeg:(0:ℝ) < qw a k:=by
     by_contra h;push Not at h;nlinarith [pow_pos (show (0:ℝ) < 4 by norm_num) a.natAbs]
   rw [abs_div,abs_of_pos hdeg,qme hk,div_le_iff₀ hdeg]
   have hμ:|(moebius k:ℝ)|<=1:=by exact_mod_cast abs_moebius_le_one
   calc |(moebius k:ℝ)|<=1:=hμ
     _=4^a.natAbs*((k:ℝ)*k.totient)⁻¹*(4^a.natAbs)⁻¹*((k:ℝ)*k.totient):=by
       field_simp;exact (div_self hpos.ne').symm
     _<=4^a.natAbs*((k:ℝ)*k.totient)⁻¹*(4^a.natAbs)⁻¹ *
         (4^a.natAbs*qw a k):=by gcongr
     _=4^a.natAbs*((k:ℝ)*k.totient)⁻¹*qw a k:=by field_simp
 . rw [zg hk,abs_zero]
   exact mul_nonneg (by positivity) (qfv k)
lemma qil {a₀ c:ℤ} (ha:¬ IsSquare a) (h₀:Squarefree a₀) (hac:a=a₀*c^2) {k:ℕ} (hk:Squarefree k):(∃ β:CyclotomicField k ℚ,β^2=a)<->a₀ % 4=1/\a₀.natAbs∣k:=by
 have hc:c≠0:=by
   rintro rfl;exact ha ⟨0,by simp [hac]⟩
 have hc':(c:CyclotomicField k ℚ)≠0:=by exact_mod_cast hc
 constructor
 . rintro ⟨β,hβ⟩
   refine qii hk h₀ (β:=β/c) ?_
   rw [div_pow,hβ,hac];push_cast;field_simp
 . rintro ⟨h4,hdvd⟩
   obtain ⟨β,hβ⟩:=ql6 hk.ne_zero h₀ h4 hdvd
   exact ⟨β*c,by rw [mul_pow,hβ,hac];push_cast;ring⟩
section Weights
variable (P:ℕ->Prop) [DecidablePred P]
noncomputable def xw (p:ℕ):ℝ:=(if P p then (p:ℝ) else 1)*((p:ℝ)*((p:ℝ)-1))⁻¹
noncomputable def hw (j:ℕ):ℝ :=
 if Odd j/\Squarefree j then ∏ p∈j.primeFactors,-xw P p else 0
noncomputable def qac (g:ℕ->ℝ) (D:ℕ):ℝ:=∑' j,if Nat.Coprime j D then g j else 0
variable {P}
lemma qp7 {p:ℕ} (hp:p.Prime):0 < xw P p:=by
 have h2:(2:ℝ)<=p:=by exact_mod_cast hp.two_le
 unfold xw
 apply mul_pos
 . split_ifs <;> linarith
 . apply inv_pos.2;nlinarith
lemma qqa {p:ℕ} (hp:p.Prime):xw P p<=((p:ℝ)-1)⁻¹:=by
 have h2:(2:ℝ)<=p:=by exact_mod_cast hp.two_le
 have hp0:(0:ℝ) < p:=by linarith
 have hp1:(0:ℝ) < p-1:=by linarith
 unfold xw
 calc (if P p then (p:ℝ) else 1)*((p:ℝ)*((p:ℝ)-1))⁻¹
     <= p*((p:ℝ)*((p:ℝ)-1))⁻¹:=by
       apply mul_le_mul_of_nonneg_right _ (by positivity)
       split_ifs <;> linarith
   _=((p:ℝ)-1)⁻¹:=by field_simp
lemma qpj {p:ℕ} (hp:p.Prime) (hp2:p≠2):xw P p<=1/2:=by
 have h3:(3:ℝ)<=p:=by have:=hp.two_le;exact_mod_cast (by omega:3<=p)
 refine (qqa hp).trans ?_
 calc ((p:ℝ)-1)⁻¹<=(2:ℝ)⁻¹:=inv_anti₀ (by norm_num) (by linarith)
   _=1/2:=by norm_num
lemma qp0 {p:ℕ} (hp:p.Prime) (hp2:p≠2) (hp3:p≠3):xw P p < 1/2:=by
 have h5:(5:ℝ)<=p:=by
   have:=hp.two_le
   have h4:p≠4:=by rintro rfl;exact absurd hp (by decide)
   exact_mod_cast (by omega:5<=p)
 refine (qqa hp).trans_lt ?_
 calc ((p:ℝ)-1)⁻¹<=(4:ℝ)⁻¹:=inv_anti₀ (by norm_num) (by linarith)
   _ < 1/2:=by norm_num
lemma qp9 (hP2:¬ P 2):xw P 2=1/2:=by
 simp [xw,hP2];norm_num
lemma qol:hw P 1=1:=by simp [hw]
lemma qpl {j:ℕ} (hj:¬ Odd j):hw P j=0:=by simp [hw,hj]
lemma qmh {j:ℕ} (hj:Odd j) (hsq:Squarefree j):hw P j=∏ p∈j.primeFactors,-xw P p:=by simp [hw,hj,hsq]
lemma qpq {p j:ℕ} (hp:p.Prime) (hp2:p≠2) (hj:¬ p∣j):hw P (p*j)=-xw P p*hw P j:=by
 have hj0:j≠0:=by rintro rfl;exact hj (dvd_zero p)
 have hpodd:Odd p:=hp.odd_of_ne_two hp2
 have hcop:Nat.Coprime p j:=(Nat.Prime.coprime_iff_not_dvd hp).2 hj
 have hodd:Odd (p*j)<->Odd j:=by rw [Nat.odd_mul];simp [hpodd]
 have hsq:Squarefree (p*j)<->Squarefree j:=by
   rw [Nat.squarefree_mul_iff]
   exact ⟨fun h=>h.2.2,fun h=>⟨hcop,hp.prime.squarefree,h⟩⟩
 unfold hw
 by_cases h:Odd j/\Squarefree j
 . rw [if_pos ⟨hodd.2 h.1,hsq.2 h.2⟩,if_pos h,Nat.primeFactors_mul hp.ne_zero hj0,
     hp.primeFactors,Finset.singleton_union,
     Finset.prod_insert (fun h'=>hj (Nat.dvd_of_mem_primeFactors h'))]
 . rw [if_neg (fun h'=>h ⟨hodd.1 h'.1,hsq.1 h'.2⟩),if_neg h,mul_zero]
lemma qnc {p j:ℕ} (hp:p.Prime) (hj:p∣j):hw P (p*j)=0:=by
 unfold hw
 rw [if_neg]
 rintro ⟨-,hsq⟩
 obtain ⟨i,rfl⟩:=hj
 have:=hsq p ⟨i,by ring⟩
 exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)
lemma qoc {m j:ℕ} (h:Nat.Coprime m j):hw P (m*j)=hw P m*hw P j:=by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 . simp [hw]
 rcases Nat.eq_zero_or_pos j with rfl | hj
 . simp [hw]
 have hsq:Squarefree (m*j)<->Squarefree m/\Squarefree j:=by
   rw [Nat.squarefree_mul_iff]
   exact ⟨fun h'=>⟨h'.2.1,h'.2.2⟩,fun h'=>⟨h,h'.1,h'.2⟩⟩
 unfold hw
 by_cases h1:Odd m/\Squarefree m <;> by_cases h2:Odd j/\Squarefree j
 . rw [if_pos ⟨Nat.odd_mul.2 ⟨h1.1,h2.1⟩,hsq.2 ⟨h1.2,h2.2⟩⟩,if_pos h1,if_pos h2,
     Nat.primeFactors_mul hm.ne' hj.ne',Finset.prod_union h.disjoint_primeFactors]
 . rw [if_neg (fun h'=>h2 ⟨(Nat.odd_mul.1 h'.1).2,(hsq.1 h'.2).2⟩),if_neg h2,mul_zero]
 . rw [if_neg (fun h'=>h1 ⟨(Nat.odd_mul.1 h'.1).1,(hsq.1 h'.2).1⟩),if_neg h1,zero_mul]
 . rw [if_neg (fun h'=>h1 ⟨(Nat.odd_mul.1 h'.1).1,(hsq.1 h'.2).1⟩),if_neg h1,zero_mul]
lemma ql4 {m j:ℕ} (h:¬ Nat.Coprime m j):hw P (m*j)=0:=by
 unfold hw
 rw [if_neg]
 rintro ⟨-,hsq⟩
 exact h (Nat.squarefree_mul_iff.1 hsq).1
end Weights
section Peel
lemma qiq {g:ℕ->ℝ} (hg:Summable g) (D:ℕ):Summable fun j=>if Nat.Coprime j D then g j else 0:=
 Summable.of_norm_bounded hg.norm fun j=>by split_ifs <;> simp
lemma qo5 {g:ℕ->ℝ} (hg:Summable g) {p D:ℕ} (hp:p.Prime) (hpD:¬ p∣D)
   {c:ℝ} (hmul:∀ j,¬ p∣j->g (p*j)=c*g j) (hsq:∀ j,p∣j->g (p*j)=0) :
   qac g D=(1+c)*qac g (p*D):=by
 set A:ℕ->ℝ:=fun j=>if Nat.Coprime j D then g j else 0 with hA_def
 set B:ℕ->ℝ:=fun j=>if Nat.Coprime j (p*D) then g j else 0 with hB_def
 set C:ℕ->ℝ:=fun j=>if p∣j then A j else 0 with hC_def
 have hA:Summable A:=qiq hg D
 have hB:Summable B:=qiq hg (p*D)
 have hC:Summable C :=
   Summable.of_norm_bounded hA.norm fun j=>by simp only [C];split_ifs <;> simp
 have hcopD:Nat.Coprime p D:=(Nat.Prime.coprime_iff_not_dvd hp).2 hpD
 have hiff:∀ j,Nat.Coprime j p<->¬ p∣j:=fun j =>
   Nat.coprime_comm.trans hp.coprime_iff_not_dvd
 have hsplit:A=B+C:=by
   funext j
   simp only [A,B,C,Pi.add_apply,Nat.coprime_mul_iff_right,hiff]
   by_cases hj:p∣j <;> simp [hj]
 have hCsum:∑' j,C j=c*∑' j,B j:=by
   have hsupp:Function.support C⊆Set.range (p*·):=by
     intro j hj
     simp only [Function.mem_support,C] at hj
     split_ifs at hj with h
     . obtain ⟨i,rfl⟩:=h;exact ⟨i,rfl⟩
     . exact absurd rfl hj
   rw [<- (mul_right_injective₀ hp.ne_zero).tsum_eq hsupp,<- tsum_mul_left]
   congr 1;funext i
   simp only [C,A,B,dvd_mul_right,ite_true,Nat.coprime_mul_iff_left,
     Nat.coprime_mul_iff_right,hiff]
   by_cases hi:p∣i
   . simp [hsq i hi,hi]
   . simp only [hmul i hi,hi,not_false_eq_true]
     by_cases hc:i.Coprime D
     . rw [if_pos ⟨hcopD,hc⟩,if_pos ⟨trivial,hc⟩]
     . rw [if_neg (fun h=>hc h.2),if_neg (fun h=>hc h.2),mul_zero]
 unfold qac
 change ∑' j,A j=(1+c)*∑' j,B j
 rw [hsplit,show ∑' j,(B+C) j=∑' j,(B j+C j) from rfl,hB.tsum_add hC,hCsum];ring
variable {P:ℕ->Prop} [DecidablePred P]
lemma qgu (hs:Summable (hw P)) (S:Finset ℕ) (hS:∀ p∈S,p.Prime/\p≠2)
   {D:ℕ} (hSD:∀ p∈S,¬ p∣D) :
   qac (hw P) D=(∏ p∈S,(1-xw P p))*qac (hw P) (D*∏ p∈S,p):=by
 induction S using Finset.induction_on generalizing D with
 | empty=>simp
 | insert p S hpS ih =>
   have hp:=hS p (Finset.mem_insert_self p S)
   rw [ih (fun q hq=>hS q (Finset.mem_insert_of_mem hq))
     (fun q hq=>hSD q (Finset.mem_insert_of_mem hq))]
   have hpD':¬ p∣D*∏ q∈S,q:=by
     intro h
     rcases (Nat.Prime.dvd_mul hp.1).1 h with h | h
     . exact hSD p (Finset.mem_insert_self p S) h
     . obtain ⟨q,hq,hpq⟩:=(hp.1.prime.dvd_finsetProd_iff _).1 h
       have:=(Nat.prime_dvd_prime_iff_eq hp.1 (hS q (Finset.mem_insert_of_mem hq)).1).1 hpq
       exact hpS (this ▸ hq)
   rw [qo5 hs hp.1 hpD' (c:=-xw P p) (fun j hj=>qpq hp.1 hp.2 hj)
     (fun j hj=>qnc hp.1 hj),Finset.prod_insert hpS,Finset.prod_insert hpS,
     show p*(D*∏ q∈S,q)=D*(p*∏ q∈S,q) by ring]
   ring
lemma qps (D:ℕ) (hD:D≠0):∑' j,(if D∣j then hw P j else 0)=hw P D*qac (hw P) D:=by
 have hsupp:Function.support (fun j=>if D∣j then hw P j else 0)⊆Set.range (D*·):=by
   intro j hj
   simp only [Function.mem_support] at hj
   split_ifs at hj with h
   . obtain ⟨i,rfl⟩:=h;exact ⟨i,rfl⟩
   . exact absurd rfl hj
 rw [<- (mul_right_injective₀ hD).tsum_eq hsupp,qac,<- tsum_mul_left]
 congr 1;funext i
 simp only [dvd_mul_right,ite_true]
 by_cases hi:Nat.Coprime i D
 . rw [if_pos hi,qoc hi.symm]
 . rw [if_neg hi,ql4 (fun h=>hi h.symm),mul_zero]
lemma qkr (hs:Summable (hw P)) {M:ℕ} (hM:∀ p,p.Prime->P p->p∣M):0 < qac (hw P) M:=by
 have hlow:∀ j,(if j=1 then (1:ℝ) else 0)-qdm j <=
     if Nat.Coprime j M then hw P j else 0:=by
   intro j
   by_cases h1:j=1
   . subst h1;simp [qol,qdm]
   simp only [h1,↓reduceIte,zero_sub]
   by_cases hgood:Nat.Coprime j M/\Odd j/\Squarefree j
   . obtain ⟨hc,ho,hsq⟩:=hgood
     rw [if_pos hc,qmh ho hsq]
     have hw':qdm j=∏ p∈j.primeFactors,((p:ℝ)*((p:ℝ)-1))⁻¹:=by
       simp [qdm,qaa,ho,h1,hsq]
     have hx:∀ p∈j.primeFactors,xw P p=((p:ℝ)*((p:ℝ)-1))⁻¹:=by
       intro p hp
       have hp':=Nat.mem_primeFactors.1 hp
       have hnP:¬ P p:=fun hP =>
         hp'.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hp'.2.1 hc)
           (hM p hp'.1 hP))
       simp [xw,hnP]
     have hprod:∏ p∈j.primeFactors,-xw P p =
         ∏ p∈j.primeFactors,-((p:ℝ)*((p:ℝ)-1))⁻¹ :=
       Finset.prod_congr rfl fun p hp=>by rw [hx p hp]
     have habs:|∏ p∈j.primeFactors,-((p:ℝ)*((p:ℝ)-1))⁻¹| =
         ∏ p∈j.primeFactors,((p:ℝ)*((p:ℝ)-1))⁻¹:=by
       rw [Finset.abs_prod]
       exact Finset.prod_congr rfl fun p hp=>by
         rw [abs_neg,abs_of_nonneg (qau (Nat.prime_of_mem_primeFactors hp).one_le)]
     rw [hw',hprod]
     linarith [neg_abs_le (∏ p∈j.primeFactors,-((p:ℝ)*((p:ℝ)-1))⁻¹)]
   . have:(if Nat.Coprime j M then hw P j else 0)=0:=by
       split_ifs with hc
       . unfold hw;rw [if_neg (fun h=>hgood ⟨hc,h⟩)]
       . rfl
     rw [this];linarith [qir j]
 have hs1:Summable fun j:ℕ=>(if j=1 then (1:ℝ) else 0)-qdm j :=
   (summable_of_ne_finset_zero (s:={1}) fun j hj=>by
     rw [Finset.mem_singleton] at hj;simp [hj]).sub qj1
 have hs2:=qiq hs M
 have hle:=hs1.tsum_le_tsum hlow hs2
 rw [Summable.tsum_sub (summable_of_ne_finset_zero (s:={1}) fun j hj=>by
     rw [Finset.mem_singleton] at hj;simp [hj]) qj1,
   tsum_ite_eq 1 (fun _=>(1:ℝ))] at hle
 unfold qac
 linarith [qls]
end Peel
section Main
variable {P:ℕ->Prop} [DecidablePred P]
lemma qpw {D:ℕ} (hD:Squarefree D) (hodd:Odd D) (hD1:D≠1):0 < ∏ p∈D.primeFactors,(1-xw P p)-hw P D:=by
 rw [qmh hodd hD]
 have hp2:∀ p∈D.primeFactors,p.Prime/\p≠2:=fun p hp =>
   ⟨Nat.prime_of_mem_primeFactors hp,by
     rintro rfl
     exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))⟩
 by_cases h:∃ p∈D.primeFactors,p≠3
 . have hlt:∏ p∈D.primeFactors,xw P p < ∏ p∈D.primeFactors,(1-xw P p):=by
     refine Finset.prod_lt_prod (fun p hp=>qp7 (hp2 p hp).1) (fun p hp=>?_) ?_
     . linarith [qpj (P:=P) (hp2 p hp).1 (hp2 p hp).2]
     . obtain ⟨p,hp,hp3⟩:=h
       exact ⟨p,hp,by linarith [qp0 (P:=P) (hp2 p hp).1 (hp2 p hp).2 hp3]⟩
   have habs:|∏ p∈D.primeFactors,-xw P p|=∏ p∈D.primeFactors,xw P p:=by
     rw [Finset.abs_prod]
     exact Finset.prod_congr rfl fun p hp=>by rw [abs_neg,abs_of_pos (qp7 (hp2 p hp).1)]
   linarith [le_abs_self (∏ p∈D.primeFactors,-xw P p)]
 . push Not at h
   have hne:D.primeFactors.Nonempty:=Nat.nonempty_primeFactors.2 (by
     have:=hD.ne_zero;omega)
   have h3:D.primeFactors={3}:=by
     refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_,h⟩
     obtain ⟨p,hp⟩:=hne
     exact h p hp ▸ hp
   rw [h3];simp
open Classical in
lemma qg4 (ha0:a≠0) (hP2:¬ ∃ c:ℤ,c^2=a)
   {k:ℕ} (hk:Squarefree k) :
   (moebius k:ℝ)/qw a k =
     qgy a k*∏ q∈k.primeFactors,-xw (fun q=>∃ c:ℤ,c^q=a) q:=by
 set P:ℕ->Prop:=fun q=>∃ c:ℤ,c^q=a with hP
 have hk0:k≠0:=hk.ne_zero
 have hM:(qmg a k:ℝ) =
     qgy a k*∏ q∈k.primeFactors,(if P q then (q:ℝ) else 1):=by
   unfold qmg
   rw [Finset.prod_filter]
   push_cast
   by_cases h2:2∣k
   . have h2m:2∈k.primeFactors:=Nat.mem_primeFactors.2 ⟨Nat.prime_two,h2,hk0⟩
     rw [<- Finset.mul_prod_erase _ _ h2m,<- Finset.mul_prod_erase _ _ h2m]
     have hB:(if P 2 then ((2:ℕ):ℝ) else 1)=1:=if_neg hP2
     rw [hB,one_mul]
     unfold qgy
     simp only [↓reduceIte,h2,true_and]
     congr 1
     . split_ifs <;> simp
     . refine Finset.prod_congr rfl fun x hx=>?_
       have hx2:=Finset.ne_of_mem_erase hx
       simp only [hx2,↓reduceIte,P]
   . rw [qla h2,Nat.cast_one,one_mul]
     refine Finset.prod_congr rfl fun x hx=>?_
     have hx2:x≠2:=by rintro rfl;exact h2 (Nat.dvd_of_mem_primeFactors hx)
     simp only [hx2,↓reduceIte,P]
 have hdegR:(qw a k:ℝ)*qmg a k=k*k.totient:=by
   exact_mod_cast qkn ha0 hk
 have hpos:(0:ℝ) < k*k.totient:=by
   have:=Nat.pos_of_ne_zero hk0
   have:=Nat.totient_pos.2 this
   positivity
 have hdeg0:(qw a k:ℝ)≠0:=by
   intro h;rw [h,zero_mul] at hdegR;linarith
 have hM0:(qmg a k:ℝ)≠0:=by
   intro h;rw [h,mul_zero] at hdegR;linarith
 have hf:(moebius k:ℝ)/qw a k=moebius k*qmg a k*qaa k:=by
   rw [qme hk,<- hdegR];field_simp
 have hμ:(moebius k:ℝ)=∏ q∈k.primeFactors,(-1:ℝ):=by
   rw [moebius_apply_of_squarefree hk,Finset.prod_const,
     <- (cardDistinctFactors_eq_cardFactors_iff_squarefree hk0).2 hk,
     qpx]
   push_cast;ring
 have hw:qaa k=∏ q∈k.primeFactors,((q:ℝ)*((q:ℝ)-1))⁻¹:=by
   simp [qaa,hk]
 rw [hf,hμ,hM,hw,Finset.prod_congr rfl (fun q _=>show -xw P q =
   (-1)*(if P q then (q:ℝ) else 1)*((q:ℝ)*((q:ℝ)-1))⁻¹ by unfold xw;ring),
   Finset.prod_mul_distrib,Finset.prod_mul_distrib]
 ring
lemma qjh {S:Finset ℕ} (hS:∀ p∈S,p.Prime/\p≠2):0 < ∏ p∈S,(1-xw P p):=
 Finset.prod_pos fun p hp=>by linarith [qpj (P:=P) (hS p hp).1 (hS p hp).2]
lemma qgk (ha:¬ IsSquare a) (ha':a≠-1):0 < qgx a:=by
 classical
 have ha0:a≠0:=by rintro rfl;exact ha ⟨0,by simp⟩
 have ha1:a≠1:=by rintro rfl;exact ha ⟨1,by simp⟩
 obtain ⟨a₀,c,h₀,hac⟩:∃ a₀ c:ℤ,Squarefree a₀/\a=a₀*c^2:=by
   obtain ⟨b,c,hbc,hb⟩:=Nat.sq_mul_squarefree a.natAbs
   rcases Int.natAbs_eq a with h | h
   . exact ⟨b,c,Int.squarefree_natCast.2 hb,by rw [h,<- hbc];push_cast;ring⟩
   . exact ⟨-b,c,Int.squarefree_natAbs.1 (by simpa using hb),by rw [h,<- hbc];push_cast;ring⟩
 have hc0:c≠0:=by rintro rfl;exact ha ⟨0,by simp [hac]⟩
 set P:ℕ->Prop:=fun q=>∃ c:ℤ,c^q=a with hP
 have hP2:¬ ∃ c:ℤ,c^2=a:=fun ⟨c,hc⟩=>ha ⟨c,by rw [<- hc];ring⟩
 have hPle:∀ q,P q->q<=a.natAbs:=fun q ⟨c,hc⟩=>qfw c hc ha0 ha1 ha'
 set D:ℕ:=a₀.natAbs with hD
 have hDsq:Squarefree D:=Int.squarefree_natAbs.2 h₀
 have hDodd:a₀ % 4=1->Odd D:=fun h=>by
   rw [hD,Int.natAbs_odd];exact Int.odd_iff.2 (by omega)
 have hD0:D≠0:=hDsq.ne_zero
 set f:ℕ->ℝ:=fun k=>(moebius k:ℝ)/qw a k with hf_def
 have hf:Summable f:=qa2 ha0 ha1 ha'
 have hform:∀ k,Squarefree k->f k=qgy a k*∏ q∈k.primeFactors,-xw P q :=
   fun k hk=>qg4 ha0 hP2 hk
 have hf0:∀ k,¬ Squarefree k->f k=0:=fun k hk =>
   zg hk
 have hodd_eq:∀ j,Odd j->f j=hw P j:=by
   intro j hj
   by_cases hsq:Squarefree j
   . rw [hform j hsq,qla (fun h=>(Nat.not_even_iff_odd.2 hj)
       (even_iff_two_dvd.2 h)),qmh hj hsq]
     simp
   . rw [hf0 j hsq];simp [hw,hsq]
 have hs:Summable (hw P):=Summable.of_norm_bounded hf.norm fun j=>by
   by_cases hj:Odd j
   . rw [hodd_eq j hj]
   . rw [qpl hj];simp
 set g:ℕ->ℝ:=fun j=>if a₀ % 4=1/\D∣j then 0 else hw P j with hg_def
 have hpair:∀ j,f (2*j)+(if Odd j then f j else 0)=g j/2:=by
   intro j
   by_cases hgood:Odd j/\Squarefree j
   . obtain ⟨hj,hsq⟩:=hgood
     have h2sq:Squarefree (2*j):=qnj hj hsq
     rw [if_pos hj,hodd_eq j hj]
     have h2j:(2:ℕ) ∉ j.primeFactors:=fun h =>
       (Nat.not_even_iff_odd.2 hj) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors h))
     have hf2:f (2*j)=qgy a (2*j)*(-(1/2))*hw P j:=by
       rw [hform _ h2sq,Nat.primeFactors_mul two_ne_zero hsq.ne_zero,
         Nat.prime_two.primeFactors,Finset.singleton_union,Finset.prod_insert h2j,
         qp9 hP2,qmh hj hsq]
       ring
     have hiff:(2∣2*j/\∃ β:CyclotomicField (2*j) ℚ,β^2=a) <->
         (a₀ % 4=1/\D∣j):=by
       rw [qil ha h₀ hac h2sq]
       constructor
       . rintro ⟨-,h4,hdvd⟩
         exact ⟨h4,(Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.2 (hDodd h4))).1 hdvd⟩
       . rintro ⟨h4,hdvd⟩;exact ⟨dvd_mul_right 2 j,h4,hdvd.mul_left 2⟩
     have hε:qgy a (2*j)=if a₀ % 4=1/\D∣j then 2 else 1:=by
       unfold qgy
       by_cases h:a₀ % 4=1/\D∣j
       . rw [if_pos (hiff.2 h),if_pos h]
       . rw [if_neg (fun h'=>h (hiff.1 h')),if_neg h]
     rw [hf2,hε]
     simp only [g]
     split_ifs <;> push_cast <;> ring
   . have h2:¬ Squarefree (2*j):=by
       intro h
       by_cases hj:Odd j
       . exact hgood ⟨hj,h.squarefree_of_dvd (dvd_mul_left j 2)⟩
       . exact qhz (Nat.not_odd_iff_even.1 hj) h
     have h1:(if Odd j then f j else 0)=0:=by
       split_ifs with hj
       . exact hf0 j fun h=>hgood ⟨hj,h⟩
       . rfl
     have hg0:g j=0:=by
       simp only [g]
       split_ifs
       . rfl
       . unfold hw;rw [if_neg hgood]
     rw [hf0 _ h2,h1,hg0];ring
 have hs_e:Summable fun j=>f (2*j) :=
   hf.comp_injective (mul_right_injective₀ two_ne_zero)
 have hs_o:Summable fun j=>f (2*j+1) :=
   hf.comp_injective fun x y h=>by simpa using h
 set ind:ℕ->ℝ:=fun j=>if Odd j then f j else 0
 have hs_i:Summable ind :=
   Summable.of_norm_bounded hf.norm fun j=>by
     simp only [ind];split_ifs <;> simp
 have hind:∑' j,ind j=∑' j,f (2*j+1):=by
   rw [<- tsum_even_add_odd (hs_i.comp_injective (mul_right_injective₀ two_ne_zero))
     (hs_i.comp_injective fun x y h=>by simpa using h)]
   have he:∀ j,ind (2*j)=0:=fun j=>by simp [ind]
   have ho:∀ j,ind (2*j+1)=f (2*j+1):=fun j=>by simp [ind]
   simp only [he,ho,tsum_zero,zero_add]
 have hsum:qgx a=∑' j,g j/2:=by
   rw [qgx,<- hf_def,<- tsum_even_add_odd hs_e hs_o,<- hind,<- hs_e.tsum_add hs_i]
   exact tsum_congr hpair
 rw [hsum,tsum_div_const]
 refine div_pos ?_ two_pos
 set H:Finset ℕ:=(Finset.range (a.natAbs+1)).filter fun q=>q.Prime/\q≠2/\P q
 have hH:∀ p∈H,p.Prime/\p≠2:=fun p hp=>by
   have:=(Finset.mem_filter.1 hp).2;exact ⟨this.1,this.2.1⟩
 have hPmem:∀ p,p.Prime->P p->p∈H:=by
   intro p hp hPp
   have hp2:p≠2:=by rintro rfl;exact hP2 hPp
   exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hPle p hPp)),hp,hp2,hPp⟩
 have hcs1:∑' j,hw P j=qac (hw P) 1:=by
   unfold qac;simp
 by_cases hE:a₀ % 4=1
 . have hD1:D≠1:=by
     intro h1
     rcases Int.natAbs_eq a₀ with h | h <;> rw [<- hD,h1] at h
     . exact ha ⟨c,by rw [hac,h];ring⟩
     . rw [h] at hE;norm_num at hE
   have hDo:=hDodd hE
   have hpfD:∀ p∈D.primeFactors,p.Prime/\p≠2:=fun p hp =>
     ⟨Nat.prime_of_mem_primeFactors hp,by
       rintro rfl
       exact (Nat.not_even_iff_odd.2 hDo) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))⟩
   have hgeq:g=fun j=>hw P j-if D∣j then hw P j else 0:=by
     funext j
     simp only [g,hE,true_and]
     split_ifs <;> ring
   have hsD:Summable fun j=>if D∣j then hw P j else 0 :=
     Summable.of_norm_bounded hs.norm fun j=>by split_ifs <;> simp
   have h1:qac (hw P) 1 =
       (∏ p∈D.primeFactors,(1-xw P p))*qac (hw P) D:=by
     rw [qgu hs D.primeFactors hpfD (D:=1) (fun p hp h =>
       (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 h)),one_mul,
       Nat.prod_primeFactors_of_squarefree hDsq]
   set S:=H \ D.primeFactors
   have hS:∀ p∈S,p.Prime/\p≠2:=fun p hp=>hH p (Finset.mem_sdiff.1 hp).1
   have hSD:∀ p∈S,¬ p∣D:=fun p hp h =>
     (Finset.mem_sdiff.1 hp).2 (Nat.mem_primeFactors.2 ⟨(hS p hp).1,h,hD0⟩)
   have h2:=qgu hs S hS hSD
   have hpos:0 < qac (hw P) (D*∏ p∈S,p):=by
     refine qkr hs fun p hp hPp=>?_
     by_cases hpD:p∈D.primeFactors
     . exact (Nat.dvd_of_mem_primeFactors hpD).trans (dvd_mul_right _ _)
     . exact (Finset.dvd_prod_of_mem (fun q:ℕ=>q)
         (Finset.mem_sdiff.2 ⟨hPmem p hp hPp,hpD⟩)).trans (dvd_mul_left _ _)
   rw [hgeq]
   show 0 < ∑' j,(hw P j-if D∣j then hw P j else 0)
   rw [hs.tsum_sub hsD,qps D hD0,hcs1,h1,h2]
   have hfac:=qpw (P:=P) hDsq hDo hD1
   have hSpos:=qjh (P:=P) hS
   have heq:(∏ p∈D.primeFactors,(1-xw P p)) *
         ((∏ p∈S,(1-xw P p))*qac (hw P) (D*∏ p∈S,p)) -
       hw P D*((∏ p∈S,(1-xw P p))*qac (hw P) (D*∏ p∈S,p)) =
       (∏ p∈D.primeFactors,(1-xw P p)-hw P D) *
         ((∏ p∈S,(1-xw P p))*qac (hw P) (D*∏ p∈S,p)):=by ring
   rw [heq]
   exact mul_pos hfac (mul_pos hSpos hpos)
 . have hgeq:g=hw P:=by
     funext j;simp only [g,hE,false_and,↓reduceIte]
   rw [hgeq,hcs1,qgu hs H hH (D:=1) (fun p hp h =>
     (hH p hp).1.one_lt.ne' (Nat.dvd_one.1 h)),one_mul]
   refine mul_pos (qjh hH) (qkr hs fun p hp hPp=>?_)
   exact Finset.dvd_prod_of_mem (fun q:ℕ=>q) (hPmem p hp hPp)
end Main
end Artin.K0
end


noncomputable section
namespace Artin.K0
open Polynomial NumberField MulAction Ideal
open scoped Pointwise NumberField
lemma qob {a:ℤ} {p q:ℕ} (hp:p.Prime) (hq:0 < q) (ha:(a:ZMod p)≠0) (hd:q∣p-1) (hw:(a:ZMod p)^((p-1)/q)=1):(X^q-C (a:ZMod p)).Splits:=by
 let:Fact p.Prime:=⟨hp⟩
 obtain ⟨g,hg⟩:=isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
 rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
 have hg':IsPrimitiveRoot (g:ZMod p) (p-1) :=
  IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
 have:NeZero (p-1):=⟨by have:=hp.one_lt;omega⟩
 obtain ⟨j,-,hj⟩:=hg'.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
 have hkj:q∣j:=by
  have hdiv:p-1∣j*((p-1)/q):=hg'.dvd_of_pow_eq_one _ (by rw [pow_mul,hj,hw])
  have hpos:=Nat.div_pos (Nat.le_of_dvd (by have:=hp.one_lt;omega) hd) hq
  conv_lhs at hdiv=>rw [<- Nat.mul_div_cancel' hd]
  exact Nat.dvd_of_mul_dvd_mul_right hpos hdiv
 obtain ⟨t,ht⟩:=hkj
 have hu:=IsPrimitiveRoot.iff_orderOf.mpr
  (orderOf_pow_orderOf_div (orderOf_pos g).ne' (show q∣orderOf g by rwa [hg]))
 apply X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.coe_units_iff.mpr hu)
  (α:=(g:ZMod p)^t)
 rw [<- pow_mul,Nat.mul_comm,<- ht,hj]
lemma qni {a:ℤ} {p q:ℕ} (hp:p.Prime) (hq:0 < q) (ha:(a:ZMod p)≠0) (hd:q∣p-1) (hw:(a:ZMod p)^((p-1)/q)=1) (P:Ideal (𝓞 (zh a q))) [P.IsMaximal] [P.LiesOver (Ideal.span {(p:ℤ)})]:∀ g:stabilizer Gal(zh a q/ℚ) P,g.val=1:=by
 let:Fact p.Prime:=⟨hp⟩
 let K:=zh a q
 let R:=𝓞 K
 let F:=R ⧸ P
 let:Field F:=Ideal.Quotient.field P
 let:CharP F p:=ringChar.of_eq (by rw [Ideal.ringChar_quot,<- (inferInstance:P.LiesOver (Ideal.span {(p:ℤ)})).over];simp)
 let i:ZMod p →+* F:=ZMod.castHom (by simp) F
 let φ:=Ideal.Quotient.mk P
 let f (S:Type) [CommRing S]:S[X]:=X^q-C (a:S)
 have hmap {S T:Type} [CommRing S] [CommRing T] (j:S →+* T) :
     (f S).map j=f T:=by simp [f]
 have hm (S:Type) [CommRing S] [Nontrivial S]:(f S).Monic:=monic_X_pow_sub_C _ hq.ne'
 have hroot {S:Type} [CommRing S] [IsDomain S] (x:S) :
     x∈(f S).roots<->x^q=(a:S):=by rw [Polynomial.mem_roots (hm S).ne_zero];simp only [f,Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
 have hsR:(f R).Splits:=by
   let j:=algebraMap R K
   apply Splits.of_splits_map_of_injective (i:=j) (FaithfulSMul.algebraMap_injective R K)
   . rw [hmap,<- hmap (algebraMap ℚ K)];exact IsSplittingField.splits K _
   . rw [hmap]
     intro x hx
     have he:=(hroot x).mp hx
     exact ⟨⟨x,f ℤ,hm ℤ,by change aeval x (X^q-C a)=0;simp [he]⟩,rfl⟩
 have hsp:(f (ZMod p)).Splits:=qob hp hq ha hd hw
 have hqz:(q:ZMod p)≠0:=by
   rw [ne_eq,ZMod.natCast_eq_zero_iff]
   intro hh
   have hP:=hp.one_lt
   have hqle:=Nat.le_of_dvd (by omega:0 < p-1) hd
   have:=Nat.le_of_dvd hq hh
   omega
 have hsep:(f F).Separable:=separable_X_pow_sub_C _ (by simpa using (_root_.map_ne_zero i).mpr hqz)
   (by simpa using (_root_.map_ne_zero i).mpr ha)
 have hnod:((f R).roots.map φ).Nodup:=by
   rw [<- hsR.roots_map_of_ne_zero (φ:=φ) (by rw [hmap];exact (hm F).ne_zero),hmap]
   exact nodup_roots hsep
 intro g
 apply Polynomial.Gal.ext
 intro x hx
 have hxe:=(qen (a:=a) hq.ne').mp hx
 let u:R:=⟨x,f ℤ,hm ℤ,by change aeval x (X^q-C a)=0;simp [hxe]⟩
 have hu:u^q=(a:R):=by
   apply Subtype.ext
   change algebraMap R K (u^q)=algebraMap R K (a:R)
   exact (map_pow _ u q).trans (hxe.trans (map_intCast (algebraMap R K) a).symm)
 have hgu:(g.val • u)^q=(a:R):=by rw [<- smul_pow',hu];exact map_intCast ((MulSemiringAction.toRingAut _ _) g.val) _
 have hφ:=hsp.mem_range_of_isRoot (i:=i) (hm _).ne_zero (x:=φ u) (by
   rw [hmap];exact isRoot_of_mem_roots ((hroot _).mpr (by rw [<- map_pow,hu];simp)))
 obtain ⟨v,hv⟩:=hφ
 let τ:=Ideal.Quotient.stabilizerHom P (Ideal.span {(p:ℤ)}) Gal(K/ℚ) g
 have heq:τ (φ u)=φ u:=by
   rw [<- hv]
   exact DFunLike.congr_fun (Subsingleton.elim (τ.toRingHom.comp i) i) v
 have he:g.val • u=u:=Multiset.inj_on_of_nodup_map hnod _
   ((hroot _).mpr hgu) _ ((hroot _).mpr hu) heq
 exact congrArg (fun v:R=>(v:K)) he
end Artin.K0
end
noncomputable section
namespace Artin.K0
open Polynomial NumberField IntermediateField Ideal
open scoped NumberField
lemma qkw (E L:Type) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L] (u:𝓞 L) {a:ℤ} {q:ℕ} (hq:0 < q) (ha:a≠0) (hpow:u^q=(a:𝓞 L)) (htop:Algebra.adjoin E {algebraMap (𝓞 L) L u}=⊤):(differentIdeal (𝓞 E) (𝓞 L)).absNorm<=(q*a.natAbs)^(Module.finrank ℚ L):=by
 let f:=X^q-C (a:𝓞 E)
 have he:aeval u f=0:=by simp [f,hpow]
 have hu:IsIntegral (𝓞 E) u:=Algebra.IsIntegral.isIntegral u
 obtain ⟨g,hg⟩:=minpoly.isIntegrallyClosed_dvd hu he
 let D:=differentIdeal (𝓞 E) (𝓞 L)
 have hmin:=aeval_derivative_mem_differentIdeal (𝓞 E) E L u htop
 have hd:aeval u f.derivative∈D:=by
   rw [hg,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
   exact D.mul_mem_right _ hmin
 have hv:((q:𝓞 L)*a)∈D:=by
   have h:=D.mul_mem_right u hd
   have hder:aeval u f.derivative=(q:𝓞 L)*u^(q-1):=by simp [f,derivative_X_pow]
   rw [hder,mul_assoc,<- pow_succ,Nat.sub_add_cancel hq,hpow] at h
   exact h
 have habs:((q*a.natAbs:ℕ):𝓞 L)∈D:=by
   rw [Nat.cast_mul]
   cases a.natAbs_eq with
   | inl h=>exact (show (a:𝓞 L)=(a.natAbs:𝓞 L) by simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:𝓞 L)) h) ▸ hv
   | inr h =>
     rw [show (a.natAbs:𝓞 L)=-(a:𝓞 L) by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ=>(z:𝓞 L)) (by omega:(a.natAbs:ℤ)=-a),mul_neg]
     exact D.neg_mem hv
 have hdiv:=absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem D).mpr habs)
 rw [absNorm_span_natCast,RingOfIntegers.rank] at hdiv
 exact Nat.le_of_dvd (pow_pos (mul_pos hq (Int.natAbs_pos.mpr ha)) _) hdiv
lemma qno {a:ℤ} (ha:a≠0) {q:ℕ} (hq:q.Prime):letI:=NumberField.of_module_finite ℚ (zh a q)
   (NumberField.discr (zh a q)).natAbs<=(q^2*a.natAbs)^qw a q:=by
 let K:=zh a q
 let:NumberField K:=NumberField.of_module_finite ℚ K
 let:Fact q.Prime:=⟨hq⟩
 let:NeZero q:=⟨hq.ne_zero⟩
 obtain ⟨ζ,hζ⟩:=qb0 ha hq.ne_zero
 obtain ⟨α,hα⟩:=qjn ha hq.ne_zero
 let E:=ℚ⟮ζ⟯
 let:IsCyclotomicExtension {q} ℚ E:=hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
 let u:𝓞 K:=⟨α,X^q-C a,monic_X_pow_sub_C _ hq.ne_zero,by change aeval α (X^q-C a)=0;simp [hα]⟩
 have hu:u^q=(a:𝓞 K):=by
   apply Subtype.ext
   change algebraMap (𝓞 K) K (u^q)=algebraMap (𝓞 K) K (a:𝓞 K)
   exact (map_pow _ u q).trans (hα.trans (map_intCast (algebraMap (𝓞 K) K) a).symm)
 have H:=qkw E K u hq.pos ha hu
   (Algebra.adjoin_eq_top_of_intermediateField (fun x _=>IsAlgebraic.of_finite _ _) (qj3 ha hq.ne_zero hζ hα))
 have hE:(NumberField.discr E).natAbs=q^(q-2):=by
   rw [IsCyclotomicExtension.Rat.discr_prime q E]
   simp [Int.natAbs_mul]
 have hd:(q-2)*Module.finrank E K<=qw a q:=by
   change _<=Module.finrank ℚ K
   rw [<- Module.finrank_mul_finrank ℚ E K]
   apply Nat.mul_le_mul_right
   change q-2<=Module.finrank ℚ ℚ⟮ζ⟯
   rw [qjm hq.ne_zero hζ,Nat.totient_prime hq]
   omega
 change (NumberField.discr K).natAbs<=_
 rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K),hE,<- pow_mul]
 calc
   _<=(q*a.natAbs)^qw a q*q^qw a q :=
     Nat.mul_le_mul H (Nat.pow_le_pow_right hq.pos hd)
   _=_:=by rw [<- mul_pow];ring
end Artin.K0
end
noncomputable section
namespace L0
open NumberField Ideal Filter Polynomial
open scoped Topology Classical Pointwise
lemma qhc (K:Type*) [Field K] [NumberField K] (p:ℕ) (hp:p.Prime) (S:Prop) (hS:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K),S<->absNorm P.val=p) (hu:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K),P.val.ramificationIdx ℤ=1):qh K p=if S then (Module.finrank ℚ K:ℝ)*Real.log p else 0:=by
 have:Fact p.Prime:=⟨hp⟩
 let B:=(Ideal.span {(p:ℤ)}).primesOver (𝓞 K)
 let T:={u:q8 K × ℕ // vd K u=p}
 have hN (u:T):absNorm u.val.1.val=p/\u.val.2+1=1:=hp.pow_eq_iff.mp u.property
 let inc (u:T):B :=
   ⟨u.val.1.val,u.val.1.property.1,by
     have h:=qel K u.val
     rw [u.property,hp.minFac_eq] at h
     exact (congrArg (fun m:ℕ=>u.val.1.val.LiesOver (Ideal.span {(m:ℤ)})) h).mpr
       (Int.liesOver_span_absNorm u.val.1.val)⟩
 have hn (P:B):P.val≠⊥ :=
   Ideal.absNorm_eq_zero_iff.not.mp ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
 by_cases hs:S
 . let e:T ≃ B:={
     toFun:=inc
     invFun:=fun P=>⟨(⟨P.val,P.property.1,hn P⟩,0),by
       change absNorm P.val^(0+1)=p
       simpa using (hS P).mp hs⟩
     left_inv:=fun u=>by
       apply Subtype.ext
       apply Prod.ext
       . rfl
       . exact (Nat.add_right_cancel ((hN u).2:u.val.2+1=0+1)).symm
     right_inv:=fun _=>rfl }
   have hcard:Nat.card B=Module.finrank ℚ K:=by
     let:Fintype B:=inferInstanceAs (Fintype ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)))
     have h:=sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 K)
     have hf (P:B):P.val.inertiaDeg ℤ=1 :=
       (hp.pow_eq_iff.mp ((Ideal.pow_inertiaDeg p P.val).trans ((hS P).mp hs))).2
     simpa only [hu,hf,mul_one,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
       RingOfIntegers.rank,Nat.card_eq_fintype_card] using h
   rw [if_pos hs,qh]
   change (∑' u:T,Real.log (absNorm u.val.1.val))=_
   simp only [(hN _).1,tsum_const,nsmul_eq_mul,Nat.card_congr e,hcard]
 . have:IsEmpty T:=⟨fun u=>hs ((hS (inc u)).mpr (hN u).1)⟩
   rw [if_neg hs]
   exact tsum_empty (f:=fun u:T=>Real.log (absNorm u.val.1.val))
lemma qa9 {a:ℤ} {p q:ℕ} (hp:p.Prime) (hq:0 < q) (ha:(a:ZMod p)≠0) (hd:q∣p-1) (hw:(a:ZMod p)^((p-1)/q)=1):letI:=NumberField.of_module_finite ℚ (Artin.K0.zh a q)
   qh (Artin.K0.zh a q) p=Artin.qw a q*Real.log p:=by
 let K:=Artin.K0.zh a q
 let:NumberField K:=NumberField.of_module_finite ℚ K
 let:Fact p.Prime:=⟨hp⟩
 let:IsGalois ℚ K:=IsGalois.of_separable_splitting_field
   (p:=X^q-C (a:ℚ)) (separable_X_pow_sub_C _ (by exact_mod_cast hq.ne') (by
     exact_mod_cast (show a≠0 by rintro rfl;simp at ha)))
 let I:=Ideal.span {(p:ℤ)}
 have hloc (P:I.primesOver (𝓞 K)):P.val.ramificationIdx ℤ=1/\P.val.inertiaDeg ℤ=1:=by
   have hP:P.val≠⊥:=Ideal.absNorm_eq_zero_iff.not.mp
     ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
   let:P.val.IsMaximal:=P.property.1.isMaximal hP
   let:P.val.LiesOver I:=P.property.2
   have htr:=Artin.K0.qni hp hq ha hd hw P.val
   have hsub:Subsingleton (MulAction.stabilizer Gal(K/ℚ) P.val) :=
     ⟨fun g h=>Subtype.ext ((htr g).trans (htr h).symm)⟩
   have hc:Nat.card (MulAction.stabilizer Gal(K/ℚ) P.val)=1:=Nat.card_unique
   rw [Ideal.card_stabilizer_eq I,Ideal.ramificationIdxIn_eq_ramificationIdx I P.val Gal(K/ℚ),
     Ideal.inertiaDegIn_eq_inertiaDeg I P.val Gal(K/ℚ)] at hc
   exact ⟨Nat.eq_one_of_mul_eq_one_right hc,Nat.eq_one_of_mul_eq_one_left hc⟩
 have hh:=qhc K p hp True (fun P=>by
   rw [true_iff,<- Ideal.pow_inertiaDeg p P.val,(hloc P).2,pow_one])
   (fun P=>(hloc P).1)
 change qh K p=(Module.finrank ℚ K:ℝ)*Real.log p
 simpa only [if_true] using hh
end L0
end
noncomputable section
namespace OMA.H0
open Real Finset Filter NumberField Artin.K0
open scoped Classical Topology
def qcf (a:ℤ) (q x:ℕ):=x.primesLE.filter fun (p:ℕ) =>
 √(x:ℝ) < p/\(a:ZMod p)≠0/\q∣p-1/\(a:ZMod p)^((p-1)/q)=1
lemma qm6 (hqkg : (∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → ∀ x : ℕ, 4 ≤ Real.log x → ∑ n ∈ Finset.Icc 1 x, L0.qh K n ≤ (8 / 3 : ℝ) * x + C * Real.sqrt x * (Real.log x) ^ 2 * (Real.log (NumberField.discr K).natAbs + Module.finrank ℚ K))) (a:ℤ) (ha1:1 < a.natAbs) (herh:ArtinPrimitiveRootsConjecture.HooleyHypothesis a):∃ C:ℝ,0 < C/\∀ x q:ℕ,4<=log x->a.natAbs<=x->q.Prime->a.natAbs < q->q<=x → ((qcf a q x).card:ℝ)*log x <= (16/3:ℝ)*x/((q:ℝ)*(q-1))+C*√(x:ℝ)*(log x)^3:=by
 obtain ⟨B,hB,hcount⟩:=hqkg
 refine ⟨8*B,by positivity,?_⟩
 intro x q hx hax hq hqbig hqx
 let K:=zh a q
 let:NumberField K:=NumberField.of_module_finite ℚ K
 let n:ℝ:=Module.finrank ℚ K
 have hnpos:0 < n:=by dsimp [n];exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
 have ha:a≠0:=by omega
 have hane1:a≠1:=by omega
 have hanem1:a≠-1:=by omega
 have hnp:∀ d:ℤ,a≠d^q:=fun d hd=>by
   have:=qfw d hd.symm ha hane1 hanem1
   omega
 have hψ:=hcount K (herh q hq.squarefree) x hx
 have hdeg:n=(q:ℝ)*(q-1):=by
   change (Artin.qw a q:ℝ)=_
   rw [qm9 hq ha hnp,Nat.cast_mul,Nat.cast_sub hq.one_lt.le,Nat.cast_one]
 have hd:=qno ha hq
 have hDpos:(0:ℝ)<(NumberField.discr K).natAbs:=by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hx0:(0:ℝ)<x:=by exact_mod_cast hq.pos.trans_le hqx
 have hD:log (NumberField.discr K).natAbs<=3*n*log x:=by
   have h:((NumberField.discr K).natAbs:ℝ)<=((x:ℝ)^3)^Artin.qw a q:=by
     apply (show ((NumberField.discr K).natAbs:ℝ)<=((q:ℝ)^2*a.natAbs)^Artin.qw a q by exact_mod_cast hd).trans
     apply pow_le_pow_left₀ (by positivity)
     rw [pow_succ (x:ℝ) 2]
     gcongr
   have H:=log_le_log hDpos h
   rw [log_pow,log_pow] at H
   change _<=n*(3*log x) at H
   linarith
 let S:=qcf a q x
 have hsum:(S.card:ℝ)*(n*log x/2)<=∑ p∈Icc 1 x,L0.qh K p:=by
   rw [<- nsmul_eq_mul,<- sum_const]
   apply (sum_le_sum (g:=fun p=>L0.qh K p) ?_).trans
   . exact sum_le_sum_of_subset_of_nonneg (fun p hp=>by
       have h:=Nat.mem_primesLE.mp (mem_filter.mp hp).1
       exact mem_Icc.mpr ⟨h.2.pos,h.1⟩) (fun p _ _=>L0.v5 K p)
   . intro p hp
     obtain ⟨h,hs,ha',hd',hw⟩:=mem_filter.mp hp
     have hprime:=(Nat.mem_primesLE.mp h).2
     have H:=L0.qa9 hprime hq.pos ha' hd' hw
     change L0.qh K p=n*log p at H
     rw [H]
     have hh:=log_le_log (sqrt_pos.mpr hx0) hs.le
     rw [log_sqrt hx0.le] at hh
     nlinarith [mul_le_mul_of_nonneg_left hh hnpos.le]
 have hh:=hsum.trans hψ
 have hE:log (NumberField.discr K).natAbs+n<=4*n*log x:=by
   nlinarith [mul_le_mul_of_nonneg_left hx hnpos.le]
 have hprod:=mul_le_mul_of_nonneg_left hE (show 0<=B*√(x:ℝ)*(log x)^2 by positivity)
 rw [<- hdeg]
 apply (mul_le_mul_iff_left₀ hnpos).mp
 rw [add_mul,div_mul_cancel₀ _ hnpos.ne']
 change (S.card:ℝ)*(n*log x/2)<=8/3*(x:ℝ)+B*√(x:ℝ)*(log x)^2*(log (NumberField.discr K).natAbs+n) at hh
 change (S.card:ℝ)*log x*n<=_
 linarith only [hh,hprod]
end OMA.H0
end
section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace ArithmeticFunction.IsMultiplicative
variable {R:Type*}
end ArithmeticFunction.IsMultiplicative
namespace Aux
lemma qon {α:Type _} [Ring α] {P:ℕ} (hP:P≠0) {n:ℕ} (hn:n∣P)
   {f:ℕ->α}:∑ d∈n.divisors,f d=∑ d∈P.divisors,if d∣n then f d else 0 :=
 by
 rw [<-Finset.sum_filter,Nat.divisors_filter_dvd_of_dvd hP hn]
lemma moebius_inv_dvd_lower_bound (l m:ℕ) (hm:Squarefree m):(∑ d∈m.divisors,if l∣d then (μ d:ℤ) else 0)=if l=m then (μ l:ℤ) else 0:=by
 have hm_pos:0 < m:=Nat.pos_of_ne_zero hm.ne_zero
 revert hm
 revert m
 apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
   {n | Squarefree n} (fun _ _=>Squarefree.squarefree_of_dvd)).mpr
 intro m hm_pos hm
 rw [sum_divisorsAntidiagonal' (f:= fun x y=>μ x • if l=y then μ l else 0)]
 by_cases hl:l∣m
 . rw [if_pos hl,sum_eq_single l]
   . have hmul:m/l*l=m:=Nat.div_mul_cancel hl
     rw [if_pos rfl,smul_eq_mul,<-isMultiplicative_moebius.map_mul_of_coprime,
       hmul]
     apply coprime_of_squarefree_mul;rw [hmul];exact hm
   . intro d _ hdl;rw [if_neg hdl.symm,smul_zero]
   . intro h;rw[mem_divisors] at h;exfalso;exact h ⟨hl,(Nat.ne_of_lt hm_pos).symm⟩
 . rw [if_neg hl,sum_eq_zero];intro d hd
   rw [if_neg,smul_zero]
   by_contra h;rw [<-h] at hd;exact hl (dvd_of_mem_divisors hd)
lemma moebius_inv_dvd_lower_bound' {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m∣P):(∑ d∈P.divisors,if l∣d/\d∣m then μ d else 0)=if l=m then μ l else 0:=by
 rw [<-moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
  qon hP.ne_zero hm]
 simp_rw[ite_and,<-sum_filter,filter_comm]
lemma moebius_inv_dvd_lower_bound_real {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m∣P):(∑ d∈P.divisors,if l∣d/\d∣m then (μ d:ℝ) else 0) = if l=m then (μ l:ℝ) else 0:=by
 norm_cast
 apply moebius_inv_dvd_lower_bound' hP l m hm
lemma ql2
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c:R) :
   AntitoneOn (fun x:R=>(x-c)⁻¹) (Set.Ioi c):=by
 refine antitoneOn_iff_forall_lt.mpr ?_
 intro a ha b hb hab
 rw [Set.mem_Ioi] at ha hb
 gcongr
lemma qhi
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b c:R) (ha:c < a) :
   AntitoneOn (fun x=>(x-c)⁻¹) (Set.Icc a b):=by
 by_cases hab:a<=b
 . exact ql2 c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
 . simp [hab,Set.Subsingleton.antitoneOn]
lemma qnr {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a b:R) (ha:0 < a):AntitoneOn (fun x=>x⁻¹) (Set.Icc a b):=by
 convert qhi a b 0 ha;ring
lemma qlp (n:ℕ):Real.log ↑(n+1)<=∑ d∈Finset.Icc 1 n,(d:ℝ)⁻¹:=by
 calc _=∫ x in (1)..↑(n+1),x⁻¹:=?_
      _=∫ x in (1:ℕ)..↑(n+1),x⁻¹:=?_
      _<=_:=?_
 . rw[integral_inv (by simp[(show ¬ (1:ℝ)<=0 by norm_num)])];congr;ring
 . norm_num
 . apply AntitoneOn.integral_le_sum_Ico (by norm_num)
   apply qnr
   norm_num
lemma log_le_sum_inv (y:ℝ) (hy:1<=y):Real.log y<=∑ d∈Finset.Icc 1 (⌊y⌋₊),(d:ℝ)⁻¹:=by
 calc _<=Real.log ↑(Nat.floor y+1):=?_
      _<=_:=?_
 . gcongr
   apply (le_ceil y).trans
   norm_cast
   exact ceil_le_floor_add_one y
 . apply qlp
lemma qpb (n:ℕ) (hn:1<=n):∑ d∈Finset.Icc 1 n,(d:ℝ)⁻¹<=1+Real.log ↑n:=
 by
 rw [<- Finset.sum_erase_add (Icc 1 n) _ (by simp [hn]:1∈Icc 1 n),add_comm]
 gcongr
 . norm_num
 simp only [Icc_erase_left]
 calc
   ∑ d∈Ico 2 (n+1),(d:ℝ)⁻¹=∑ d∈Ico 2 (n+1),(↑(d+1)-1)⁻¹:=?_
   _<=∫ x in (2).. ↑(n+1),(x-1)⁻¹:=?_
   _=Real.log ↑n:=?_
 . congr;norm_num;
 . apply @AntitoneOn.sum_le_integral_Ico 2 (n+1) fun x:ℝ=>(x-1)⁻¹
   . linarith [hn]
   apply qhi;norm_num
 rw [intervalIntegral.integral_comp_sub_right _ 1,integral_inv]
 . norm_num
 norm_num;simp[hn,show (0:ℝ) < 1 by norm_num]
lemma qm8 (y:ℝ) (hy:1<=y):∑ d∈Finset.Icc 1 (⌊y⌋₊),(d:ℝ)⁻¹<=1+Real.log y:=by
 trans (1+Real.log (⌊y⌋₊))
 . apply qpb (⌊y⌋₊)
   apply le_floor;norm_cast
 gcongr
 . norm_cast;apply Nat.lt_of_succ_le;apply le_floor;norm_cast
 . apply floor_le;linarith
lemma qch {P k:ℕ} (x:ℝ) (hx:1<=x) (hP:Squarefree P):(∑ d∈P.divisors,if d<=x then (k:ℝ)^(ω d)/(d:ℝ) else (0:ℝ)) <= (1+Real.log x)^k:=by
 have hx_pos:0 < x:=by
   linarith
 calc
   _=∑ d∈P.divisors,
         ∑ a∈Fintype.piFinset fun _i:Fin k=>P.divisors,
           if ∏ i,a i=d/\d∣P then if ↑d<=x then (d:ℝ)⁻¹ else 0 else 0:=?_
   _=∑ a∈Fintype.piFinset fun _i:Fin k=>P.divisors,
         if ∏ i,a i∣P then if ↑(∏ i,a i)<=x then ∏ i,(a i:ℝ)⁻¹ else 0 else 0:=?_
   _<=∑ a∈Fintype.piFinset fun _i:Fin k=>P.divisors,
         if ↑(∏ i,a i)<=x then ∏ i,(a i:ℝ)⁻¹ else 0:=?_
   _<=∑ a∈Fintype.piFinset fun _i:Fin k=>P.divisors,
         ∏ i,if ↑(a i)<=x then (a i:ℝ)⁻¹ else 0:=?_
   _=∏ _i:Fin k,∑ d∈P.divisors,if ↑d<=x then (d:ℝ)⁻¹ else 0:=by rw [prod_univ_sum]
   _=(∑ d∈P.divisors,if ↑d<=x then (d:ℝ)⁻¹ else 0)^k:=by
     rw [prod_const,Finset.card_fin]
   _<=(1+Real.log x)^k:=?_
 . apply sum_congr rfl;intro d hd
   rw [mem_divisors] at hd
   simp_rw [ite_and];
   rw [<- sum_filter,Finset.sum_const,<- finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
     card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1,if_pos hd.1]
   simp only [div_eq_mul_inv,nsmul_eq_mul,cast_pow,mul_ite,mul_zero]
 . rw [sum_comm];apply sum_congr rfl;intro a _;rw [sum_eq_single (∏ i,a i)]
   . apply if_ctx_congr _ _ (fun _=>rfl)
     . rw [Iff.comm,iff_and_self];exact fun _=>rfl
     . intro;rw [cast_prod,<- prod_inv_distrib]
   . exact fun d _ hd_ne=>if_neg fun h=>hd_ne.symm h.1
   . exact fun h=>if_neg fun h'=>h (mem_divisors.mpr ⟨h'.2,hP.ne_zero⟩)
 . apply sum_le_sum;intro a _
   by_cases h:(∏ i,a i∣P)
   . rw [if_pos h]
   rw [if_neg h]
   split_ifs with h'
   . apply prod_nonneg;intro i _;norm_num
   . rfl
 . apply sum_le_sum;intro a ha
   split_ifs with h
   . gcongr with i hi
     rw [if_pos]
     apply le_trans _ h
     norm_cast
     rw [<-prod_erase_mul (a:=i) (h:= hi)]
     apply Nat.le_mul_of_pos_left
     rw [Fintype.mem_piFinset] at ha
     apply prod_pos;intro j _;apply pos_of_mem_divisors (ha j)
   . apply prod_nonneg;intro j _
     split_ifs
     . norm_num
     . rfl
 . rw [<-sum_filter]
   gcongr
   trans (∑ d∈Icc 1 (floor x),(d:ℝ)⁻¹)
   . apply sum_le_sum_of_subset_of_nonneg
     . intro d;rw[mem_filter,mem_Icc]
       intro hd
       constructor
       . rw [Nat.succ_le_iff];exact pos_of_mem_divisors hd.1
       . rw [le_floor_iff hx_pos.le]
         exact hd.2
     . norm_num
   apply qm8
   linarith
lemma sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h:ℕ} (x:ℝ) (hx:1<=x) (hP:Squarefree P):(∑ d∈P.divisors,if ↑d<=x then (h:ℝ)^ω d else (0:ℝ)) <= x*(1+Real.log x)^h:=by
 trans (∑ d∈P.divisors,x*if ↑d<=x then (h:ℝ)^ω d/d else (0:ℝ))
 . simp_rw [mul_ite,mul_zero,<-sum_filter]
   gcongr with i hi
   rw [div_eq_mul_inv,mul_comm _ (i:ℝ)⁻¹,<-mul_assoc]
   trans (1*(h:ℝ)^ω i)
   . rw [one_mul]
   gcongr
   rw [mem_filter] at hi
   rw [<-div_eq_mul_inv]
   apply one_le_div (by norm_cast;apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
 rw [<-mul_sum];
 gcongr
 apply qch x hx hP
end Aux
end
end
section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset Real Nat Aux BoundingSieve
namespace SelbergSieve
variable (s:BoundingSieve)
section UpperBoundSieve
structure UpperBoundSieve where mk ::
 μPlus:ℕ->ℝ
 hμPlus:IsUpperMoebius μPlus
instance ubToμPlus:CoeFun UpperBoundSieve fun _=>ℕ->ℝ where coe ub:=ub.μPlus
end UpperBoundSieve
section SieveLemmas
lemma qcn (μPlus:UpperBoundSieve):siftedSum (s:=s)<=s.totalMass*mainSum (s:=s) μPlus+errSum (s:=s) μPlus:=by
 apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus
end SieveLemmas
section LambdaSquared
lemma qbe {w:ℕ->ℝ} {y:ℝ}
   (hw:∀ (d:ℕ),¬d^2<=y->w d=0)
   {d:ℕ} (hd:¬↑d<=y) (d1:ℕ) (d2:ℕ) (h:d=Nat.lcm d1 d2) (hle:d1<=d2) :
   w d1*w d2=0:=by
 rw [hw d2,mul_zero]
 by_contra hyp;apply hd
 apply le_trans _ hyp
 norm_cast
 calc _<=(d1.lcm d2):=by rw [h]
     _<=(d1*d2):=Nat.div_le_self _ _
     _<=_:=?_
 . rw [sq];gcongr
lemma qg9 (w:ℕ->ℝ) (y:ℝ) (hw:∀ d:ℕ,¬d^2<=y->w d=0) (d:ℕ) (hd:¬d<=y):lambdaSquared w d=0:=by
 dsimp only [lambdaSquared]
 by_cases hy:0<=y
 swap
 . push Not at hd hy
   have:∀ d':ℕ,w d'=0:=by
     intro d';apply hw
     have:(0:ℝ)<=(d')^2:=by norm_num
     linarith
   apply sum_eq_zero;intro d1 _
   apply sum_eq_zero;intro d2 _
   rw [this d1,this d2]
   simp only [mul_zero,ite_self]
 apply sum_eq_zero;intro d1 _
 apply sum_eq_zero;intro d2 _
 split_ifs with h
 swap
 . rfl
 rcases Nat.le_or_le d1 d2 with hle | hle
 . apply qbe hw hd d1 d2 h hle
 . rw [mul_comm]
   apply qbe hw hd d2 d1
     (Nat.lcm_comm d1 d2 ▸ h) hle
end LambdaSquared
end SelbergSieve
end
end
section
noncomputable section
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega
open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
namespace SelbergSieve
variable (s:SelbergSieve)
@[simp]
def selbergBoundingSum:ℝ :=
 ∑ l∈divisors s.prodPrimes,if l^2<=s.level then s.selbergTerms l else 0
lemma selbergBoundingSum_pos:0 < s.selbergBoundingSum:=by
 dsimp only [selbergBoundingSum]
 rw [<- sum_filter]
 apply sum_pos;
 . intro l hl
   rw [mem_filter,mem_divisors] at hl
   . apply BoundingSieve.selbergTerms_pos (hl.1.1)
 . simp_rw [Finset.Nonempty,mem_filter];use 1
   constructor
   . apply one_mem_divisors.mpr prodPrimes_ne_zero
   rw [cast_one,one_pow]
   exact s.one_le_level
lemma selbergBoundingSum_ne_zero:s.selbergBoundingSum≠0:=by
 apply _root_.ne_of_gt
 exact s.selbergBoundingSum_pos
lemma selbergBoundingSum_nonneg:0<=s.selbergBoundingSum:=_root_.le_of_lt s.selbergBoundingSum_pos
def selbergWeights:ℕ->ℝ:=fun d =>
 if d∣s.prodPrimes then
  (s.nu d)⁻¹*s.selbergTerms d*μ d*s.selbergBoundingSum⁻¹ *
   ∑ m∈divisors s.prodPrimes,if (d*m)^2<=s.level/\m.Coprime d then s.selbergTerms m else 0
 else 0
lemma selbergWeights_eq_zero_of_not_dvd {d:ℕ} (hd:¬ d∣s.prodPrimes):s.selbergWeights d=0:=by
 rw [selbergWeights,if_neg hd]
lemma selbergWeights_eq_zero (d:ℕ) (hd:¬d^2<=s.level):s.selbergWeights d=0:=by
 dsimp only [selbergWeights]
 split_ifs with h
 . rw [mul_eq_zero_of_right _]
   apply Finset.sum_eq_zero
   refine fun m hm=>if_neg ?_
   intro hyp
   have:(d^2:ℝ)<=(d*m)^2:=by
     norm_cast;
     refine Nat.pow_le_pow_left ?h 2
     exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
   linarith [hyp.1]
 . rfl
lemma selbergWeights_mul_mu_nonneg (d:ℕ) (hdP:d∣s.prodPrimes):0<=s.selbergWeights d*μ d:=by
 dsimp only [selbergWeights]
 rw [if_pos hdP,mul_assoc]
 trans ((μ d :ℝ)^2*(s.nu d)⁻¹*s.selbergTerms d*s.selbergBoundingSum⁻¹*∑ m∈divisors s.prodPrimes,
         if (d*m)^2<=s.level/\Coprime m d then s.selbergTerms m else 0)
 swap
 . apply le_of_eq;ring
 refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
 . apply sq_nonneg
 . exact inv_nonneg.mpr (le_of_lt <| nu_pos_of_dvd_prodPrimes hdP)
 . exact le_of_lt <| BoundingSieve.selbergTerms_pos hdP
 . exact inv_nonneg.mpr s.selbergBoundingSum_nonneg
 apply sum_nonneg;intro m hm
 split_ifs with h
 . exact le_of_lt <| BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm)
 . rfl
lemma qnx (k n:ℕ) {f:ℕ->ℝ} (h:∀ l,l∣n->¬ k∣l->f l=0):∑ l∈n.divisors,f l = ∑ m∈n.divisors,if k*m∣n then f (k*m) else 0:=by
 by_cases hn: n=0
 . simp [hn]
 by_cases hkn:k∣n
 swap
 . rw [sum_eq_zero,sum_eq_zero]
   . rintro m _
     rw [if_neg]
     rintro h
     apply hkn
     exact (Nat.dvd_mul_right k m).trans h
   . intro l hl;apply h l (dvd_of_mem_divisors hl)
     apply fun hkl=>hkn <| hkl.trans (dvd_of_mem_divisors hl)
 trans (∑ l∈n.divisors,∑ m∈n.divisors,if l=k*m then f l else 0)
 . rw [sum_congr rfl];intro l hl
   by_cases hkl:k∣l
   swap
   . rw [h l (dvd_of_mem_divisors hl) hkl,sum_eq_zero];
     intro m _;rw [ite_id]
   rw [sum_eq_single (l/k)]
   . rw[if_pos];rw [Nat.mul_div_cancel' hkl]
   . intro m _ hmlk
     apply if_neg;revert hmlk;contrapose!;intro hlkm
     rw [hlkm,mul_comm,Nat.mul_div_cancel];
     apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
   . contrapose!;intro _
     rw [mem_divisors]
     exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl),hn⟩
 . rw [sum_comm,sum_congr rfl];intro m _
   split_ifs with hdvd
   . rw [sum_ite_eq_of_mem']
     simp only [mem_divisors,hdvd,ne_eq,hn,not_false_eq_true,and_self]
   . apply sum_eq_zero;intro l hl
     apply if_neg;
     rintro rfl
     simp only [mem_divisors,ne_eq] at hl
     exact hdvd hl.1
lemma qjq (d:ℕ):s.nu d*s.selbergWeights d = s.selbergBoundingSum⁻¹*μ d * ∑ l∈divisors s.prodPrimes,if d∣l/\l^2<=s.level then s.selbergTerms l else 0:=by
 by_cases h_dvd:d∣s.prodPrimes
 swap
 . dsimp only [selbergWeights];rw [if_neg h_dvd]
   rw [sum_eq_zero]
   . ring
   intro l hl;rw [mem_divisors] at hl
   rw [if_neg];push Not;intro h
   exfalso;exact h_dvd (dvd_trans h hl.left)
 dsimp only [selbergWeights]
 rw [if_pos h_dvd]
 repeat rw [mul_sum]
 apply symm
 rw [qnx d s.prodPrimes]
 . apply sum_congr rfl
   intro m hm
   rw [mul_ite_zero,<-ite_and,mul_ite_zero,mul_ite_zero]
   apply if_ctx_congr _ _ fun _=>rfl
   . rw [coprime_comm]
     constructor
     . intro h
       push_cast at h
       exact ⟨h.2.2,coprime_of_squarefree_mul
         <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
     . intro h
       push_cast
       exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
         Nat.dvd_mul_right d m,h.1⟩
   . intro h
     trans ((s.nu d)⁻¹*(s.nu d)*s.selbergTerms d*μ d/s.selbergBoundingSum*s.selbergTerms m)
     . rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
         (BoundingSieve.selbergTerms_isMultiplicative (s:=s.toBoundingSieve)).map_mul_of_coprime <| coprime_comm.mp h.2]
       ring
     ring
 . intro l _ hdl
   rw [if_neg,mul_zero]
   push Not;intro h;contradiction
lemma selbergWeights_diagonalisation (l:ℕ) (hl:l∈divisors s.prodPrimes):(∑ d∈divisors s.prodPrimes,if l∣d then s.nu d*s.selbergWeights d else 0) = if l^2<=s.level then s.selbergTerms l*μ l*s.selbergBoundingSum⁻¹ else 0:=by
 calc
   (∑ d∈divisors s.prodPrimes,if l∣d then s.nu d*s.selbergWeights d else 0) =
       ∑ d∈divisors s.prodPrimes,∑ k∈divisors s.prodPrimes,
         if l∣d/\d∣k/\k^2<=s.level then s.selbergTerms k*s.selbergBoundingSum⁻¹*(μ d:ℝ) else 0:=by
     apply sum_congr rfl;intro d _
     rw [qjq,<- boole_mul,mul_sum,mul_sum]
     apply sum_congr rfl;intro k _
     rw [mul_ite_zero,ite_zero_mul_ite_zero]
     apply if_ctx_congr Iff.rfl _ (fun _=>rfl);
     intro _;ring
   _=∑ k∈divisors s.prodPrimes,if k^2<=s.level then
           (∑ d∈divisors s.prodPrimes,if l∣d/\d∣k then (μ d:ℝ) else 0)*s.selbergTerms k*s.selbergBoundingSum⁻¹
         else 0:=by
     rw [sum_comm];apply sum_congr rfl;intro k _
     apply symm
     rw [<- boole_mul,sum_mul,sum_mul,mul_sum,sum_congr rfl]
     intro d _
     rw [ite_zero_mul,ite_zero_mul,ite_zero_mul,one_mul,<-ite_and]
     apply if_ctx_congr _ _ (fun _=>rfl)
     . tauto
     intro _;ring
   _=if l^2<=s.level then s.selbergTerms l*μ l*s.selbergBoundingSum⁻¹ else 0:=by
     rw [<- sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _=>if l^2<=s.level then s.selbergTerms l*μ l*s.selbergBoundingSum⁻¹ else 0) hl]
     apply sum_congr rfl;intro k hk
     rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
       <-ite_and,ite_zero_mul,ite_zero_mul,<- ite_and]
     apply if_ctx_congr _ _ fun _=>rfl
     . rw [and_comm,eq_comm];apply and_congr_right
       intro heq;rw [heq]
     . intro h;rw [h.1];ring
def selbergMuPlus:ℕ->ℝ :=
 lambdaSquared s.selbergWeights
lemma weight_one_of_selberg:s.selbergWeights 1=1:=by
 dsimp only [selbergWeights]
 rw [if_pos (one_dvd s.prodPrimes),s.nu_mult.left,(BoundingSieve.selbergTerms_isMultiplicative (s:=s.toBoundingSieve)).map_one]
 simp only [inv_one,mul_one,isUnit_one,IsUnit.squarefree,moebius_apply_of_squarefree,
  cardFactors_one,_root_.pow_zero,Int.cast_one,selbergBoundingSum,one_mul,
  coprime_one_right_eq_true,and_true,cast_one]
 rw [inv_mul_cancel₀]
 convert! s.selbergBoundingSum_ne_zero
lemma selbergμPlus_eq_zero (d:ℕ) (hd:¬d<=s.level):s.selbergMuPlus d=0:=by
 apply qg9 _ s.level _ d hd
 apply s.selbergWeights_eq_zero
def selbergUbSieve:UpperBoundSieve :=
 ⟨s.selbergMuPlus,BoundingSieve.upperMoebius_lambdaSquared s.selbergWeights (s.weight_one_of_selberg)⟩
lemma qj6:mainSum (s:=s.toBoundingSieve) s.selbergMuPlus =
  ∑ l∈divisors s.prodPrimes,
   1/s.selbergTerms l *
    (∑ d∈divisors s.prodPrimes,if l∣d then s.nu d*s.selbergWeights d else 0)^2 :=
 by simpa only [one_div,selbergMuPlus] using s.toBoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq s.selbergWeights
lemma selberg_bound_simple_mainSum:mainSum (s:=s.toBoundingSieve) s.selbergMuPlus=s.selbergBoundingSum⁻¹:=by
 rw [qj6]
 trans (∑ l∈divisors s.prodPrimes,(if l^2<=s.level then s.selbergTerms l*(s.selbergBoundingSum⁻¹)^2 else 0))
 . apply sum_congr rfl;intro l hl
   rw [s.selbergWeights_diagonalisation l hl,ite_pow,zero_pow two_ne_zero,mul_ite_zero]
   apply if_congr Iff.rfl _ rfl
   trans (1/s.selbergTerms l*s.selbergTerms l*s.selbergTerms l*(μ l:ℝ)^2*(s.selbergBoundingSum⁻¹)^2)
   . ring
   norm_cast;rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
   rw [one_div_mul_cancel <| _root_.ne_of_gt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hl]
   ring
 conv=>{lhs;congr;{skip};{ext i;rw [<- ite_zero_mul]}}
 dsimp only [selbergBoundingSum]
 rw [<-sum_mul,sq,<-mul_assoc,mul_inv_cancel₀]
 . ring
 . apply _root_.ne_of_gt;apply selbergBoundingSum_pos
lemma qi1 {k d m:ℕ} (hkd:k∣d) (hmd:Coprime m d) (hk:k≠0):k=d.gcd (k*m):=by
 obtain ⟨r,hr⟩:=hkd
 have hrdvd:r∣d:=by use k;rw [mul_comm];exact hr
 apply symm;rw [hr,Nat.gcd_mul_left,mul_eq_left₀ hk,Nat.gcd_comm]
 apply Coprime.coprime_dvd_right hrdvd hmd
private lemma _helper {k m d:ℕ} (hkd:k∣d) (hk:k∈divisors s.prodPrimes) (hm:m∈divisors s.prodPrimes):k*m∣s.prodPrimes/\k=Nat.gcd d (k*m)/\(k*m)^2<=s.level <-> (k*m)^2<=s.level/\Coprime m d:=by
 constructor
 . intro h
   constructor
   . exact h.2.2
   . obtain ⟨r,hr⟩:=hkd
     rw [hr,Nat.gcd_mul_left,eq_comm,mul_eq_left₀ (by rintro rfl;simp at hk ⊢)] at h
     rw [hr,coprime_comm];apply Coprime.mul_left
     . apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
     . exact h.2.1
 . intro h
   constructor
   . apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
     . rw [coprime_comm];exact Coprime.coprime_dvd_right hkd h.2
     . exact dvd_of_mem_divisors hk
     . exact dvd_of_mem_divisors hm
   constructor
   . exact qi1 hkd h.2 (by rintro rfl;simp at hk ⊢)
   . exact h.1
lemma selbergBoundingSum_ge {d:ℕ} (hdP:d∣s.prodPrimes):s.selbergBoundingSum>=s.selbergWeights d*↑(μ d)*s.selbergBoundingSum:=by
 calc
 _=(∑ k∈divisors s.prodPrimes,∑ l∈divisors s.prodPrimes,if k=d.gcd l/\l^2<=s.level then s.selbergTerms l else 0):=by
   dsimp only [selbergBoundingSum]
   rw [sum_comm,sum_congr rfl];intro l _
   simp_rw [ite_and]
   rw [sum_ite_eq_of_mem']
   . rw [mem_divisors]
     exact ⟨(Nat.gcd_dvd_left d l).trans (hdP),prodPrimes_ne_zero⟩
 _=(∑ k∈divisors s.prodPrimes,
         if k∣d then
           s.selbergTerms k*∑ m∈divisors s.prodPrimes,if (k*m)^2<=s.level/\m.Coprime d then s.selbergTerms m else 0
         else 0):=by
   apply sum_congr rfl;intro k hk
   rw [mul_sum]
   split_ifs with hkd
   swap
   . rw [sum_eq_zero];intro l _
     rw [if_neg]
     push Not;intro h;exfalso
     rw [h] at hkd
     exact hkd <| Nat.gcd_dvd_left d l
   rw [qnx k s.prodPrimes,sum_congr rfl]
   . intro m hm
     rw [mul_ite_zero,<- ite_and]
     apply if_ctx_congr _ _ fun _=>rfl
     . exact_mod_cast s._helper hkd hk hm
     . intro h
       apply (BoundingSieve.selbergTerms_isMultiplicative (s:=s.toBoundingSieve)).map_mul_of_coprime
       rw [gcd_comm];apply h.2.coprime_dvd_right hkd
   . intro l _ hkl;apply if_neg
     push Not;intro h;exfalso
     rw [h] at hkl;exact hkl (Nat.gcd_dvd_right d l)
 _>=(∑ k∈divisors s.prodPrimes,if k∣d
         then s.selbergTerms k*∑ m∈divisors s.prodPrimes,if (d*m)^2<=s.level/\m.Coprime d then s.selbergTerms m else 0
         else 0):=by
   apply sum_le_sum;intro k _
   split_ifs with hkd
   swap
   . rfl
   apply mul_le_mul le_rfl _ _ (le_of_lt <| BoundingSieve.selbergTerms_pos <| hkd.trans hdP)
   . apply sum_le_sum;intro m hm
     split_ifs with h h' h'
     . rfl
     . exfalso;apply h'
       refine ⟨?_,h.2⟩
       . trans ((d*m)^2:ℝ)
         . norm_cast;gcongr
           refine Nat.le_of_dvd ?_ hkd
           apply Nat.pos_of_ne_zero;apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
         exact h.1
     . refine le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
     . rfl
   apply sum_nonneg;intro m hm
   split_ifs
   . apply le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
   . rfl
 _=_:=by
   conv=>enter [1,2,k];rw [<- ite_zero_mul]
   rw [<-sum_mul,BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
   trans (s.selbergBoundingSum*s.selbergBoundingSum⁻¹*(μ d:ℝ)^2*(s.nu d)⁻¹*s.selbergTerms d*(∑ m∈divisors s.prodPrimes,if (d*m)^2<=s.level /\
     Coprime m d then s.selbergTerms m else 0))
   . rw [mul_inv_cancel₀,<-Int.cast_pow,moebius_sq_eq_one_of_squarefree]
     . ring
     . exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
     . exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
   dsimp only [selbergWeights];rw [if_pos hdP]
   ring
lemma selberg_bound_weights (d:ℕ):|s.selbergWeights d|<=1:=by
 by_cases hdP:d∣s.prodPrimes
 swap
 . rw [s.selbergWeights_eq_zero_of_not_dvd hdP];simp only [zero_le_one,abs_zero]
 have:1*s.selbergBoundingSum>=s.selbergWeights d*↑(μ d)*s.selbergBoundingSum:=by
   rw[one_mul]
   exact s.selbergBoundingSum_ge hdP
 replace this:s.selbergWeights d*μ d<=1:=by
   apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
 convert this using 1
 rw [<- abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
   abs_mul,<-Int.cast_abs,abs_moebius_eq_one_of_squarefree <|
   (s.prodPrimes_squarefree.squarefree_of_dvd hdP),Int.cast_one,mul_one]
lemma selberg_bound_muPlus (n:ℕ) (hn:n∈divisors s.prodPrimes) :
   |s.selbergMuPlus n|<=(3:ℝ)^ω n:=by
 let f:ℕ->ℕ->ℝ:=fun x z:ℕ=>if n=x.lcm z then 1 else 0
 dsimp only [selbergMuPlus,lambdaSquared]
 calc
   |∑ d1∈n.divisors,∑ d2∈n.divisors,if n=d1.lcm d2 then s.selbergWeights d1*s.selbergWeights d2 else 0| <=
       ∑ d1∈n.divisors,|∑ d2∈n.divisors,if n=d1.lcm d2 then s.selbergWeights d1*s.selbergWeights d2 else 0|:=?_
   _<=∑ d1∈n.divisors,∑ d2∈n.divisors,|if n=d1.lcm d2 then s.selbergWeights d1*s.selbergWeights d2 else 0|:=?_
   _<=∑ d1∈n.divisors,∑ d2∈n.divisors,f d1 d2:=?_
   _=(n.divisors ×ˢ n.divisors).sum fun p=>f p.fst p.snd:=?_
   _=Finset.card ((n.divisors ×ˢ n.divisors).filter fun p:ℕ × ℕ=>n=p.fst.lcm p.snd):=?_
   _=(3:ℕ)^ω n:=?_
   _=(3:ℝ)^ω n:=?_
 . apply abs_sum_le_sum_abs
 . gcongr;apply abs_sum_le_sum_abs
 . gcongr with d1 _ d2
   rw [apply_ite abs,abs_zero,abs_mul]
   simp only [f]
   by_cases h:n=d1.lcm d2
   . rw [if_pos h,if_pos h]
     exact (mul_le_of_le_one_left (abs_nonneg <| s.selbergWeights d2) (s.selberg_bound_weights d1)).trans
       (s.selberg_bound_weights d2)
   rw [if_neg h,if_neg h]
 . rw [<- Finset.sum_product']
 . rw [<- sum_filter,Finset.sum_const,smul_one_eq_cast]
 . norm_cast
   simp [<- card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn),eq_comm]
 norm_num
lemma selberg_bound_simple_errSum:errSum (s:=s.toBoundingSieve) s.selbergMuPlus <=
     ∑ d∈divisors s.prodPrimes,if (d:ℝ)<=s.level then (3:ℝ)^ω d*|(BoundingSieve.rem (s:=s.toBoundingSieve)) d| else 0:=by
 dsimp only [errSum]
 gcongr with d hd
 split_ifs with h
 . apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s:=s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
   . apply s.selberg_bound_muPlus d hd
   . norm_num
 . rw [s.selbergμPlus_eq_zero d h,abs_zero,zero_mul]
lemma qmr:siftedSum (s:=s.toBoundingSieve) <=
     s.totalMass/s.selbergBoundingSum +
       ∑ d∈divisors s.prodPrimes,if (d:ℝ)<=s.level then (3:ℝ)^ω d*|(BoundingSieve.rem (s:=s.toBoundingSieve)) d| else 0:=by
 let μPlus:=s.selbergUbSieve
 calc
   siftedSum<=s.totalMass*mainSum μPlus+errSum μPlus :=
     qcn _ μPlus
   _<=_:=?_
 gcongr
 . erw [s.selberg_bound_simple_mainSum,div_eq_mul_inv]
 . apply s.selberg_bound_simple_errSum
end SelbergSieve
end
end
section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
 ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma qif (s:Finset ℕ) (h:∀ p∈s,p.Prime):Squarefree (∏ p∈s,p):=by
 refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
 intro p hp;by_contra h_dvd
 by_cases hps:p∈s
 . rw [<-Finset.mul_prod_erase (a:=p) (h:=hps),mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
     at h_dvd
   obtain ⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd h_dvd
   rw [Finset.mem_erase] at hq
   exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
 . have:p∣∏ p∈s,p:=Trans.trans (dvd_mul_right p p) h_dvd
   obtain ⟨q,hq⟩:=hp.prime.exists_mem_finset_dvd this
   have heq:p=q:=by
     rw [<-Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
     exact hq.2
   rw [heq] at hps;exact hps hq.1
def CompletelyMultiplicative (f:ArithmeticFunction ℝ):Prop :=
 f 1=1/\∀ a b,f (a*b)=f a*f b
namespace CompletelyMultiplicative
open ArithmeticFunction
lemma zeta:CompletelyMultiplicative ζ:=by
 unfold CompletelyMultiplicative
 simp_rw [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply,one_ne_zero,ite_false,
  mul_eq_zero,Nat.cast_ite,Nat.cast_one,CharP.cast_eq_zero,mul_ite,mul_zero,mul_one,
  true_and,<- ite_or,or_comm,implies_true]
lemma id:CompletelyMultiplicative ArithmeticFunction.id:=by
 constructor <;> simp
lemma pdiv {f g:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f) (hg:CompletelyMultiplicative g):CompletelyMultiplicative (ArithmeticFunction.pdiv f g):=by
 constructor
 . rw [pdiv_apply,hf.1,hg.1,div_one]
 intro a b
 simp_rw [pdiv_apply,hf.2,hg.2];ring
lemma isMultiplicative {f:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f):ArithmeticFunction.IsMultiplicative f:=
 ⟨hf.1,fun _=>hf.2 _ _⟩
lemma apply_pow (f:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f) (a n:ℕ):f (a^n)=f a^n:=by
 induction n with
 | zero=>simp_rw [pow_zero,hf.1]
 | succ n' ih=>simp_rw [pow_succ,hf.2,ih]
end CompletelyMultiplicative
lemma qg1 (M:ℕ) (f:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f) (hf_nonneg:∀ n,0<=f n) (d:ℕ) (hd:Squarefree d) (hf_size:∀ n,n.Prime->n∣d->f n < 1):f d*∏ p∈d.primeFactors,1/(1-f p) >= ∏ p∈d.primeFactors,∑ n∈Finset.Icc 1 M,f (p^n):=by
 calc f d*∏ p∈d.primeFactors,1/(1-f p)
   = ∏ p∈d.primeFactors,f p/(1-f p):=by
       conv=>{ lhs;congr;rw [<-Nat.prod_primeFactors_of_squarefree hd] }
       rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
         <-Finset.prod_mul_distrib]
       simp_rw[one_div,div_eq_mul_inv]
 _>=∏ p∈d.primeFactors,∑ n∈Finset.Icc 1 M,(f p)^n:=by
   gcongr with p hp
   . exact fun p _=>Finset.sum_nonneg fun n _=>pow_nonneg (hf_nonneg p) n
   rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
   rw [<- Finset.Ico_add_one_right_eq_Icc,geom_sum_Ico,
     <- mul_div_mul_left (c:=(-1:ℝ)) (f p^(M+1)-f p^1)]
   . gcongr
     . apply hf_nonneg
     . linarith [hf_size p hp.1 hp.2]
     . rw [pow_one]
       have:0<=f p^(M+1):=by
         apply pow_nonneg
         apply hf_nonneg
       linarith only [this]
     . linarith only
   . norm_num
   . apply ne_of_lt <| hf_size p hp.1 hp.2
   . apply Nat.succ_le_iff.mpr (Nat.succ_pos _)
 _=∏ p∈d.primeFactors,∑ n∈Finset.Icc 1 M,f (p^n):=by
    simp_rw [hf.apply_pow]
lemma qie (M:ℕ) (hM:M≠0) (f:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f) (d:ℕ) (hd:Squarefree d):∏ p∈d.primeFactors,∑ n∈Finset.Icc 1 M,f (p^n) = ∑ m∈(d^M).divisors.filter (d∣·),f m:=by
 rw [Finset.prod_sum]
 let i:(a:_)->(ha:a∈Finset.pi d.primeFactors fun p=>Finset.Icc 1 M)->ℕ :=
   fun a _=>∏ p∈d.primeFactors.attach,p.1^(a p p.2)
 have hfact_i:∀ a ha,
     ∀ p ,Nat.factorization (i a ha) p=if hp:p∈d.primeFactors then a p hp else 0:=by
   intro a ha p
   by_cases hp:p∈d.primeFactors
   . rw [dif_pos hp,Nat.factorization_prod,Finset.sum_apply',
       Finset.sum_eq_single ⟨p,hp⟩,Nat.factorization_pow,Finsupp.smul_apply,
       Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
     . ring
     . intro q _ hq
       rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_zero];right
       apply Nat.factorization_eq_zero_of_not_dvd
       rw [Nat.Prime.dvd_iff_eq,<- exists_eq_subtype_mk_iff]
       . push Not
         exact fun _=>hq
       . exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
       . exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
     . intro h
       exfalso
       exact h (Finset.mem_attach _ _)
     . exact fun q _=>pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
         (List.mem_toFinset.mp q.2)))
   . rw [dif_neg hp]
     by_cases hpp:p.Prime
     swap
     . apply Nat.factorization_eq_zero_of_not_prime _ hpp
     apply Nat.factorization_eq_zero_of_not_dvd
     intro hp_dvd
     obtain ⟨⟨q,hq⟩,_,hp_dvd_pow⟩:=Prime.exists_mem_finset_dvd hpp.prime hp_dvd
     apply hp
     rw [Nat.mem_primeFactors]
     constructor
     . exact hpp
     refine ⟨?_,hd.ne_zero⟩
     trans q
     . apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
     . apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq
 have hi_ne_zero:∀ (a:_) (ha:a∈Finset.pi d.primeFactors fun _p=>Finset.Icc 1 M),
     i a ha≠0:=by
   intro a ha
   erw [Finset.prod_ne_zero_iff]
   exact fun p _=>pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
     (List.mem_toFinset.mp p.property)))
 have hi:∀ (a:_) (ha:a∈Finset.pi d.primeFactors fun _p=>Finset.Icc 1 M),
     i a ha∈(d^M).divisors.filter (d∣·):=by
   intro a ha
   rw [Finset.mem_filter,Nat.mem_divisors,<-Nat.factorization_le_iff_dvd hd.ne_zero
     (hi_ne_zero a ha),<- Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
   constructor;constructor
   . rw [Finsupp.le_iff];intro p _
     rw [hfact_i a ha]
     by_cases hp:p∈d.primeFactors
     . rw [dif_pos hp]
       rw [Nat.factorization_pow,Finsupp.smul_apply]
       simp_rw [Finset.mem_pi,Finset.mem_Icc] at ha
       trans (M • 1)
       . norm_num
         exact (ha p hp).2
       . gcongr
         rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
         rw [<-Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
         exact hp.2
     . rw [dif_neg hp];norm_num
   . apply pow_ne_zero _ hd.ne_zero
   . rw [Finsupp.le_iff];intro p hp
     rw [Nat.support_factorization] at hp
     rw [hfact_i a ha]
     rw [dif_pos hp]
     trans 1
     . exact hd.natFactorization_le_one p
     simp_rw [Finset.mem_pi,Finset.mem_Icc] at ha
     exact (ha p hp).1
 have h:∀ (a:_) (ha:a∈Finset.pi d.primeFactors fun _p=>Finset.Icc 1 M),
     ∏ p∈d.primeFactors.attach,f (p.1^(a p p.2))=f (i a ha):=by
   intro a ha
   apply symm
   apply hf.isMultiplicative.map_prod
   intro x _ y _ hxy
   simp_rw [Finset.mem_pi,Finset.mem_Icc,Nat.succ_le_iff] at ha
   apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
   apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
   have hxp:=Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
   rw [Nat.Prime.coprime_iff_not_dvd hxp]
   rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
     (List.mem_toFinset.mp y.2)]
   exact fun hc=>hxy (Subtype.ext hc)
 have i_inj:∀ a ha b hb,i a ha=i b hb->a=b:=by
   intro a ha b hb hiab
   apply_fun Nat.factorization at hiab
   ext p hp
   obtain hiabp:=DFunLike.ext_iff.mp hiab p
   rw [hfact_i a ha,hfact_i b hb,dif_pos hp,dif_pos hp] at hiabp
   exact hiabp
 have i_surj:∀ (b:ℕ),b∈(d^M).divisors.filter (d∣·)->∃ a ha,i a ha=b:=by
   intro b hb
   have h:(fun p _=>b.factorization p)∈Finset.pi d.primeFactors fun p=>Finset.Icc 1 M:=by
     rw [Finset.mem_pi];intro p hp
     rw [Finset.mem_Icc]
     rw [Finset.mem_filter] at hb
     have hb_ne_zero:b≠0:=ne_of_gt <| Nat.pos_of_mem_divisors hb.1
     have hpp:p.Prime:=Nat.prime_of_mem_primeFactors hp
     constructor
     . rw [<-Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
       . exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
     . rw [Nat.mem_divisors] at hb
       trans Nat.factorization (d^M) p
       . exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
       rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
       have:d.factorization p<=1:=by
         apply hd.natFactorization_le_one
       exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
   use (fun p _=>Nat.factorization b p)
   use h
   apply Nat.eq_of_factorization_eq
   . apply hi_ne_zero _ h
   . exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
   intro p
   rw [hfact_i (fun p _=>(Nat.factorization b) p) h p]
   rw [Finset.mem_filter,Nat.mem_divisors] at hb
   by_cases hp:p∈d.primeFactors
   . rw [dif_pos hp]
   . rw [dif_neg hp,eq_comm,Nat.factorization_eq_zero_iff,<-or_assoc]
     rw [Nat.mem_primeFactors] at hp
     left
     push Not at hp
     by_cases hpp:p.Prime
     . right;intro h
       apply absurd (hp hpp)
       push Not
       exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1),hd.ne_zero⟩
     . left;exact hpp
 exact Finset.sum_bij i hi i_inj i_surj h
lemma qlk (P:ℕ) {s:Finset ℕ} (h:∀ p∈s,p∣P) (h':∀ p∈s,p.Prime):∏ p∈s,p∣P:=by
 simp_rw [Nat.prime_iff] at h'
 apply Finset.prod_primes_dvd _ h' h
lemma qog (x:ℝ) (hx:1<=x):Real.sqrt x<=x:=by
 refine Iff.mpr Real.sqrt_le_iff ?_
 constructor
 . linarith
 refine le_self_pow₀ hx ?right.h
 norm_num
lemma Nat.squarefree_dvd_pow (a b N:ℕ) (ha:Squarefree a) (hab:a∣b^N):a∣b:=by
 by_cases hN:N=0
 . rw [hN,pow_zero,Nat.dvd_one] at hab
   rw [hab];simp
 rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
 exact hab
open ArithmeticFunction
lemma qe4 (s:SelbergSieve) (q:ℕ) (hP:∀ p:ℕ,p.Prime->(p:ℝ)<=s.level->¬ p∣q->p∣s.prodPrimes) (hnu:CompletelyMultiplicative s.nu) (hnu_nonneg:∀ n,0<=s.nu n) (hnu_lt:∀ p,p.Prime->p∣s.prodPrimes->s.nu p < 1):s.selbergBoundingSum>=∑ m∈(Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m=>m.Coprime q),s.nu m:=by
 unfold selbergBoundingSum
 calc ∑ l∈s.prodPrimes.divisors,(if l^2<=s.level then s.toBoundingSieve.selbergTerms l else 0)
    >= ∑ l∈s.prodPrimes.divisors.filter (fun (l:ℕ)=>l^2<=s.level),
       ∑ m∈(l^(Nat.floor s.level)).divisors.filter (l∣·),s.nu m:=?_
  _>=∑ m∈(Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
         (fun m=>m.Coprime q),s.nu m:=?_
 . rw [<-Finset.sum_filter];apply Finset.sum_le_sum;intro l hl
   rw [Finset.mem_filter,Nat.mem_divisors] at hl
   have hlsq:Squarefree l:=Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
   trans (∏ p∈l.primeFactors,∑ n∈Finset.Icc 1 (Nat.floor s.level),s.nu (p^n))
   . rw [qie (Nat.floor s.level) _ s.nu]
     . exact hnu
     . exact hlsq
     . rw [ne_eq,Nat.floor_eq_zero,not_lt]
       exact s.one_le_level
   rw [BoundingSieve.selbergTerms_apply l]
   simp_rw [<- one_div]
   apply qg1 _ _ hnu _ _ hlsq
   . intro p hpp hpl
     apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
   . exact hnu_nonneg
 rw [<-Finset.sum_biUnion]
 . apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>hnu_nonneg _)
   intro m hm'
   rw [Finset.mem_filter] at hm'
   obtain ⟨hm,hmq⟩:=hm'
   have hprod_pos:0 < (∏ p∈m.primeFactors,p):=by
     apply Finset.prod_pos;
     intro p hp;exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
   have hprod_ne_zero: (∏ p∈m.primeFactors,p)^⌊s.level⌋₊≠0:=by
     apply pow_ne_zero;apply ne_of_gt;apply hprod_pos
   rw [Finset.mem_biUnion];simp_rw [Finset.mem_filter,Nat.mem_divisors]
   rw [Finset.mem_Icc,Nat.le_floor_iff] at hm
   . have hm_ne_zero:m≠0:=by
       exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
     use ∏ p∈m.primeFactors,p
     constructor;constructor;constructor
     . apply qlk <;> intro p hp
       . refine hP p (Nat.prime_of_mem_primeFactors hp) ?_ ?_
         . trans (m:ℝ)
           . exact_mod_cast Nat.le_of_mem_primeFactors hp
           trans (Real.sqrt s.level)
           . exact hm.2
           apply qog s.level s.one_le_level
         . intro hpq
           have hcop:p.Coprime q:=hmq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
           exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (hcop.eq_one_of_dvd hpq)
       exact Nat.prime_of_mem_primeFactors hp
     . exact prodPrimes_ne_zero
     . rw [<-Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]),Real.sqrt_sq]
       . trans (m:ℝ)
         . norm_cast;apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
           exact Nat.prod_primeFactors_dvd m
         exact hm.2
       apply le_of_lt;norm_cast
     constructor;constructor
     . rw [<-Nat.factorization_le_iff_dvd _ hprod_ne_zero,Nat.factorization_pow]
       . intro p
         have hy_mul_prod_nonneg :
             0<=⌊s.level⌋₊*(Nat.factorization (∏ p∈m.primeFactors,p)) p:=by
           apply mul_nonneg
           . apply Nat.le_floor;norm_cast;linarith only [s.one_le_level]
           . norm_num
         trans (Nat.factorization m) p*1
         . rw [mul_one]
         rw [Finsupp.smul_apply,smul_eq_mul]
         by_cases hpp:p.Prime
         swap
         . rw [Nat.factorization_eq_zero_of_not_prime _ hpp,zero_mul];exact hy_mul_prod_nonneg
         by_cases hpdvd:p∣m
         swap
         . rw [Nat.factorization_eq_zero_of_not_dvd hpdvd,zero_mul];exact hy_mul_prod_nonneg
         apply mul_le_mul
         . trans m
           . apply le_of_lt <| Nat.factorization_lt _ _
             apply hm_ne_zero
           apply Nat.le_floor
           refine le_trans hm.2 ?_
           apply qog _ s.one_le_level
         . rw [<-Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos,pow_one]
           apply Finset.dvd_prod_of_mem
           rw [Nat.mem_primeFactors]
           exact ⟨hpp,hpdvd,hm_ne_zero⟩
         . norm_num
         . norm_num
       exact hm_ne_zero
     . exact hprod_ne_zero
     . exact Nat.prod_primeFactors_dvd m
   . apply Real.sqrt_nonneg
 . intro i hi j hj hij t hti htj x hx
   simp only [Finset.bot_eq_empty,Finset.notMem_empty]
   specialize hti hx
   specialize htj hx
   simp_rw [Finset.mem_coe,Finset.mem_filter,Nat.mem_divisors] at *
   have h:∀ i j {n},i∣s.prodPrimes->i∣x->x∣j^n->i∣j:=by
     intro i j n hiP hix hij
     apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
     exact Trans.trans hix hij
   have hidvdj:i∣j:=by
     apply h i j hi.1.1 hti.2 htj.1.1
   have hjdvdi:j∣i:=by
     apply h j i hj.1.1 htj.2 hti.1.1
   exact hij <| Nat.dvd_antisymm hidvdj hjdvdi
lemma qjr (s:SelbergSieve) (C:ℝ) (hrem:∀ d∈s.prodPrimes.divisors,|rem (s:=s.toBoundingSieve) d|<=C) :
   ∑ d∈s.prodPrimes.divisors,
       (if (d:ℝ)<=s.level then (3:ℝ)^ω d*|rem (s:=s.toBoundingSieve) d| else 0)
     <= C*s.level*(1+Real.log s.level)^3:=by
 rw [<-Finset.sum_filter]
 trans (∑ d∈Finset.filter (fun d:ℕ=>↑d<=s.level) (s.prodPrimes.divisors),3^ω d*C)
 . gcongr with d hd
   rw [Finset.mem_filter] at hd
   exact hrem d hd.1
 rw [<-Finset.sum_mul,mul_comm,mul_assoc]
 gcongr
 . have h1:1∈s.prodPrimes.divisors:=Nat.one_mem_divisors.mpr prodPrimes_ne_zero
   linarith [abs_nonneg <| rem (s:=s.toBoundingSieve) 1,hrem 1 h1]
 rw [Finset.sum_filter]
 apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx:=s.one_le_level)
 apply prodPrimes_squarefree
end Sieve
end
end
section
open Finset Sieve SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.omega
noncomputable section
namespace Artin.B0
lemma qnh (q N:ℕ):((q.totient:ℝ)/q)*∑ m∈Icc 1 N,(m:ℝ)⁻¹ <= ∑ m∈(Icc 1 N).filter (fun m=>m.Coprime q),(m:ℝ)⁻¹:=by
 induction q using Nat.recOnPrimePow generalizing N with
 | zero =>
   simp only [Nat.totient_zero,CharP.cast_eq_zero,zero_div,zero_mul]
   exact sum_nonneg fun _ _=>by positivity
 | one=>simp
 | prime_pow_mul a p n hp hpa hn ih =>
   have ha:a≠0:=by rintro rfl;exact hpa (dvd_zero p)
   have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
   set T:=(Icc 1 N).filter (fun m=>m.Coprime a) with hT
   have hsplit:∑ m∈T,(m:ℝ)⁻¹ =
       ∑ m∈(Icc 1 N).filter (fun m=>m.Coprime (p^n*a)),(m:ℝ)⁻¹ +
         ∑ m∈T.filter (fun m=>p∣m),(m:ℝ)⁻¹:=by
     rw [<- sum_filter_not_add_sum_filter T (fun m=>p∣m),hT,filter_filter]
     congr 2
     ext m
     simp only [mem_filter,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hn,
       Nat.coprime_comm (m:=p),Nat.Prime.coprime_iff_not_dvd hp]
     tauto
   have hmult:∑ m∈T.filter (fun m=>p∣m),(m:ℝ)⁻¹<=(p:ℝ)⁻¹*∑ m∈T,(m:ℝ)⁻¹:=by
     have hsub:T.filter (fun m=>p∣m)⊆T.image (fun m=>p*m):=by
       intro m hm
       simp only [hT,mem_filter,mem_Icc] at hm
       obtain ⟨⟨⟨h1,hN⟩,hcop⟩,k,rfl⟩:=hm
       refine mem_image.mpr ⟨k,?_,rfl⟩
       simp only [hT,mem_filter,mem_Icc]
       have hk:1<=k:=by
         rcases Nat.eq_zero_or_pos k with h | h
         . rw [h,mul_zero] at h1;omega
         . exact h
       refine ⟨⟨hk,?_⟩,hcop.coprime_dvd_left (dvd_mul_left k p)⟩
       nlinarith [hp.two_le]
     calc ∑ m∈T.filter (fun m=>p∣m),(m:ℝ)⁻¹
         <= ∑ m∈T.image (fun m=>p*m),(m:ℝ)⁻¹ :=
           sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>by positivity
       _=∑ m∈T,((p*m:ℕ):ℝ)⁻¹:=by
           rw [sum_image]
           intro i _ j _ hij
           exact Nat.eq_of_mul_eq_mul_left hp.pos hij
       _=(p:ℝ)⁻¹*∑ m∈T,(m:ℝ)⁻¹:=by
           rw [mul_sum]
           refine sum_congr rfl fun m _=>?_
           push_cast
           rw [mul_inv]
   have htot:((p^n*a).totient:ℝ)/((p^n*a:ℕ):ℝ) =
       (1-(p:ℝ)⁻¹)*((a.totient:ℝ)/a):=by
     have hcop:(p^n).Coprime a :=
       Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
     rw [Nat.totient_mul hcop,Nat.totient_prime_pow hp hn]
     have hp1:(((p-1:ℕ)):ℝ)=p-1:=by
       rw [Nat.cast_sub hp.one_lt.le];simp
     have ha0:(a:ℝ)≠0:=by exact_mod_cast ha
     obtain ⟨k,rfl⟩:∃ k,n=k+1:=⟨n-1,by omega⟩
     push_cast
     rw [hp1]
     field_simp
     ring
   have hB:=ih N
   have hH:0<=∑ m∈Icc 1 N,(m:ℝ)⁻¹:=sum_nonneg fun _ _=>by positivity
   have hpinv:(p:ℝ)⁻¹<=1:=inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
   rw [htot]
   calc (1-(p:ℝ)⁻¹)*((a.totient:ℝ)/a)*∑ m∈Icc 1 N,(m:ℝ)⁻¹
       = (1-(p:ℝ)⁻¹)*(((a.totient:ℝ)/a)*∑ m∈Icc 1 N,(m:ℝ)⁻¹):=by ring
     _<=(1-(p:ℝ)⁻¹)*∑ m∈T,(m:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hB (by linarith)
     _<=_:=by linarith
def qng (q:ℕ) (z:ℝ):Finset ℕ :=
 (range (⌊z⌋₊+1)).filter fun p=>p.Prime/\¬ p∣q
def qfn (q:ℕ) (z:ℝ):ℕ:=∏ p∈qng q z,p
lemma qmp (q:ℕ) (z:ℝ):Squarefree (qfn q z) :=
 qif _ fun _ hp=>(mem_filter.mp hp).2.1
lemma qod (q:ℕ) (z:ℝ):(qfn q z).Coprime q :=
 Nat.Coprime.prod_left fun _ hp =>
  (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp hp).2.1).mpr (mem_filter.mp hp).2.2
lemma qpm {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:(p:ℝ)<=z) (hpq:¬ p∣q):p∣qfn q z:=by
 apply dvd_prod_of_mem
 simp only [qng,mem_filter,mem_range]
 refine ⟨Nat.lt_succ_of_le (Nat.le_floor hpz),hp,hpq⟩
lemma qk4 {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:⌊z⌋₊ < p):(qfn q z).Coprime p:=
 Nat.Coprime.prod_left fun r hr=>by
  simp only [qng,mem_filter,mem_range] at hr
  exact (Nat.coprime_primes hr.2.1 hp).mpr (by omega)
def qof (q:ℕ) (x z:ℝ) (hz:1<=z):SelbergSieve where
 support:=(range (⌊x⌋₊+1)).filter (· ≡ 1 [MOD q])
 prodPrimes:=qfn q z
 prodPrimes_squarefree:=qmp q z
 weights:=fun _=>1
 weights_nonneg:=fun _=>zero_le_one
 totalMass:=x/q
 nu:=(ζ:ArithmeticFunction ℝ).pdiv .id
 nu_mult:=by arith_mult
 nu_pos_of_prime:=fun p hp _=>by
  simp [if_neg hp.ne_zero,Nat.pos_of_ne_zero hp.ne_zero]
 nu_lt_one_of_prime:=fun p hp _=>by
  simp only [ArithmeticFunction.pdiv_apply,ArithmeticFunction.natCoe_apply,
   ArithmeticFunction.zeta_apply,hp.ne_zero,↓reduceIte,Nat.cast_one,
   ArithmeticFunction.id_apply,one_div]
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast hp.one_lt
 level:=z
 one_le_level:=hz
lemma qle {d:ℕ} (hd:d≠0):((ζ:ArithmeticFunction ℝ).pdiv .id) d=(d:ℝ)⁻¹:=by
 simp [hd]
lemma qke (q d M:ℕ) (hq:0 < q) (hd:0 < d) (hcop:q.Coprime d):∃ e:ℕ,e<=1 /\ ((range M).filter (fun n=>n ≡ 1 [MOD q]/\d∣n)).card=M/(q*d)+e:=by
 have hcrt:=(Nat.chineseRemainder hcop 1 0).prop
 set c:=(Nat.chineseRemainder hcop 1 0:ℕ)
 have hset:(range M).filter (fun n=>n ≡ 1 [MOD q]/\d∣n) =
     (range M).filter (· ≡ c [MOD q*d]):=by
   ext n
   simp only [mem_filter]
   constructor
   . rintro ⟨h1,h2,h3⟩
     exact ⟨h1,Nat.chineseRemainder_modEq_unique hcop h2 (Nat.modEq_zero_iff_dvd.mpr h3)⟩
   . rintro ⟨h1,h2⟩
     exact ⟨h1,(h2.of_mul_right d).trans hcrt.1,
       Nat.modEq_zero_iff_dvd.mp ((h2.of_mul_left q).trans hcrt.2)⟩
 rw [hset,<- Nat.count_eq_card_filter_range,Nat.count_modEq_card _ (Nat.mul_pos hq hd)]
 exact ⟨_,by split_ifs <;> simp,rfl⟩
lemma qnw (q:ℕ) (hq:0 < q) (x z:ℝ) (hx:0<=x) (hz:1<=z) {d:ℕ}
  (hd:d∈(qfn q z).divisors) :
  |rem (s:=(qof q x z hz).toBoundingSieve) d|<=2:=by
 have hd0:d≠0:=Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
 have hcop:q.Coprime d :=
  ((qod q z).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).symm
 obtain ⟨e,he,hcard⟩:=qke q d (⌊x⌋₊+1) hq (Nat.pos_of_ne_zero hd0) hcop
 have hmult:multSum (s:=(qof q x z hz).toBoundingSieve) d =
   (((⌊x⌋₊+1)/(q*d)+e:ℕ):ℝ):=by
  rw [<- hcard]
  simp only [multSum,qof,sum_filter,<- sum_boole]
  refine sum_congr rfl fun n _=>?_
  by_cases h1:n ≡ 1 [MOD q] <;> by_cases h2:d∣n <;> simp [h1,h2]
 rw [rem,hmult]
 simp only [qof,qle hd0]
 set M:=⌊x⌋₊+1
 set r:=M/(q*d)
 set D:ℝ:=(q:ℝ)*d
 have hD1:(1:ℝ)<=D:=by
  have:1<=q*d:=Nat.mul_pos hq (Nat.pos_of_ne_zero hd0)
  simp only [D];exact_mod_cast this
 have hD:(0:ℝ) < D:=by linarith
 have hdiv:=Nat.div_add_mod M (q*d)
 have hmod:=Nat.mod_lt M (Nat.mul_pos hq (Nat.pos_of_ne_zero hd0))
 have hMR:(M:ℝ)=D*r+((M % (q*d):ℕ):ℝ):=by
  simp only [D,r];exact_mod_cast hdiv.symm
 have hmodR:((M % (q*d):ℕ):ℝ) < D:=by simp only [D];exact_mod_cast hmod
 have hmod0:(0:ℝ)<=((M % (q*d):ℕ):ℝ):=Nat.cast_nonneg _
 have hxM:x < M:=by simp only [M];push_cast;exact Nat.lt_floor_add_one x
 have hMx:(M:ℝ)<=x+1:=by simp only [M];push_cast;linarith [Nat.floor_le hx]
 have heq:(d:ℝ)⁻¹*(x/q)=x/D:=by
  simp only [D];field_simp
 rw [heq]
 have hlo:(r:ℝ)-1<=x/D:=by
  rw [le_div_iff₀ hD];nlinarith
 have hhi:x/D<=r+1:=by
  rw [div_le_iff₀ hD];nlinarith
 have he':(e:ℝ)<=1:=by exact_mod_cast he
 have he0:(0:ℝ)<=e:=Nat.cast_nonneg e
 push_cast
 rw [abs_le]
 constructor <;> linarith
def qa6 (q:ℕ) (x:ℝ):ℕ :=
 ((range (⌊x⌋₊+1)).filter fun p=>p.Prime/\p ≡ 1 [MOD q]).card
lemma qkx {t:ℝ} (ht:1<=t):(1+Real.log t)^4<=6561*Real.sqrt t:=by
 have ht0:0<=t:=by linarith
 have h8:Real.log t<=t^(1/8:ℝ)/(1/8):=Real.log_le_rpow_div ht0 (by norm_num)
 have h1:1<=t^(1/8:ℝ):=Real.one_le_rpow ht (by norm_num)
 have hlog:0<=Real.log t:=Real.log_nonneg ht
 have h9:1+Real.log t<=9*t^(1/8:ℝ):=by linarith
 have hpow:(t^(1/8:ℝ))^4=Real.sqrt t:=by
   rw [Real.sqrt_eq_rpow,<- Real.rpow_natCast,<- Real.rpow_mul ht0]
   norm_num
 calc (1+Real.log t)^4<=(9*t^(1/8:ℝ))^4:=by
       gcongr
   _=6561*Real.sqrt t:=by rw [mul_pow,hpow];norm_num
lemma qoz (q:ℕ) (hq:1<=q) (x:ℝ) (hqx:(q:ℝ) < x):(qa6 q x:ℝ)<=20000*x/(q.totient*Real.log (x/q)):=by
 classical
 have hq0:(0:ℝ) < q:=by exact_mod_cast hq
 have hx0:0 < x:=by linarith
 set t:=x/q with ht_def
 have ht1:1 < t:=by rw [ht_def,lt_div_iff₀ hq0];linarith
 have hlogt:0 < Real.log t:=Real.log_pos ht1
 set z:=Real.sqrt t with hz_def
 have hz1:1<=z:=by rw [hz_def,Real.one_le_sqrt];linarith
 have hlogz:Real.log z=Real.log t/2:=by
   rw [hz_def,Real.log_sqrt (by linarith)]
 have hphi:(0:ℝ) < q.totient:=by exact_mod_cast Nat.totient_pos.mpr hq
 have hphiq:(q.totient:ℝ)<=q:=by exact_mod_cast Nat.totient_le q
 set s:=qof q x z hz1 with hs
 have h1:(qa6 q x:ℝ)<=siftedSum (s:=s.toBoundingSieve)+z:=by
   have hsift:siftedSum (s:=s.toBoundingSieve) =
       (((range (⌊x⌋₊+1)).filter (· ≡ 1 [MOD q])).filter
         (fun n=>(qfn q z).Coprime n)).card:=by
     simp only [siftedSum,hs,qof]
     rw [<- sum_boole,sum_filter]
   have hsub:(range (⌊x⌋₊+1)).filter (fun p=>p.Prime/\p ≡ 1 [MOD q]) ⊆
       (((range (⌊x⌋₊+1)).filter (· ≡ 1 [MOD q])).filter
         (fun n=>(qfn q z).Coprime n))∪Icc 1 ⌊z⌋₊:=by
     intro p hp
     simp only [mem_filter] at hp
     obtain ⟨hpx,hp,hp1⟩:=hp
     rw [mem_union]
     by_cases hpz:p<=⌊z⌋₊
     . right;exact mem_Icc.mpr ⟨hp.one_lt.le,hpz⟩
     . left
       simp only [mem_filter]
       exact ⟨⟨hpx,hp1⟩,qk4 hp (by omega)⟩
   rw [hsift,qa6]
   calc (((range (⌊x⌋₊+1)).filter (fun p=>p.Prime/\p ≡ 1 [MOD q])).card:ℝ)
       <= ((((range (⌊x⌋₊+1)).filter (· ≡ 1 [MOD q])).filter
         (fun n=>(qfn q z).Coprime n))∪Icc 1 ⌊z⌋₊).card:=by
         exact_mod_cast card_le_card hsub
     _<=((((range (⌊x⌋₊+1)).filter (· ≡ 1 [MOD q])).filter
         (fun n=>(qfn q z).Coprime n)).card:ℝ)+(Icc 1 ⌊z⌋₊).card:=by
         exact_mod_cast card_union_le _ _
     _<=_:=by
         gcongr
         rw [Nat.card_Icc,Nat.add_sub_cancel]
         exact Nat.floor_le (by linarith)
 have h2:=SelbergSieve.qmr s
 have h3:∑ d∈Nat.divisors (s.prodPrimes),(if (d:ℝ)<=s.level then
     (3:ℝ)^ω d*|rem (s:=s.toBoundingSieve) d| else 0)<=2*z*(1+Real.log z)^3 :=
   qjr s 2 fun d hd=>qnw q hq x z hx0.le hz1 hd
 have hnu_eq:s.nu=(ζ:ArithmeticFunction ℝ).pdiv .id:=rfl
 have h4:((q.totient:ℝ)/q)*(Real.log t/4)<=s.selbergBoundingSum:=by
   have hS:=qe4 s q
     (fun p hp hpz hpq=>qpm hp hpz hpq)
     (by rw [hnu_eq];exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id)
     (fun n=>by
       rw [hnu_eq]
       by_cases h:n=0 <;> simp [h])
     (fun p hp _=>s.nu_lt_one_of_prime p hp (by assumption))
   have hlev:s.level=z:=rfl
   rw [hlev] at hS
   have hsqz:1<=Real.sqrt z:=by rw [Real.one_le_sqrt];exact hz1
   have hsum:∑ m∈(Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m=>m.Coprime q),s.nu m =
       ∑ m∈(Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m=>m.Coprime q),(m:ℝ)⁻¹:=by
     refine sum_congr rfl fun m hm=>?_
     have:m≠0:=by
       simp only [mem_filter,mem_Icc] at hm;omega
     rw [hnu_eq,qle this]
   have hlog:=Aux.log_le_sum_inv (Real.sqrt z) hsqz
   have hlogsq:Real.log (Real.sqrt z)=Real.log t/4:=by
     rw [Real.log_sqrt (by linarith),hlogz];ring
   have hcop:=qnh q ⌊Real.sqrt z⌋₊
   have hfrac:0<=(q.totient:ℝ)/q:=by positivity
   calc ((q.totient:ℝ)/q)*(Real.log t/4)
       = ((q.totient:ℝ)/q)*Real.log (Real.sqrt z):=by rw [hlogsq]
     _<=((q.totient:ℝ)/q)*∑ d∈Icc 1 ⌊Real.sqrt z⌋₊,(d:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hlog hfrac
     _<=_:=hcop
     _=_:=hsum.symm
     _<=_:=hS
 have hX:s.totalMass=x/q:=rfl
 have h5:s.totalMass/s.selbergBoundingSum<=4*x/(q.totient*Real.log t):=by
   rw [hX]
   have hpos:0 < ((q.totient:ℝ)/q)*(Real.log t/4):=by positivity
   calc x/q/s.selbergBoundingSum<=x/q/(((q.totient:ℝ)/q)*(Real.log t/4)) :=
         div_le_div_of_nonneg_left (by positivity) hpos h4
     _=4*x/(q.totient*Real.log t):=by
         field_simp
 have h6:2*z*(1+Real.log z)^3+z<=19683*x/(q.totient*Real.log t):=by
   have hlz:Real.log z<=Real.log t:=by rw [hlogz];linarith
   have hlz0:0<=Real.log z:=Real.log_nonneg hz1
   have hA:1<=(1+Real.log z)^3:=one_le_pow₀ (by linarith)
   have hz0:0<=z:=by linarith
   have hstep:2*z*(1+Real.log z)^3+z<=3*z*(1+Real.log t)^3:=by
     have:(1+Real.log z)^3<=(1+Real.log t)^3:=by gcongr
     nlinarith
   have hzz:z*z=t:=Real.mul_self_sqrt (by linarith)
   have hkey:3*z*(1+Real.log t)^3*Real.log t<=19683*t:=by
     have h4':=qkx ht1.le
     have hB:(1+Real.log t)^3*Real.log t<=(1+Real.log t)^4:=by
       rw [pow_succ]
       have:0<=(1+Real.log t)^3:=by positivity
       nlinarith
     calc 3*z*(1+Real.log t)^3*Real.log t
         = 3*z*((1+Real.log t)^3*Real.log t):=by ring
       _<=3*z*(6561*z) :=
           mul_le_mul_of_nonneg_left (hB.trans h4') (by positivity)
       _=19683*t:=by rw [<- hzz];ring
   have htx:19683*t/Real.log t<=19683*x/(q.totient*Real.log t):=by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hxq:x/q*q.totient<=x:=by
       rw [div_mul_eq_mul_div,div_le_iff₀ hq0];nlinarith
     have h19:0<=19683*Real.log t:=by positivity
     rw [ht_def] at h19 ⊢
     nlinarith [mul_le_mul_of_nonneg_right hxq h19]
   calc 2*z*(1+Real.log z)^3+z<=3*z*(1+Real.log t)^3:=hstep
     _<=19683*t/Real.log t:=by rw [le_div_iff₀ hlogt];exact hkey
     _<=_:=htx
 calc (qa6 q x:ℝ)<=siftedSum (s:=s.toBoundingSieve)+z:=h1
   _<=s.totalMass/s.selbergBoundingSum+2*z*(1+Real.log z)^3+z:=by
       have:s.level=z:=rfl
       simp only [this] at h2 h3
       linarith
   _<=4*x/(q.totient*Real.log t)+19683*x/(q.totient*Real.log t):=by
       linarith
   _<=20000*x/(q.totient*Real.log t):=by
       rw [<- add_div]
       gcongr
       linarith
end Artin.B0
end
end
noncomputable section
namespace OMA.H0
open Finset Filter Real
open scoped Classical Topology
lemma qki {B:ℝ} (hB:2<=B):∑ q∈(Ioc ⌊B⌋₊ ⌊2*B⌋₊).filter Nat.Prime,(q:ℝ)⁻¹<=2*Real.log 4/Real.log B:=by
 have hB0:0 < B:=by linarith
 have hlogB:0 < Real.log B:=Real.log_pos (by linarith)
 set Q:=(Ioc ⌊B⌋₊ ⌊2*B⌋₊).filter Nat.Prime with hQ
 have hgt:∀ q∈Q,B < q:=fun q hq=>by
   simp only [hQ,mem_filter,mem_Ioc] at hq
   exact (Nat.floor_lt hB0.le).mp hq.1.1
 have hcard:(Q.card:ℝ)*Real.log B<=2*B*Real.log 4:=by
   have hθ:∑ q∈Q,Real.log q<=Chebyshev.theta (2*B):=by
     rw [Chebyshev.theta]
     apply sum_le_sum_of_subset_of_nonneg
     . intro q hq
       simp only [hQ,mem_filter,mem_Ioc] at hq ⊢
       exact ⟨⟨by omega,hq.1.2⟩,hq.2⟩
     . intro q _ _
       exact Real.log_natCast_nonneg q
   have hle:(Q.card:ℝ)*Real.log B<=∑ q∈Q,Real.log q:=by
     rw [<- nsmul_eq_mul,<- sum_const]
     exact sum_le_sum fun q hq=>Real.log_le_log hB0 (hgt q hq).le
   have:=Chebyshev.theta_le_log4_mul_x (x:=2*B) (by linarith)
   linarith
 calc ∑ q∈Q,(q:ℝ)⁻¹<=∑ _q∈Q,B⁻¹ :=
       sum_le_sum fun q hq=>inv_anti₀ hB0 (hgt q hq).le
   _=Q.card*B⁻¹:=by rw [sum_const,nsmul_eq_mul]
   _<=2*Real.log 4/Real.log B:=by
       rw [le_div_iff₀ hlogB]
       calc (Q.card:ℝ)*B⁻¹*Real.log B=(Q.card*Real.log B)*B⁻¹:=by ring
         _<=(2*B*Real.log 4)*B⁻¹:=by gcongr
         _=2*Real.log 4:=by field_simp
lemma qn7 {A:ℝ} (hA:2<=A) (J:ℕ):∑ q∈(Ioc ⌊A⌋₊ ⌊A*2^J⌋₊).filter Nat.Prime,(q:ℝ)⁻¹ <= J*(2*Real.log 4/Real.log A):=by
 have hlogA:0 < Real.log A:=Real.log_pos (by linarith)
 induction J with
 | zero=>simp
 | succ J ih =>
   have hAJ:A<=A*2^J:=le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
   have hmono1:⌊A⌋₊<=⌊A*2^J⌋₊:=Nat.floor_mono hAJ
   have hmono2:⌊A*2^J⌋₊<=⌊A*2^(J+1)⌋₊:=Nat.floor_mono (by
     rw [pow_succ];nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) J])
   rw [sum_filter,<- sum_Ioc_consecutive _ hmono1 hmono2,<- sum_filter,<- sum_filter]
   have hblock:=qki (B:=A*2^J) (by linarith)
   have h2:2*(A*2^J)=A*2^(J+1):=by ring
   rw [h2] at hblock
   have hlog:2*Real.log 4/Real.log (A*2^J)<=2*Real.log 4/Real.log A:=by
     have h4:0<=2*Real.log 4:=by positivity
     exact div_le_div_of_nonneg_left h4 hlogA (Real.log_le_log (by linarith) hAJ)
   push_cast
   linarith
def qbb (x:ℝ):=√x/(log x)^5
def qmj (x:ℝ):=√x*(log x)^2
def qpn (x:ℝ):=(Ioc ⌊qbb x⌋₊ ⌊qmj x⌋₊).filter Nat.Prime
lemma qo1 {x:ℕ} (hx:4096<=log x) (bt:∀ q:ℕ,1<=q->(q:ℝ) < x->(Artin.B0.qa6 q x:ℝ) <= 20000*x/(q.totient*log ((x:ℝ)/q))):∑ q∈qpn x,(Artin.B0.qa6 q x:ℝ) <= 61440000*(x:ℝ)*log (log x)/(log x)^2:=by
 let L:=log (x:ℝ)
 let l:=log L
 have hL:4096<=L:=hx
 have hLp:0 < L:=by linarith
 have hx0:0 < (x:ℝ):=by
   rcases Nat.eq_zero_or_pos x with rfl|h
   . norm_num at hx
   . exact_mod_cast h
 have hl1:1<=l:=by
   change 1<=log L
   rw [<- log_exp 1]
   apply log_le_log (exp_pos _)
   linarith [exp_one_lt_d9]
 have hsmall:l<=L/32:=by
   have he:=log_le_rpow_div hLp.le (by norm_num:(0:ℝ)<1/2)
   rw [<- sqrt_eq_rpow] at he
   have hs:64<=√L:=(le_sqrt (by norm_num) hLp.le).mpr (by linarith)
   dsimp [l];nlinarith [Real.sq_sqrt hLp.le]
 have hlow:L/4<=log (qbb x):=by
   rw [qbb,log_div (sqrt_pos.mpr hx0).ne' (pow_pos hLp _).ne',log_sqrt hx0.le,log_pow]
   change L/4<=L/2-5*l
   linarith
 have hA:2<=qbb x:=by
   have hp:0 < qbb x:=div_pos (sqrt_pos.mpr hx0) (pow_pos hLp _)
   apply (log_le_log_iff (by norm_num) hp).mp
   linarith [log_two_lt_d9]
 let J:=⌈7*l/log 2⌉₊
 have hlog2:=log_two_gt_d9
 have hJ1:7*l/log 2<=(J:ℝ):=Nat.le_ceil _
 have hc:(qmj x)<=qbb x*2^J:=by
   have hpow:L^7<=(2:ℝ)^J:=by
     rw [<- Real.rpow_natCast L,Real.rpow_def_of_pos hLp,<- Real.rpow_natCast 2,Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
     rw [div_le_iff₀ (by linarith)] at hJ1
     change l*7<=log 2*J
     linarith
   change √(x:ℝ)*L^2<=√(x:ℝ)/L^5*2^J
   rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hLp 5)]
   calc
     _=√(x:ℝ)*L^7:=by ring
     _<=_:=mul_le_mul_of_nonneg_left hpow (sqrt_nonneg _)
 have hJ:(J:ℝ)<=16*l:=by
   have h:=Nat.ceil_lt_add_one (show 0<=7*l/log 2 by positivity)
   have h':7*l/log 2<=15*l:=by rw [div_le_iff₀ (by linarith)];nlinarith [mul_nonneg (by linarith:0<=l) (sub_nonneg.mpr (le_of_lt hlog2))]
   change (⌈7*l/log 2⌉₊:ℝ)<=_
   linarith
 have hsum:∑ q∈qpn x,(q:ℝ)⁻¹<=384*l/L:=by
   apply le_trans (b:=∑ q∈(Ioc ⌊qbb x⌋₊ ⌊qbb x*2^J⌋₊).filter Nat.Prime,(q:ℝ)⁻¹)
   . apply sum_le_sum_of_subset_of_nonneg
     . intro q hq
       simp only [qpn,mem_filter,mem_Ioc] at hq ⊢
       exact ⟨⟨hq.1.1,hq.1.2.trans (Nat.floor_mono hc)⟩,hq.2⟩
     . intros;positivity
   apply (qn7 hA J).trans
   calc
     _<=(16*l)*(2*3/(L/4)):=by
       have h4:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)
       have:0 < log (qbb x):=by linarith
       have:0 < log 4:=by positivity
       gcongr;first | positivity | linarith
     _=_:=by ring
 have hpoint (q:ℕ) (hq:q∈qpn x):(Artin.B0.qa6 q x:ℝ)<=160000*(x:ℝ)/L*(q:ℝ)⁻¹:=by
   obtain ⟨hqI,hqp⟩:=mem_filter.mp hq
   have hqp0:0 < (q:ℝ):=by exact_mod_cast hqp.pos
   have hqu:(q:ℝ)<=qmj x:=(Nat.le_floor_iff (by dsimp [qmj];positivity)).mp (mem_Ioc.mp hqI).2
   have hrel:=log_le_log hqp0 hqu
   rw [qmj,log_mul (sqrt_pos.mpr hx0).ne' (pow_pos hLp _).ne',log_pow,log_sqrt hx0.le] at hrel
   have hrat:L/4<=log ((x:ℝ)/q):=by
     rw [log_div hx0.ne' hqp0.ne']
     change log (q:ℝ)<=L/2+2*l at hrel
     change L/4<=L-log (q:ℝ)
     linarith
   have hqx:(q:ℝ)<x:=(one_lt_div hqp0).mp ((log_pos_iff (by positivity)).mp (by linarith:0 < log ((x:ℝ)/q)))
   have hφ:(q:ℝ)/2<=q.totient:=by
     rw [Nat.totient_prime hqp,Nat.cast_sub hqp.one_lt.le,Nat.cast_one]
     have h:(2:ℝ)<=q:=by exact_mod_cast hqp.two_le
     linarith
   apply (bt q hqp.one_lt.le hqx).trans
   calc
     _<=20000*(x:ℝ)/((q/2:ℝ)*(L/4)):=by gcongr
     _=_:=by field_simp;ring
 apply (sum_le_sum hpoint).trans
 rw [<- mul_sum]
 apply (mul_le_mul_of_nonneg_left hsum (by positivity:0<=160000*(x:ℝ)/L)).trans
 change _<=61440000*(x:ℝ)*l/L^2
 apply le_of_eq;ring
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Filter Finset Real
open scoped Classical Topology
def qoe (x:ℕ) (P:Finset Nat.Primes) :=
 (Nat.primesLE ⌊qbb x⌋₊).filter fun q=>q ∉ P.image Subtype.val
def qp6 (q:ℕ):=1/((q:ℝ)*(q-1))
lemma qpa:Summable qp6:=by
 apply Summable.of_norm_bounded_eventually ((Real.summable_nat_pow_inv.mpr (by decide:1 < 2)).mul_left 2)
 rw [Nat.cofinite_eq_atTop]
 filter_upwards [eventually_ge_atTop 2] with q hq
 have h:2<=(q:ℝ):=by exact_mod_cast hq
 have hpos:0 < (q:ℝ)-1:=by linarith
 rw [qp6,Real.norm_of_nonneg (by positivity),<- div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith:0<=(q:ℝ))]
lemma qox (hqkg : (∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → ∀ x : ℕ, 4 ≤ Real.log x → ∑ n ∈ Finset.Icc 1 x, L0.qh K n ≤ (8 / 3 : ℝ) * x + C * Real.sqrt x * (Real.log x) ^ 2 * (Real.log (NumberField.discr K).natAbs + Module.finrank ℚ K))) {a:ℤ} (ha1:1 < a.natAbs) (herh:ArtinPrimitiveRootsConjecture.HooleyHypothesis a) (η:ℝ) (hη:0 < η):∀ᶠ P:Finset Nat.Primes in atTop,∀ᶠ x:ℕ in atTop, (∑ q∈qoe x P,((qcf a q x).card:ℝ))*log x < η*x:=by
 obtain ⟨C,hC,hbound⟩:=qm6 hqkg a ha1 herh
 obtain ⟨T,hT⟩:=summable_iff_vanishing_norm.mp qpa (η/12) (by positivity)
 filter_upwards [eventually_ge_atTop ((T∪Finset.range (a.natAbs+1)).subtype Nat.Prime)] with P hP
 have ht:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
 have hlim:Tendsto (fun x:ℕ=>C/(log x)^2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide:2≠0)).comp ht)
 filter_upwards [ht.eventually_ge_atTop 4,eventually_ge_atTop a.natAbs,
  eventually_ge_atTop 2,hlim.eventually_lt_const (show 0 < η/2 by positivity)] with x hx ha hx2 herr
 change 4<=log (x:ℝ) at hx
 let Q:=qoe x P
 have hx':1<=(x:ℝ):=by exact_mod_cast (show 1<=x by omega)
 have hL:0 < log x:=by linarith
 have hcut:0<=qbb x:=by dsimp [qbb];positivity
 have hcut':qbb x<=x:=by
  apply (div_le_self (sqrt_nonneg _) (one_le_pow₀ (by linarith:1<=log x))).trans (sqrt_le_self_iff.mpr (Or.inr hx'))
 have hQ (q:ℕ) (hq:q∈Q):q.Prime/\q<=x:=by
  have h:=Nat.mem_primesLE.mp (mem_filter.mp hq).1
  exact ⟨h.2,by exact_mod_cast ((Nat.le_floor_iff hcut).mp h.1).trans hcut'⟩
 have hdis:Disjoint Q T:=by
  apply Finset.disjoint_left.mpr
  intro q hq ht'
  let r:Nat.Primes:=⟨q,(hQ q hq).1⟩
  have hr:r∈(T∪Finset.range (a.natAbs+1)).subtype Nat.Prime:=mem_subtype.mpr (mem_union_left _ ht')
  exact (mem_filter.mp hq).2 (mem_image.mpr ⟨r,hP hr,rfl⟩)
 have hbig (q:ℕ) (hq:q∈Q):a.natAbs < q:=by
  by_contra! hle
  let r:Nat.Primes:=⟨q,(hQ q hq).1⟩
  have hr:r∈(T∪Finset.range (a.natAbs+1)).subtype Nat.Prime :=
   mem_subtype.mpr (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le hle)))
  exact (mem_filter.mp hq).2 (mem_image.mpr ⟨r,hP hr,rfl⟩)
 have hm:=(le_abs_self _).trans_lt (hT Q hdis)
 have hc:(Q.card:ℝ)<=qbb x:=by
  have hsub:Q⊆Icc 1 ⌊qbb x⌋₊:=fun q hq=>by
   have h:=Nat.mem_primesLE.mp (mem_filter.mp hq).1
   exact mem_Icc.mpr ⟨h.2.pos,h.1⟩
  have hcard:=card_le_card hsub
  simp only [Nat.card_Icc] at hcard
  have hcard:Q.card<=⌊qbb x⌋₊:=by omega
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hcut)
 have hs (q:ℕ) (hq:q∈Q):((qcf a q x).card:ℝ)*log x <=
   (16/3:ℝ)*x*qp6 q+C*√(x:ℝ)*(log x)^3:=by
  simpa [qp6,div_eq_mul_inv] using hbound x q hx ha (hQ q hq).1 (hbig q hq) (hQ q hq).2
 rw [sum_mul]
 apply (sum_le_sum hs).trans_lt
 rw [sum_add_distrib,<- mul_sum,sum_const,nsmul_eq_mul]
 have hmul:=mul_le_mul_of_nonneg_right hc (show 0<=C*√(x:ℝ)*(log x)^3 by positivity)
 have heq:qbb x*(C*√(x:ℝ)*(log x)^3)=(C/(log x)^2)*x:=by
  rw [qbb];field_simp;nlinarith only [Real.sq_sqrt (by positivity:0<=(x:ℝ))]
 rw [heq] at hmul
 have he:=mul_lt_mul_of_pos_right herr (by linarith:0 < (x:ℝ))
 have he':=mul_lt_mul_of_pos_left hm (show 0 < (16/3:ℝ)*x by positivity)
 nlinarith only [he,he',hmul,mul_pos hη (by linarith:0 < (x:ℝ))]
end OMA.H0
end
noncomputable section
namespace OMA.H0
open Real Filter Finset
open scoped Classical Topology
def qpz (a:ℤ) (P:Finset Nat.Primes):={p:ℕ | p.Prime/\(a:ZMod p)≠0 /\
 ∃ q:Nat.Primes,q ∉ P/\q.val∣p-1/\(a:ZMod p)^((p-1)/q.val)=1}
def qks (a:ℤ) (P:Finset Nat.Primes) (x:ℕ) :=
 x.primesLE.filter fun p=>p∈qpz a P
lemma qpg (a:ℤ) (P:Finset Nat.Primes) (x:ℕ):((qks a P x).card:ℝ)<=√(x:ℝ)+∑ q∈qoe x P,((qcf a q x).card:ℝ) + ∑ q∈qpn x,(Artin.B0.qa6 q x:ℝ)+(qdo a x).card:=by
 let S:=Icc 1 ⌊√(x:ℝ)⌋₊
 let A:=(qoe x P).biUnion fun q=>qcf a q x
 let ap (q:ℕ):=(range (x+1)).filter fun p=>p.Prime/\p ≡ 1 [MOD q]
 let B:=(qpn x).biUnion ap
 have hsub:qks a P x⊆S∪A∪B∪qdo a x:=by
   intro p hp
   obtain ⟨hpx,hp',ha,q,hq,hd,hw⟩:=mem_filter.mp hp
   simp only [mem_union]
   by_cases hs:(p:ℝ)<=√(x:ℝ)
   . exact Or.inl (Or.inl (Or.inl (mem_Icc.mpr ⟨hp'.pos,Nat.le_floor hs⟩)))
   by_cases hl:(q.val:ℝ)<=qbb x
   . apply Or.inl (Or.inl (Or.inr (mem_biUnion.mpr ⟨q.val,?_,?_⟩)))
     . apply mem_filter.mpr
       refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hl,q.property⟩,?_⟩
       rintro he
       obtain ⟨r,hr,hrq⟩:=mem_image.mp he
       exact hq ((Subtype.ext hrq:r=q) ▸ hr)
     . exact mem_filter.mpr ⟨hpx,lt_of_not_ge hs,ha,hd,hw⟩
   by_cases hu:(q.val:ℝ)<=qmj x
   . apply Or.inl (Or.inr (mem_biUnion.mpr ⟨q.val,?_,?_⟩))
     . apply mem_filter.mpr
       refine ⟨mem_Ioc.mpr ⟨?_,Nat.le_floor hu⟩,q.property⟩
       exact (Nat.floor_lt (by dsimp [qbb];positivity)).mpr (lt_of_not_ge hl)
     . exact mem_filter.mpr ⟨mem_range.mpr (by have:=(Nat.mem_primesLE.mp hpx).1;omega),
         hp',((Nat.modEq_iff_dvd' hp'.one_lt.le).mpr hd).symm⟩
   . exact Or.inr (mem_filter.mpr ⟨hpx,q,lt_of_not_ge hu,hd,hw⟩)
 have hU:=card_le_card hsub
 have hA:A.card<=∑ q∈qoe x P,(qcf a q x).card:=card_biUnion_le
 have hB:B.card<=∑ q∈qpn x,(ap q).card:=card_biUnion_le
 have hS:S.card=⌊√(x:ℝ)⌋₊:=by simp [S]
 have he:(qks a P x).card<=⌊√(x:ℝ)⌋₊+∑ q∈qoe x P,(qcf a q x).card +
     ∑ q∈qpn x,(ap q).card+(qdo a x).card:=by
   have:=card_union_le (S∪A∪B) (qdo a x)
   have:=card_union_le (S∪A) B
   have:=card_union_le S A
   omega
 have hep (q:ℕ):(ap q).card=Artin.B0.qa6 q x:=by
   simp [ap,Artin.B0.qa6]
 simp_rw [hep] at he
 apply (Nat.cast_le (α:=ℝ).mpr he).trans
 push_cast
 gcongr
 exact Nat.floor_le (sqrt_nonneg _)
lemma qpk (hqkg : (∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → ∀ x : ℕ, 4 ≤ Real.log x → ∑ n ∈ Finset.Icc 1 x, L0.qh K n ≤ (8 / 3 : ℝ) * x + C * Real.sqrt x * (Real.log x) ^ 2 * (Real.log (NumberField.discr K).natAbs + Module.finrank ℚ K))) (a:ℤ) (ha:1 < a.natAbs) (herh:ArtinPrimitiveRootsConjecture.HooleyHypothesis a) (ε:ℝ) (hε:0 < ε):∀ᶠ P:Finset Nat.Primes in atTop,∀ᶠ x:ℕ in atTop, ((qks a P x).card:ℝ)/x.primeCounting < ε:=by
 let c:=log 2/2
 have hc:0 < c:=by dsimp [c];positivity
 let η:=ε*c/5
 have hη:0 < η:=by dsimp [η];positivity
 filter_upwards [qox hqkg ha herh η hη] with P hP
 have hNat:=tendsto_natCast_atTop_atTop (R:=ℝ)
 have hL:=Real.tendsto_log_atTop.comp hNat
 have hm:=hL.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < η/61440000 by positivity))
 have hs:=hNat.eventually ((isLittleO_log_rpow_atTop (by norm_num:0 < (1/2:ℝ))).bound hη)
 filter_upwards [hP,qiu,qnb a ha (ε/4) (by positivity),
  hm,hs,hL.eventually_ge_atTop 4096,eventually_ge_atTop 2] with x hsmall hcount hlarge hmid hsqrt hx hx2
 change 4096<=log x at hx
 have hx0:0 < (x:ℝ):=by exact_mod_cast (show 0 < x by omega)
 have hl:0 < log x:=by linarith
 have hπ:0 < (x.primeCounting:ℝ):=by
  change (x:ℝ)*c<=(x.primeCounting:ℝ)*log x at hcount
  by_contra! h
  exact (mul_pos hx0 hc).not_ge (hcount.trans (mul_nonpos_of_nonpos_of_nonneg h hl.le))
 rw [div_lt_iff₀ hπ] at hlarge ⊢
 change ‖log (log x)‖<=η/61440000*‖log (x:ℝ)‖ at hmid
 rw [Real.norm_of_nonneg hl.le] at hmid
 have hmid':=(le_abs_self _).trans hmid
 change ‖log x‖<=η*‖(x:ℝ)^(1/2:ℝ)‖ at hsqrt
 rw [<- sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg hl.le] at hsqrt
 have hs':=mul_le_mul_of_nonneg_left hsqrt (sqrt_nonneg (x:ℝ))
 have hsr:√(x:ℝ)*log x<=η*x:=by nlinarith [Real.sq_sqrt hx0.le]
 have hBT:=qo1 hx (fun q hq hqx=>Artin.B0.qoz q hq x hqx)
 have hmidBound:(∑ q∈qpn x,(Artin.B0.qa6 q x:ℝ))*log x<=η*x:=by
  apply (mul_le_mul_iff_left₀ hl).mp
  rw [le_div_iff₀ (sq_pos_of_pos hl)] at hBT
  nlinarith only [hBT,mul_le_mul_of_nonneg_left hmid' (show 0<=61440000*(x:ℝ) by positivity)]
 have hc':=mul_le_mul_of_nonneg_left hcount (show 0<=ε by positivity)
 have hb:=mul_le_mul_of_nonneg_right (qpg a P x) hl.le
 apply (mul_lt_mul_iff_left₀ hl).mp
 dsimp [η,c] at hsr hmidBound hsmall
 nlinarith only [hb,hsr,hmidBound,hsmall,hc',mul_lt_mul_of_pos_right hlarge hl,
  mul_pos (mul_pos hε hπ) hl]
end OMA.H0
end


noncomputable section
namespace OMA.A0
open Filter Finset Real NumberField Polynomial Ideal
open scoped Classical Topology NumberField
def qd2 (f:ℕ->ℝ) (N:ℕ):ℝ :=
 ∑ n∈Icc 1 N,f n*((N:ℝ)-n)^2
lemma qjs {a:ℤ} {k p:ℕ} (hp:p.Prime) (hk:0 < k) (ha:(a:ZMod p)≠0) (hpk:¬ p∣k):letI:=NumberField.of_module_finite ℚ (Artin.K0.zh a k)
   L0.qh (Artin.K0.zh a k) p =
     if k∣p-1/\(a:ZMod p)^((p-1)/k)=1
     then (Artin.qw a k:ℝ)*Real.log p
     else 0:=by
 let K:=Artin.K0.zh a k
 let:NumberField K:=NumberField.of_module_finite ℚ K
 let:Fact p.Prime:=⟨hp⟩
 by_cases hs:k∣p-1/\(a:ZMod p)^((p-1)/k)=1
 . rw [if_pos hs]
   exact L0.qa9 hp hk ha hs.1 hs.2
 . rw [if_neg hs,L0.qh]
   have:IsEmpty {u:L0.q8 K × ℕ // L0.vd K u=p}:=by
     refine ⟨fun u=>hs ?_⟩
     have hN:absNorm u.val.1.val=p:=(hp.pow_eq_iff.mp u.property).1
     let P:Ideal (𝓞 K):=u.val.1.val
     have hPprime:P.IsPrime:=u.val.1.property.1
     have hPne:P≠⊥:=u.val.1.property.2
     let:P.IsMaximal:=hPprime.isMaximal hPne
     have hlo:P.LiesOver (Ideal.span {(p:ℤ)}):=by
       have h:=L0.qel K u.val
       rw [u.property,hp.minFac_eq] at h
       exact (congrArg (fun m:ℕ=>P.LiesOver (Ideal.span {(m:ℤ)})) h).mpr
         (Int.liesOver_span_absNorm P)
     let R:=𝓞 K
     let F:=R ⧸ P
     let:Field F:=Ideal.Quotient.field P
     let:CharP F p:=ringChar.of_eq (by
       rw [Ideal.ringChar_quot,<- hlo.over];simp)
     let i:ZMod p →+* F:=ZMod.castHom (by simp) F
     have hcardF:Nat.card F=p:=by
       rw [<- Submodule.cardQuot_apply,<- Ideal.absNorm_apply];exact hN
     have:Finite F:=Nat.finite_of_card_ne_zero (hcardF ▸ hp.ne_zero)
     let:Fintype F:=Fintype.ofFinite F
     have hbij:Function.Bijective i :=
       (Fintype.bijective_iff_injective_and_card i).mpr ⟨i.injective,by
         rw [ZMod.card,<- Nat.card_eq_fintype_card,hcardF]⟩
     let e:ZMod p ≃+* F:=RingEquiv.ofBijective i hbij
     let φ:R →+* F:=Ideal.Quotient.mk P
     let f (S:Type) [CommRing S]:S[X]:=X^k-C (a:S)
     have hmap {S T:Type} [CommRing S] [CommRing T] (j:S →+* T):(f S).map j=f T:=by
       simp [f]
     have hm (S:Type) [CommRing S] [Nontrivial S]:(f S).Monic:=monic_X_pow_sub_C _ hk.ne'
     have hsR:(f R).Splits:=by
       apply Splits.of_splits_map_of_injective (i:=algebraMap R K) (FaithfulSMul.algebraMap_injective R K)
       . rw [hmap,<- hmap (algebraMap ℚ K)];exact IsSplittingField.splits K _
       . rw [hmap]
         intro x hx
         rw [Polynomial.mem_roots (hm K).ne_zero] at hx
         simp only [f,Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hx
         exact ⟨⟨x,f ℤ,hm ℤ,by change aeval x (X^k-C a)=0;simp [hx]⟩,rfl⟩
     have hsp:(f (ZMod p)).Splits:=by
       have h1:((f R).map φ).Splits:=hsR.map φ
       rw [hmap] at h1
       have h2:=h1.map e.symm.toRingHom
       rwa [hmap] at h2
     have hkz:(k:ZMod p)≠0:=fun h=>hpk ((ZMod.natCast_eq_zero_iff k p).mp h)
     have hsep:(f (ZMod p)).Separable:=separable_X_pow_sub_C _ hkz ha
     have hcard:Fintype.card ((f (ZMod p)).rootSet (ZMod p))=k:=by
       rw [card_rootSet_eq_natDegree hsep (by simpa using hsp),natDegree_X_pow_sub_C]
     have hroot_iff {x:ZMod p}:x∈(f (ZMod p)).rootSet (ZMod p)<->x^k=a:=by
       rw [mem_rootSet_of_ne (hm (ZMod p)).ne_zero]
       simp [f,sub_eq_zero]
     have hne_roots:Nonempty ((f (ZMod p)).rootSet (ZMod p)):=by
       rw [<- Fintype.card_pos_iff,hcard];exact hk
     obtain ⟨⟨α,hα_mem⟩⟩:=hne_roots
     have hα:α^k=a:=hroot_iff.mp hα_mem
     have hα0:α≠0:=by
       rintro rfl;rw [zero_pow hk.ne'] at hα;exact ha hα.symm
     let:NeZero k:=⟨hk.ne'⟩
     let g:(f (ZMod p)).rootSet (ZMod p)->rootsOfUnity k (ZMod p) :=
       fun r=>⟨Units.mk0 (r.1/α) (div_ne_zero (by
         intro h0;have hr:=hroot_iff.mp r.2;rw [h0,zero_pow hk.ne'] at hr
         exact ha hr.symm) hα0),by
         rw [mem_rootsOfUnity']
         simp [div_pow,hroot_iff.mp r.2,hα,ha]⟩
     have hg:Function.Injective g:=by
       intro r s hrs
       have:=congrArg (fun v:rootsOfUnity k (ZMod p)=>((v:(ZMod p)ˣ):ZMod p)) hrs
       simp only [g,Units.val_mk0] at this
       exact Subtype.ext ((div_left_inj' hα0).1 this)
     have hcard_u:k<=Nat.card (rootsOfUnity k (ZMod p)):=by
       have:=Nat.card_le_card_of_injective g hg
       rwa [Nat.card_eq_fintype_card,hcard] at this
     obtain ⟨ζ,hζ⟩:=(HasEnoughRootsOfUnity.of_card_le hcard_u).prim
     have hζ0:ζ≠0:=hζ.ne_zero hk.ne'
     have hd:k∣p-1:=hζ.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one hζ0)
     refine ⟨hd,?_⟩
     rw [<- hα,<- pow_mul,Nat.mul_div_cancel' hd]
     exact ZMod.pow_card_sub_one_eq_one hα0
   exact tsum_empty
def vg (a:ℤ) (k:ℕ):Set ℕ :=
 {p:ℕ | p.Prime/\(a:ZMod p)≠0/\k∣p-1/\(a:ZMod p)^((p-1)/k)=1}
lemma qor {a:ℤ} (ha:a≠0):Artin.qw a 1=1:=by
 obtain ⟨ζ,hζ⟩:=Artin.K0.qb0 ha one_ne_zero
 obtain ⟨α,hα⟩:=Artin.K0.qjn ha one_ne_zero
 rw [Artin.K0.qby ha one_ne_zero hζ hα,Nat.totient_one,one_mul]
 exact Nat.dvd_one.mp (Artin.K0.qib ha one_ne_zero hζ hα)
lemma nonprime_vonMangoldt_sum_tendsto_zero:Tendsto (fun N:ℕ => (∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n)/N) atTop (𝓝 0):=by
 have hNat:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have hlog_sq:Tendsto (fun N:ℕ=>(Real.log N)^2/(N:ℝ)^(1/2:ℝ)) atTop (𝓝 0):=by
   have h1:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hNat
   have h2:=h1.mul h1
   rw [mul_zero] at h2
   refine h2.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
   change (Real.log N/(N:ℝ)^(1/4:ℝ))*(Real.log N/(N:ℝ)^(1/4:ℝ))=_
   rw [div_mul_div_comm,<- sq,<- Real.rpow_add hNpos];norm_num
 have htop:Tendsto (fun N:ℕ=>(1/Real.log 2)*((Real.log N)^2/(N:ℝ)^(1/2:ℝ)))
     atTop (𝓝 0):=by
   simpa using hlog_sq.const_mul (1/Real.log 2)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
   (.of_forall fun N=>div_nonneg (sum_nonneg fun n _=>ArithmeticFunction.vonMangoldt_nonneg)
     (Nat.cast_nonneg _)) ?_
 filter_upwards [eventually_ge_atTop 2] with N hN
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hlog2:0 < Real.log 2:=Real.log_pos (by norm_num)
 let B:=(Icc 1 N).filter (fun n=>IsPrimePow n/\¬ n.Prime)
 have hsum_eq:∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n =
     ∑ n∈B,ArithmeticFunction.vonMangoldt n:=by
   symm
   refine sum_subset (fun n hn=>?_) fun n hn hnb=>?_
   . simp only [B,mem_filter] at hn ⊢;exact ⟨hn.1,hn.2.2⟩
   . simp only [B,mem_filter] at hn hnb
     have hnot:¬ IsPrimePow n:=fun hpp=>hnb ⟨hn.1,hpp,hn.2⟩
     exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot
 rw [hsum_eq]
 have hterm (n:ℕ) (hn:n∈B):ArithmeticFunction.vonMangoldt n<=Real.log N:=by
   have hn1:=mem_Icc.mp (mem_filter.mp hn).1
   have hmin_pos:(0:ℝ) < n.minFac:=by exact_mod_cast Nat.minFac_pos n
   have hmin_le:(n.minFac:ℝ)<=N:=by
     exact_mod_cast (Nat.minFac_le (by omega:0 < n)).trans hn1.2
   rw [ArithmeticFunction.vonMangoldt_apply]
   split_ifs
   . exact Real.log_le_log hmin_pos hmin_le
   . exact Real.log_nonneg (by exact_mod_cast (show 1<=N by omega))
 have hcard:B.card<=Nat.sqrt N*Nat.log 2 N:=by
   let T:=(Icc 1 (Nat.sqrt N)) ×ˢ (Icc 1 (Nat.log 2 N))
   have hTcard:T.card=Nat.sqrt N*Nat.log 2 N:=by simp [T]
   rw [<- hTcard]
   refine card_le_card_of_injOn (fun n=>(n.minFac,n.factorization n.minFac)) ?_ ?_
   . intro n hn
     obtain ⟨hnI,hpp,hnp⟩:=mem_filter.mp hn
     obtain ⟨p,m,hp,hm,rfl⟩:=(isPrimePow_nat_iff n).mp hpp
     have hm2:2<=m:=by
       by_contra! hlt
       have:m=1:=by omega
       subst this;simp [hp] at hnp
     have hmf:(p^m).minFac=p:=hp.pow_minFac (by omega)
     have hfac:(p^m).factorization p=m:=by simp [hp.factorization_pow]
     simp only [T,Finset.mem_coe,mem_product,mem_Icc,hmf,hfac]
     have hpmN:p^m<=N:=(mem_Icc.mp hnI).2
     have hp2:p^2<=N:=(Nat.pow_le_pow_right hp.pos hm2).trans hpmN
     have h2m:2^m<=N:=(Nat.pow_le_pow_left hp.two_le m).trans hpmN
     exact ⟨⟨hp.pos,Nat.le_sqrt.mpr (by simpa [sq] using hp2)⟩,
       ⟨by omega,Nat.le_log_of_pow_le (by decide) h2m⟩⟩
   . intro n₁ hn₁ n₂ hn₂ heq
     obtain ⟨p₁,m₁,hp₁,hm₁,rfl⟩:=(isPrimePow_nat_iff n₁).mp (mem_filter.mp hn₁).2.1
     obtain ⟨p₂,m₂,hp₂,hm₂,rfl⟩:=(isPrimePow_nat_iff n₂).mp (mem_filter.mp hn₂).2.1
     have h1:(p₁^m₁).minFac=p₁:=hp₁.pow_minFac (by omega)
     have h2:(p₂^m₂).minFac=p₂:=hp₂.pow_minFac (by omega)
     have hf1:(p₁^m₁).factorization p₁=m₁:=by simp [hp₁.factorization_pow]
     have hf2:(p₂^m₂).factorization p₂=m₂:=by simp [hp₂.factorization_pow]
     simp only [h1,h2,hf1,hf2,Prod.mk.injEq] at heq
     rw [heq.1,heq.2]
 have hsqrt:(Nat.sqrt N:ℝ)<=(N:ℝ)^(1/2:ℝ):=by
   rw [<- Real.sqrt_eq_rpow]
   exact Real.le_sqrt_of_sq_le (by exact_mod_cast (show Nat.sqrt N^2<=N by rw [sq];exact Nat.sqrt_le N))
 have hlog2N:(Nat.log 2 N:ℝ)<=Real.log N/Real.log 2:=by
   rw [le_div_iff₀ hlog2]
   have hpow:((2:ℝ)^(Nat.log 2 N))<=N:=by
     exact_mod_cast Nat.pow_log_le_self 2 (by omega:N≠0)
   have h:=Real.log_le_log (by positivity) hpow
   rwa [Real.log_pow] at h
 have hsum_le:∑ n∈B,ArithmeticFunction.vonMangoldt n<=(B.card:ℝ)*Real.log N:=by
   calc ∑ n∈B,ArithmeticFunction.vonMangoldt n
       <= ∑ _n∈B,Real.log N:=sum_le_sum hterm
     _=(B.card:ℝ)*Real.log N:=by simp
 have hB_le:(B.card:ℝ)<=(N:ℝ)^(1/2:ℝ)*(Real.log N/Real.log 2):=by
   calc (B.card:ℝ)<=(Nat.sqrt N:ℝ)*(Nat.log 2 N:ℝ):=by exact_mod_cast hcard
     _<=(N:ℝ)^(1/2:ℝ)*(Real.log N/Real.log 2) :=
         mul_le_mul hsqrt hlog2N (Nat.cast_nonneg _) (by positivity)
 have hlogN_nn:0<=Real.log N:=Real.log_nonneg (by exact_mod_cast (show 1<=N by omega))
 calc (∑ n∈B,ArithmeticFunction.vonMangoldt n)/N
     <= ((N:ℝ)^(1/2:ℝ)*(Real.log N/Real.log 2)*Real.log N)/N:=by
       gcongr;exact hsum_le.trans (mul_le_mul_of_nonneg_right hB_le hlogN_nn)
   _=(1/Real.log 2)*((Real.log N)^2/(N:ℝ)^(1/2:ℝ)):=by
       have hsq:(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/2:ℝ)=(N:ℝ):=by
         rw [<- Real.rpow_add hNpos];norm_num
       have hNh:(0:ℝ) < (N:ℝ)^(1/2:ℝ):=Real.rpow_pos_of_pos hNpos _
       field_simp [hNpos.ne',hlog2.ne',hNh.ne']
       nlinarith [hsq]
lemma qhh (hqkb : (∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, L0.qh K n) / N) Filter.atTop (nhds 1))) {a:ℤ} (ha:a≠0) {k:ℕ} (hk:Squarefree k) (hRH:ArtinPrimitiveRootsConjecture.HooleyHypothesis a):Tendsto (fun N:ℕ => (∑ p∈(range N).filter (fun p=>p∈vg a k),Real.log p)/N) atTop (𝓝 (1/(Artin.qw a k:ℝ))):=by
 let K:=Artin.K0.zh a k
 let:NumberField K:=NumberField.of_module_finite ℚ K
 have hk_pos:0 < k:=Nat.pos_of_ne_zero hk.ne_zero
 let d:ℝ:=Artin.qw a k
 have hd_pos:0 < d:=by
   dsimp [d,Artin.qw]
   exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
 have hmain:=hqkb K (hRH k hk)
 have hrange:Tendsto (fun N:ℕ=>(∑ n∈range N,L0.qh K n)/N) atTop (𝓝 1):=by
   have hdiff:Tendsto (fun N:ℕ=>L0.qh K N/N) atTop (𝓝 0):=by
     have hlog:Tendsto (fun N:ℕ=>d*(Real.log N/N)) atTop (𝓝 0):=by
       have h:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1)).tendsto_div_nhds_zero.comp
         (tendsto_natCast_atTop_atTop (R:=ℝ))
       simpa [Function.comp_def,Real.rpow_one] using h.const_mul d
     refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
       (.of_forall fun N=>div_nonneg (L0.v5 K N) (Nat.cast_nonneg _)) ?_
     filter_upwards [eventually_ge_atTop 1] with N hN
     have h1:=L0.qdl K N
     have h2:ArithmeticFunction.vonMangoldt N<=Real.log N:=by
       rw [ArithmeticFunction.vonMangoldt_apply]
       split_ifs
       . exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos N)
           (by exact_mod_cast Nat.minFac_le (by omega:0 < N))
       . exact Real.log_nonneg (by exact_mod_cast hN)
     have h3:L0.qh K N<=d*Real.log N :=
       h1.trans (mul_le_mul_of_nonneg_left h2 hd_pos.le)
     rw [<- mul_div_assoc]
     exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)
   have hsub:=hmain.sub hdiff
   rw [sub_zero] at hsub
   refine hsub.congr' ?_
   filter_upwards [eventually_ge_atTop 1] with N hN
   have h0:L0.qh K 0=0:=by
     have h1:=L0.qdl K 0
     have hnn:=L0.v5 K 0
     rw [ArithmeticFunction.map_zero,mul_zero] at h1
     linarith
   have hset:range N∪{N}=insert 0 (Icc 1 N):=by
     ext n;simp only [mem_union,mem_range,mem_singleton,mem_insert,mem_Icc];omega
   have hsum:(∑ n∈Icc 1 N,L0.qh K n)-L0.qh K N =
       ∑ n∈range N,L0.qh K n:=by
     have h1:∑ n∈range N∪{N},L0.qh K n =
         (∑ n∈range N,L0.qh K n)+L0.qh K N:=by
       rw [sum_union (by simp [Finset.disjoint_singleton_right]),sum_singleton]
     have h2:∑ n∈insert 0 (Icc 1 N),L0.qh K n =
         ∑ n∈Icc 1 N,L0.qh K n:=by
       rw [sum_insert (by simp only [mem_Icc];omega),h0,zero_add]
     rw [hset] at h1;linarith
   rw [<- sub_div,hsum]
 let C:ℝ:=∑ n∈Icc 1 (a.natAbs+k),L0.qh K n
 have hC_lim:Tendsto (fun N:ℕ=>C/N) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have herr_lim:Tendsto (fun N:ℕ =>
     (∑ n∈range N,L0.qh K n)/N -
     d*((∑ p∈(range N).filter (fun p=>p∈vg a k),Real.log p)/N)) atTop (𝓝 0):=by
   have hup:Tendsto (fun N:ℕ =>
       d*((∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n)/N) +
       C/N) atTop (𝓝 0):=by
     simpa using (nonprime_vonMangoldt_sum_tendsto_zero.const_mul d).add hC_lim
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup (.of_forall fun N=>?_)
     (.of_forall fun N=>?_)
   . rw [<- mul_div_assoc,<- sub_div,mul_sum]
     refine div_nonneg ?_ (Nat.cast_nonneg _)
     rw [sub_nonneg]
     calc ∑ p∈(range N).filter (fun p=>p∈vg a k),d*Real.log p
         = ∑ p∈(range N).filter (fun p=>p∈vg a k),L0.qh K p:=by
           refine sum_congr rfl fun p hp=>?_
           obtain ⟨hp',ha',hd',hw'⟩:=(mem_filter.mp hp).2
           exact (L0.qa9 hp' hk_pos ha' hd' hw').symm
       _<=∑ n∈range N,L0.qh K n :=
           sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
             L0.v5 K n
   . rw [<- mul_div_assoc,<- sub_div,mul_sum]
     have hsplit:(∑ n∈range N,L0.qh K n) -
         ∑ p∈(range N).filter (fun p=>p∈vg a k),d*Real.log p =
         ∑ n∈(range N).filter (fun n=>n ∉ vg a k),L0.qh K n:=by
       have h1:∑ p∈(range N).filter (fun p=>p∈vg a k),d*Real.log p =
           ∑ p∈(range N).filter (fun p=>p∈vg a k),L0.qh K p:=by
         refine sum_congr rfl fun p hp=>?_
         obtain ⟨hp',ha',hd',hw'⟩:=(mem_filter.mp hp).2
         exact (L0.qa9 hp' hk_pos ha' hd' hw').symm
       rw [h1,<- sum_filter_add_sum_filter_not (range N) (fun n=>n∈vg a k)]
       ring
     rw [hsplit]
     have hsub:(∑ n∈(range N).filter (fun n=>n ∉ vg a k),L0.qh K n) <=
         d*(∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n)+C:=by
       let S1:=(range N).filter (fun n=>n ∉ vg a k/\¬ n.Prime)
       let S2:=(range N).filter (fun n=>n ∉ vg a k/\n.Prime)
       have hpart:∑ n∈(range N).filter (fun n=>n ∉ vg a k),L0.qh K n =
           (∑ n∈S1,L0.qh K n)+(∑ n∈S2,L0.qh K n):=by
         rw [<- sum_filter_add_sum_filter_not ((range N).filter (fun n=>n ∉ vg a k))
           (fun n=>¬ n.Prime)]
         simp only [S1,S2,filter_filter,not_not]
       rw [hpart]
       apply add_le_add
       . calc ∑ n∈S1,L0.qh K n
             <= ∑ n∈S1,d*ArithmeticFunction.vonMangoldt n :=
               sum_le_sum fun n _=>L0.qdl K n
           _=d*∑ n∈S1,ArithmeticFunction.vonMangoldt n:=by rw [mul_sum]
           _=d*∑ n∈S1.filter (·≠0),ArithmeticFunction.vonMangoldt n:=by
               congr 1;symm
               refine sum_subset (filter_subset _ _) fun n _ hnz=>?_
               have:n=0:=by simp only [mem_filter] at hnz;tauto
               subst this;exact ArithmeticFunction.map_zero
           _<=d*∑ n∈(Icc 1 N).filter (fun n=>¬ n.Prime),ArithmeticFunction.vonMangoldt n:=by
               refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
               refine sum_le_sum_of_subset_of_nonneg (fun n hn=>?_) fun _ _ _ =>
                 ArithmeticFunction.vonMangoldt_nonneg
               simp only [S1,mem_filter,mem_range,mem_Icc] at hn ⊢
               exact ⟨⟨by omega,by omega⟩,hn.1.2.2⟩
       . let S2':=S2.filter (fun n=>n<=a.natAbs+k)
         have hS2_eq:∑ n∈S2,L0.qh K n=∑ n∈S2',L0.qh K n:=by
           symm
           refine sum_subset (filter_subset _ _) fun n hn hle=>?_
           simp only [S2',mem_filter,S2,mem_range] at hn hle
           obtain ⟨hnN,hnot,hp⟩:=hn
           have hgt:a.natAbs+k < n:=by
             by_contra! h
             exact hle ⟨⟨hnN,hnot,hp⟩,h⟩
           have ha0:(a:ZMod n)≠0:=by
             intro hz
             have hdvd:n∣a.natAbs:=by
               rw [<- Int.natCast_dvd]
               exact (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mp hz
             have:=Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdvd
             omega
           have hpk:¬ n∣k:=fun hdvd=>by
             have:=Nat.le_of_dvd hk_pos hdvd;omega
           have hval:=qjs hp hk_pos ha0 hpk
           have hcond:¬ (k∣n-1/\(a:ZMod n)^((n-1)/k)=1) :=
             fun hc=>hnot ⟨hp,ha0,hc.1,hc.2⟩
           rwa [if_neg hcond] at hval
         rw [hS2_eq]
         refine sum_le_sum_of_subset_of_nonneg (fun n hn=>?_) fun _ _ _ =>
           L0.v5 K _
         simp only [S2',S2,mem_filter,mem_Icc] at hn ⊢
         exact ⟨hn.1.2.2.pos,hn.2⟩
     have hdiv_le:=div_le_div_of_nonneg_right hsub (Nat.cast_nonneg N)
     rw [add_div,mul_div_assoc] at hdiv_le
     exact hdiv_le
 have hd_tendsto:Tendsto (fun N:ℕ =>
     d*((∑ p∈(range N).filter (fun p=>p∈vg a k),Real.log p)/N)) atTop (𝓝 1):=by
   have h:=hrange.sub herr_lim
   rw [sub_zero] at h
   exact h.congr fun N=>by ring
 simpa [hd_pos.ne'] using hd_tendsto.const_mul d⁻¹
lemma z3 (A:Set ℕ) {c:ℝ} (hc:0<=c) (h:Tendsto (fun N:ℕ=>(∑ n∈(range N).filter (·∈A),Real.log n)/N) atTop (𝓝 c)):Tendsto (fun N:ℕ=>(((range N).filter (·∈A)).card:ℝ)*Real.log N/N) atTop (𝓝 c):=by
 rw [Metric.tendsto_nhds] at h ⊢
 intro ε hε
 let δ:ℝ:=min (1/3) (ε/(4*(c+1)))
 have hδ_pos:0 < δ:=lt_min (by norm_num) (by positivity)
 have hδ_half:δ<=1/3:=min_le_left _ _
 have h1mδ:0 < 1 - δ:=by linarith
 have hNat:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have hlog_δ:Tendsto (fun N:ℕ=>Real.log N/(N:ℝ)^δ) atTop (𝓝 0) :=
   (isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero.comp hNat
 have hlog_1:Tendsto (fun N:ℕ=>Real.log N/(N:ℝ)) atTop (𝓝 0):=by
   have h1:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1)).tendsto_div_nhds_zero.comp hNat
   simpa [Function.comp_def,Real.rpow_one] using h1
 have hM_lim:=hlog_δ.add hlog_1
 rw [add_zero] at hM_lim
 have hε':0 < ε/4:=by positivity
 filter_upwards [h (ε/4) hε',hM_lim.eventually_lt_const hε',eventually_ge_atTop 2] with N hθ hM_small hN2
 rw [Real.dist_eq,abs_lt] at hθ ⊢
 change Real.log N/(N:ℝ)^δ+Real.log N/N < ε/4 at hM_small
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hlogN_pos:0 < Real.log N:=Real.log_pos (by exact_mod_cast (show 1 < N by omega))
 have hlo:(∑ n∈(range N).filter (·∈A),Real.log n)/N <=
     (((range N).filter (·∈A)).card:ℝ)*Real.log N/N:=by
   apply div_le_div_of_nonneg_right _ hNpos.le
   calc ∑ n∈(range N).filter (·∈A),Real.log n
       <= ∑ _n∈(range N).filter (·∈A),Real.log N:=by
         refine sum_le_sum fun n hn=>?_
         rcases Nat.eq_zero_or_pos n with rfl | hn0
         . simp [hlogN_pos.le]
         . exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast (mem_range.mp (mem_filter.mp hn).1).le)
     _=(((range N).filter (·∈A)).card:ℝ)*Real.log N:=by simp
 let M:ℕ:=⌈(N:ℝ)^(1 - δ)⌉₊
 have hM_ge:(N:ℝ)^(1 - δ)<=M:=Nat.le_ceil _
 have hM_le:(M:ℝ)<=(N:ℝ)^(1 - δ)+1 :=
   (Nat.ceil_lt_add_one (by positivity)).le
 have hM_pos:(0:ℝ) < M:=(Real.rpow_pos_of_pos hNpos _).trans_le hM_ge
 let S_hi:=(range N).filter (fun n=>n∈A/\M<=n)
 let S_lo:=(range N).filter (fun n=>n∈A/\n < M)
 have hcard_split:((range N).filter (·∈A)).card<=M+S_hi.card:=by
   have hsub:(range N).filter (·∈A)⊆S_lo∪S_hi:=fun n hn=>by
     simp only [S_lo,S_hi,mem_union,mem_filter] at hn ⊢
     by_cases hlt:n < M
     . exact Or.inl ⟨hn.1,hn.2,hlt⟩
     . exact Or.inr ⟨hn.1,hn.2,by omega⟩
   have hlo_sub:S_lo⊆range M:=fun n hn=>mem_range.mpr (mem_filter.mp hn).2.2
   have h1:=card_le_card hsub
   have h2:=card_union_le S_lo S_hi
   have h3:=card_le_card hlo_sub
   rw [card_range] at h3
   omega
 have hhi_sum:(S_hi.card:ℝ)*((1 - δ)*Real.log N) <=
     ∑ n∈(range N).filter (·∈A),Real.log n:=by
   have hlogM:(1 - δ)*Real.log N<=Real.log M:=by
     have:=Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hM_ge
     rwa [Real.log_rpow hNpos] at this
   calc (S_hi.card:ℝ)*((1 - δ)*Real.log N)
       = ∑ _n∈S_hi,((1 - δ)*Real.log N):=by simp
     _<=∑ n∈S_hi,Real.log n :=
         sum_le_sum fun n hn=>hlogM.trans (Real.log_le_log hM_pos (by exact_mod_cast (mem_filter.mp hn).2.2))
     _<=∑ n∈(range N).filter (·∈A),Real.log n :=
         sum_le_sum_of_subset_of_nonneg (fun n hn=>by
           simp only [S_hi,mem_filter] at hn ⊢;exact ⟨hn.1,hn.2.1⟩) fun n _ _=>by
           rcases Nat.eq_zero_or_pos n with rfl | hn0
           . simp
           . exact Real.log_nonneg (by exact_mod_cast hn0)
 have hhi_bound:(S_hi.card:ℝ)*Real.log N/N <=
     ((∑ n∈(range N).filter (·∈A),Real.log n)/N)/(1 - δ):=by
   rw [le_div_iff₀ h1mδ,div_mul_eq_mul_div]
   apply div_le_div_of_nonneg_right _ hNpos.le
   linarith only [hhi_sum]
 have hM_bound:(M:ℝ)*Real.log N/N<=Real.log N/(N:ℝ)^δ+Real.log N/N:=by
   have h1:(M:ℝ)*Real.log N/N<=((N:ℝ)^(1 - δ)+1)*Real.log N/N:=by
     gcongr
   have h2:((N:ℝ)^(1 - δ)+1)*Real.log N/N =
       Real.log N/(N:ℝ)^δ+Real.log N/N:=by
     have hpow:(N:ℝ)^(1 - δ)*(N:ℝ)^δ=(N:ℝ):=by
       rw [<- Real.rpow_add hNpos];norm_num
     have hNδ:(0:ℝ) < (N:ℝ)^δ:=Real.rpow_pos_of_pos hNpos _
     field_simp [hNpos.ne',hNδ.ne']
     rw [add_mul,one_mul,hpow]
   linarith only [h1,h2]
 have hpi_le:(((range N).filter (·∈A)).card:ℝ)*Real.log N/N <=
     (M:ℝ)*Real.log N/N+(S_hi.card:ℝ)*Real.log N/N:=by
   rw [<- add_div,<- add_mul]
   exact div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_split) hlogN_pos.le) hNpos.le
 have hδc:δ*(c+1)<=ε/4:=by
   have h:=min_le_right (1/3:ℝ) (ε/(4*(c+1)))
   have hpos:0 < 4*(c+1):=by positivity
   have h':=(le_div_iff₀ hpos).mp h
   linarith only [h']
 have hfrac:(c+ε/4)/(1 - δ)<=c+3*ε/4:=by
   rw [div_le_iff₀ h1mδ]
   nlinarith only [hδc,hδ_half,hε,hc,hδ_pos]
 have hθ_div:((∑ n∈(range N).filter (·∈A),Real.log n)/N)/(1 - δ) < (c+ε/4)/(1 - δ) :=
   div_lt_div_of_pos_right (by linarith only [hθ.2]) h1mδ
 constructor <;> linarith only [hlo,hθ.1,hpi_le,hM_bound,hM_small,hhi_bound,hθ_div,hfrac,hε]
lemma qmu (hqkb : (∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, L0.qh K n) / N) Filter.atTop (nhds 1))) {a:ℤ} (ha:a≠0) {k:ℕ} (hk:Squarefree k) (hRH:ArtinPrimitiveRootsConjecture.HooleyHypothesis a):(vg a k).HasDensity (1/(Artin.qw a k:ℝ)) {p | p.Prime}:=by
 have hk_num:=z3 (vg a k) (by positivity)
   (qhh hqkb ha hk hRH)
 have h1_num:=z3 (vg a 1) (by positivity)
   (qhh hqkb ha squarefree_one hRH)
 rw [qor ha,Nat.cast_one,div_one] at h1_num
 have hpi:Tendsto (fun N:ℕ=>(((range N).filter Nat.Prime).card:ℝ)*Real.log N/N)
     atTop (𝓝 1):=by
   have hdiff:Tendsto (fun N:ℕ =>
       ((((range N).filter Nat.Prime).card:ℝ)-(((range N).filter (·∈vg a 1)).card:ℝ)) *
         Real.log N/N) atTop (𝓝 0):=by
     have hlog:Tendsto (fun N:ℕ=>(a.natAbs:ℝ)*(Real.log N/N)) atTop (𝓝 0):=by
       have h:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1)).tendsto_div_nhds_zero.comp
         (tendsto_natCast_atTop_atTop (R:=ℝ))
       simpa [Function.comp_def,Real.rpow_one] using h.const_mul (a.natAbs:ℝ)
     refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
     . filter_upwards [eventually_ge_atTop 1] with N hN
       have hsub:(range N).filter (·∈vg a 1)⊆(range N).filter Nat.Prime :=
         fun p hp=>mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
       have hle:(((range N).filter (·∈vg a 1)).card:ℝ) <=
           (((range N).filter Nat.Prime).card:ℝ):=Nat.cast_le.mpr (card_le_card hsub)
       have hlogN:0<=Real.log N:=Real.log_nonneg (by exact_mod_cast hN)
       exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) hlogN) (Nat.cast_nonneg _)
     . filter_upwards [eventually_ge_atTop 1] with N hN
       have hsub:(range N).filter Nat.Prime ⊆
           (range N).filter (·∈vg a 1)∪Icc 1 a.natAbs:=fun p hp=>by
         obtain ⟨hpr,hprime⟩:=mem_filter.mp hp
         by_cases ha0:(a:ZMod p)=0
         . refine mem_union_right _ (mem_Icc.mpr ⟨hprime.pos,?_⟩)
           have hdvd:p∣a.natAbs:=by
             rw [<- Int.natCast_dvd]
             exact (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
           exact Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdvd
         . refine mem_union_left _ (mem_filter.mpr ⟨hpr,hprime,ha0,one_dvd _,?_⟩)
           let:Fact p.Prime:=⟨hprime⟩
           simpa using ZMod.pow_card_sub_one_eq_one ha0
       have hc:=(card_le_card hsub).trans (card_union_le _ _)
       simp only [Nat.card_Icc] at hc
       have hc':(((range N).filter Nat.Prime).card:ℝ) -
           (((range N).filter (·∈vg a 1)).card:ℝ)<=a.natAbs:=by
         have:((range N).filter Nat.Prime).card <=
             ((range N).filter (·∈vg a 1)).card+a.natAbs:=by omega
         have hcast:(((range N).filter Nat.Prime).card:ℝ) <=
             (((range N).filter (·∈vg a 1)).card:ℝ)+a.natAbs:=by exact_mod_cast this
         linarith
       have hlogN:0<=Real.log N:=Real.log_nonneg (by exact_mod_cast hN)
       rw [<- mul_div_assoc]
       exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hlogN) (Nat.cast_nonneg _)
   have hsum:=h1_num.add hdiff
   rw [add_zero] at hsum
   exact hsum.congr fun N=>by ring
 have hdiv:=hk_num.div hpi one_ne_zero
 rw [div_one] at hdiv
 rw [Set.HasDensity]
 refine hdiv.congr' ?_
 filter_upwards [eventually_ge_atTop 2] with N hN
 have hNpos:(0:ℝ) < N:=by exact_mod_cast (show 0 < N by omega)
 have hlogN:(Real.log N)≠0:=(Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
 have hnum_eq:((vg a k∩{p | p.Prime})∩Set.Iio N).ncard =
     ((range N).filter (·∈vg a k)).card:=by
   rw [<- Set.ncard_coe_finset]
   congr 1;ext p
   simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_range]
   exact ⟨fun ⟨⟨hk',_⟩,hlt⟩=>⟨hlt,hk'⟩,fun ⟨hlt,hk'⟩=>⟨⟨hk',hk'.1⟩,hlt⟩⟩
 have hden_eq:({p:ℕ | p.Prime}∩Set.Iio N).ncard=((range N).filter Nat.Prime).card:=by
   rw [<- Set.ncard_coe_finset]
   congr 1;ext p
   simp [and_comm]
 rw [Set.partialDensity,hnum_eq,hden_eq]
 dsimp only [Pi.div_apply]
 field_simp [hNpos.ne',hlogN]
def qdn (a:ℤ) (P:Finset Nat.Primes):Set ℕ :=
 {p:ℕ | p.Prime/\(a:ZMod p)≠0 /\
   ∀ q∈P,(q:ℕ)∣p-1->(a:ZMod p)^((p-1)/(q:ℕ))≠1}
lemma qdu (S:Finset Nat.Primes):Squarefree (∏ q∈S,(q:ℕ)):=by
 induction S using Finset.induction with
 | empty=>simp
 | insert q s hq ih =>
   rw [prod_insert hq]
   refine Nat.squarefree_mul_iff.mpr ⟨?_,q.property.squarefree,ih⟩
   refine Nat.Coprime.prod_right fun r hr=>?_
   exact (Nat.coprime_primes q.property r.property).mpr fun heq=>hq ((Subtype.ext heq:q=r) ▸ hr)
lemma qf1 (S:Finset Nat.Primes):(∏ q∈S,(q:ℕ)).primeFactors=S.image (fun q:Nat.Primes=>(q:ℕ)):=by
 induction S using Finset.induction with
 | empty=>simp
 | insert q s hq ih =>
   have hprod_ne:(∏ r∈s,(r:ℕ))≠0:=(qdu s).ne_zero
   rw [prod_insert hq,Nat.primeFactors_mul q.property.ne_zero hprod_ne,
     q.property.primeFactors,ih,image_insert]
   ext x
   simp
lemma qna (S:Finset Nat.Primes):ArithmeticFunction.moebius (∏ q∈S,(q:ℕ))=(-1:ℤ)^S.card:=by
 induction S using Finset.induction with
 | empty=>simp
 | insert q s hq ih =>
   rw [prod_insert hq,card_insert_of_notMem hq,pow_succ']
   have hcop:Nat.Coprime (q:ℕ) (∏ r∈s,(r:ℕ)) :=
     Nat.Coprime.prod_right fun r hr =>
       (Nat.coprime_primes q.property r.property).mpr fun heq=>hq ((Subtype.ext heq:q=r) ▸ hr)
   rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
     ArithmeticFunction.moebius_apply_prime q.property,ih]
lemma qlo {a:ℤ} (S:Finset Nat.Primes) {p:ℕ} (hp:p.Prime) (ha:(a:ZMod p)≠0):p∈vg a (∏ q∈S,(q:ℕ))<->∀ q∈S,p∈vg a (q:ℕ):=by
 let:Fact p.Prime:=⟨hp⟩
 have hpp:0 < p-1:=by have:=hp.two_le;omega
 let k:=∏ q∈S,(q:ℕ)
 have hk_pos:0 < k:=Nat.pos_of_ne_zero (qdu S).ne_zero
 constructor
 . rintro ⟨_,_,hdk,hwk⟩ q hq
   have hqk:(q:ℕ)∣k:=dvd_prod_of_mem (fun r:Nat.Primes=>(r:ℕ)) hq
   have hqp:(q:ℕ)∣p-1:=hqk.trans hdk
   refine ⟨hp,ha,hqp,?_⟩
   have hdiv:(p-1)/(q:ℕ)=((p-1)/k)*(k/(q:ℕ)):=by
     have h1:(q:ℕ)*((p-1)/(q:ℕ))=p-1:=Nat.mul_div_cancel' hqp
     have h2:k*((p-1)/k)=p-1:=Nat.mul_div_cancel' hdk
     have h3:(q:ℕ)*(k/(q:ℕ))=k:=Nat.mul_div_cancel' hqk
     have h4:(q:ℕ)*(((p-1)/k)*(k/(q:ℕ)))=(q:ℕ)*((p-1)/(q:ℕ)):=by
       calc (q:ℕ)*(((p-1)/k)*(k/(q:ℕ)))
           = ((q:ℕ)*(k/(q:ℕ)))*((p-1)/k):=by ring
         _=k*((p-1)/k):=by rw [h3]
         _=p-1:=h2
         _=(q:ℕ)*((p-1)/(q:ℕ)):=h1.symm
     exact (Nat.mul_left_cancel q.property.pos h4).symm
   rw [hdiv,pow_mul,hwk,one_pow]
 . intro hall
   let d:=orderOf (a:ZMod p)
   have hd_dvd:d∣p-1:=orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
   have hd_pos:0 < d:=Nat.pos_of_dvd_of_pos hd_dvd hpp
   let m:=(p-1)/d
   have hdm:d*m=p-1:=Nat.mul_div_cancel' hd_dvd
   have hkm:k∣m:=by
     have:∀ T:Finset Nat.Primes,(∀ q∈T,(q:ℕ)∣m)->(∏ q∈T,(q:ℕ))∣m:=by
       intro T
       induction T using Finset.induction with
       | empty=>intro _;simp
       | insert q t hqt ih =>
         intro hT
         rw [prod_insert hqt]
         refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hT q (mem_insert_self _ _))
           (ih fun r hr=>hT r (mem_insert_of_mem hr))
         refine Nat.Coprime.prod_right fun r hr=>?_
         exact (Nat.coprime_primes q.property r.property).mpr fun heq =>
           hqt ((Subtype.ext heq:q=r) ▸ hr)
     apply this S
     intro q hq
     obtain ⟨_,_,hqp,hwq⟩:=hall q hq
     have hdq:d∣(p-1)/(q:ℕ):=orderOf_dvd_of_pow_eq_one hwq
     have hmul:d*(q:ℕ)∣p-1:=by
       obtain ⟨t,ht⟩:=hdq
       refine ⟨t,?_⟩
       calc p-1=(q:ℕ)*((p-1)/(q:ℕ)):=(Nat.mul_div_cancel' hqp).symm
         _=(q:ℕ)*(d*t):=by rw [ht]
         _=d*(q:ℕ)*t:=by ring
     rw [<- hdm] at hmul
     exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hmul
   have hdk:k∣p-1:=hkm.trans (dvd_mul_left m d |>.trans (by rw [hdm]))
   have hdk2:d*k∣p-1:=by
     rw [<- hdm];exact Nat.mul_dvd_mul_left d hkm
   have hd_div:d∣(p-1)/k:=by
     obtain ⟨t,ht⟩:=hdk2
     refine ⟨t,?_⟩
     have h1:k*((p-1)/k)=k*(d*t):=by
       rw [Nat.mul_div_cancel' hdk,ht];ring
     exact Nat.mul_left_cancel hk_pos h1
   exact ⟨hp,ha,hdk,orderOf_dvd_iff_pow_eq_one.mp hd_div⟩
lemma qk1 (hqkb : (∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, L0.qh K n) / N) Filter.atTop (nhds 1))) {a:ℤ} (ha:a≠0) (P:Finset Nat.Primes)
   (hRH:ArtinPrimitiveRootsConjecture.HooleyHypothesis a) :
   (qdn a P).HasDensity
     (∑ S∈P.powerset,(-1:ℝ)^S.card/(Artin.qw a (∏ q∈S,(q:ℕ)):ℝ))
     {p | p.Prime}:=by
 have hsum_lim:Tendsto (fun N:ℕ =>
     ∑ S∈P.powerset,(-1:ℝ)^S.card *
       (vg a (∏ q∈S,(q:ℕ))).partialDensity {p | p.Prime} N)
     atTop (𝓝 (∑ S∈P.powerset,
       (-1:ℝ)^S.card/(Artin.qw a (∏ q∈S,(q:ℕ)):ℝ))):=by
   refine tendsto_finsetSum P.powerset fun S _=>?_
   have h:=(qmu hqkb ha (qdu S) hRH).const_mul ((-1:ℝ)^S.card)
   simpa only [mul_one_div] using h
 rw [Set.HasDensity]
 refine hsum_lim.congr fun N=>?_
 have hpie:(((qdn a P∩{p | p.Prime})∩Set.Iio N).ncard:ℝ) =
     ∑ S∈P.powerset,(-1:ℝ)^S.card *
       (((vg a (∏ q∈S,(q:ℕ))∩{p | p.Prime})∩Set.Iio N).ncard:ℝ):=by
   have hcard_eq (T:Set ℕ) :
       (((T∩{p | p.Prime})∩Set.Iio N).ncard:ℝ) =
         ∑ p∈(range N).filter Nat.Prime,if p∈T then (1:ℝ) else 0:=by
     rw [sum_boole]
     have hset:((T∩{p | p.Prime})∩Set.Iio N)=(((range N).filter Nat.Prime).filter (·∈T):Set ℕ):=by
       ext p
       simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_range]
       exact ⟨fun ⟨⟨ht,hp⟩,hlt⟩=>⟨⟨hlt,hp⟩,ht⟩,fun ⟨⟨hlt,hp⟩,ht⟩=>⟨⟨ht,hp⟩,hlt⟩⟩
     rw [hset,Set.ncard_coe_finset]
   rw [hcard_eq]
   simp_rw [hcard_eq,mul_sum]
   rw [sum_comm]
   refine sum_congr rfl fun p hp=>?_
   have hprime:p.Prime:=(mem_filter.mp hp).2
   by_cases ha0:(a:ZMod p)=0
   . have hL:p ∉ qdn a P:=fun h=>h.2.1 ha0
     have hR (S:Finset Nat.Primes):p ∉ vg a (∏ q∈S,(q:ℕ)):=fun h=>h.2.1 ha0
     simp [hL,hR]
   . let B:Finset Nat.Primes:=P.filter (fun q:Nat.Primes=>p∈vg a (q:ℕ))
     have hmemF:p∈qdn a P<->B=∅:=by
       simp only [qdn,B,Set.mem_ofPred_eq,hprime,ha0,true_and,ne_eq,not_false_eq_true,
         Finset.eq_empty_iff_forall_notMem,mem_filter,vg,not_and]
     have hS_iff (S:Finset Nat.Primes) (hSP:S∈P.powerset) :
         p∈vg a (∏ q∈S,(q:ℕ))<->S∈B.powerset:=by
       rw [qlo S hprime ha0,mem_powerset]
       exact ⟨fun h q hq=>mem_filter.mpr ⟨mem_powerset.mp hSP hq,h q hq⟩,
         fun h q hq=>(mem_filter.mp (h hq)).2⟩
     have hR:(∑ S∈P.powerset,(-1:ℝ)^S.card*if p∈vg a (∏ q∈S,(q:ℕ)) then 1 else 0) =
         ∑ S∈B.powerset,(-1:ℝ)^S.card:=by
       rw [<- sum_subset (powerset_mono.mpr (filter_subset (fun q:Nat.Primes=>p∈vg a (q:ℕ)) P))]
       . refine sum_congr rfl fun S hSB=>?_
         have hSP:S∈P.powerset:=powerset_mono.mpr (filter_subset _ P) hSB
         rw [if_pos ((hS_iff S hSP).mpr hSB),mul_one]
       . intro S hSP hSB
         rw [if_neg (fun h=>hSB ((hS_iff S hSP).mp h)),mul_zero]
     rw [hR]
     have hbin:∑ S∈B.powerset,(-1:ℝ)^S.card=if B=∅ then 1 else 0:=by
       have h1:∑ S∈B.powerset,(-1:ℝ)^S.card=((-1:ℝ)+1)^B.card:=by
         rw [add_pow]
         have h2:∑ S∈B.powerset,(-1:ℝ)^S.card =
             ∑ k∈range (B.card+1),(B.card.choose k:ℝ)*(-1:ℝ)^k:=by
           rw [Finset.sum_powerset_apply_card (f:=fun k=>(-1:ℝ)^k)]
           refine sum_congr rfl fun k _=>by ring
         rw [h2]
         refine sum_congr rfl fun k _=>by simp [mul_comm]
       rw [h1]
       by_cases hB:B=∅
       . simp [hB]
       . have hpos:B.card≠0:=card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hB)
         simp [hB,zero_pow hpos]
     simp only [hbin,hmemF]
 simp only [Set.partialDensity,<- mul_div_assoc,<- sum_div]
 rw [hpie]
lemma qih {a:ℤ} (ha0:a≠0) (ha1:a≠1) (ha2:a≠-1):Tendsto (fun P:Finset Nat.Primes => ∑ S∈P.powerset,(-1:ℝ)^S.card/(Artin.qw a (∏ q∈S,(q:ℕ)):ℝ)) atTop (𝓝 (Artin.K0.qgx a)):=by
 let f (k:ℕ):ℝ:=(ArithmeticFunction.moebius k:ℝ)/(Artin.qw a k:ℝ)
 have hs:Summable f:=Artin.K0.qa2 ha0 ha1 ha2
 have hsum_eq (P:Finset Nat.Primes) :
     (∑ S∈P.powerset,(-1:ℝ)^S.card/(Artin.qw a (∏ q∈S,(q:ℕ)):ℝ)) =
     ∑ k∈P.powerset.image (fun S:Finset Nat.Primes=>∏ q∈S,(q:ℕ)),f k:=by
   rw [sum_image]
   . refine sum_congr rfl fun S _=>?_
     simp [f,qna S]
   . intro S₁ _ S₂ _ heq
     have heq':(∏ q∈S₁,(q:ℕ))=∏ q∈S₂,(q:ℕ):=heq
     have hpf:S₁.image (fun q:Nat.Primes=>(q:ℕ))=S₂.image (fun q:Nat.Primes=>(q:ℕ)):=by
       rw [<- qf1 S₁,<- qf1 S₂,heq']
     ext q
     have hmem:=Finset.ext_iff.mp hpf (q:ℕ)
     simp only [mem_image] at hmem
     exact ⟨fun h=>by obtain ⟨r,hr,hreq⟩:=hmem.mp ⟨q,h,rfl⟩;exact (Subtype.ext hreq) ▸ hr,
       fun h=>by obtain ⟨r,hr,hreq⟩:=hmem.mpr ⟨q,h,rfl⟩;exact (Subtype.ext hreq) ▸ hr⟩
 simp_rw [hsum_eq]
 rw [Metric.tendsto_nhds]
 intro ε hε
 obtain ⟨s₀,hs₀⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp hs.hasSum ε hε)
 let P₀:Finset Nat.Primes:=(s₀.biUnion Nat.primeFactors).subtype Nat.Prime
 filter_upwards [eventually_ge_atTop P₀] with P hP
 let im:=P.powerset.image (fun S:Finset Nat.Primes=>∏ q∈S,(q:ℕ))
 have hsub_eq:∑ k∈im,f k=∑ k∈im∪s₀,f k:=by
   refine sum_subset subset_union_left fun k hk hnim=>?_
   have hks₀:k∈s₀:=(mem_union.mp hk).resolve_left hnim
   by_cases hsq:Squarefree k
   . exfalso;apply hnim
     let S:Finset Nat.Primes:=k.primeFactors.subtype Nat.Prime
     have hSP:S⊆P:=fun q hq=>hP (mem_subtype.mpr (mem_biUnion.mpr ⟨k,hks₀,mem_subtype.mp hq⟩))
     refine mem_image.mpr ⟨S,mem_powerset.mpr hSP,?_⟩
     have hprod:∏ q∈S,(q:ℕ)=∏ p∈k.primeFactors,p:=by
       have hbij:S.image (fun q:Nat.Primes=>(q:ℕ))=k.primeFactors:=by
         ext p
         rw [mem_image]
         constructor
         . rintro ⟨q,hq,rfl⟩
           exact (mem_subtype (p:=Nat.Prime)).mp hq
         . intro hp
           exact ⟨⟨p,Nat.prime_of_mem_primeFactors hp⟩,(mem_subtype (p:=Nat.Prime)).mpr hp,rfl⟩
       rw [<- hbij,Finset.prod_image (f:=fun p:ℕ=>p) (g:=fun q:Nat.Primes=>(q:ℕ))
         (fun x _ y _ h=>Subtype.ext h)]
     exact hprod.trans (Nat.prod_primeFactors_of_squarefree hsq)
   . exact Artin.K0.zg hsq
 rw [hsub_eq]
 exact hs₀ (im∪s₀) subset_union_right
lemma qp3 {A B R:Set ℕ} (h:A⊆B) (N:ℕ):A.partialDensity R N<=B.partialDensity R N:=by
 unfold Set.partialDensity
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left R h))
  ((Set.finite_Iio N).subset Set.inter_subset_right)
lemma qp4 (A B R:Set ℕ) (N:ℕ):(A∪B).partialDensity R N<=A.partialDensity R N+B.partialDensity R N:=by
 unfold Set.partialDensity
 simp only [Set.union_inter_distrib_right,<- add_div,<- Nat.cast_add]
 exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le _ _) (Nat.cast_nonneg _)
lemma qpc {ι:Type*} (R S:Set ℕ) (F T:ι->Set ℕ) (L:Filter ι) [L.NeBot] (d:ι->ℝ) (D:ℝ) (sub:∀ i,S⊆F i) (miss:∀ i,F i⊆S∪T i) (approx:∀ i,(F i).HasDensity (d i) R) (lim:Tendsto d L (𝓝 D)) (tail:∀ ε > (0:ℝ),∀ᶠ i in L,∀ᶠ N:ℕ in atTop,(T i).partialDensity R N < ε):S.HasDensity D R:=by
 apply Metric.tendsto_nhds.mpr
 intro ε he
 have pos:0 < ε/3:=by positivity
 obtain ⟨i,hi,ht⟩:=((Metric.tendsto_nhds.mp lim _ pos).and (tail _ pos)).exists
 have near:=Metric.tendsto_nhds.mp (approx i) _ pos
 filter_upwards [near,ht] with N hn htail
 have low:=(qp3 (R:=R) (miss i) N).trans (qp4 S (T i) R N)
 have high:=qp3 (R:=R) (sub i) N
 rw [Real.dist_eq,abs_lt] at hi hn ⊢
 change -(ε/3) < (F i).partialDensity R N-d i/\(F i).partialDensity R N-d i < ε/3 at hn
 change -ε < S.partialDensity R N-D/\S.partialDensity R N-D < ε
 constructor <;> linarith
lemma qny (p:ℕ) (a:ℤ) (hp:p.Prime):orderOf (a:ZMod p)=p-1 <-> (a:ZMod p)≠0/\∀ q:Nat.Primes,(q:ℕ)∣p-1->(a:ZMod p)^((p-1)/(q:ℕ))≠1:=by
 let:Fact p.Prime:=⟨hp⟩
 have pp:0 < p-1:=by have:=hp.two_le;omega
 constructor
 . intro h
   have ha:(a:ZMod p)≠0:=by
     intro hz;rw [hz,orderOf_zero] at h;omega
   refine ⟨ha,?_⟩
   intro q hd hpow
   have divides:=orderOf_dvd_of_pow_eq_one hpow
   rw [h] at divides
   exact (Nat.not_le_of_gt (Nat.div_lt_self pp q.property.one_lt))
     (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pp hd) q.property.pos) divides)
 . rintro ⟨nz,good⟩
   exact orderOf_eq_of_pow_and_pow_div_prime pp (ZMod.pow_card_sub_one_eq_one nz)
     (fun q hq=>good ⟨q,hq⟩)
end OMA.A0
end
open Filter Set OMA.H0 OMA.A0 ArtinPrimitiveRootsConjecture in
open Filter Set OMA.H0 OMA.A0 ArtinPrimitiveRootsConjecture in
private theorem conditional_artin_parts_i (hqkg : (∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → ∀ x : ℕ, 4 ≤ Real.log x → ∑ n ∈ Finset.Icc 1 x, L0.qh K n ≤ (8 / 3 : ℝ) * x + C * Real.sqrt x * (Real.log x) ^ 2 * (Real.log (NumberField.discr K).natAbs + Module.finrank ℚ K))) (hqkb : (∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K → Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, L0.qh K n) / N) Filter.atTop (nhds 1))) :
    ∀ (a : ℤ), ¬IsSquare a → a ≠ -1 → ArtinPrimitiveRootsConjecture.HooleyHypothesis a →
      ∃ x > 0, (ArtinPrimitiveRootsConjecture.S a).HasDensity x {p | p.Prime} := by
 intro a ha ha' hRH
 have ha0:a≠0:=fun h=>ha ⟨0,by simp [h]⟩
 have ha1:a≠1:=fun h=>ha ⟨1,by simp [h]⟩
 have haabs:1 < a.natAbs:=by omega
 refine ⟨Artin.K0.qgx a,Artin.K0.qgk ha ha',?_⟩
 apply qpc {p:ℕ | p.Prime} (S a) (qdn a) (qpz a) atTop _ _ _ _
   (fun P=>qk1 hqkb ha0 P hRH) (qih ha0 ha1 ha')
 . intro ε hε
   filter_upwards [qpk hqkg a haabs hRH ε hε] with P hP
   obtain ⟨N,hN⟩:=eventually_atTop.mp hP
   apply eventually_atTop.mpr
   refine ⟨N+1,?_⟩
   intro x hx
   obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show x≠0 by omega)
   have hden:({p:ℕ | p.Prime}∩Iio (n+1))=(n.primesLE:Set ℕ):=by
     ext p;simp [Nat.mem_primesLE,and_comm]
   have hnum:(qpz a P∩{p:ℕ | p.Prime})∩Iio (n+1)=(qks a P n:Set ℕ):=by
     classical
     ext p
     simp only [qks,Finset.mem_coe,Finset.mem_filter,Nat.mem_primesLE,
       Set.mem_inter_iff,mem_Iio,Set.mem_ofPred_eq,Nat.lt_succ_iff]
     tauto
   change (qpz a P).partialDensity {p | p.Prime} (n+1) < ε
   rw [Set.partialDensity,hden,hnum,Set.ncard_coe_finset,Set.ncard_coe_finset,
     Nat.primesLE_card_eq_primeCounting]
   exact hN n (by omega)
 . intro P p ⟨hp,gen⟩
   obtain ⟨nz,criterion⟩:=(qny p a hp).mp gen
   exact ⟨hp,nz,fun q _=>criterion q⟩
 . intro P p ⟨hp,nz,small⟩
   by_cases h:∀ q:Nat.Primes,(q:ℕ)∣p-1->(a:ZMod p)^((p-1)/(q:ℕ))≠1
   . exact Or.inl ⟨hp,(qny p a hp).mpr ⟨nz,h⟩⟩
   . push Not at h
     obtain ⟨q,hd,he⟩:=h
     exact Or.inr ⟨hp,nz,q,(fun mem=>small q mem hd he),hd,he⟩


section
noncomputable section
open NumberField Filter
open scoped Topology Classical

namespace Mo504015Bridge

private theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

private theorem erh_of_criticalLine
    (hCL : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2))
    (K : Type*) [Field K] [NumberField K] :
    ERH.ExtendedRiemannHypothesis K := by
  intro Z hZ s h0 h1 hs
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  obtain ⟨g, hg, _, heq, hline⟩ := hCL ι.fieldRange
  let M : ℂ → ℂ := fun z => g z / (z - 1)
  have hM_an : AnalyticOnNhd ℂ M {1}ᶜ := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    exact ((hg.analyticAt z).div ((analyticAt_id.sub analyticAt_const)) hz1)
  have hEv : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    (Complex.continuous_re.continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)))
  have hEq : Set.EqOn Z M {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd isOpen_compl_singleton) hM_an
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    filter_upwards [hEv] with z hz
    have hz1 : z - 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    rw [hZ.2 z hz, dedekindZeta_eq e]
    simp only [M, heq z hz, mul_div_cancel_left₀ _ hz1]
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  have hMs : M s = 0 := (hEq hne).symm.trans hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hgs : g s = 0 := (div_eq_zero_iff.mp hMs).resolve_right hs1
  exact hline s h0 h1 hgs

private lemma prime_not_isSquare_int {q : ℕ} (hq : q.Prime) : ¬ IsSquare (q : ℤ) := by
  rintro ⟨k, hk⟩
  have hnat : q = k.natAbs * k.natAbs := by
    have h1 : ((q : ℤ)).natAbs = (k * k).natAbs := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using h1
  have hdvd : k.natAbs ∣ q := ⟨k.natAbs, hnat⟩
  rcases hq.eq_one_or_self_of_dvd k.natAbs hdvd with h1 | hself
  · rw [h1, mul_one] at hnat
    exact hq.ne_one hnat
  · rw [hself] at hnat
    have : q * 1 = q * q := by simpa [mul_one] using hnat
    exact hq.ne_one (mul_left_cancel₀ hq.ne_zero this).symm

private lemma exists_gt_of_pos_prime_density {T : Set ℕ} {x : ℝ} (hx : 0 < x)
    (hd : T.HasDensity x {p : ℕ | p.Prime}) (q : ℕ) :
    ∃ p ∈ T, p.Prime ∧ q < p := by
  by_contra hno
  push Not at hno
  have hsub : ∀ N : ℕ, ((T ∩ {p : ℕ | p.Prime}) ∩ Set.Iio N).ncard ≤ q + 1 := by
    intro N
    have hle : (T ∩ {p : ℕ | p.Prime}) ∩ Set.Iio N ⊆ (Finset.range (q + 1) : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      exact hno p hp.1.1 hp.1.2
    calc ((T ∩ {p : ℕ | p.Prime}) ∩ Set.Iio N).ncard
        ≤ ((Finset.range (q + 1) : Set ℕ)).ncard :=
          Set.ncard_le_ncard hle (Finset.finite_toSet _)
      _ = q + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hden_tendsto : Tendsto (fun N : ℕ => (({p : ℕ | p.Prime} ∩ Set.Iio N).ncard : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_gt B
    have hinf : ({p : ℕ | p.Prime}).Infinite := Nat.infinite_setOfPred_prime
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq M
    refine ⟨F.sup id + 1, fun N hN => ?_⟩
    have hF_in : (F : Set ℕ) ⊆ {p : ℕ | p.Prime} ∩ Set.Iio N := by
      intro p hp
      refine ⟨hFsub hp, ?_⟩
      have hle : p ≤ F.sup id := Finset.le_sup (f := id) hp
      exact lt_of_le_of_lt hle hN
    have hcard : M ≤ ({p : ℕ | p.Prime} ∩ Set.Iio N).ncard := by
      rw [← hFcard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hF_in ((Set.finite_lt_nat N).subset Set.inter_subset_right)
    exact le_trans hM.le (by exact_mod_cast hcard)
  have hzero : Tendsto (fun N : ℕ => T.partialDensity {p : ℕ | p.Prime} N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => ((q + 1 : ℕ) : ℝ) / (({p : ℕ | p.Prime} ∩ Set.Iio N).ncard : ℝ)) ?_ ?_
    · filter_upwards with N
      rw [Real.norm_of_nonneg (by unfold Set.partialDensity; positivity)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsub N) (Nat.cast_nonneg _)
    · simpa using tendsto_const_nhds.div_atTop hden_tendsto
  exact hx.ne' (tendsto_nhds_unique hd hzero)

end Mo504015Bridge
end
end

theorem OMA.solution : OMA.R_mo_504015_R3_H2_R1.H2 := by
  rintro ⟨hqkg, hqkb⟩ hERH q hq
  have hnotSq : ¬ IsSquare (q : ℤ) := Mo504015Bridge.prime_not_isSquare_int hq
  have hne : (q : ℤ) ≠ -1 := by omega
  have hHH : ArtinPrimitiveRootsConjecture.HooleyHypothesis (q : ℤ) := by
    intro k _
    let := NumberField.of_module_finite ℚ (Polynomial.X ^ k - Polynomial.C ((q : ℤ) : ℚ)).SplittingField
    exact Mo504015Bridge.erh_of_criticalLine hERH _
  obtain ⟨x, hx, hd⟩ := conditional_artin_parts_i hqkg hqkb (q : ℤ) hnotSq hne hHH
  obtain ⟨p, hpS, hp, hqp⟩ := Mo504015Bridge.exists_gt_of_pos_prime_density hx hd q
  refine ⟨p, hp, hqp, ?_⟩
  simpa [ArtinPrimitiveRootsConjecture.S] using hpS.2
