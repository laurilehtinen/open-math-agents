import OMAStatements.S_mo_373935
import Mathlib
open scoped BigOperators
open OMA.S_mo_373935
open Finset (sum_le_sum card_bij card_univ sum_add_distrib sum_sub_distrib sum_comm mul_sum sum_mul sum_eq_zero mem_insert mem_union card_filter card_image_of_injective card_erase_of_mem card_le_univ sum_filter sum_filter_add_sum_filter_not add_sum_erase sum_image sum_attach sum_ite sum_const_zero sum_neg_distrib card_sigma card_product mem_product mem_sigma mem_biUnion card_biUnion card_biUnion_le nonempty_iff_ne_empty disjoint_left subset_univ filter_subset card_empty sum_empty sum_singleton mem_singleton mem_singleton_self mem_insert_self mem_insert_of_mem mem_image_of_mem le_sup sup_le sum_union sum_ite_mem univ_inter card_compl card_union_add_card_inter card_sdiff_add_card_eq_card erase_eq_of_notMem notMem_empty notMem_erase insert_erase erase_insert card_insert_of_notMem sum_insert card_le_card_of_injOn exists_max_image sum_lt_sum_of_nonempty sum_le_univ_sum_of_nonneg sdiff_union_inter disjoint_sdiff_inter inter_comm mem_symmDiff image_injective singleton_subset_iff sum_range_succ mem_range sum_subset prod_const prod_congr prod_eq_zero sum_eq_single univ_nonempty card_add_card_compl not_subset eq_of_subset_of_card_le sum_cons prod_cons cons_induction card_sdiff mem_powerset union_sdiff_of_subset disjoint_sdiff)
open MvPolynomial (eval eval_C eval_X eval_mul totalDegree_C totalDegree_add totalDegree_mul totalDegree_pow totalDegree_finsetSum totalDegree_finsetProd totalDegree_zero totalDegree_eq_zero_iff_eq_C le_totalDegree mem_support_iff coeff coeff_X aeval aeval_X aeval_def eval₂_eq' algebraMap_eq)
open Fintype (card_pi card_prod card_fin card_coe card_finset card_congr card_pos card_ne_zero sum_prod_type sum_prod_type_right sum_sigma prod_sum equivFin equivFinOfCardEq sum_unique card_subtype_compl)
open Real (logb_pos logb_nonneg logb_mul logb_pow logb_self_eq_one logb_le_logb_of_le le_logb_iff_rpow_le log_pos log_nonneg log_mul log_pow log_le_log norm_eq_abs)
open Complex (norm_natCast ofReal_natCast ofReal_pow ofReal_re conj_natCast conj_re re_le_norm re_sum div_ofReal_re norm_real conj_mul')
open Equiv (sum_comp prod_comp symm_apply_apply apply_symm_apply)
open Nat (pow_le_pow_right mul_le_mul mul_le_mul_left mul_le_mul_right le_add_right zero_le lt_succ_self)
open Finset renaming univ -> FU, mem_filter -> mf, mem_univ -> mu, mem_compl -> mc, mem_image -> mi, mem_erase -> me, mem_sdiff -> ms, sum_congr -> scg, sum_const -> scs, card_le_card -> clc, card_pos -> cp
open Fintype renaming card -> FC
open Module renaming finrank -> FR
open MvPolynomial renaming totalDegree -> tD, monomial -> mM, C -> mC, X -> mX
open Real renaming logb -> lB
open Nat renaming cast_pos -> ncp, cast_ne_zero -> ncn, cast_nonneg -> ncg
open Pi renaming single -> psg
open _root_ renaming Real -> RR, Nat -> NN, Complex -> CC, DecidableEq -> DE, MvPolynomial -> MP, Submodule -> SM, ZMod -> ZM
namespace MO373935
noncomputable def eC (p:NN) (a:ZM p):CC :=Complex.exp (2*Real.pi*Complex.I*(a.val:CC)/(p:CC))
lemma z31 (p:NN):eC p 0=1:=by
 simp[eC]
lemma z208 (p:NN) [NeZero p] (k:NN) :
  eC p (k:ZM p)=Complex.exp (2*Real.pi*Complex.I*(k:CC)/(p:CC)):=by
 unfold eC;have hp0:(p:CC)≠0:=ncn.mpr (NeZero.ne p);have hval:((k:ZM p).val:NN)=k % p:=ZMod.val_natCast (n:=p) k;rw[hval]
 have hdiv:(k:CC)=((k % p:NN):CC)+(p:CC)*((k/p:NN):CC):=by
  exact_mod_cast (Nat.mod_add_div k p).symm
 rw[hdiv]
 have hsplit :
   2*(Real.pi:CC)*Complex.I*(((k % p:NN):CC)+(p:CC)*((k/p:NN):CC)) / (p:CC) =2*(Real.pi:CC)*Complex.I*((k % p:NN):CC)/(p:CC) +((k/p:NN):CC)*(2*Real.pi*Complex.I):=by
  field_simp[hp0]
 rw[hsplit,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]
lemma z37 (p:NN) [NeZero p] (a b:ZM p) :
  eC p (a+b)=eC p a*eC p b:=by
 have ha:(a.val:ZM p)=a:=ZMod.natCast_zmod_val a;have hb:(b.val:ZM p)=b:=ZMod.natCast_zmod_val b
 conv_lhs=>rw[<- ha,<- hb,<- Nat.cast_add,z208]
 unfold eC;rw[<- Complex.exp_add];congr 1;push_cast;ring
lemma z44 (p:NN) (a:ZM p):‖eC p a‖=1:=by
 unfold eC
 have h:2*(Real.pi:CC)*Complex.I*(a.val:CC)/(p:CC) =
   ((2*Real.pi*(a.val:RR)/(p:RR):RR):CC)*Complex.I:=by
  push_cast;ring
 rw[h,Complex.norm_exp_ofReal_mul_I]
lemma z108 (p:NN) [NeZero p] (a:ZM p) :
  eC p (-a)=star (eC p a):=by
 have h1:eC p (-a)*eC p a=1:=by
  rw[<- z37,neg_add_cancel,z31]
 have h2:star (eC p a)*eC p a=1:=by
  rw[RCLike.star_def,conj_mul',z44];norm_num
 have hne:eC p a≠0:=by
  intro h0
  have:=z44 p a
  rw[h0,norm_zero] at this;norm_num at this
 exact mul_right_cancel₀ hne (h1.trans h2.symm)
lemma z207 (p:NN) [NeZero p] (a b:ZM p) :
  eC p (a-b)=eC p a*star (eC p b):=by
 rw[sub_eq_add_neg,z37,z108]
lemma z85 {p:NN} [NeZero p] {a:ZM p} (ha:a≠0) :
  eC p a≠1:=by
 unfold eC;intro h;rw[Complex.exp_eq_one_iff] at h;obtain⟨k,hk⟩:=h;have hp_pos:(0:RR) < (p:RR):=ncp.mpr (NeZero.pos p)
 have hpi:(2*Real.pi:CC)*Complex.I≠0:=by
  simp[Real.pi_ne_zero]
 have hval_eq:(a.val:CC)/(p:CC)=(k:CC):=by
  have hmul:2*(Real.pi:CC)*Complex.I*((a.val:CC)/(p:CC)) =
    2*(Real.pi:CC)*Complex.I*(k:CC):=by
   calc
    2*(Real.pi:CC)*Complex.I*((a.val:CC)/(p:CC))
     = 2*(Real.pi:CC)*Complex.I*(a.val:CC)/(p:CC):=by ring
    _ =(k:CC)*(2*Real.pi*Complex.I):=hk
    _ =2*(Real.pi:CC)*Complex.I*(k:CC):=by ring
  exact mul_left_cancel₀ hpi hmul
 have hreal:(a.val:RR)/(p:RR)=(k:RR):=by
  have hval_eq':(((a.val:RR)/(p:RR):RR):CC)=((k:RR):CC):=by
   push_cast;exact hval_eq
  exact Complex.ofReal_injective hval_eq'
 have hlt:(a.val:RR) < (p:RR):=by exact_mod_cast a.val_lt
 have hpos:(0:RR) < (a.val:RR):=by
  have hv:a.val≠0:=λ h0=>ha (by rw[<- ZMod.natCast_zmod_val a,h0];simp)
  exact_mod_cast Nat.pos_of_ne_zero hv
 have hk_gt:(0:RR) < (k:RR):=by rw[<- hreal];positivity
 have hk_lt:(k:RR) < 1:=by rw[<- hreal,div_lt_one hp_pos];exact hlt
 have hk1:(0:ℤ) < k:=by exact_mod_cast hk_gt
 have hk2:k < 1:=by exact_mod_cast hk_lt
 omega
lemma z156 {p:NN} [NeZero p] (t:ZM p) :
  ∑ a:ZM p,eC p (t*a)=if t=0 then (p:CC) else 0:=by
 split_ifs with ht
 .
  subst ht;simp[z31]
 .
  have hshift:eC p t*(∑ a:ZM p,eC p (t*a)) =
    ∑ a:ZM p,eC p (t*a):=by
   rw[mul_sum]
   calc
    ∑ a:ZM p,eC p t*eC p (t*a)
     = ∑ a:ZM p,eC p (t*(a+1)):=by
      refine scg rfl λ a _=>?_;rw[mul_add,mul_one,add_comm,z37]
    _ =∑ a:ZM p,eC p (t*a) :=sum_comp (Equiv.addRight (1:ZM p)) (λ a=>eC p (t*a))
  have hmul:(eC p t-1)*(∑ a:ZM p,eC p (t*a))=0:=by
   linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (z85 ht))
lemma z89 {p:NN} [NeZero p] (a:ZM p) :
  ∑ t:ZM p,eC p (t*a)=if a=0 then (p:CC) else 0:=by
 have h:=z156 a
 convert h using 2 with t
 ring_nf
lemma z145 {p:NN} [NeZero p] {a:ZM p} (ha:a≠0) :
  (2:RR)/(p:RR)<=‖eC p a-1‖:=by
 have hp_pos:(0:RR) < (p:RR):=ncp.mpr (NeZero.pos p)
 have hv_pos:1<=a.val:=by
  have hv:a.val≠0:=λ h0=>ha (by rw[<- ZMod.natCast_zmod_val a,h0];simp);omega
 have hv_lt:a.val < p:=a.val_lt;set θ:RR:=Real.pi*(a.val:RR)/(p:RR)
 have hθ_pos:0 < θ:=by positivity
 have hθ_lt:θ < Real.pi:=by
  dsimp[θ];rw[mul_div_assoc,mul_lt_iff_lt_one_right Real.pi_pos,div_lt_one hp_pos]
  exact_mod_cast hv_lt
 have hre:eC p a-1 =
   Complex.exp ((θ:CC)*Complex.I) *(Complex.exp ((θ:CC)*Complex.I)-Complex.exp (-((θ:CC)*Complex.I))):=by
  unfold eC;rw[mul_sub,<- Complex.exp_add,<- Complex.exp_add]
  have h1:(θ:CC)*Complex.I+(θ:CC)*Complex.I =
    2*(Real.pi:CC)*Complex.I*(a.val:CC)/(p:CC):=by
   dsimp[θ];push_cast;ring
  have h2:(θ:CC)*Complex.I+-((θ:CC)*Complex.I)=0:=by ring
  rw[h1,h2,Complex.exp_zero]
 have hsin:Complex.exp ((θ:CC)*Complex.I)-Complex.exp (-((θ:CC)*Complex.I)) =
   2*Complex.I*(Real.sin θ:CC):=by
  have h1:Complex.exp ((θ:CC)*Complex.I)=Complex.cos θ+Complex.sin θ*Complex.I :=
   Complex.exp_mul_I (θ:CC)
  have h2:Complex.exp (-((θ:CC)*Complex.I))=Complex.cos θ-Complex.sin θ*Complex.I:=by
   rw[show -((θ:CC)*Complex.I)=(-(θ:CC))*Complex.I by ring,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg];ring
  rw[h1,h2,Complex.ofReal_sin];ring
 have hnorm:‖eC p a-1‖=2*Real.sin θ:=by
  rw[hre,hsin,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_mul];simp only[Complex.norm_ofNat,Complex.norm_I,mul_one,norm_real,norm_eq_abs];rw[abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)]
 rw[hnorm]
 have h1p_pos:(0:RR) < 1/(p:RR):=by positivity
 have hmin:(1:RR)/(p:RR)<=Real.sin θ:=by
  by_cases hle:θ<=Real.pi/2
  .
   have h1:=Real.mul_le_sin hθ_pos.le hle
   have h2:(2/Real.pi)*(Real.pi*(1:RR)/(p:RR))<=(2/Real.pi)*θ:=by
    apply mul_le_mul_of_nonneg_left _ (by positivity);dsimp[θ];apply div_le_div_of_nonneg_right _ hp_pos.le;exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv_pos) Real.pi_pos.le
   have h3:(2/Real.pi)*(Real.pi*1/(p:RR))=2*(1/(p:RR)):=by
    field_simp[Real.pi_ne_zero]
   linarith
  .
   push Not at hle;set φ:RR:=Real.pi-θ
   have hφ_pos:0 < φ:=by linarith
   have hφ_le:φ<=Real.pi/2:=by linarith
   have h1:=Real.mul_le_sin hφ_pos.le hφ_le;have hsin_eq:Real.sin φ=Real.sin θ:=Real.sin_pi_sub θ
   have hp_sub:(1:RR)<=(p:RR)-(a.val:RR):=by
    have:1<=p-a.val:=by omega
    have hcast:((p-a.val:NN):RR)=(p:RR)-(a.val:RR):=Nat.cast_sub hv_lt.le;linarith [show (1:RR)<=((p-a.val:NN):RR) by exact_mod_cast this]
   have hφ_ge:Real.pi/(p:RR)<=φ:=by
    dsimp[φ,θ]
    have:Real.pi-Real.pi*(a.val:RR)/(p:RR) =
     Real.pi*((p:RR)-(a.val:RR))/(p:RR):=by field_simp
    rw[this];apply div_le_div_of_nonneg_right _ hp_pos.le;nlinarith [Real.pi_pos]
   have h2:(2/Real.pi)*(Real.pi/(p:RR))<=(2/Real.pi)*φ :=
    mul_le_mul_of_nonneg_left hφ_ge (by positivity)
   have h3:(2/Real.pi)*(Real.pi/(p:RR))=2*(1/(p:RR)):=by
    field_simp[Real.pi_ne_zero]
   linarith
 have h2p:(2:RR)/(p:RR)=2*(1/(p:RR)):=by ring
 linarith
lemma z179 {p:NN} [NeZero p] {a b:ZM p} (hab:a≠b) :
  (2:RR)/(p:RR)<=‖eC p a-eC p b‖:=by
 have h:eC p a-eC p b=eC p b*(eC p (a-b)-1):=by
  rw[mul_sub,mul_one,<- z37,add_sub_cancel]
 rw[h,norm_mul,z44,one_mul];exact z145 (sub_ne_zero.mpr hab)
noncomputable def bias {p n:NN} [NeZero p] (f:(Fin n->ZM p)->ZM p):RR :=‖(∑ x:Fin n->ZM p,eC p (f x))/((p:CC)^n)‖
lemma z226 {p n:NN} [NeZero p] (f:(Fin n->ZM p)->ZM p) :
 0<=bias f:=norm_nonneg _
lemma z149 {p n:NN} [NeZero p]
  (f:(Fin n->ZM p)->ZM p) (c:ZM p) :
  ((FU.filter (λ x:Fin n->ZM p=>f x=c)).card:CC) =(1/(p:CC))*∑ t:ZM p,eC p (-(t*c)) *∑ x:Fin n->ZM p,eC p (t*f x):=by
 have hp0:(p:CC)≠0:=ncn.mpr (NeZero.ne p)
 have hsum:∑ t:ZM p,eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*f x) =
   ∑ x:Fin n->ZM p,∑ t:ZM p,eC p (t*(f x-c)):=by
  calc
   ∑ t:ZM p,eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*f x)
    = ∑ t:ZM p,∑ x:Fin n->ZM p,eC p (-(t*c))*eC p (t*f x):=by
     simp_rw[mul_sum]
   _ =∑ x:Fin n->ZM p,∑ t:ZM p,eC p (-(t*c))*eC p (t*f x) :=sum_comm
   _ =∑ x:Fin n->ZM p,∑ t:ZM p,eC p (t*(f x-c)):=by
     refine scg rfl λ x _=>scg rfl λ t _=>?_;rw[<- z37];congr 1;ring
 rw[hsum];simp_rw[z89,sub_eq_zero];rw[sum_ite,sum_const_zero,add_zero,scs,nsmul_eq_mul]
 field_simp[hp0]
lemma z42 {p n:NN} (hp:p.Prime) [NeZero p] (hn:0 < n)
  (P:MP (Fin n) (ZM p)) (δ:RR)
  (hbias:∀ t:ZM p,t≠0 ->bias (λ x=>t*eval x P)<=δ/((p:RR)-1)) :
  IsEquidistributed P δ:=by
 intro c;have hp_pos:(0:RR) < (p:RR):=ncp.mpr hp.pos
 have hp_ge2:(2:RR)<=(p:RR):=by exact_mod_cast hp.two_le
 have hp0:(p:CC)≠0:=ncn.mpr hp.ne_zero;have hcf:=z149 (λ x=>eval x P) c
 have hsplit:∑ t:ZM p,eC p (-(t*c)) *
    ∑ x:Fin n->ZM p,eC p (t*eval x P) =
   (p:CC)^n+∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P):=by
  rw[<- add_sum_erase _ _ (mu (0:ZM p))];simp[z31]
 have hdiff:(((FU.filter (λ x:Fin n->ZM p =>
   eval x P=c)).card:RR)-(p:RR)^(n-1):CC) =
   (1/(p:CC))*∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P):=by
  have hpow:(1/(p:CC))*(p:CC)^n=(p:CC)^(n-1):=by
   cases n with
   | zero=>omega
   | succ m =>
    simp only[Nat.add_sub_cancel,pow_succ]
    field_simp[hp0]
  calc
   (((FU.filter (λ x:Fin n->ZM p =>eval x P=c)).card:RR)-(p:RR)^(n-1):CC)
    = ((FU.filter (λ x:Fin n->ZM p =>eval x P=c)).card:CC)-(p:CC)^(n-1):=by push_cast;rfl
   _ =(1/(p:CC))*((p:CC)^n+∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P)) - (p:CC)^(n-1):=by rw[hcf,hsplit]
   _ =(1/(p:CC))*∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P):=by
     rw[mul_add,hpow];ring
 have hnorm_eq:|(((FU.filter (λ x:Fin n->ZM p =>
   eval x P=c)).card:RR)-(p:RR)^(n-1))| =
   ‖(1/(p:CC))*∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P)‖:=by
  rw[<- hdiff]
  have:=norm_real
   ((((FU.filter (λ x:Fin n->ZM p =>eval x P=c)).card:RR)-(p:RR)^(n-1)))
  simpa[norm_eq_abs] using this.symm
 rw[hnorm_eq,norm_mul,norm_div,norm_one,norm_natCast]
 have hsum_le:‖∑ t∈FU.erase (0:ZM p),
   eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P)‖ <=
   ((p:RR)-1)*(δ/((p:RR)-1)*(p:RR)^n):=by
  calc
   ‖∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P)‖
    <= ∑ t∈FU.erase (0:ZM p),‖eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P)‖ :=norm_sum_le _ _
   _ <=∑ _t∈FU.erase (0:ZM p),(δ/((p:RR)-1)*(p:RR)^n):=by
     refine sum_le_sum λ t ht=>?_;have ht0:t≠0:=(me.mp ht).1;rw[norm_mul,z44,one_mul];have hb:=hbias t ht0;unfold bias at hb;rw[norm_div,norm_pow,norm_natCast] at hb;have hpn:(0:RR) < (p:RR)^n:=pow_pos hp_pos n;exact (div_le_iff₀ hpn).mp hb
   _ =(((FU.erase (0:ZM p)).card:NN):RR)*(δ/((p:RR)-1)*(p:RR)^n):=by
     rw[scs,nsmul_eq_mul]
   _ =((p:RR)-1)*(δ/((p:RR)-1)*(p:RR)^n):=by
     have hc:(FU.erase (0:ZM p)).card=p-1:=by
      rw[card_erase_of_mem (mu _),card_univ,ZMod.card]
     rw[hc,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
 have hpm1:(p:RR)-1≠0:=by linarith
 have hpow_r:(1/(p:RR))*(p:RR)^n=(p:RR)^(n-1):=by
  cases n with
  | zero=>omega
  | succ m=>simp only[Nat.add_sub_cancel,pow_succ];field_simp[hp_pos.ne']
 calc
  (1/(p:RR))*‖∑ t∈FU.erase (0:ZM p),eC p (-(t*c))*∑ x:Fin n->ZM p,eC p (t*eval x P)‖
   <= (1/(p:RR))*(((p:RR)-1)*(δ/((p:RR)-1)*(p:RR)^n)) :=mul_le_mul_of_nonneg_left hsum_le (by positivity)
  _ =δ*((1/(p:RR))*(p:RR)^n):=by field_simp[hpm1]
  _ =δ*(p:RR)^(n-1):=by rw[hpow_r]
lemma z102 {p n d r:NN} (hp:p.Prime)
  {t:ZM p} (ht:t≠0) {P:MP (Fin n) (ZM p)}
  (h:HasRankAtMost (mC t*P) d r) :
  HasRankAtMost P d r:=by
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨s,hs,Q,B,hdeg,hB⟩:=h;refine⟨s,hs,Q,λ v=>t⁻¹*B v,hdeg,λ x=>?_⟩;dsimp only;have hx:=hB x;rw[map_mul,eval_C] at hx;rw[<- hx,<- mul_assoc,inv_mul_cancel₀ ht,one_mul]
lemma z75 {p n:NN} (hp:p.Prime)
  {t:ZM p} (ht:t≠0) (P:MP (Fin n) (ZM p)) :
  (mC t*P).totalDegree=P.totalDegree:=by
 let _:Fact p.Prime:=⟨hp⟩;apply le_antisymm
 . exact (totalDegree_mul _ _).trans (by simp)
 .
  have h:P=mC t⁻¹*(mC t*P):=by
   rw[<- mul_assoc,<- map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  conv_lhs=>rw[h]
  exact (totalDegree_mul _ _).trans (by simp)
lemma z49 {p n:NN} (hp:p.Prime)
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree=1) :
  letI:NeZero p:=⟨hp.ne_zero⟩
  bias (λ x=>eval x P)=0:=by
 let _:NeZero p:=⟨hp.ne_zero⟩;let _:Fact p.Prime:=⟨hp⟩
 have hsupp:P.support.Nonempty:=by
  by_contra hempty
  rw[Finset.not_nonempty_iff_eq_empty,MvPolynomial.support_eq_empty] at hempty;rw[hempty,totalDegree_zero] at hdeg;omega
 obtain⟨m,hm,hmsum⟩:=Finset.exists_mem_eq_sup P.support hsupp (λ s=>s.sum λ _ e=>e)
 have hmsum1:m.sum (λ _ e=>e)=1:=by
  rw[<- hmsum];exact hdeg
 have hm_ne:m≠0:=by
  intro h0;rw[h0,Finsupp.sum_zero_index] at hmsum1;omega
 obtain⟨j,hj⟩:=Finsupp.support_nonempty_iff.mpr hm_ne;have hmj_pos:0 < m j:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
 have hmj_le:m j<=1:=by
  have h1:=Finset.single_le_sum (f:=λ i=>m i) (λ _ _=>zero_le _) hj;simpa[Finsupp.sum] using h1.trans hmsum1.le
 have hmj_eq:m j=1:=by omega
 have hm_other:∀ i,i≠j->m i=0:=by
  intro i hij
  by_contra hi
  have hi_mem:i∈m.support:=Finsupp.mem_support_iff.mpr hi
  have h2:m i+m j<=m.sum (λ _ e=>e):=by
   have hpair:({i,j}:Finset (Fin n))⊆m.support:=by
    intro x hx;simp only[mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
   have hsub:=Finset.sum_le_sum_of_subset (f:=λ a=>m a) hpair;rw[Finset.sum_pair hij] at hsub;exact hsub
  omega
 have hm_eq:m=Finsupp.single j 1:=by
  ext i
  by_cases hij:i=j
  . subst hij;simp[hmj_eq]
  . simp[Finsupp.single_eq_of_ne hij,hm_other i hij]
 set c:ZM p:=P.coeff (Finsupp.single j 1)
 have hc_ne:c≠0:=by
  dsimp only[c];rw[<- hm_eq];exact mem_support_iff.mp hm
 have heval_split:∀ x:Fin n->ZM p,
   eval x P=c*x j+eval (Function.update x j 0) P:=by
  intro x;rw[MvPolynomial.eval_eq',MvPolynomial.eval_eq']
  have hmon:∀ s∈P.support,
    P.coeff s*∏ i:Fin n,x i^s i =(if s=Finsupp.single j 1 then c*x j else 0) +P.coeff s*∏ i:Fin n,Function.update x j 0 i^s i:=by
   intro s hs
   have hs_le:s.sum (λ _ e=>e)<=1:=by
    have:=le_totalDegree hs
    omega
   by_cases hsj:s j=0
   .
    have hsne:s≠Finsupp.single j 1:=by
     intro h;rw[h,Finsupp.single_eq_same] at hsj;omega
    rw[if_neg hsne,zero_add];congr 1;refine prod_congr rfl λ i _=>?_
    by_cases hij:i=j
    . subst hij;simp[hsj]
    . rw[Function.update_of_ne hij]
   .
    have hsj_ge:1<=s j:=Nat.one_le_iff_ne_zero.mpr hsj;have hsj_mem:j∈s.support:=Finsupp.mem_support_iff.mpr hsj
    have hsj_le:s j<=1:=by
     have:=Finset.single_le_sum (f:=λ i=>s i) (λ _ _=>zero_le _) hsj_mem
     simpa[Finsupp.sum] using this.trans hs_le
    have hsj1:s j=1:=by omega
    have hs_other:∀ i,i≠j->s i=0:=by
     intro i hij
     by_contra hi
     have hi_mem:i∈s.support:=Finsupp.mem_support_iff.mpr hi
     have hpair:({i,j}:Finset (Fin n))⊆s.support:=by
      intro a ha;simp only[mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
     have hsub:=Finset.sum_le_sum_of_subset (f:=λ a=>s a) hpair;rw[Finset.sum_pair hij] at hsub;change s i+s j<=s.sum (λ _ e=>e) at hsub
     have:1<=s i:=Nat.one_le_iff_ne_zero.mpr hi
     omega
    have hs_eq:s=Finsupp.single j 1:=by
     ext i
     by_cases hij:i=j
     . subst hij;simp[hsj1]
     . simp[Finsupp.single_eq_of_ne hij,hs_other i hij]
    subst hs_eq;rw[if_pos rfl]
    have hprod1:∏ i:Fin n,x i^(Finsupp.single j 1) i=x j:=by
     rw[Finset.prod_eq_single j]
     . simp
     . intro i _ hij;simp[Finsupp.single_eq_of_ne hij]
     . intro hj';exact absurd (mu j) hj'
    have hprod2:∏ i:Fin n,Function.update x j 0 i^(Finsupp.single j 1) i=0:=by
     rw[Finset.prod_eq_single j]
     . simp
     . intro i _ hij;simp[Finsupp.single_eq_of_ne hij]
     . intro hj';exact absurd (mu j) hj'
    rw[hprod1,hprod2,mul_zero,add_zero]
  rw[scg rfl hmon,sum_add_distrib,Finset.sum_ite_eq'];have hmem':Finsupp.single j 1∈P.support:=hm_eq ▸ hm;rw[if_pos hmem']
 have hsum0:∑ x:Fin n->ZM p,eC p (eval x P)=0:=by
  have hshift:eC p c*∑ x:Fin n->ZM p,eC p (eval x P) =
    ∑ x:Fin n->ZM p,eC p (eval x P):=by
   rw[mul_sum]
   let e:(Fin n->ZM p) ≃ (Fin n->ZM p) :=
    Equiv.addRight (psg j (1:ZM p))
   calc
    ∑ x:Fin n->ZM p,eC p c*eC p (eval x P)
     = ∑ x:Fin n->ZM p,eC p (eval (e x) P):=by
       refine scg rfl λ x _=>?_;rw[heval_split x,heval_split (e x)]
       have hupd:Function.update (e x) j 0=Function.update x j 0:=by
        ext i
        by_cases hij:i=j
        . subst hij;simp
        . simp[e,hij]
       have hxj:e x j=x j+1:=by simp[e]
       rw[hupd,hxj,<- z37];congr 1;ring
    _ =∑ x:Fin n->ZM p,eC p (eval x P) :=sum_comp e (λ x=>eC p (eval x P))
  have hmul:(eC p c-1)*∑ x:Fin n->ZM p,eC p (eval x P)=0:=by
   linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (z85 hc_ne))
 unfold bias;rw[hsum0,zero_div,norm_zero]
lemma z69 {p n:NN} (hp:p.Prime) (hn:0 < n)
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree=1) {δ:RR} (hδ:0 < δ) :
  letI:NeZero p:=⟨hp.ne_zero⟩
  IsEquidistributed P δ:=by
 let _:NeZero p:=⟨hp.ne_zero⟩;apply z42 hp hn P δ;intro t ht
 have hdeg':(mC t*P).totalDegree=1:=by
  rw[z75 hp ht,hdeg]
 have hb:=z49 hp hdeg'
 have heq:(λ x:Fin n->ZM p=>t*eval x P) =
   (λ x:Fin n->ZM p=>eval x (mC t*P)):=by
  ext x;simp
 rw[heq,hb]
 have hp2:(2:RR)<=(p:RR):=by exact_mod_cast hp.two_le
 exact div_nonneg hδ.le (by linarith)
noncomputable def z16 {p n:NN} (y:Fin n->ZM p)
  (P:MP (Fin n) (ZM p)):MP (Fin n) (ZM p) :=
 aeval (λ i=>mX i+mC (y i)) P
noncomputable def z6 {p n:NN} (y:Fin n->ZM p)
  (P:MP (Fin n) (ZM p)):MP (Fin n) (ZM p) :=
 z16 y P-P
lemma z173 {p n:NN} (y:Fin n->ZM p) :
 z16 y (0:MP (Fin n) (ZM p))=0:=map_zero _
lemma z218 {p n:NN} {ι:Type*} (y:Fin n->ZM p) (s:Finset ι)
 (f:ι->MP (Fin n) (ZM p)) :
 z16 y (∑ i∈s,f i)=∑ i∈s,z16 y (f i):=map_sum _ f s
lemma z117 {p n:NN} (y:Fin n->ZM p) (P Q:MP (Fin n) (ZM p)) :
 z16 y (P+Q)=z16 y P+z16 y Q:=map_add _ P Q
lemma z189 {p n:NN} (y:Fin n->ZM p) (P Q:MP (Fin n) (ZM p)) :
 z16 y (P-Q)=z16 y P-z16 y Q:=map_sub _ P Q
lemma z34 {p n:NN} (y:Fin n->ZM p) (P Q:MP (Fin n) (ZM p)) :
 z16 y (P*Q)=z16 y P*z16 y Q:=map_mul _ P Q
lemma z88 {p n:NN} (y:Fin n->ZM p) (c:ZM p) :
  z16 y (mC c)=mC c:=by
 simp[z16]
lemma z87 {p n:NN} (y:Fin n->ZM p) (i:Fin n) :
  z16 y (mX i)=mX i+mC (y i):=by
 simp[z16]
lemma z188 {p n:NN} (P:MP (Fin n) (ZM p)) :
  z16 0 P=P:=by
 unfold z16
 have h:(λ i:Fin n=>mX i+mC ((0:Fin n->ZM p) i)) =
   (λ i:Fin n=>(mX i:MP (Fin n) (ZM p))):=by
  ext i;simp
 rw[h,MvPolynomial.aeval_X_left];rfl
lemma z174 {p n:NN} (y z:Fin n->ZM p) (P:MP (Fin n) (ZM p)) :
  z16 z (z16 y P)=z16 (y+z) P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[z88]
 | add P Q ihP ihQ=>simp[z117,ihP,ihQ]
 | mul_X P i ihP =>
  simp only[z34,z87,z117,z88,ihP,Pi.add_apply,map_add];ring
lemma z216 {p n:NN} (x y:Fin n->ZM p) (P:MP (Fin n) (ZM p)) :
  eval x (z16 y P)=eval (x+y) P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp[z88]
 | add P Q ihP ihQ=>simp[z117,ihP,ihQ]
 | mul_X P i ihP=>simp[z34,z87,ihP]
lemma z46 {p n:NN} (x y:Fin n->ZM p) (P:MP (Fin n) (ZM p)) :
  eval x (z6 y P)=eval (x+y) P-eval x P:=by
 simp[z6,z216]
lemma z219 {p n:NN} (y:Fin n->ZM p) (P Q:MP (Fin n) (ZM p)) :
  z6 y (P+Q)=z6 y P+z6 y Q:=by
 simp only[z6,z117];ring
lemma z144 {p n:NN} (y:Fin n->ZM p) (c:ZM p) :
  z6 y (mC c)=0:=by
 simp[z6,z88]
lemma z158 {p n:NN} (y:Fin n->ZM p) (c:ZM p)
  (P:MP (Fin n) (ZM p)) :
  z6 y (mC c*P)=mC c*z6 y P:=by
 simp only[z6,z34,z88];ring
lemma z175 {p n:NN} (y z:Fin n->ZM p) (P:MP (Fin n) (ZM p)) :
  z6 y (z6 z P)=z6 z (z6 y P):=by
 simp only[z6,z189,z174,add_comm];ring
lemma z195 {p n:NN} (u v:Fin n->ZM p) (P:MP (Fin n) (ZM p)) :
  z6 (u+v) P=z6 u P+z6 v P+z6 u (z6 v P):=by
 simp only[z6,z189,z174,add_comm];ring
lemma z190 {p n:NN} (P:MP (Fin n) (ZM p)) :
  z6 0 P=0:=by
 simp[z6,z188]
lemma z81 {p n:NN} (y:Fin n->ZM p)
  (m:Fin n →₀ NN) (c:ZM p) :
  (z16 y (mM m c)).totalDegree<=m.sum (λ _ e=>e) /\(0 < m.sum (λ _ e=>e) ->(z6 y (mM m c)).totalDegree < m.sum (λ _ e=>e)):=by
 suffices h:∀ s:Fin n →₀ NN,(z16 y (mM s (1:ZM p))).totalDegree<=s.sum (λ _ e=>e) /\(0 < s.sum (λ _ e=>e) ->(z6 y (mM s (1:ZM p))).totalDegree < s.sum (λ _ e=>e)) by
  have hmc:mM m c=mC c*mM m 1:=by
   rw[MvPolynomial.C_mul_monomial,mul_one]
  obtain⟨hs,hd⟩:=h m;refine⟨?_,λ hpos=>?_⟩
  .
   rw[hmc,z34,z88];exact (totalDegree_mul _ _).trans (by simpa using hs)
  .
   rw[hmc,z158];exact ((totalDegree_mul _ _).trans (by simp)).trans_lt (hd hpos)
 intro s
 induction s using Finsupp.induction_linear with
 | zero =>
  refine⟨by simp[z16],λ h=>by simp at h⟩
 | add a b iha ihb =>
  have hmul:mM (a+b) (1:ZM p) =
    mM a 1*mM b 1:=by
   rw[MvPolynomial.monomial_mul,mul_one]
  have hsum:(a+b).sum (λ _ e=>e)=a.sum (λ _ e=>e)+b.sum (λ _ e=>e) :=
   Finsupp.sum_add_index' (λ _=>rfl) (λ _ _ _=>rfl)
  rw[hmul,hsum]
  have hsh:(z16 y (mM a 1*mM b 1)).totalDegree <=
    a.sum (λ _ e=>e)+b.sum (λ _ e=>e):=by
   rw[z34];exact (totalDegree_mul _ _).trans (Nat.add_le_add iha.1 ihb.1)
  refine⟨hsh,λ hpos=>?_⟩
  have hdecomp:z6 y (mM a 1*mM b 1) =
    z16 y (mM a 1)*z6 y (mM b 1) +
    z6 y (mM a 1)*mM b 1:=by
   simp only[z6,z34];ring
  rw[hdecomp]
  have hmon_b:(mM b (1:ZM p)).totalDegree<=b.sum (λ _ e=>e) :=
   MvPolynomial.totalDegree_monomial_le b 1
  refine (totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
  .
   by_cases hb0:b.sum (λ _ e=>e)=0
   .
    have hb:b=0:=by
     ext i
     by_contra hi
     have h1:=Finset.single_le_sum (f:=λ j=>b j) (λ _ _=>zero_le _)
      (Finsupp.mem_support_iff.mpr hi)
     have h2:1<=b i:=Nat.one_le_iff_ne_zero.mpr hi;change b i<=b.sum (λ _ e=>e) at h1;omega
    subst hb
    have hdb:z6 y (mM 0 (1:ZM p))=0:=by
     rw[MvPolynomial.monomial_zero',z144]
    rw[hdb,mul_zero,totalDegree_zero];omega
   .
    exact (totalDegree_mul _ _).trans_lt
     (Nat.add_lt_add_of_le_of_lt iha.1 (ihb.2 (Nat.pos_of_ne_zero hb0)))
  .
   by_cases ha0:a.sum (λ _ e=>e)=0
   .
    have ha:a=0:=by
     ext i
     by_contra hi
     have h1:=Finset.single_le_sum (f:=λ j=>a j) (λ _ _=>zero_le _)
      (Finsupp.mem_support_iff.mpr hi)
     have h2:1<=a i:=Nat.one_le_iff_ne_zero.mpr hi;change a i<=a.sum (λ _ e=>e) at h1;omega
    subst ha
    have hda:z6 y (mM 0 (1:ZM p))=0:=by
     rw[MvPolynomial.monomial_zero',z144]
    rw[hda,zero_mul,totalDegree_zero];omega
   .
    exact (totalDegree_mul _ _).trans_lt
     (Nat.add_lt_add_of_lt_of_le (iha.2 (Nat.pos_of_ne_zero ha0)) hmon_b)
 | single i k =>
  induction k with
  | zero =>
   refine⟨by simp[z16],λ h=>by simp at h⟩
  | succ k ihk =>
   have hsingle:Finsupp.single i (k+1)=Finsupp.single i k+Finsupp.single i 1:=by
    rw[<- Finsupp.single_add]
   have hmul:mM (Finsupp.single i (k+1)) (1:ZM p) =
     mM (Finsupp.single i k) 1*mX i:=by
    rw[hsingle,mX,MvPolynomial.monomial_mul,mul_one]
   have hsum_succ:(Finsupp.single i (k+1)).sum (λ _ e=>e)=k+1:=by
    rw[Finsupp.sum_single_index rfl]
   have hsum_k:(Finsupp.single i k).sum (λ _ e=>e)=k:=by
    rw[Finsupp.sum_single_index rfl]
   rw[hsum_succ];rw[hsum_k] at ihk
   have hX_shift:(z16 y (mX i:MP (Fin n) (ZM p))).totalDegree<=1:=by
    rw[z87]
    have hX1:(mX i:MP (Fin n) (ZM p)).totalDegree<=1:=by
     rw[mX];exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (totalDegree_add _ _).trans (max_le hX1 (by simp))
   have hX_deriv:z6 y (mX i:MP (Fin n) (ZM p)) =
     mC (y i):=by
    simp[z6,z87]
   have hsh:(z16 y (mM (Finsupp.single i (k+1)) (1:ZM p))).totalDegree <=
     k+1:=by
    rw[hmul,z34];exact (totalDegree_mul _ _).trans (Nat.add_le_add ihk.1 hX_shift)
   refine⟨hsh,λ _=>?_⟩
   have hdecomp:z6 y (mM (Finsupp.single i (k+1)) (1:ZM p)) =
     z16 y (mM (Finsupp.single i k) 1)*mC (y i) +
     z6 y (mM (Finsupp.single i k) 1)*mX i:=by
    rw[hmul,<- hX_deriv];simp only[z6,z34];ring
   rw[hdecomp];refine (totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
   . exact ((totalDegree_mul _ _).trans (by simpa using ihk.1)).trans_lt (lt_succ_self k)
   .
    by_cases hk0:k=0
    .
     subst hk0
     have h0:z6 y (mM (Finsupp.single i 0) (1:ZM p))=0:=by
      simp[z6,z16]
     rw[h0,zero_mul,totalDegree_zero];omega
    .
     have hX1:(mX i:MP (Fin n) (ZM p)).totalDegree<=1:=by
      rw[mX];exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
     exact (totalDegree_mul _ _).trans_lt
      (Nat.add_lt_add_of_lt_of_le (ihk.2 (Nat.pos_of_ne_zero hk0)) hX1)
lemma z26 {p n:NN} (y:Fin n->ZM p)
  {P:MP (Fin n) (ZM p)} (hpos:0 < P.totalDegree) :
  (z6 y P).totalDegree < P.totalDegree:=by
 have hsum:z6 y P=∑ m∈P.support,z6 y (mM m (P.coeff m)):=by
  conv_lhs=>rw[P.as_sum]
  simp only[z6,z218,sum_sub_distrib]
 rw[hsum];refine (totalDegree_finsetSum _ _).trans_lt ?_;rw[Finset.sup_lt_iff hpos];intro m hm
 by_cases hm0:m.sum (λ _ e=>e)=0
 .
  have hm_eq:m=0:=by
   ext i
   by_contra hi
   have h1:=Finset.single_le_sum (f:=λ j=>m j) (λ _ _=>zero_le _)
    (Finsupp.mem_support_iff.mpr hi)
   have h2:1<=m i:=Nat.one_le_iff_ne_zero.mpr hi;change m i<=m.sum (λ _ e=>e) at h1;omega
  subst hm_eq;rw[MvPolynomial.monomial_zero',z144,totalDegree_zero];exact hpos
 .
  exact ((z81 y m (P.coeff m)).2 (Nat.pos_of_ne_zero hm0)).trans_le
   (le_totalDegree hm)
lemma z13 {p n:NN} (y:Fin n->ZM p)
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree=0) :
  z6 y P=0:=by
 rw[totalDegree_eq_zero_iff_eq_C.mp hdeg,z144]
noncomputable def z8 {p n:NN}:∀ {k:NN},(Fin k->Fin n->ZM p)->MP (Fin n) (ZM p)->MP (Fin n) (ZM p)
 | 0,_,P=>P
 | _+1,ys,P=>z6 (ys 0) (z8 (λ i=>ys i.succ) P)
lemma z118 {p n k:NN} (ys:Fin k->Fin n->ZM p)
  (P Q:MP (Fin n) (ZM p)) :
  z8 ys (P+Q)=z8 ys P+z8 ys Q:=by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only[z8,ih,z219]
lemma z126 {p n k:NN} (ys:Fin k->Fin n->ZM p) (c:ZM p)
  (P:MP (Fin n) (ZM p)) :
  z8 ys (mC c*P)=mC c*z8 ys P:=by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only[z8,ih,z158]
lemma z214 {p n k:NN} (ys:Fin k->Fin n->ZM p) :
  z8 ys (0:MP (Fin n) (ZM p))=0:=by
 induction k with
 | zero=>rfl
 | succ k ih=>simp[z8,ih,z6,z16]
lemma z125 {p n k:NN} (ys:Fin k->Fin n->ZM p) (y:Fin n->ZM p)
  (P:MP (Fin n) (ZM p)) :
  z8 ys (z6 y P)=z6 y (z8 ys P):=by
 induction k with
 | zero=>rfl
 | succ k ih=>simp only[z8,ih,z175]
lemma z56 {p n k:NN} (ys:Fin k->Fin n->ZM p)
  (P:MP (Fin n) (ZM p)) :
  (z8 ys P).totalDegree<=P.totalDegree-k:=by
 induction k with
 | zero=>simp[z8]
 | succ k ih =>
  simp only[z8];have h1:=ih (λ i=>ys i.succ)
  by_cases h0:(z8 (λ i=>ys i.succ) P).totalDegree=0
  .
   rw[z13 _ h0,totalDegree_zero];exact zero_le _
  .
   have hlt:=z26 (ys 0) (Nat.pos_of_ne_zero h0);omega
lemma z23 {p n k:NN} (ys:Fin k->Fin n->ZM p)
  {P:MP (Fin n) (ZM p)} (hlt:P.totalDegree < k) :
  z8 ys P=0:=by
 induction k with
 | zero=>omega
 | succ k ih =>
  simp only[z8]
  by_cases h:P.totalDegree < k
  . rw[ih (λ i=>ys i.succ) h,z6,z173,sub_self]
  .
   have h0:(z8 (λ i=>ys i.succ) P).totalDegree=0:=by
    have hle:=z56 (λ i=>ys i.succ) P;omega
   exact z13 _ h0
lemma z78 {p n:NN} [NeZero p] (f:(Fin n->ZM p)->ZM p) :
  ((bias f)^2:CC) =(∑ y:Fin n->ZM p,∑ x:Fin n->ZM p,eC p (f (x+y)-f x)) / ((p:CC)^(2*n)):=by
 have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p))
 have h1':((bias f:CC)^2) =
   ((∑ x:Fin n->ZM p,eC p (f x))/((p:CC)^n)) *star ((∑ x:Fin n->ZM p,eC p (f x))/((p:CC)^n)):=by
  rw[RCLike.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq];unfold bias;push_cast;rfl
 rw[h1',star_div₀,star_sum,star_pow,RCLike.star_def,conj_natCast]
 have hnum:(∑ z:Fin n->ZM p,eC p (f z)) *
    (∑ x:Fin n->ZM p,star (eC p (f x))) =
   ∑ y:Fin n->ZM p,∑ x:Fin n->ZM p,eC p (f (x+y)-f x):=by
  rw[sum_mul]
  calc
   ∑ z:Fin n->ZM p,eC p (f z)*∑ x:Fin n->ZM p,star (eC p (f x))
    = ∑ z:Fin n->ZM p,∑ x:Fin n->ZM p,eC p (f z)*star (eC p (f x)):=by
     simp_rw[mul_sum]
   _ =∑ x:Fin n->ZM p,∑ z:Fin n->ZM p,eC p (f z-f x):=by
     rw[sum_comm];refine scg rfl λ x _=>scg rfl λ z _=>?_;exact (z207 p (f z) (f x)).symm
   _ =∑ x:Fin n->ZM p,∑ y:Fin n->ZM p,eC p (f (x+y)-f x):=by
     refine scg rfl λ x _=>?_;exact (sum_comp (Equiv.addLeft x) (λ z=>eC p (f z-f x))).symm
   _ =∑ y:Fin n->ZM p,∑ x:Fin n->ZM p,eC p (f (x+y)-f x) :=sum_comm
 have hpow:(p:CC)^(2*n)=(p:CC)^n*(p:CC)^n:=by rw[two_mul,pow_add]
 rw[div_mul_div_comm,<- hpow,<- RCLike.star_def,hnum]
lemma z90 {α:Type*} [Fintype α] [Nonempty α] (a:α->RR) :
  ((∑ i:α,a i)/(FC α:RR))^2 <=(∑ i:α,(a i)^2)/(FC α:RR):=by
 have hN:(0:RR) < (FC α:RR):=ncp.mpr card_pos;set avg:RR:=(∑ i:α,a i)/(FC α:RR);have hnn:0<=∑ i:α,(a i-avg)^2:=Finset.sum_nonneg λ i _=>sq_nonneg _
 have hexp:∑ i:α,(a i-avg)^2 =
   (∑ i:α,(a i)^2)-2*avg*(∑ i:α,a i)+(FC α:RR)*avg^2:=by
  have h1:∀ i:α,(a i-avg)^2=(a i)^2-2*avg*a i+avg^2:=λ i=>by ring
  simp_rw[h1,sum_add_distrib,sum_sub_distrib,<- mul_sum,scs,card_univ,nsmul_eq_mul]
 have hsum_eq:∑ i:α,a i=(FC α:RR)*avg:=by
  dsimp[avg];field_simp[hN.ne']
 rw[hexp,hsum_eq] at hnn
 have hle:(FC α:RR)*avg^2<=∑ i:α,(a i)^2:=by nlinarith
 exact (le_div_iff₀ hN).mpr (by linarith)
lemma z110 {p n:NN} [NeZero p]:∀ (k:NN) (_hk:1<=k)
  (P:MP (Fin n) (ZM p)),
  (bias (λ x=>eval x P))^(2^k) <=((∑ ys:Fin k->Fin n->ZM p,∑ x:Fin n->ZM p,eC p (eval x (z8 ys P))) / ((p:CC)^((k+1)*n))).re
 | 0,hk,_=>by omega
 | 1,_,P=>by
  have hsq:=z78 (λ x=>eval x P);have hre:=congrArg Complex.re hsq;simp only[<- ofReal_pow,ofReal_re] at hre;rw[show 2^1=2 by norm_num,show (1+1)*n=2*n by ring,hre];refine le_of_eq ?_;congr 2
  let e:(Fin n->ZM p) ≃ (Fin 1->Fin n->ZM p) :=
   (Equiv.funUnique (Fin 1) (Fin n->ZM p)).symm
  have heq:=sum_comp e (λ ys:Fin 1->Fin n->ZM p =>
   ∑ x:Fin n->ZM p,eC p (eval x (z8 ys P)))
  rw[<- heq];refine scg rfl λ y _=>scg rfl λ x _=>?_;simp[e,z8,z46]
 | k+2,_,P=>by
  have ih:=z110 (k+1) (by omega) P;have hp_pos:(0:RR) < (p:RR):=ncp.mpr (NeZero.pos p);have hpow_pos:(0:RR) < (p:RR)^((k+1)*n):=pow_pos hp_pos _;have hpn_pos:(0:RR) < (p:RR)^n:=pow_pos hp_pos _
  have hcard:(FC (Fin (k+1)->Fin n->ZM p):RR)=(p:RR)^((k+1)*n):=by
   simp[card_pi,ZMod.card,pow_mul,mul_comm]
  have hstep1 :
    ((∑ ys':Fin (k+1)->Fin n->ZM p,∑ x:Fin n->ZM p,eC p (eval x (z8 ys' P))) / ((p:CC)^((k+1+1)*n))).re <=
    (∑ ys':Fin (k+1)->Fin n->ZM p,bias (λ x=>eval x (z8 ys' P))) / ((p:RR)^((k+1)*n)):=by
   have hdiv_re :
     ((∑ ys':Fin (k+1)->Fin n->ZM p,∑ x:Fin n->ZM p,eC p (eval x (z8 ys' P))) / ((p:CC)^((k+1+1)*n))).re =
     (∑ ys':Fin (k+1)->Fin n->ZM p,((∑ x:Fin n->ZM p,eC p (eval x (z8 ys' P))) / ((p:CC)^n)).re)/((p:RR)^((k+1)*n)):=by
    have hpow_c:(p:CC)^((k+1+1)*n)=(p:CC)^n*(p:CC)^((k+1)*n):=by
     rw[<- pow_add];congr 1;ring
    have hcast:((p:CC)^((k+1)*n))=(((p:RR)^((k+1)*n):RR):CC):=by
     push_cast;rfl
    rw[hpow_c,<- div_div,Finset.sum_div,hcast,div_ofReal_re,re_sum]
   rw[hdiv_re];refine div_le_div_of_nonneg_right (sum_le_sum λ ys' _=>?_) hpow_pos.le;exact re_le_norm _
  have hnonneg:0<=(bias (λ x=>eval x P))^(2^(k+1)) :=
   pow_nonneg (z226 _) _
  have hsq1:((bias (λ x=>eval x P))^(2^(k+1)))^2 <=
    ((∑ ys':Fin (k+1)->Fin n->ZM p,bias (λ x=>eval x (z8 ys' P))) / ((p:RR)^((k+1)*n)))^2:=by
   exact pow_le_pow_left₀ hnonneg (ih.trans hstep1) 2
  have hcs:=z90
   (λ ys':Fin (k+1)->Fin n->ZM p =>bias (λ x=>eval x (z8 ys' P)))
  rw[hcard] at hcs
  have hpow_exp:(bias (λ x=>eval x P))^(2^(k+2)) =
    ((bias (λ x=>eval x P))^(2^(k+1)))^2:=by
   rw[<- pow_mul,pow_succ]
  have havg_eq :
    (∑ ys':Fin (k+1)->Fin n->ZM p,(bias (λ x=>eval x (z8 ys' P)))^2) / ((p:RR)^((k+1)*n)) =
    ((∑ ys:Fin (k+2)->Fin n->ZM p,∑ x:Fin n->ZM p,eC p (eval x (z8 ys P))) / ((p:CC)^((k+2+1)*n))).re:=by
   have hterm:∀ ys':Fin (k+1)->Fin n->ZM p,
     (bias (λ x=>eval x (z8 ys' P)))^2 =
     ((∑ y:Fin n->ZM p,∑ x:Fin n->ZM p,eC p (eval x (z6 y (z8 ys' P)))) / ((p:CC)^(2*n))).re:=by
    intro ys';have h:=congrArg Complex.re (z78 (λ x=>eval x (z8 ys' P)));simp only[<- ofReal_pow,ofReal_re] at h;rw[h];congr 2;refine scg rfl λ y _=>scg rfl λ x _=>?_;simp[z46]
   simp_rw[hterm]
   have hpow_c:(p:CC)^((k+2+1)*n)=(p:CC)^(2*n)*(p:CC)^((k+1)*n):=by
    rw[<- pow_add];congr 1;ring
   have hcast:((p:CC)^((k+1)*n))=(((p:RR)^((k+1)*n):RR):CC):=by
    push_cast;rfl
   rw[hpow_c,<- div_div,hcast,div_ofReal_re];congr 1;rw[<- re_sum,<- Finset.sum_div];congr 2;let e:(Fin n->ZM p) × (Fin (k+1)->Fin n->ZM p) ≃
     (Fin (k+2)->Fin n->ZM p) :=
    Fin.consEquiv (λ _:Fin (k+2)=>Fin n->ZM p)
   rw[<- sum_comp e,sum_prod_type_right];refine scg rfl λ ys' _=>scg rfl λ y _=>?_;refine scg rfl λ x _=>?_
   have h0:e (y,ys') 0=y:=by simp[e]
   have hs:(λ i:Fin (k+1)=>e (y,ys') i.succ)=ys':=by
    ext i;simp[e]
   have hid:z8 (e (y,ys')) P=z6 y (z8 ys' P):=by
    conv_lhs=>unfold z8
    rw[h0,hs]
   rw[hid]
  rw[hpow_exp,<- havg_eq];exact hsq1.trans hcs
noncomputable def z9 {p n d:NN} (P:MP (Fin n) (ZM p))
  (ys:Fin d->Fin n->ZM p):ZM p :=
 eval 0 (z8 ys P)
lemma z113 {p n d:NN}
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree<=d)
  (x:Fin n->ZM p) (ys:Fin d->Fin n->ZM p) :
  eval x (z8 ys P)=z9 P ys:=by
 have h0:(z8 ys P).totalDegree=0:=by
  have hle:=z56 ys P;omega
 have hc:=totalDegree_eq_zero_iff_eq_C.mp h0;unfold z9;rw[hc,eval_C,eval_C]
lemma z40 {p n:NN}:∀ {d:NN} (i:Fin (d+1)) (y:Fin n->ZM p)
  (ys:Fin (d+1)->Fin n->ZM p) (P:MP (Fin n) (ZM p)),
  z8 (Function.update ys i y) P =z6 y (z8 (λ j:Fin d=>ys (i.succAbove j)) P)
 | 0,i,y,ys,P=>by
  have hi:i=0:=Fin.eq_zero i;subst hi;simp[z8]
 | d+1,i,y,ys,P=>by
  refine Fin.cases ?_ (λ i'=>?_) i
  .
   conv_lhs=>unfold z8
   rw[Function.update_self]
   have heq:(λ j:Fin (d+1)=>Function.update ys 0 y j.succ) =
     (λ j:Fin (d+1)=>ys ((0:Fin (d+2)).succAbove j)):=by
    ext j;simp
   rw[heq]
  .
   conv_lhs=>unfold z8
   have h0:Function.update ys i'.succ y 0=ys 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i').symm _ _
   rw[h0]
   have hsub:(λ j:Fin (d+1)=>Function.update ys i'.succ y j.succ) =
     Function.update (λ j:Fin (d+1)=>ys j.succ) i' y:=by
    ext j
    by_cases hji:j=i'
    . subst hji;simp
    . simp[Function.update_of_ne hji,Function.update_of_ne (λ h=>hji (Fin.succ_injective _ h))]
   rw[hsub,z40 i' y (λ j=>ys j.succ) P,z175];congr 1
   conv_rhs=>unfold z8
   dsimp only
   have h0':ys (i'.succ.succAbove 0)=ys 0 :=
    congrArg ys (Fin.succAbove_of_castSucc_lt i'.succ 0 (Fin.succ_pos i'))
   rw[h0'];congr 1;refine congrArg (λ f=>z8 f P) ?_;ext j;congr 1;exact (Fin.succ_succAbove_succ i' j).symm
lemma z77 {p n d:NN} {P:MP (Fin n) (ZM p)}
  (hdeg:P.totalDegree<=d) (ys:Fin d->Fin n->ZM p) (i:Fin d)
  (u v:Fin n->ZM p) :
  z9 P (Function.update ys i (u+v)) =z9 P (Function.update ys i u)+z9 P (Function.update ys i v):=by
 cases d with
 | zero=>exact Fin.elim0 i
 | succ m =>
  unfold z9;rw[z40,z40,z40,z195]
  have hQdeg:(z8 (λ j:Fin m=>ys (i.succAbove j)) P).totalDegree<=1:=by
   have hle:=z56 (λ j:Fin m=>ys (i.succAbove j)) P;omega
  have huv0:z6 u (z6 v (z8 (λ j:Fin m=>ys (i.succAbove j)) P))=0:=by
   by_cases h0:(z8 (λ j:Fin m=>ys (i.succAbove j)) P).totalDegree=0
   . rw[z13 _ h0,z6,z173,sub_self]
   .
    have hlt:=z26 v (Nat.pos_of_ne_zero h0)
    have h0':(z6 v (z8 (λ j:Fin m=>ys (i.succAbove j)) P)).totalDegree=0:=by
     omega
    exact z13 _ h0'
  rw[huv0,add_zero,map_add]
lemma z109 {p n d:NN} {P:MP (Fin n) (ZM p)}
  (ys:Fin d->Fin n->ZM p) (i:Fin d) :
  z9 P (Function.update ys i 0)=0:=by
 cases d with
 | zero=>exact Fin.elim0 i
 | succ m =>
  unfold z9;rw[z40,z190,map_zero]
lemma z159 {p n d:NN} [NeZero p] {P:MP (Fin n) (ZM p)}
  (hdeg:P.totalDegree<=d) (ys:Fin d->Fin n->ZM p) (i:Fin d)
  (c:ZM p) (u:Fin n->ZM p) :
  z9 P (Function.update ys i (c•u)) =c*z9 P (Function.update ys i u):=by
 have hc:c=(c.val:ZM p):=(ZMod.natCast_zmod_val c).symm;rw[hc]
 generalize c.val=m
 induction m with
 | zero =>
  simp[z109]
 | succ m ih =>
  have hsmul:((m+1:NN):ZM p)•u=((m:ZM p)•u)+u:=by
   ext j;simp[add_mul]
  rw[hsmul,z77 hdeg,ih];push_cast;ring
lemma z52 {p n d:NN} [NeZero p]
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree<=d)
  (ys:Fin d->Fin n->ZM p) :
  z9 P ys =∑ idx:Fin d->Fin n,z9 P (λ r=>psg (idx r) (1:ZM p))*∏ r:Fin d,ys r (idx r):=by
 suffices h:∀ (m:NN) (hm:m<=d) (ys:Fin d->Fin n->ZM p),z9 P ys =∑ idx:Fin m->Fin n,z9 P (λ r=>if hr:(r:NN) < m then psg (idx ⟨r,hr⟩) (1:ZM p) else ys r) *∏ r:Fin m,ys ⟨r,by omega⟩ (idx r) by
  have hd:=h d le_rfl ys;rw[hd];refine scg rfl λ idx _=>?_;congr 1;congr 1;ext r;simp[r.isLt]
 intro m
 induction m with
 | zero =>
  intro _ ys;rw[sum_unique];simp only[Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  have hfun:(λ r:Fin d=>if hr:(r:NN) < 0 then
    psg ((default:Fin 0->Fin n) ⟨r,hr⟩) (1:ZM p) else ys r)=ys :=
   funext λ r=>dif_neg (Nat.not_lt_zero _)
  rw[hfun]
 | succ m ih =>
  intro hm ys;rw[ih (by omega) ys];set i₀:Fin d:=⟨m,hm⟩
  have hexpand:∀ (idx:Fin m->Fin n),
    z9 P (λ r=>if hr:(r:NN) < m then psg (idx ⟨r,hr⟩) (1:ZM p) else ys r) =∑ a:Fin n,ys i₀ a *z9 P (Function.update (λ r=>if hr:(r:NN) < m then psg (idx ⟨r,hr⟩) (1:ZM p) else ys r) i₀ (psg a (1:ZM p))):=by
   intro idx;set w:Fin d->Fin n->ZM p :=λ r=>if hr:(r:NN) < m then psg (idx ⟨r,hr⟩) (1:ZM p) else ys r
   have hwi:w i₀=ys i₀:=by simp[w,i₀]
   have hvec:ys i₀=∑ a:Fin n,ys i₀ a•psg a (1:ZM p):=by
    ext j;rw[Finset.sum_apply];simp only[Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero];rw[Finset.sum_ite_eq]
    simp
   have hlin:∀ (s:Finset (Fin n)),
     z9 P (Function.update w i₀ (∑ a∈s,ys i₀ a•psg a (1:ZM p))) =∑ a∈s,ys i₀ a*z9 P (Function.update w i₀ (psg a (1:ZM p))):=by
    intro s
    induction s using cons_induction with
    | empty =>
     simp[z109]
    | cons a s ha ihs =>
     rw[sum_cons,sum_cons,z77 hdeg,z159 hdeg,ihs]
   have hw_upd:Function.update w i₀ (ys i₀)=w:=by
    rw[<- hwi,Function.update_eq_self]
   conv_lhs=>rw[<- hw_upd,hvec]
   exact hlin FU
  simp_rw[hexpand,sum_mul]
  let e:Fin n × (Fin m->Fin n) ≃ (Fin (m+1)->Fin n) :=
   Fin.snocEquiv (λ _:Fin (m+1)=>Fin n)
  rw[<- Fintype.sum_prod_type_right',<- sum_comp e];refine scg rfl λ ⟨a,idx⟩ _=>?_
  have hprod:∏ r:Fin (m+1),ys ⟨r,by omega⟩ (e (a,idx) r) =
    (∏ r:Fin m,ys ⟨r,by omega⟩ (idx r))*ys i₀ a:=by
   rw[Fin.prod_univ_castSucc];congr 1
   .
    refine prod_congr rfl λ r _=>?_
    have:e (a,idx) r.castSucc=idx r:=by simp[e]
    rw[this];rfl
   .
    have:e (a,idx) (Fin.last m)=a:=by simp[e]
    rw[this];rfl
  have hvec_eq :
    Function.update
     (λ r:Fin d=>if hr:(r:NN) < m then psg (idx ⟨r,hr⟩) (1:ZM p) else ys r)
     i₀ (psg a (1:ZM p)) =
    (λ r:Fin d=>if hr:(r:NN) < m+1 then psg (e (a,idx) ⟨r,hr⟩) (1:ZM p) else ys r):=by
   ext r j
   by_cases hrm:(r:NN) < m
   .
    have hrne:r≠i₀:=by intro h;rw[h] at hrm;exact lt_irrefl m hrm
    have hrm1:(r:NN) < m+1:=by omega
    simp only[Function.update_of_ne hrne,dif_pos hrm,dif_pos hrm1]
    have he_idx:e (a,idx) ⟨r,hrm1⟩=idx ⟨r,hrm⟩:=by
     have hcast:(⟨r,hrm1⟩:Fin (m+1))=(⟨r,hrm⟩:Fin m).castSucc:=rfl;rw[hcast];exact Fin.snoc_castSucc (α:=λ _=>Fin n) a idx ⟨r,hrm⟩
    rw[he_idx]
   .
    by_cases hreq:(r:NN)=m
    .
     have hri:r=i₀:=Fin.ext hreq;subst hri
     have hi0_lt:(i₀:NN) < m+1:=by simp[i₀]
     simp only[Function.update_self,dif_pos hi0_lt]
     have he_last:e (a,idx) ⟨i₀,hi0_lt⟩=a:=by
      have hlast:(⟨i₀,hi0_lt⟩:Fin (m+1))=Fin.last m:=Fin.ext hreq;rw[hlast];exact Fin.snoc_last (α:=λ _=>Fin n) a idx
     rw[he_last]
    .
     have hrne:r≠i₀:=by intro h;apply hreq;exact congrArg Fin.val h
     have hnot1:¬ (r:NN) < m+1:=by omega
     simp[Function.update_of_ne hrne,hrm,hnot1]
  rw[hvec_eq,hprod];ring
lemma z133 {p n d:NN} (m:Fin n →₀ NN)
  (hm:m.sum (λ _ e=>e)=d) (x:Fin n->ZM p) :
  z9 (mM m (1:ZM p)) (λ _:Fin d=>x) =(d.factorial:ZM p)*eval x (mM m 1):=by
 induction d generalizing m with
 | zero =>
  have hm0:m=0:=by
   ext i
   by_contra hi
   have h1:=Finset.single_le_sum (f:=λ j=>m j) (λ _ _=>zero_le _)
    (Finsupp.mem_support_iff.mpr hi)
   have h2:1<=m i:=Nat.one_le_iff_ne_zero.mpr hi;change m i<=m.sum (λ _ e=>e) at h1;omega
  subst hm0;simp[z9,z8]
 | succ d ih =>
  have hm_ne:m≠0:=by
   intro h0;rw[h0,Finsupp.sum_zero_index] at hm;omega
  obtain⟨j,hj⟩:=Finsupp.support_nonempty_iff.mpr hm_ne;have hmj_pos:1<=m j:=Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj);set m':Fin n →₀ NN:=m-Finsupp.single j 1
  have hm_eq:m=m'+Finsupp.single j 1:=by
   ext i
   by_cases hij:i=j
   . subst hij;simp[m'];omega
   . simp[m',Finsupp.single_eq_of_ne hij]
  have hm'_sum:m'.sum (λ _ e=>e)=d:=by
   have hs:=Finsupp.sum_add_index' (f:=m') (g:=Finsupp.single j 1)
    (h:=λ (_:Fin n) (e:NN)=>e) (λ _=>rfl) (λ _ _ _=>rfl)
   rw[<- hm_eq,hm] at hs;rw[Finsupp.sum_single_index rfl] at hs;omega
  have hmul:mM m (1:ZM p) =
    mM m' 1*mX j:=by
   rw[hm_eq,mX,MvPolynomial.monomial_mul,mul_one]
  have hstep:z6 x (mM m' (1:ZM p)*mX j) =
    mC (x j)*mM m' 1 +
    mC (x j)*z6 x (mM m' 1) +
    z6 x (mM m' 1)*mX j:=by
   simp only[z6,z34,z87];ring
  have hprod_iter:∀ (k:NN) (Q:MP (Fin n) (ZM p)),
    Q.totalDegree<=k ->
    eval 0 (z8 (λ _:Fin (k+1)=>x) (Q*mX j)) =((k+1:NN):ZM p)*x j *eval 0 (z8 (λ _:Fin k=>x) Q):=by
   intro k
   induction k with
   | zero =>
    intro Q hQle
    have hQ0:Q.totalDegree=0:=by omega
    have hQc:=totalDegree_eq_zero_iff_eq_C.mp hQ0;rw[hQc];simp[z8,z6,z34,z88,z87,mul_comm]
   | succ k ihk =>
    intro Q hQle
    have hstepQ:z6 x (Q*mX j) =
      mC (x j)*Q +
      mC (x j)*z6 x Q +
      z6 x Q*mX j:=by
     simp only[z6,z34,z87];ring
    have hiter:z8 (λ _:Fin (k+2)=>x) (Q*mX j) =
      z8 (λ _:Fin (k+1)=>x) (z6 x (Q*mX j)):=by
     simp only[z8,z125]
    rw[hiter,hstepQ,z118,z118,z126,z126]
    have hdeg_dQ:(z6 x Q).totalDegree < k+1:=by
     by_cases hQ0:Q.totalDegree=0
     .
      rw[z13 _ hQ0,totalDegree_zero];exact Nat.succ_pos k
     . exact (z26 x (Nat.pos_of_ne_zero hQ0)).trans_le hQle
    have hmid0:z8 (λ _:Fin (k+1)=>x) (z6 x Q)=0 :=
     z23 _ hdeg_dQ
    rw[hmid0,mul_zero,add_zero,map_add,map_mul,eval_C];rw[ihk (z6 x Q) (Nat.lt_succ_iff.mp hdeg_dQ)]
    have hshift_iter :
      z8 (λ _:Fin k=>x) (z6 x Q) =z8 (λ _:Fin (k+1)=>x) Q:=by
     simp only[z8,z125]
    rw[hshift_iter];push_cast;ring
  have hQdeg:(mM m' (1:ZM p)).totalDegree<=d :=
   (MvPolynomial.totalDegree_monomial_le m' 1).trans (le_of_eq hm'_sum)
  unfold z9;rw[hmul,hprod_iter d (mM m' 1) hQdeg];have hih:=ih m' hm'_sum;unfold z9 at hih;rw[hih,Nat.factorial_succ];simp only[map_mul,eval_X,Nat.cast_mul];ring
lemma z92 {p n d:NN} (hd:0 < d)
  (P:MP (Fin n) (ZM p)) (hdeg:P.totalDegree<=d) :
  ∃ W:MP (Fin n) (ZM p),W.totalDegree < d /\∀ x:Fin n->ZM p,z9 P (λ _:Fin d=>x) =(d.factorial:ZM p)*eval x P-eval x W:=by
 let W:MP (Fin n) (ZM p) :=
  mC (d.factorial:ZM p) *∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e) < d),mM m (P.coeff m)
 refine⟨W,?_,λ x=>?_⟩
 .
  refine (totalDegree_mul _ _).trans_lt ?_;simp only[totalDegree_C,zero_add];refine (totalDegree_finsetSum _ _).trans_lt ?_;rw[Finset.sup_lt_iff hd];intro m hm;exact (MvPolynomial.totalDegree_monomial_le m (P.coeff m)).trans_lt (mf.mp hm).2
 .
  have hP:P=∑ m∈P.support,mM m (P.coeff m):=P.as_sum
  have hsplit:P =
    (∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e)=d),mM m (P.coeff m)) +
    (∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e) < d),mM m (P.coeff m)):=by
   conv_lhs=>rw[hP]
   rw[<- sum_filter_add_sum_filter_not P.support (λ m=>m.sum (λ _ e=>e)=d)];congr 1;refine scg ?_ (λ _ _=>rfl);ext m;simp only[mf,and_congr_right_iff];intro hm;have hle:m.sum (λ _ e=>e)<=d:=(le_totalDegree hm).trans hdeg;omega
  have hpol_sum:∀ (s:Finset (Fin n →₀ NN)) (f:(Fin n →₀ NN)->MP (Fin n) (ZM p)),
    z9 (∑ m∈s,f m) (λ _:Fin d=>x) =∑ m∈s,z9 (f m) (λ _:Fin d=>x):=by
   intro s f
   induction s using cons_induction with
   | empty=>simp[z9,z214]
   | cons a s ha ih =>
    rw[sum_cons,sum_cons];unfold z9;rw[z118,map_add];exact congrArg (z9 (f a) (λ _=>x)+·) ih
  conv_lhs=>rw[hsplit]
  unfold z9;rw[z118,map_add];change z9 (∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e)=d),mM m (P.coeff m)) (λ _=>x) +z9 (∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e) < d),mM m (P.coeff m)) (λ _=>x)=_;rw[hpol_sum,hpol_sum]
  have hlt_zero:∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e) < d),
    z9 (mM m (P.coeff m)) (λ _:Fin d=>x)=0:=by
   refine sum_eq_zero λ m hm=>?_;unfold z9
   have hmd:(mM m (P.coeff m)).totalDegree < d :=
    (MvPolynomial.totalDegree_monomial_le m (P.coeff m)).trans_lt (mf.mp hm).2
   rw[z23 _ hmd,map_zero]
  rw[hlt_zero,add_zero]
  have heq_top:∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e)=d),
    z9 (mM m (P.coeff m)) (λ _:Fin d=>x) =
    (d.factorial:ZM p) *eval x (∑ m∈P.support.filter (λ m=>m.sum (λ _ e=>e)=d),mM m (P.coeff m)):=by
   rw[map_sum,mul_sum];refine scg rfl λ m hm=>?_
   have hmc:mM m (P.coeff m) =
     mC (P.coeff m)*mM m 1:=by
    rw[MvPolynomial.C_mul_monomial,mul_one]
   rw[hmc];unfold z9;rw[z126,map_mul,eval_C];change P.coeff m*z9 (mM m 1) (λ _:Fin d=>x)=_;rw[z133 m (mf.mp hm).2 x,map_mul,eval_C];ring
  rw[heq_top]
  conv_rhs=>rw[hsplit]
  simp only[W,map_add,map_mul,eval_C];ring
lemma z111 {p n d r:NN} (hp:p.Prime) (hd0:0 < d) (hdp:d < p)
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree<=d)
  (hdecomp:∃ (S:Fin r->Finset (Fin d)) (A:Fin r->(Fin d->Fin n->ZM p)->ZM p) (B:Fin r->(Fin d->Fin n->ZM p)->ZM p),(∀ k,(S k).Nonempty/\(S k)≠FU) /\(∀ k,∃ pA:MP (Fin n) (ZM p),pA.totalDegree<=(S k).card /\∀ x,A k (λ _=>x)=eval x pA) /\(∀ k,∃ pB:MP (Fin n) (ZM p),pB.totalDegree<=d-(S k).card /\∀ x,B k (λ _=>x)=eval x pB) /\∀ x:Fin n->ZM p,z9 P (λ _:Fin d=>x)=∑ k:Fin r,A k (λ _=>x)*B k (λ _=>x)) :
  HasRankAtMost P d (2*r+1):=by
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨S,A,B,hS,hA,hB,hsum⟩:=hdecomp;obtain⟨W,hWdeg,hW⟩:=z92 hd0 P hdeg
 choose pA hpAdeg hpAeq using hA
 choose pB hpBdeg hpBeq using hB
 have hfac_ne:(d.factorial:ZM p)≠0:=by
  intro h0;rw[ZMod.natCast_eq_zero_iff] at h0;have hle:p<=d:=(hp.dvd_factorial).mp h0;omega
 let Q:Fin (2*r+1)->MP (Fin n) (ZM p):=λ j =>
  if h1:(j:NN) < r then pA ⟨j,h1⟩
  else if h2:(j:NN) < 2*r then pB ⟨j-r,by omega⟩
  else W
 let G:(Fin (2*r+1)->ZM p)->ZM p:=λ v =>
  (d.factorial:ZM p)⁻¹ *((∑ k:Fin r,v ⟨k,by omega⟩*v ⟨r+k,by omega⟩)+v ⟨2*r,by omega⟩)
 refine⟨2*r+1,le_rfl,Q,G,?_,λ x=>?_⟩
 .
  intro j;dsimp[Q]
  split_ifs with h1 h2
  .
   have hlt:(S ⟨j,h1⟩).card < d:=by
    have hne:=(hS ⟨j,h1⟩).2;have hle:=card_le_univ (S ⟨j,h1⟩);rw[card_fin] at hle
    by_contra hge
    have heq:(S ⟨j,h1⟩).card=FC (Fin d):=by rw[card_fin];omega
    exact hne (Finset.eq_univ_of_card _ heq)
   exact (hpAdeg ⟨j,h1⟩).trans_lt hlt
  .
   have hpos:0 < (S ⟨j-r,by omega⟩).card:=cp.mpr (hS ⟨j-r,by omega⟩).1;exact (hpBdeg ⟨j-r,by omega⟩).trans_lt (by omega)
  . exact hWdeg
 .
  dsimp[G]
  have hsumQ:∑ k:Fin r,eval x (Q ⟨k,by omega⟩) *
     eval x (Q ⟨r+k,by omega⟩) =
    z9 P (λ _:Fin d=>x):=by
   rw[hsum x];refine scg rfl λ k _=>?_
   have h1:Q ⟨k,by omega⟩=pA k:=by simp[Q,k.isLt]
   have h2:Q ⟨r+k,by omega⟩=pB k:=by
    have hnot:¬ (r+(k:NN)) < r:=by omega
    have hlt:r+(k:NN) < 2*r:=by omega
    simp[Q,hnot,hlt]
   rw[h1,h2,hpAeq,hpBeq]
  have hW_Q:Q ⟨2*r,by omega⟩=W:=by
   dsimp[Q];rw[dif_neg (by omega),dif_neg (by omega)]
  rw[hsumQ,hW_Q,hW x,sub_add_cancel,<- mul_assoc,inv_mul_cancel₀ hfac_ne,one_mul]
lemma z83 {p n m:NN} [NeZero p]
  (T:(Fin (m+1)->Fin n->ZM p)->ZM p)
  (hlin:∀ (ys:Fin (m+1)->Fin n->ZM p) (u v:Fin n->ZM p),T (Function.update ys (Fin.last m) (u+v)) =T (Function.update ys (Fin.last m) u) +T (Function.update ys (Fin.last m) v)) :
  ((∑ ys:Fin (m+1)->Fin n->ZM p,eC p (T ys))/((p:CC)^((m+1)*n))).re =((FU.filter (λ ys':Fin m->Fin n->ZM p =>∀ v:Fin n->ZM p,T (Fin.snoc ys' v)=0)).card:RR) / ((p:RR)^(m*n)):=by
 let e:(Fin n->ZM p) × (Fin m->Fin n->ZM p) ≃ (Fin (m+1)->Fin n->ZM p) :=
  Fin.snocEquiv (λ _:Fin (m+1)=>Fin n->ZM p)
 have hinner:∀ ys':Fin m->Fin n->ZM p,
   ∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' v)) =if ∀ v:Fin n->ZM p,T (Fin.snoc ys' v)=0 then (p:CC)^n else 0:=by
  intro ys'
  split_ifs with hall
  . simp[hall,z31]
  .
   push Not at hall;obtain⟨v₀,hv₀⟩:=hall
   have hshift:eC p (T (Fin.snoc ys' v₀)) *
      (∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' v))) =
     ∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' v)):=by
    rw[mul_sum]
    calc
     ∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' v₀))*eC p (T (Fin.snoc ys' v))
      = ∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' (v+v₀))):=by
       refine scg rfl λ v _=>?_;rw[<- z37,add_comm];congr 1;have h1:=hlin (Fin.snoc ys' 0) v v₀
       have hu:Function.update (Fin.snoc (α:=λ _=>Fin n->ZM p) ys' 0) (Fin.last m) (v+v₀) =
         Fin.snoc ys' (v+v₀):=by
        ext i;refine Fin.lastCases (by simp) (λ j=>by simp[Fin.castSucc_ne_last]) i
       have hv1:Function.update (Fin.snoc (α:=λ _=>Fin n->ZM p) ys' 0) (Fin.last m) v =
         Fin.snoc ys' v:=by
        ext i;refine Fin.lastCases (by simp) (λ j=>by simp[Fin.castSucc_ne_last]) i
       have hv2:Function.update (Fin.snoc (α:=λ _=>Fin n->ZM p) ys' 0) (Fin.last m) v₀ =
         Fin.snoc ys' v₀:=by
        ext i;refine Fin.lastCases (by simp) (λ j=>by simp[Fin.castSucc_ne_last]) i
       simpa[hu,hv1,hv2] using h1.symm
     _ =∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' v)) :=sum_comp (Equiv.addRight v₀) (λ v=>eC p (T (Fin.snoc ys' v)))
   have hmul:(eC p (T (Fin.snoc ys' v₀))-1) *
     ∑ v:Fin n->ZM p,eC p (T (Fin.snoc ys' v))=0:=by
    linear_combination hshift
   exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (z85 hv₀))
 have hsum:∑ ys:Fin (m+1)->Fin n->ZM p,eC p (T ys) =
   ((FU.filter (λ ys':Fin m->Fin n->ZM p =>∀ v:Fin n->ZM p,T (Fin.snoc ys' v)=0)).card:CC)*(p:CC)^n:=by
  rw[<- sum_comp e,sum_prod_type_right];simp_rw[show ∀ ys' v,e (v,ys')=Fin.snoc ys' v from λ _ _=>rfl,hinner];rw[sum_ite,sum_const_zero,add_zero,scs,nsmul_eq_mul]
 have hp0:(p:CC)≠0:=ncn.mpr (NeZero.ne p)
 have hpow:(p:CC)^((m+1)*n)=(p:CC)^(m*n)*(p:CC)^n:=by
  rw[<- pow_add];congr 1;ring
 rw[hsum,hpow,mul_div_mul_right _ _ (pow_ne_zero n hp0)]
 have hcast:((FU.filter (λ ys':Fin m->Fin n->ZM p =>
   ∀ v:Fin n->ZM p,T (Fin.snoc ys' v)=0)).card:CC)/(p:CC)^(m*n) =
   Complex.ofReal (((FU.filter (λ ys':Fin m->Fin n->ZM p =>
   ∀ v:Fin n->ZM p,T (Fin.snoc ys' v)=0)).card:RR)/(p:RR)^(m*n)):=by
  push_cast;rfl
 rw[hcast,ofReal_re]
lemma z104 {Ω:Type*} [Fintype Ω] [Nonempty Ω]
  {m k:NN} (_hm:1<=m) (hk:1<=k) (f:Fin m->Ω->RR)
  (hbound:∀ j ω,|f j ω|<=1) (hmean:∀ j,∑ ω:Ω,f j ω=0) :
  (∑ x:Fin m->Ω,(∑ j:Fin m,f j (x j))^(2*k)) <=((FC Ω:RR)^m)*((m:RR)^k*(k:RR)^(2*k)):=by
 classical
 have hexp:∀ x:Fin m->Ω,
   (∑ j:Fin m,f j (x j))^(2*k) =∑ g:Fin (2*k)->Fin m,∏ r:Fin (2*k),f (g r) (x (g r)):=by
  intro x;rw[Fintype.sum_pow]
 simp_rw[hexp];rw[sum_comm]
 let T:Finset (Fin (2*k)->Fin m) :=
  FU.filter (λ g =>∀ j∈Finset.image g FU,2<=(FU.filter (λ r=>g r=j)).card)
 have hvanish:∀ g:Fin (2*k)->Fin m,g∉T ->
   ∑ x:Fin m->Ω,∏ r:Fin (2*k),f (g r) (x (g r))=0:=by
  intro g hg;simp only[T,mf,mu,true_and,not_forall] at hg;obtain⟨j₀,hj₀_img,hj₀_lt⟩:=hg;push Not at hj₀_lt;obtain⟨r₀,_,hr₀⟩:=mi.mp hj₀_img
  have hpos:1<=(FU.filter (λ r=>g r=j₀)).card :=
   cp.mpr ⟨r₀,mf.mpr ⟨mu _,hr₀⟩⟩
  have hcard1:(FU.filter (λ r=>g r=j₀)).card=1:=by omega
  have huniq:∀ r:Fin (2*k),g r=j₀->r=r₀:=by
   intro r hr
   have hpair:({r,r₀}:Finset (Fin (2*k)))⊆FU.filter (λ s=>g s=j₀):=by
    intro s hs;simp only[mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl
    . exact mf.mpr ⟨mu _,hr⟩
    . exact mf.mpr ⟨mu _,hr₀⟩
   by_contra hne
   have hc:=clc hpair;rw[Finset.card_pair hne] at hc;omega
  let e:Ω × ({j:Fin m // j≠j₀}->Ω) ≃ (Fin m->Ω) :=
   (Equiv.piSplitAt j₀ (λ _:Fin m=>Ω)).symm
  rw[<- sum_comp e,sum_prod_type_right];refine sum_eq_zero λ x' _=>?_;let a₀:Ω:=Classical.arbitrary Ω
  have hfactor:∀ a:Ω,
    ∏ r:Fin (2*k),f (g r) (e (a,x') (g r)) =f j₀ a*∏ r∈FU.erase r₀,f (g r) (e (a₀,x') (g r)):=by
   intro a;rw[<- Finset.mul_prod_erase _ _ (mu r₀)];congr 1
   . rw[hr₀];simp[e]
   .
    refine prod_congr rfl λ r hr=>?_;have hne:g r≠j₀:=λ h=>(me.mp hr).1 (huniq r h)
    have h1:e (a,x') (g r)=x' ⟨g r,hne⟩:=by simp[e,hne]
    have h2:e (a₀,x') (g r)=x' ⟨g r,hne⟩:=by simp[e,hne]
    rw[h1,h2]
  simp_rw[hfactor,<- sum_mul,hmean j₀,zero_mul]
 have hsum_T:∑ g:Fin (2*k)->Fin m,∑ x:Fin m->Ω,∏ r:Fin (2*k),f (g r) (x (g r)) =
   ∑ g∈T,∑ x:Fin m->Ω,∏ r:Fin (2*k),f (g r) (x (g r)):=by
  rw[<- sum_subset (subset_univ T)];intro g _ hg;exact hvanish g hg
 rw[hsum_T]
 have hterm_le:∀ g∈T,
   ∑ x:Fin m->Ω,∏ r:Fin (2*k),f (g r) (x (g r))<=(FC Ω:RR)^m:=by
  intro g _
  calc
   ∑ x:Fin m->Ω,∏ r:Fin (2*k),f (g r) (x (g r))
    <= ∑ _x:Fin m->Ω,(1:RR):=by
     refine sum_le_sum λ x _=>?_
     have habs:|∏ r:Fin (2*k),f (g r) (x (g r))|<=1:=by
      rw[Finset.abs_prod];exact Finset.prod_le_one (λ r _=>abs_nonneg _) (λ r _=>hbound _ _)
     exact le_of_abs_le habs
   _ =(FC Ω:RR)^m:=by simp
 have hT_card:T.card<=m^k*k^(2*k):=by
  let Φ:(Fin k->Fin m) × (Fin (2*k)->Fin k)->(Fin (2*k)->Fin m) :=
   λ vc r=>vc.1 (vc.2 r)
  have hsub:T⊆Finset.image Φ FU:=by
   intro g hg;have hge2:=(mf.mp hg).2;set s:Finset (Fin m):=Finset.image g FU
   have hs_card:s.card<=k:=by
    have hfib:=Finset.card_eq_sum_card_fiberwise (f:=g) (s:=FU) (t:=s)
     (λ r _=>mem_image_of_mem g (mu r))
    have h2:2*s.card<=∑ j∈s,(FU.filter (λ r=>g r=j)).card:=by
     calc
      2*s.card=∑ _j∈s,2:=by rw[scs,smul_eq_mul,mul_comm]
      _ <=∑ j∈s,(FU.filter (λ r=>g r=j)).card:=sum_le_sum hge2
    have huniv:(FU:Finset (Fin (2*k))).card=2*k:=by simp
    rw[huniv] at hfib;omega
   have hs_ne:s.Nonempty:=by
    refine⟨g ⟨0,by omega⟩,mem_image_of_mem g (mu _)⟩
   let e:Fin s.card ≃ s:=(equivFinOfCardEq (card_coe s)).symm;let a₀:Fin m:=hs_ne.choose
   let v:Fin k->Fin m:=λ i =>
    if hi:(i:NN) < s.card then (e ⟨i,hi⟩).val else a₀
   have hv_surj:∀ j∈s,∃ i:Fin k,v i=j:=by
    intro j hj;let idx:Fin s.card:=e.symm ⟨j,hj⟩;refine⟨⟨idx,lt_of_lt_of_le idx.isLt hs_card⟩,?_⟩;simp[v,idx.isLt,idx]
   have hc:∀ r:Fin (2*k),∃ i:Fin k,v i=g r :=
    λ r=>hv_surj (g r) (mem_image_of_mem g (mu r))
   choose c hceq using hc
   exact mi.mpr ⟨(v,c),mu _,funext hceq⟩
  calc
   T.card<=(Finset.image Φ FU).card:=clc hsub
   _ <=(FU:Finset ((Fin k->Fin m) × (Fin (2*k)->Fin k))).card:=Finset.card_image_le
   _ =m^k*k^(2*k):=by simp
 calc
  ∑ g∈T,∑ x:Fin m->Ω,∏ r:Fin (2*k),f (g r) (x (g r))
   <= ∑ _g∈T,(FC Ω:RR)^m:=sum_le_sum hterm_le
  _ =(T.card:RR)*(FC Ω:RR)^m:=by rw[scs,nsmul_eq_mul]
  _ <=((m^k*k^(2*k):NN):RR)*(FC Ω:RR)^m:=by
     gcongr
  _ =((FC Ω:RR)^m)*((m:RR)^k*(k:RR)^(2*k)):=by
     push_cast;ring
def vdot {p n:NN} (u v:Fin n->ZM p):ZM p :=∑ i:Fin n,u i*v i
lemma z43 {p n:NN} (u v w:Fin n->ZM p) :
  vdot u (v+w)=vdot u v+vdot u w:=by
 simp only[vdot,Pi.add_apply,mul_add,sum_add_distrib]
lemma z217 {p n:NN} (u v w:Fin n->ZM p) :
  vdot (u+v) w=vdot u w+vdot v w:=by
 simp only[vdot,Pi.add_apply,add_mul,sum_add_distrib]
lemma z169 {p n:NN} (u v:Fin n->ZM p) :
  vdot u (-v)=-vdot u v:=by
 simp only[vdot,Pi.neg_apply,mul_neg,sum_neg_distrib]
lemma z209 {p n:NN} (u v w:Fin n->ZM p) :
  vdot u (v-w)=vdot u v-vdot u w:=by
 rw[sub_eq_add_neg,z43,z169,<- sub_eq_add_neg]
lemma z210 {p n:NN} (c:ZM p) (u v:Fin n->ZM p) :
  vdot (c•u) v=c*vdot u v:=by
 simp only[vdot,Pi.smul_apply,smul_eq_mul,mul_assoc,<- mul_sum]
lemma z95 {p n:NN} (c:ZM p) (u v:Fin n->ZM p) :
  vdot u (c•v)=c*vdot u v:=by
 simp only[vdot,Pi.smul_apply,smul_eq_mul,mul_left_comm,<- mul_sum]
lemma z229 {p n:NN} (u v:Fin n->ZM p):vdot u v=vdot v u:=by
 simp only[vdot,mul_comm]
lemma z200 {p n:NN} [NeZero p] (u:Fin n->ZM p) :
  ∑ x:Fin n->ZM p,eC p (vdot u x)=if u=0 then (p:CC)^n else 0:=by
 split_ifs with hu
 .
  subst hu;simp[vdot,z31]
 .
  have hne:∃ j:Fin n,u j≠0:=by
   by_contra hall;push Not at hall;exact hu (funext hall)
  obtain⟨j,hj⟩:=hne
  have hshift:eC p (u j)*∑ x:Fin n->ZM p,eC p (vdot u x) =
    ∑ x:Fin n->ZM p,eC p (vdot u x):=by
   rw[mul_sum]
   calc
    ∑ x:Fin n->ZM p,eC p (u j)*eC p (vdot u x)
     = ∑ x:Fin n->ZM p,eC p (vdot u (x+psg j 1)):=by
      refine scg rfl λ x _=>?_;rw[z43,add_comm,<- z37];congr 2;simp[vdot,Pi.single_apply,Finset.sum_ite_eq']
    _ =∑ x:Fin n->ZM p,eC p (vdot u x) :=sum_comp (Equiv.addRight (psg j 1)) (λ x=>eC p (vdot u x))
  have hmul:(eC p (u j)-1)*∑ x:Fin n->ZM p,eC p (vdot u x)=0:=by
   linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (z85 hj))
noncomputable def z11 {p n:NN} [NeZero p] (f:(Fin n->ZM p)->CC) (γ:Fin n->ZM p):CC :=(∑ x:Fin n->ZM p,f x*star (eC p (vdot γ x)))/((p:CC)^n)
noncomputable def z33 {p n:NN} [NeZero p] (f g:(Fin n->ZM p)->CC) (x:Fin n->ZM p):CC :=(∑ y:Fin n->ZM p,f (x-y)*g y)/((p:CC)^n)
noncomputable def z115 {p n:NN} [NeZero p] (f g:(Fin n->ZM p)->CC):CC :=(∑ x:Fin n->ZM p,f x*star (g x))/((p:CC)^n)
lemma z79 {p n:NN} [NeZero p] (f g:(Fin n->ZM p)->CC) (γ:Fin n->ZM p) :
  z11 (z33 f g) γ=z11 f γ*z11 g γ:=by
 unfold z11 z33;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p));rw[div_mul_div_comm]
 have h1:(∑ x:Fin n->ZM p,(∑ y:Fin n->ZM p,f (x-y)*g y)/(p:CC)^n *
   star (eC p (vdot γ x)))/(p:CC)^n =
   (∑ x:Fin n->ZM p,∑ y:Fin n->ZM p,f (x-y)*g y*star (eC p (vdot γ x)))/((p:CC)^n*(p:CC)^n):=by
  simp_rw[div_mul_eq_mul_div,<- Finset.sum_div,sum_mul,div_div]
 rw[h1];congr 1;rw[sum_comm]
 calc
  ∑ y:Fin n->ZM p,∑ x:Fin n->ZM p,f (x-y)*g y*star (eC p (vdot γ x))
   = ∑ y:Fin n->ZM p,∑ z:Fin n->ZM p,f z*g y*star (eC p (vdot γ (z+y))):=by
    refine scg rfl λ y _=>?_;have h:=sum_comp (Equiv.addRight y) (λ x=>f (x-y)*g y*star (eC p (vdot γ x)));simpa using h.symm
  _ =∑ y:Fin n->ZM p,∑ z:Fin n->ZM p,(f z*star (eC p (vdot γ z)))*(g y*star (eC p (vdot γ y))):=by
    refine scg rfl λ y _=>scg rfl λ z _=>?_;rw[z43,z37,star_mul'];ring
  _ =(∑ z:Fin n->ZM p,f z*star (eC p (vdot γ z))) *(∑ y:Fin n->ZM p,g y*star (eC p (vdot γ y))):=by
    rw[sum_comm,sum_mul];simp_rw[mul_sum]
lemma z65 {p n:NN} [NeZero p] (f g:(Fin n->ZM p)->CC) :
  z115 f g=∑ γ:Fin n->ZM p,z11 f γ*star (z11 g γ):=by
 unfold z115 z11;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p));simp_rw[star_div₀,star_sum,star_mul',star_star,star_pow,RCLike.star_def,conj_natCast,div_mul_div_comm,<- Finset.sum_div]
 have hnum:∑ γ:Fin n->ZM p,
    (∑ x:Fin n->ZM p,f x*star (eC p (vdot γ x))) *
    (∑ y:Fin n->ZM p,eC p (vdot γ y)*star (g y)) =
   (∑ x:Fin n->ZM p,f x*star (g x))*(p:CC)^n:=by
  calc
   ∑ γ:Fin n->ZM p,(∑ x:Fin n->ZM p,f x*star (eC p (vdot γ x))) *(∑ y:Fin n->ZM p,eC p (vdot γ y)*star (g y))
    = ∑ γ:Fin n->ZM p,∑ x:Fin n->ZM p,∑ y:Fin n->ZM p,f x*star (g y)*eC p (vdot γ (y-x)):=by
     refine scg rfl λ γ _=>?_;rw[sum_mul];refine scg rfl λ x _=>?_;rw[mul_sum];refine scg rfl λ y _=>?_;rw[z209,z207];ring
   _ =∑ x:Fin n->ZM p,∑ y:Fin n->ZM p,f x*star (g y)*∑ γ:Fin n->ZM p,eC p (vdot (y-x) γ):=by
     rw[sum_comm];refine scg rfl λ x _=>?_;rw[sum_comm];refine scg rfl λ y _=>?_;rw[mul_sum];refine scg rfl λ γ _=>?_;rw[z229]
   _ =∑ x:Fin n->ZM p,∑ y:Fin n->ZM p,f x*star (g y)*(if y-x=0 then (p:CC)^n else 0):=by
     simp_rw[z200]
   _ =(∑ x:Fin n->ZM p,f x*star (g x))*(p:CC)^n:=by
     rw[sum_mul];refine scg rfl λ x _=>?_;simp_rw[sub_eq_zero,mul_ite,mul_zero];rw[Finset.sum_ite_eq']
     simp
 have hnum':∑ γ:Fin n->ZM p,
    (∑ x:Fin n->ZM p,f x*(starRingEnd CC) (eC p (vdot γ x))) *
    (∑ y:Fin n->ZM p,(starRingEnd CC) (g y)*eC p (vdot γ y)) =
   (∑ x:Fin n->ZM p,f x*(starRingEnd CC) (g x))*(p:CC)^n:=by
  have hcomm:∀ γ:Fin n->ZM p,
    (∑ y:Fin n->ZM p,(starRingEnd CC) (g y)*eC p (vdot γ y)) =
    (∑ y:Fin n->ZM p,eC p (vdot γ y)*(starRingEnd CC) (g y)) :=
   λ γ=>scg rfl λ y _=>mul_comm _ _
  simp_rw[hcomm];simpa[RCLike.star_def] using hnum
 rw[hnum',mul_div_mul_right _ _ hp0]
noncomputable def indC {p n:NN} (A:Finset (Fin n->ZM p)) (x:Fin n->ZM p):CC :=if x∈A then 1 else 0
noncomputable def muC {p n:NN} (T:Finset (Fin n->ZM p)) (x:Fin n->ZM p):CC :=if x∈T then ((p:CC)^n)/(T.card:CC) else 0
lemma z152 {p n:NN} [NeZero p] (T:Finset (Fin n->ZM p)) (γ:Fin n->ZM p) :
  z11 (muC T) γ=(∑ x∈T,star (eC p (vdot γ x)))/(T.card:CC):=by
 unfold z11 muC;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p));simp_rw[ite_mul,zero_mul,sum_ite_mem,univ_inter];simp_rw[div_mul_eq_mul_div,<- Finset.sum_div,<- mul_sum];rw[div_div,mul_comm (T.card:CC),<- div_div,mul_div_cancel_left₀ _ hp0]
lemma z132 {p n:NN} [NeZero p] (A:Finset (Fin n->ZM p)) :
  ∑ γ:Fin n->ZM p,‖z11 (indC A) γ‖ ^ 2=(A.card:RR)/((p:RR)^n):=by
 have h:=congrArg Complex.re (z65 (indC A) (indC A))
 have hlhs:(z115 (indC A) (indC A)).re=(A.card:RR)/((p:RR)^n):=by
  unfold z115 indC
  have hsum:∑ x:Fin n->ZM p,(if x∈A then (1:CC) else 0)*star (if x∈A then (1:CC) else 0) =
    (A.card:CC):=by
   have hterm:∀ x:Fin n->ZM p,
     (if x∈A then (1:CC) else 0)*star (if x∈A then (1:CC) else 0)=if x∈A then 1 else 0:=by
    intro x;split_ifs <;> simp
   simp_rw[hterm,Finset.sum_boole,Finset.filter_mem_eq_inter,univ_inter]
  rw[hsum]
  have hcast:(A.card:CC)/((p:CC)^n)=Complex.ofReal ((A.card:RR)/((p:RR)^n)):=by
   push_cast;rfl
  rw[hcast,ofReal_re]
 have hrhs:(∑ γ:Fin n->ZM p,z11 (indC A) γ*star (z11 (indC A) γ)).re =
   ∑ γ:Fin n->ZM p,‖z11 (indC A) γ‖ ^ 2:=by
  rw[re_sum];refine scg rfl λ γ _=>?_;rw[RCLike.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,ofReal_re]
 linarith
lemma z134 {p n:NN} [NeZero p] (A:Finset (Fin n->ZM p))
  (γ:Fin n->ZM p):‖z11 (indC A) γ‖<=1:=by
 unfold z11 indC;rw[norm_div,norm_pow,norm_natCast];have hp:(0:RR) < (p:RR)^n:=pow_pos (ncp.mpr (NeZero.pos p)) n;rw[div_le_one hp]
 calc
  ‖∑ x:Fin n->ZM p,(if x∈A then (1:CC) else 0)*star (eC p (vdot γ x))‖
   <= ∑ x:Fin n->ZM p,‖(if x∈A then (1:CC) else 0)*star (eC p (vdot γ x))‖ :=norm_sum_le _ _
  _ <=∑ _x:Fin n->ZM p,(1:RR):=by
    refine sum_le_sum λ x _=>?_
    split_ifs
    . simp[z44]
    . simp
  _ =(p:RR)^n:=by simp
def z204 {p n:NN} (W:SM (ZM p) (Fin n->ZM p)) :
  SM (ZM p) (Fin n->ZM p) where
 carrier:={v | ∀ w∈W,vdot w v=0}
 add_mem' {x y} hx hy w hw:=by rw[z43,hx w hw,hy w hw,add_zero]
 zero_mem' w _:=by simp[vdot]
 smul_mem' c x hx w hw:=by rw[z95,hx w hw,mul_zero]
open Classical in
lemma z151 {p n:NN} (hp:p.Prime)
  (V:SM (ZM p) (Fin n->ZM p))
  (Vf:Finset (Fin n->ZM p)) (hVf:∀ x,x∈Vf<->x∈V) (γ:Fin n->ZM p) :
  let _:NeZero p:=⟨hp.ne_zero⟩
  z11 (muC Vf) γ =if ∀ v∈V,vdot γ v=0 then 1 else 0:=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only;rw[z152];have hVne:Vf.Nonempty:=⟨0,(hVf 0).mpr V.zero_mem⟩;have hVcard_ne:(Vf.card:CC)≠0:=ncn.mpr (cp.mpr hVne).ne'
 split_ifs with horth
 .
  have h1:∑ x∈Vf,star (eC p (vdot γ x))=(Vf.card:CC):=by
   have hterm:∀ x∈Vf,star (eC p (vdot γ x))=1:=λ x hx=>by
    rw[horth x ((hVf x).mp hx),z31,star_one]
   rw[scg rfl hterm,scs,nsmul_eq_mul,mul_one]
  rw[h1,div_self hVcard_ne]
 .
  push Not at horth;obtain⟨v₀,hv₀V,hv₀⟩:=horth
  have hshift:star (eC p (vdot γ v₀))*∑ x∈Vf,star (eC p (vdot γ x)) =
    ∑ x∈Vf,star (eC p (vdot γ x)):=by
   rw[mul_sum];refine Finset.sum_bij (λ x _=>x+v₀) ?_ ?_ ?_ ?_
   .
    intro x hx;exact (hVf _).mpr (V.add_mem ((hVf x).mp hx) hv₀V)
   . intro x₁ _ x₂ _ h;exact add_right_cancel h
   .
    intro y hy
    exact⟨y-v₀,(hVf _).mpr (V.sub_mem ((hVf y).mp hy) hv₀V),sub_add_cancel y v₀⟩
   .
    intro x _;rw[z43,z37,star_mul',mul_comm]
  have hmul:(star (eC p (vdot γ v₀))-1)*∑ x∈Vf,star (eC p (vdot γ x))=0:=by
   linear_combination hshift
  have hne1:star (eC p (vdot γ v₀))≠1:=by
   rw[<- z108];exact z85 (neg_ne_zero.mpr hv₀)
  have hsum0:∑ x∈Vf,star (eC p (vdot γ x))=0 :=
   (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  rw[hsum0,zero_div]
lemma z119 {p n:NN} (hp:p.Prime) (W:SM (ZM p) (Fin n->ZM p)) :
  let _:Fact p.Prime:=⟨hp⟩
  FR (ZM p) (z204 W)+FR (ZM p) W=n:=by
 let _:Fact p.Prime:=⟨hp⟩
 let L:(Fin n->ZM p) →ₗ[ZM p] Module.Dual (ZM p) W :=
  {
   toFun:=λ v =>
    {
     toFun:=λ w=>vdot w.1 v
     map_add':=λ w₁ w₂=>z217 w₁.1 w₂.1 v
     map_smul':=λ c w=>by simp[z210] }
   map_add':=λ v₁ v₂=>by ext w;exact z43 w.1 v₁ v₂
   map_smul':=λ c v=>by ext w;simp[z95] }
 have hker:LinearMap.ker L=z204 W:=by
  ext v;simp only[LinearMap.mem_ker,z204,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,Set.mem_ofPred_eq,LinearMap.ext_iff,LinearMap.zero_apply,L]
  exact⟨λ h w hw=>h ⟨w,hw⟩,λ h ⟨w,hw⟩=>h w hw⟩
 have hsurj:Function.Surjective L:=by
  intro φ;obtain⟨ψ,hψ⟩:=LinearMap.exists_extend φ;refine⟨λ i=>ψ (psg i 1),?_⟩;ext ⟨w,hw⟩;change vdot w (λ i=>ψ (psg i 1))=φ ⟨w,hw⟩
  have hw_exp:w=∑ i:Fin n,w i•psg i (1:ZM p):=by
   ext j;rw[Finset.sum_apply];simp only[Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero];rw[Finset.sum_ite_eq]
   simp
  have hcomp:ψ w=φ ⟨w,hw⟩:=by
   have:=LinearMap.ext_iff.mp hψ ⟨w,hw⟩
   simpa using this
  rw[<- hcomp]
  conv_rhs=>rw[hw_exp]
  rw[map_sum];simp only[map_smul,smul_eq_mul,vdot]
 have hrn:=LinearMap.finrank_range_add_finrank_ker L;rw[LinearMap.range_eq_top.mpr hsurj,finrank_top,hker,Subspace.dual_finrank_eq,Module.finrank_fin_fun] at hrn;omega
lemma z64 {p n r:NN} (hp:p.Prime)
  (γ:Fin r->Fin n->ZM p)
  (hli:let _:Fact p.Prime:=⟨hp⟩;LinearIndependent (ZM p) γ) :
  Function.Surjective (λ x:Fin n->ZM p=>λ j:Fin r=>vdot (γ j) x):=by
 let _:Fact p.Prime:=⟨hp⟩
 let L:(Fin n->ZM p) →ₗ[ZM p] (Fin r->ZM p) :=
  {
   toFun:=λ x j=>vdot (γ j) x
   map_add':=λ x y=>funext λ j=>z43 (γ j) x y
   map_smul':=λ c x=>funext λ j=>by simp[z95] }
 have hrange_orth:z204 (LinearMap.range L)=⊥:=by
  rw[Submodule.eq_bot_iff];intro y hy
  have hzero:∑ j:Fin r,y j•γ j=0:=by
   ext i;rw[Finset.sum_apply];have h1:=hy (L (psg i 1)) ⟨psg i 1,rfl⟩
   have hv:vdot (L (psg i 1)) y=∑ j:Fin r,y j*γ j i:=by
    simp only[vdot,L,LinearMap.coe_mk,AddHom.coe_mk];refine scg rfl λ j _=>?_;simp only[Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mu,ite_true,mul_comm]
   rw[hv] at h1;simpa[smul_eq_mul] using h1
  have hall:=Fintype.linearIndependent_iff.mp hli y hzero;exact funext hall
 have hfr:=z119 hp (LinearMap.range L);dsimp only at hfr;rw[hrange_orth,finrank_bot,zero_add] at hfr
 have htop:LinearMap.range L=⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw[hfr,Module.finrank_fin_fun])
 exact LinearMap.range_eq_top.mp htop
lemma z68 {α:Type*} (S:Finset α) (hS:S.Nonempty) (s:NN) (h:α->RR) :
  ((∑ x∈S,h x)/(S.card:RR))^(2*s) <=(∑ x∈S,(h x)^(2*s))/(S.card:RR):=by
 have hcard_pos:(0:RR) < (S.card:RR):=ncp.mpr (cp.mpr hS)
 have hconv:ConvexOn RR Set.univ (λ t:RR=>t^(2*s)):=by
  have heven:Even (2*s):=⟨s,by ring⟩;exact heven.convexOn_pow
 have hj:=hconv.map_sum_le (t:=S) (w:=λ _=>(1:RR)/(S.card:RR)) (p:=h)
  (λ _ _=>by positivity)
  (by rw[scs,nsmul_eq_mul];field_simp[hcard_pos.ne'])
  (λ _ _=>Set.mem_univ _)
 simp only[smul_eq_mul,<- mul_sum] at hj
 have h1:1/(S.card:RR)*∑ i∈S,h i=(∑ i∈S,h i)/(S.card:RR):=by ring
 have h2:1/(S.card:RR)*∑ i∈S,h i^(2*s)=(∑ i∈S,h i^(2*s))/(S.card:RR):=by ring
 rwa[h1,h2] at hj
lemma z194 (a b:RR) (s:NN) :
  (a+b)^(2*s)<=(2:RR)^(2*s)*(a^(2*s)+b^(2*s)):=by
 have hconv:ConvexOn RR Set.univ (λ t:RR=>t^(2*s)) :=
  (even_two_mul s).convexOn_pow
 have h:=hconv.2 (Set.mem_univ a) (Set.mem_univ b)
  (by norm_num:(0:RR)<=1/2) (by norm_num:(0:RR)<=1/2) (by norm_num)
 simp only[smul_eq_mul] at h
 have hlhs:((1/2:RR)*a+(1/2:RR)*b)^(2*s)=(a+b)^(2*s)/(2:RR)^(2*s):=by
  rw[<- mul_add,mul_pow,one_div,inv_pow,div_eq_mul_inv,mul_comm]
 rw[hlhs] at h
 have h2pos:(0:RR) < (2:RR)^(2*s):=by positivity
 have hle:(a+b)^(2*s)<=((1/2:RR)*a^(2*s)+(1/2:RR)*b^(2*s))*(2:RR)^(2*s) :=
  (div_le_iff₀ h2pos).mp h
 have hnn:0<=a^(2*s)+b^(2*s) :=
  add_nonneg ((even_two_mul s).pow_nonneg a) ((even_two_mul s).pow_nonneg b)
 nlinarith
lemma z203 {p n:NN} (hp:p.Prime)
  (A:Finset (Fin n->ZM p)) (hAne:A.Nonempty)
  (f:(Fin n->ZM p)->RR) (hf0:∀ x,0<=f x) (hf1:∀ x,f x<=1)
  {r:NN} (hr:1<=r) {ε:RR} (hε:0 < ε) :
  let _:NeZero p:=⟨hp.ne_zero⟩;let m:NN:=max 1 (Nat.ceil (16*(r:RR)^2/ε^2));let conv:(Fin n->ZM p)->RR:=λ x=>(∑ a∈A,f (x-a))/(A.card:RR)
  ∃ T:Finset (Fin n->ZM p),T.Nonempty /\((1/2:RR)*((A.card:RR)/(p:RR)^n)^m*(p:RR)^n<=(T.card:RR)) /\∀ t∈T,(∑ x:Fin n->ZM p,(conv (x-t)-conv x)^(2*r))/((p:RR)^n) <=ε^(2*r):=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;set m:NN:=max 1 (Nat.ceil (16*(r:RR)^2/ε^2));set conv:(Fin n->ZM p)->RR:=λ x=>(∑ a∈A,f (x-a))/(A.card:RR);have hm1:1<=m:=le_max_left _ _
 have hm_ge:16*(r:RR)^2/ε^2<=(m:RR):=by
  have hmax:Nat.ceil (16*(r:RR)^2/ε^2)<=m:=le_max_right 1 _;exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hmax)
 have hp_pos:(0:RR) < (p:RR)^n:=pow_pos (ncp.mpr hp.pos) n;have hA_pos:(0:RR) < (A.card:RR):=ncp.mpr (cp.mpr hAne)
 have hm_pos:(0:RR) < (m:RR):=by exact_mod_cast Nat.pos_of_ne_zero (by omega)
 let _:Nonempty {a // a∈A}:=⟨⟨hAne.choose,hAne.choose_spec⟩⟩
 have hpoint:∀ x:Fin n->ZM p,
   (∑ as:Fin m->{a // a∈A},((∑ j:Fin m,f (x-(as j).val))/(m:RR)-conv x)^(2*r)) <=((A.card:RR)^m)*(ε/4)^(2*r):=by
  intro x;let g:Fin m->{a // a∈A}->RR:=λ _ a=>f (x-a.val)-conv x
  have hg_bound:∀ j a,|g j a|<=1:=by
   intro j a;have hconv0:0<=conv x:=div_nonneg (Finset.sum_nonneg λ b _=>hf0 _) hA_pos.le
   have hconv1:conv x<=1:=by
    rw[div_le_one hA_pos]
    calc
     ∑ b∈A,f (x-b)<=∑ _b∈A,(1:RR):=sum_le_sum λ b _=>hf1 _
     _ =(A.card:RR):=by simp
   rw[abs_le];constructor <;> linarith [hf0 (x-a.val),hf1 (x-a.val)]
  have hg_mean:∀ j,∑ a:{a // a∈A},g j a=0:=by
   intro j;simp only[g,sum_sub_distrib,scs,card_univ,card_coe,nsmul_eq_mul]
   have hsum_eq:∑ a:{a // a∈A},f (x-a.val)=∑ a∈A,f (x-a) :=
    Finset.sum_coe_sort A (λ a=>f (x-a))
   rw[hsum_eq];dsimp[conv]
   field_simp[hA_pos.ne']
   ring
  have hmom:=z104 hm1 hr g hg_bound hg_mean;rw[card_coe] at hmom
  have hrewrite:∀ as:Fin m->{a // a∈A},
    ((∑ j:Fin m,f (x-(as j).val))/(m:RR)-conv x)^(2*r) =(∑ j:Fin m,g j (as j))^(2*r)/((m:RR)^(2*r)):=by
   intro as
   have hsub:(∑ j:Fin m,f (x-(as j).val))/(m:RR)-conv x =
     (∑ j:Fin m,g j (as j))/(m:RR):=by
    simp only[g,sum_sub_distrib,scs,card_univ,card_fin,nsmul_eq_mul]
    field_simp[hm_pos.ne']
   rw[hsub,div_pow]
  simp_rw[hrewrite,<- Finset.sum_div];rw[div_le_iff₀ (pow_pos hm_pos _)]
  have hrat:(m:RR)^r*(r:RR)^(2*r)<=(ε/4)^(2*r)*(m:RR)^(2*r):=by
   have hbase:(r:RR)^2<=(ε/4)^2*(m:RR):=by
    have h1:16*(r:RR)^2<=(m:RR)*ε^2:=(div_le_iff₀ (pow_pos hε 2)).mp hm_ge;nlinarith
   have hpow:=pow_le_pow_left₀ (sq_nonneg (r:RR)) hbase r
   calc
    (m:RR)^r*(r:RR)^(2*r)
     = (m:RR)^r*((r:RR)^2)^r:=by rw[<- pow_mul]
    _ <=(m:RR)^r*((ε/4)^2*(m:RR))^r:=mul_le_mul_of_nonneg_left hpow (by positivity)
    _ =(ε/4)^(2*r)*(m:RR)^(2*r):=by
      rw[mul_pow,<- pow_mul]
      have hm2:(m:RR)^r*(m:RR)^r=(m:RR)^(2*r):=by rw[<- pow_add,two_mul]
      calc
       (m:RR)^r*((ε/4)^(2*r)*(m:RR)^r)
        = (ε/4)^(2*r)*((m:RR)^r*(m:RR)^r):=by ring
       _ =(ε/4)^(2*r)*(m:RR)^(2*r):=by rw[hm2]
  calc
   ∑ as:Fin m->{a // a∈A},(∑ j:Fin m,g j (as j))^(2*r)
    <= (A.card:RR)^m*((m:RR)^r*(r:RR)^(2*r)):=hmom
   _ <=(A.card:RR)^m*((ε/4)^(2*r)*(m:RR)^(2*r)) :=mul_le_mul_of_nonneg_left hrat (by positivity)
   _ =(A.card:RR)^m*(ε/4)^(2*r)*(m:RR)^(2*r):=by ring
 let E:(Fin m->{a // a∈A})->RR:=λ as =>
  (∑ x:Fin n->ZM p,((∑ j:Fin m,f (x-(as j).val))/(m:RR)-conv x)^(2*r)) / ((p:RR)^n)
 have hE_nonneg:∀ as,0<=E as:=λ as =>
  div_nonneg (Finset.sum_nonneg λ x _=>(even_two_mul r).pow_nonneg _) hp_pos.le
 have hE_avg:∑ as:Fin m->{a // a∈A},E as<=((A.card:RR)^m)*(ε/4)^(2*r):=by
  simp only[E,<- Finset.sum_div];rw[div_le_iff₀ hp_pos,sum_comm]
  calc
   ∑ x:Fin n->ZM p,∑ as:Fin m->{a // a∈A},((∑ j:Fin m,f (x-(as j).val))/(m:RR)-conv x)^(2*r)
    <= ∑ _x:Fin n->ZM p,((A.card:RR)^m)*(ε/4)^(2*r) :=sum_le_sum λ x _=>hpoint x
   _ =((A.card:RR)^m)*(ε/4)^(2*r)*(p:RR)^n:=by
     rw[scs,card_univ,Fintype.card_pi_const,ZMod.card,nsmul_eq_mul];push_cast;ring
 let Good:Finset (Fin m->{a // a∈A}) :=
  FU.filter (λ as=>E as<=2*(ε/4)^(2*r))
 have hGood_card:(1/2:RR)*(A.card:RR)^m<=(Good.card:RR):=by
  let Bad:Finset (Fin m->{a // a∈A}):=FU.filter (λ as=>¬ (E as<=2*(ε/4)^(2*r)))
  have hBad_le:(Bad.card:RR)*(2*(ε/4)^(2*r))<=∑ as:Fin m->{a // a∈A},E as:=by
   calc
    (Bad.card:RR)*(2*(ε/4)^(2*r))
     = ∑ _as∈Bad,(2*(ε/4)^(2*r)):=by rw[scs,nsmul_eq_mul]
    _ <=∑ as∈Bad,E as:=by
      refine sum_le_sum λ as has=>?_;have hlt:=(mf.mp has).2;push Not at hlt;exact hlt.le
    _ <=∑ as:Fin m->{a // a∈A},E as :=sum_le_univ_sum_of_nonneg hE_nonneg
  have hε4:0 < (ε/4)^(2*r):=by positivity
  have hBad_half:(Bad.card:RR)<=(1/2:RR)*(A.card:RR)^m:=by
   nlinarith [hBad_le,hE_avg]
  have htot:Good.card+Bad.card=A.card^m:=by
   have hdisj:Disjoint Good Bad:=Finset.disjoint_filter.mpr (λ _ _ h1 h2=>h2 h1)
   have hunion:Good ∪ Bad=FU:=by
    ext as;simp only[Good,Bad,mem_union,mf,mu,true_and];exact iff_true_intro (em _)
   rw[<- Finset.card_union_of_disjoint hdisj,hunion,card_univ,Fintype.card_pi_const,card_coe]
  have htot_r:(Good.card:RR)+(Bad.card:RR)=(A.card:RR)^m:=by exact_mod_cast htot
  linarith
 let π:(Fin m->{a // a∈A})->(Fin (m-1)->Fin n->ZM p) :=
  λ as j=>(as ⟨j+1,by omega⟩).val-(as ⟨0,by omega⟩).val
 have hpig:∃ d₀:Fin (m-1)->Fin n->ZM p,
   ((Good.card:RR)/((p:RR)^((m-1)*n))) <=((Good.filter (λ as=>π as=d₀)).card:RR):=by
  have hsum_fib:∑ d:Fin (m-1)->Fin n->ZM p,((Good.filter (λ as=>π as=d)).card:RR) =
    (Good.card:RR):=by
   exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f:=π) (s:=Good) (t:=FU) (λ _ _=>mu _)).symm
  have hcard_d:(FC (Fin (m-1)->Fin n->ZM p):RR)=(p:RR)^((m-1)*n):=by
   simp[card_pi,ZMod.card,pow_mul,mul_comm]
  have hpos_d:(0:RR) < (p:RR)^((m-1)*n):=pow_pos (ncp.mpr hp.pos) _
  by_contra hall
  push Not at hall
  have hlt:∑ d:Fin (m-1)->Fin n->ZM p,((Good.filter (λ as=>π as=d)).card:RR) <
    ∑ _d:Fin (m-1)->Fin n->ZM p,((Good.card:RR)/((p:RR)^((m-1)*n))) :=
   sum_lt_sum_of_nonempty univ_nonempty (λ d _=>hall d)
  rw[scs,card_univ,nsmul_eq_mul,hcard_d,mul_div_cancel₀ _ hpos_d.ne',hsum_fib] at hlt;exact lt_irrefl _ hlt
 obtain⟨d₀,hd₀⟩:=hpig;set F:=Good.filter (λ as=>π as=d₀)
 have hF_lb:(1/2:RR)*((A.card:RR)/(p:RR)^n)^m*(p:RR)^n<=(F.card:RR):=by
  have hpow_eq:((A.card:RR)/(p:RR)^n)^m*(p:RR)^n =
    (A.card:RR)^m/(p:RR)^((m-1)*n):=by
   rw[div_pow,<- pow_mul]
   have hmn:n*m=(m-1)*n+n:=by
    rw[mul_comm,<- Nat.add_one_mul,Nat.sub_add_cancel hm1]
   rw[hmn,pow_add]
   have hpm:(0:RR) < (p:RR)^((m-1)*n) :=
    pow_pos (ncp.mpr hp.pos) ((m-1)*n)
   field_simp[hp_pos.ne',hpm.ne']
  rw[mul_assoc,hpow_eq];have hpos_d:(0:RR) < (p:RR)^((m-1)*n):=pow_pos (ncp.mpr hp.pos) _
  calc
   (1/2:RR)*((A.card:RR)^m/(p:RR)^((m-1)*n))
    = ((1/2:RR)*(A.card:RR)^m)/(p:RR)^((m-1)*n):=by ring
   _ <=(Good.card:RR)/(p:RR)^((m-1)*n) :=div_le_div_of_nonneg_right hGood_card hpos_d.le
   _ <=(F.card:RR):=hd₀
 have hF_ne:F.Nonempty:=by
  rw[nonempty_iff_ne_empty];intro hempty
  have h0:(F.card:RR)=0:=by simp[hempty]
  have hpos:0 < (1/2:RR)*((A.card:RR)/(p:RR)^n)^m*(p:RR)^n:=by positivity
  linarith
 let proj0:(Fin m->{a // a∈A})->(Fin n->ZM p):=λ as=>(as ⟨0,by omega⟩).val
 have hproj_inj:Set.InjOn proj0 (F:Set (Fin m->{a // a∈A})):=by
  intro a₁ ha₁ a₂ ha₂ heq;have hπ1:π a₁=d₀:=(mf.mp ha₁).2;have hπ2:π a₂=d₀:=(mf.mp ha₂).2;funext j;apply Subtype.ext
  by_cases hj0:(j:NN)=0
  .
   have hj:j=⟨0,by omega⟩:=Fin.ext hj0;rw[hj];exact heq
  .
   have h1:=congrFun hπ1 ⟨j-1,by omega⟩;have h2:=congrFun hπ2 ⟨j-1,by omega⟩;have hidx:(⟨(j:NN)-1+1,by omega⟩:Fin m)=j:=Fin.ext (by dsimp;omega);simp only[π,hidx] at h1 h2
   have hsub:(a₁ j).val-(a₁ ⟨0,by omega⟩).val=(a₂ j).val-(a₂ ⟨0,by omega⟩).val :=
    h1.trans h2.symm
   have heq0:(a₁ ⟨0,by omega⟩).val=(a₂ ⟨0,by omega⟩).val:=heq;rw[heq0] at hsub;exact sub_left_inj.mp hsub
 set X:Finset (Fin n->ZM p):=F.image proj0;have hX_card:X.card=F.card:=Finset.card_image_of_injOn hproj_inj;have hX_ne:X.Nonempty:=hF_ne.image proj0;let x₀:Fin n->ZM p:=hX_ne.choose;have hx₀:x₀∈X:=hX_ne.choose_spec;set T:Finset (Fin n->ZM p):=X.image (λ x=>x-x₀)
 have hT_card:T.card=X.card :=
  card_image_of_injective X (λ a b h=>sub_left_inj.mp h)
 let g:(Fin n->ZM p)->RR:=λ y =>
  (f y+∑ j:Fin (m-1),f (y-d₀ j))/(m:RR)
 have hX_good:∀ a∈X,
   (∑ y:Fin n->ZM p,(g (y-a)-conv y)^(2*r))/((p:RR)^n) <=2*(ε/4)^(2*r):=by
  intro a ha;obtain⟨as,hasF,has0⟩:=mi.mp ha;have hasGood:E as<=2*(ε/4)^(2*r):=(mf.mp (mf.mp hasF).1).2;have hasπ:π as=d₀:=(mf.mp hasF).2
  have hgeq:∀ y:Fin n->ZM p,g (y-a)=(∑ j:Fin m,f (y-(as j).val))/(m:RR):=by
   intro y;dsimp[g];congr 1;let j0:Fin m:=⟨0,by omega⟩;rw[<- add_sum_erase FU (λ j:Fin m=>f (y-(as j).val)) (mu j0)];congr 1
   .
    have h0:(as j0).val=a:=has0;rw[h0]
   .
    refine Finset.sum_bij (λ (j:Fin (m-1)) _=>(⟨(j:NN)+1,by omega⟩:Fin m))
     ?_ ?_ ?_ ?_
    .
     intro j _;refine me.mpr ⟨?_,mu _⟩;intro h;have:=congrArg Fin.val h;dsimp[j0] at this;omega
    .
     intro j₁ _ j₂ _ h
     have:=congrArg Fin.val h;dsimp at this;exact Fin.ext (by omega)
    .
     intro j hj;have hne:(j:NN)≠0:=λ h=>(me.mp hj).1 (Fin.ext h)
     exact⟨⟨(j:NN)-1,by omega⟩,mu _,Fin.ext (by dsimp;omega)⟩
    .
     intro j _;have hπj:=congrFun hasπ j;dsimp[π] at hπj
     have hval:(as ⟨(j:NN)+1,by omega⟩).val=a+d₀ j:=by
      have ha0:(as ⟨0,by omega⟩).val=a:=has0;rw[ha0] at hπj;exact eq_add_of_sub_eq' hπj
     rw[hval,sub_sub,add_comm a]
  simpa only [E,hgeq] using hasGood
 refine⟨T,hX_ne.image _,by rw[hT_card,hX_card];exact hF_lb,λ t ht=>?_⟩;obtain⟨x,hxX,rfl⟩:=mi.mp ht
 have hbound_y:∀ y:Fin n->ZM p,
   (conv (y-(x-x₀))-conv y)^(2*r) <=(2:RR)^(2*r)*((conv (y-(x-x₀))-g (y-x))^(2*r)+(g (y-x)-conv y)^(2*r)):=by
  intro y
  have hsplit:conv (y-(x-x₀))-conv y=(conv (y-(x-x₀))-g (y-x))+(g (y-x)-conv y):=by
   ring
  rw[hsplit];exact z194 _ _ r
 have hshift_eq:∑ y:Fin n->ZM p,(conv (y-(x-x₀))-g (y-x))^(2*r) =
   ∑ z:Fin n->ZM p,(g (z-x₀)-conv z)^(2*r):=by
  have hbij:=sum_comp (Equiv.subRight (x-x₀))
   (λ z:Fin n->ZM p=>(g (z-x₀)-conv z)^(2*r))
  rw[<- hbij];refine scg rfl λ y _=>?_
  have hy:y-(x-x₀)-x₀=y-x:=by abel
  dsimp[Equiv.subRight];rw[hy]
  have hneg:conv (y-(x-x₀))-g (y-x)=-(g (y-x)-conv (y-(x-x₀))):=by ring
  rw[hneg,(even_two_mul r).neg_pow]
 have hgx:=hX_good x hxX;have hgx0:=hX_good x₀ hx₀
 calc
  (∑ y:Fin n->ZM p,(conv (y-(x-x₀))-conv y)^(2*r))/((p:RR)^n)
   <= (∑ y:Fin n->ZM p,(2:RR)^(2*r) *((conv (y-(x-x₀))-g (y-x))^(2*r)+(g (y-x)-conv y)^(2*r))) / ((p:RR)^n):=by
      gcongr with y
      exact hbound_y y
  _ =(2:RR)^(2*r) *((∑ z:Fin n->ZM p,(g (z-x₀)-conv z)^(2*r))/((p:RR)^n) +(∑ y:Fin n->ZM p,(g (y-x)-conv y)^(2*r))/((p:RR)^n)):=by
      rw[<- mul_sum,sum_add_distrib,hshift_eq];ring
  _ <=(2:RR)^(2*r)*(2*(ε/4)^(2*r)+2*(ε/4)^(2*r)):=by
      gcongr
  _ =4*(ε/2)^(2*r):=by
      have hpow:(2:RR)^(2*r)*(ε/4)^(2*r)=(ε/2)^(2*r):=by
       rw[<- mul_pow];congr 1;ring
      linarith
  _ <=ε^(2*r):=by
      have h4:(4:RR)<=(2:RR)^(2*r):=by
       have h2r:2<=2*r:=by omega
       calc
        (4:RR)=(2:RR)^2:=by norm_num
        _ <=(2:RR)^(2*r):=by exact_mod_cast pow_le_pow_right (by norm_num) h2r
      rw[div_pow]
      have h2pos:(0:RR) < (2:RR)^(2*r):=by positivity
      rw[mul_div_assoc',div_le_iff₀ h2pos];nlinarith [pow_nonneg hε.le (2*r)]
lemma z225 {p n:NN} (hp:p.Prime)
  (T:Finset (Fin n->ZM p)) (hTne:T.Nonempty) :
  let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩
  let Spec:Finset (Fin n->ZM p) :=
   FU.filter (λ γ=>(1/2:RR)<=‖z11 (muC T) γ‖)
  let W:SM (ZM p) (Fin n->ZM p) :=
   Submodule.span (ZM p) (Spec:Set (Fin n->ZM p))
  (FR (ZM p) W:RR) <=32*(lB 2 (2/((T.card:RR)/((p:RR)^n))))^2:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;set Spec:Finset (Fin n->ZM p) :=FU.filter (λ γ=>(1/2:RR)<=‖z11 (muC T) γ‖);set W:SM (ZM p) (Fin n->ZM p) :=Submodule.span (ZM p) (Spec:Set (Fin n->ZM p));set η:RR:=(T.card:RR)/((p:RR)^n);set d:NN:=FR (ZM p) W;have hp_pos:(0:RR) < (p:RR)^n:=pow_pos (ncp.mpr hp.pos) n;have hT_pos:(0:RR) < (T.card:RR):=ncp.mpr (cp.mpr hTne);have hη_pos:0 < η:=div_pos hT_pos hp_pos
 have hη_le:η<=1:=by
  rw[div_le_one hp_pos];have hc:T.card<=FC (Fin n->ZM p):=card_le_univ T
  have hcard:FC (Fin n->ZM p)=p^n:=by simp[card_pi,ZMod.card]
  rw[hcard] at hc
  exact_mod_cast hc
 have hlog_ge:1<=lB 2 (2/η):=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];rw[Real.rpow_one,le_div_iff₀ hη_pos];linarith
 by_cases hd0:d=0
 .
  dsimp only;change (d:RR)<=32*(lB 2 (2/η))^2;rw[hd0,Nat.cast_zero];positivity
 have hd1:1<=d:=Nat.pos_of_ne_zero hd0;obtain⟨B,hB_sub,hB_span,hB_li⟩:=exists_linearIndependent (ZM p) (Spec:Set (Fin n->ZM p))
 have hW_eq:Submodule.span (ZM p) (Set.range (Subtype.val:B->Fin n->ZM p))=W:=by
  rw[Subtype.range_coe_subtype];exact hB_span
 let b:Module.Basis B (ZM p) W :=
  Module.Basis.span hB_li |>.map (LinearEquiv.ofEq _ _ hW_eq)
 have hB_card:FC B=d:=by
  have hfr:=Module.finrank_eq_card_basis b;exact hfr.symm
 let eB:Fin d ≃ B:=(equivFinOfCardEq hB_card).symm;let γ:Fin d->Fin n->ZM p:=λ j=>(eB j).val
 have hγ_spec:∀ j:Fin d,(1/2:RR)<=‖z11 (muC T) (γ j)‖:=by
  intro j;have hmem:γ j∈(Spec:Set (Fin n->ZM p)):=hB_sub (eB j).property;exact (mf.mp hmem).2
 have hγ_li:LinearIndependent (ZM p) γ:=hB_li.comp eB eB.injective
 let c:Fin d->CC:=λ j =>
  star (z11 (muC T) (γ j))/((‖z11 (muC T) (γ j)‖:RR):CC)
 have hc_norm:∀ j:Fin d,‖c j‖=1:=by
  intro j
  have hpos:(0:RR) < ‖z11 (muC T) (γ j)‖:=by linarith [hγ_spec j]
  simp only[c,norm_div,norm_star,norm_real,norm_eq_abs,abs_of_pos hpos,div_self hpos.ne']
 have hc_align:∀ j:Fin d,(c j*z11 (muC T) (γ j)).re=‖z11 (muC T) (γ j)‖:=by
  intro j
  have hpos:(0:RR) < ‖z11 (muC T) (γ j)‖:=by linarith [hγ_spec j]
  dsimp[c];rw[div_mul_eq_mul_div,mul_comm ((starRingEnd CC) _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hcast:(((‖z11 (muC T) (γ j)‖:RR)^2:RR):CC)/((‖z11 (muC T) (γ j)‖:RR):CC) =
    ((‖z11 (muC T) (γ j)‖:RR):CC):=by
   have hne:((‖z11 (muC T) (γ j)‖:RR):CC)≠0:=Complex.ofReal_ne_zero.mpr hpos.ne';rw[sq,Complex.ofReal_mul,mul_div_cancel_right₀ _ hne]
  rw[hcast,ofReal_re]
 let f:Fin d->ZM p->RR:=λ j a=>(c j*star (eC p a)).re
 have hf_bound:∀ j a,|f j a|<=1:=by
  intro j a
  calc
   |f j a|<=‖c j*star (eC p a)‖:=Complex.abs_re_le_norm _
   _ =‖c j‖*‖eC p a‖:=by rw[norm_mul,norm_star]
   _ =1:=by rw[hc_norm j,z44,mul_one]
 have hf_mean:∀ j,∑ a:ZM p,f j a=0:=by
  intro j
  have hsum_c:∑ a:ZM p,c j*star (eC p a)=0:=by
   rw[<- mul_sum,<- star_sum];have h1:(1:ZM p)≠0:=one_ne_zero;have hz:=z89 (p:=p) (1:ZM p);simp only[h1,ite_false,mul_one] at hz;rw[hz,star_zero,mul_zero]
  have hre:=congrArg Complex.re hsum_c;simpa[f,re_sum] using hre
 let F:(Fin n->ZM p)->RR:=λ x=>∑ j:Fin d,f j (vdot (γ j) x)
 have hF_avg_T:(d:RR)/2<=(∑ x∈T,F x)/(T.card:RR):=by
  have hswap:(∑ x∈T,F x)/(T.card:RR) =
    ∑ j:Fin d,(c j*z11 (muC T) (γ j)).re:=by
   simp only[F];rw[sum_comm,Finset.sum_div];refine scg rfl λ j _=>?_;rw[z152,mul_div_assoc',mul_sum]
   have hcast:(T.card:CC)=Complex.ofReal (T.card:RR):=by simp
   rw[hcast,div_ofReal_re,re_sum]
  rw[hswap]
  calc
   (d:RR)/2=∑ _j:Fin d,(1/2:RR):=by simp[div_eq_mul_inv]
   _ <=∑ j:Fin d,(c j*z11 (muC T) (γ j)).re:=by
     refine sum_le_sum λ j _=>?_;rw[hc_align j];exact hγ_spec j
 let L:(Fin n->ZM p) →ₗ[ZM p] (Fin d->ZM p) :=
  {
   toFun:=λ x j=>vdot (γ j) x
   map_add':=λ x y=>funext λ j=>z43 (γ j) x y
   map_smul':=λ r x=>funext λ j=>by simp[z95] }
 have hL_surj:Function.Surjective L:=z64 hp γ hγ_li
 have hfiber_card:∀ a:Fin d->ZM p,
   ((FU.filter (λ x:Fin n->ZM p=>L x=a)).card:RR)*((p:RR)^d) =(p:RR)^n:=by
  intro a;obtain⟨x₀,hx₀⟩:=hL_surj a
  have hcard_eq:(FU.filter (λ x:Fin n->ZM p=>L x=a)).card =
    (FU.filter (λ x:Fin n->ZM p=>L x=0)).card:=by
   refine card_bij (λ x _=>x-x₀) ?_ ?_ ?_
   .
    intro x hx;have hLx:L x=a:=(mf.mp hx).2;exact mf.mpr ⟨mu _,by rw[map_sub,hLx,hx₀,sub_self]⟩
   . intro x₁ _ x₂ _ h;exact sub_left_inj.mp h
   .
    intro y hy;have hLy:L y=0:=(mf.mp hy).2
    exact⟨y+x₀,mf.mpr ⟨mu _,by rw[map_add,hLy,hx₀,zero_add]⟩,add_sub_cancel_right y x₀⟩
  have htot:=Finset.card_eq_sum_card_fiberwise (f:=L) (s:=FU) (t:=FU)
   (λ _ _=>mu _)
  have hconst:∑ b:Fin d->ZM p,(FU.filter (λ x=>L x=b)).card =
    (p^d)*(FU.filter (λ x=>L x=0)).card:=by
   have hterm:∀ b:Fin d->ZM p,(FU.filter (λ x=>L x=b)).card =
     (FU.filter (λ x=>L x=0)).card:=by
    intro b;obtain⟨xb,hxb⟩:=hL_surj b;refine card_bij (λ x _=>x-xb) ?_ ?_ ?_
    .
     intro x hx
     exact mf.mpr ⟨mu _,
      by rw[map_sub,(mf.mp hx).2,hxb,sub_self]⟩
    . intro x₁ _ x₂ _ h;exact sub_left_inj.mp h
    .
     intro y hy
     exact⟨y+xb,mf.mpr ⟨mu _,
      by rw[map_add,(mf.mp hy).2,hxb,zero_add]⟩,
      add_sub_cancel_right y xb⟩
   rw[scg rfl λ b _=>hterm b,scs,card_univ,Fintype.card_pi_const,ZMod.card,smul_eq_mul]
  rw[hconst] at htot
  have huniv:(FU:Finset (Fin n->ZM p)).card=p^n:=by
   simp[card_pi,ZMod.card]
  rw[huniv] at htot;rw[hcard_eq]
  have hcast:(((FU.filter (λ x=>L x=0)).card:NN):RR)*((p:RR)^d) =
    ((p^d*(FU.filter (λ x=>L x=0)).card:NN):RR):=by
   push_cast;ring
  rw[hcast,<- htot];push_cast;rfl
 set s:NN:=Nat.ceil (lB 2 (2/η))
 have hs1:1<=s:=by
  have:(1:RR)<=(s:RR):=hlog_ge.trans (Nat.le_ceil _)
  exact_mod_cast this
 have hs_le:(s:RR)<=2*lB 2 (2/η):=by
  have hlt:(s:RR) < lB 2 (2/η)+1:=Nat.ceil_lt_add_one (by linarith);linarith
 have h2pow_s:1/η<=(2:RR)^s:=by
  have hle:lB 2 (2/η)<=(s:RR):=Nat.le_ceil _
  have h2:2/η<=(2:RR)^(s:RR) :=
   (Real.logb_le_iff_le_rpow (by norm_num:(1:RR) < 2) (by positivity)).mp hle
  rw[Real.rpow_natCast] at h2
  have:1/η<=2/η:=by gcongr;norm_num
  linarith
 have hmoment:(∑ x:Fin n->ZM p,(F x)^(2*s))/((p:RR)^n) <=
   (d:RR)^s*(s:RR)^(2*s):=by
  have hfib_sum:∑ x:Fin n->ZM p,(F x)^(2*s) =
    ∑ a:Fin d->ZM p,((FU.filter (λ x=>L x=a)).card:RR)*(∑ j:Fin d,f j (a j))^(2*s):=by
   rw[<- Finset.sum_fiberwise_of_maps_to (g:=L) (t:=FU) (λ _ _=>mu _)];refine scg rfl λ a _=>?_
   have hcongr:∑ x∈FU.filter (λ x=>L x=a),(F x)^(2*s) =
     ∑ _x∈FU.filter (λ x=>L x=a),(∑ j:Fin d,f j (a j))^(2*s):=by
    refine scg rfl λ x hx=>?_;have hLx:L x=a:=(mf.mp hx).2
    have hFx:F x=∑ j:Fin d,f j (a j):=by
     simp only[F];refine scg rfl λ j _=>?_;have hj:vdot (γ j) x=a j:=congrFun hLx j;rw[hj]
    rw[hFx]
   rw[hcongr,scs,nsmul_eq_mul]
  rw[hfib_sum];have hpd_pos:(0:RR) < (p:RR)^d:=pow_pos (ncp.mpr hp.pos) d
  have hdiv_eq:(∑ a:Fin d->ZM p,
     ((FU.filter (λ x=>L x=a)).card:RR)*(∑ j:Fin d,f j (a j))^(2*s)) /
     ((p:RR)^n) =
    (∑ a:Fin d->ZM p,(∑ j:Fin d,f j (a j))^(2*s))/((p:RR)^d):=by
   rw[Finset.sum_div,Finset.sum_div];refine scg rfl λ a _=>?_;have hfc:=hfiber_card a
   have hfc':((FU.filter (λ x=>L x=a)).card:RR)/((p:RR)^n) =
     1/((p:RR)^d):=by
    rw[div_eq_div_iff hp_pos.ne' hpd_pos.ne',one_mul];exact hfc
   calc
    ((FU.filter (λ x=>L x=a)).card:RR)*(∑ j:Fin d,f j (a j))^(2*s) / (p:RR)^n
     = (((FU.filter (λ x=>L x=a)).card:RR)/(p:RR)^n) *(∑ j:Fin d,f j (a j))^(2*s):=by ring
    _ =(1/(p:RR)^d)*(∑ j:Fin d,f j (a j))^(2*s):=by rw[hfc']
    _ =(∑ j:Fin d,f j (a j))^(2*s)/(p:RR)^d:=by ring
  rw[hdiv_eq,div_le_iff₀ hpd_pos];have hm:=z104 hd1 hs1 f hf_bound hf_mean;rw[ZMod.card] at hm;linarith
 have hlower:((d:RR)/2)^(2*s)<=(1/η)*((d:RR)^s*(s:RR)^(2*s)):=by
  have h1:((d:RR)/2)^(2*s)<=((∑ x∈T,F x)/(T.card:RR))^(2*s) :=
   pow_le_pow_left₀ (by positivity) hF_avg_T (2*s)
  have h2:((∑ x∈T,F x)/(T.card:RR))^(2*s) <=
    (∑ x∈T,(F x)^(2*s))/(T.card:RR):=z68 T hTne s F
  have h3:(∑ x∈T,(F x)^(2*s))/(T.card:RR) <=
    (∑ x:Fin n->ZM p,(F x)^(2*s))/(T.card:RR) :=
   div_le_div_of_nonneg_right
    (sum_le_univ_sum_of_nonneg λ x=>(even_two_mul s).pow_nonneg _) hT_pos.le
  have h4:(∑ x:Fin n->ZM p,(F x)^(2*s))/(T.card:RR) =
    (1/η)*((∑ x:Fin n->ZM p,(F x)^(2*s))/((p:RR)^n)):=by
   dsimp[η]
   field_simp[hp_pos.ne',hT_pos.ne']
  calc
   ((d:RR)/2)^(2*s)
    <= (∑ x:Fin n->ZM p,(F x)^(2*s))/(T.card:RR):=le_trans h1 (le_trans h2 h3)
   _ =(1/η)*((∑ x:Fin n->ZM p,(F x)^(2*s))/((p:RR)^n)):=h4
   _ <=(1/η)*((d:RR)^s*(s:RR)^(2*s)):=mul_le_mul_of_nonneg_left hmoment (by positivity)
 have hd_pow:(d:RR)^s<=(8*(s:RR)^2)^s:=by
  have hd_pos:(0:RR) < (d:RR)^s:=by positivity
  have hlhs:((d:RR)/2)^(2*s)=(d:RR)^s*(d:RR)^s/((2:RR)^(2*s)):=by
   rw[div_pow,two_mul,pow_add]
  rw[hlhs,div_le_iff₀ (by positivity:(0:RR) < (2:RR)^(2*s))] at hlower
  have hmul:(d:RR)^s*(d:RR)^s <=
    (d:RR)^s*((1/η)*(s:RR)^(2*s)*(2:RR)^(2*s)):=by linarith
  have hcancel:(d:RR)^s<=(1/η)*(s:RR)^(2*s)*(2:RR)^(2*s) :=
   le_of_mul_le_mul_left hmul hd_pos
  calc
   (d:RR)^s
    <= (1/η)*(s:RR)^(2*s)*(2:RR)^(2*s):=hcancel
   _ <=(2:RR)^s*(s:RR)^(2*s)*(2:RR)^(2*s):=by gcongr
   _ =(8*(s:RR)^2)^s:=by
     rw[mul_pow,<- pow_mul,mul_comm 2 s]
     have h8:(8:RR)^s=(2:RR)^s*(2:RR)^(2*s):=by
      have:(8:RR)=2*2^2:=by norm_num
      rw[this,mul_pow,<- pow_mul,mul_comm 2 s]
     rw[h8];ring
 have hd_le:(d:RR)<=8*(s:RR)^2 :=
  le_of_pow_le_pow_left₀ (by omega:s≠0) (by positivity) hd_pow
 calc
  (d:RR)<=8*(s:RR)^2:=hd_le
  _ <=8*(2*lB 2 (2/η))^2:=by
    gcongr
  _ =32*(lB 2 (2/η))^2:=by ring
lemma z228 {p n:NN} [NeZero p] (f g:(Fin n->ZM p)->CC):z33 f g=z33 g f:=by
 funext x;unfold z33;congr 1;have h:=sum_comp (Equiv.subLeft x) (λ y=>f (x-y)*g y);rw[<- h];refine scg rfl λ y _=>?_;dsimp[Equiv.subLeft];rw[sub_sub_cancel,mul_comm]
lemma z141 {p n:NN} [NeZero p] (f g h:(Fin n->ZM p)->CC) :
  z33 (z33 f g) h=z33 f (z33 g h):=by
 funext x;unfold z33;simp_rw[div_mul_eq_mul_div,mul_div_assoc',<- Finset.sum_div,sum_mul,mul_sum,div_div];congr 1;rw[sum_comm]
 calc
  ∑ z:Fin n->ZM p,∑ y:Fin n->ZM p,f (x-y-z)*g z*h y
   = ∑ y:Fin n->ZM p,∑ z:Fin n->ZM p,f (x-y-z)*g z*h y:=sum_comm
  _ =∑ y:Fin n->ZM p,∑ w:Fin n->ZM p,f (x-w)*(g (w-y)*h y):=by
    refine scg rfl λ y _=>?_;have hb:=sum_comp (Equiv.subRight y) (λ z=>f (x-y-z)*g z*h y);rw[<- hb];refine scg rfl λ w _=>?_;dsimp[Equiv.subRight]
    have heq:x-y-(w-y)=x-w:=by abel
    rw[heq,mul_assoc]
  _ =∑ w:Fin n->ZM p,∑ y:Fin n->ZM p,f (x-w)*(g (w-y)*h y):=sum_comm
noncomputable def z32 {p n:NN} [NeZero p] (f:(Fin n->ZM p)->CC):NN->(Fin n->ZM p)->CC
 | 0=>λ x=>if x=0 then (p:CC)^n else 0
 | k+1=>z33 (z32 f k) f
lemma z136 {p n:NN} [NeZero p] (f:(Fin n->ZM p)->CC) (k:NN) (γ:Fin n->ZM p) :
  z11 (z32 f k) γ=(z11 f γ)^k:=by
 induction k with
 | zero =>
  unfold z32 z11;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p));simp[vdot,z31]
 | succ k ih =>
  rw[z32,z79,ih,pow_succ]
lemma z176 {p n:NN} [NeZero p] (f g:(Fin n->ZM p)->CC) :
  z33 f (z32 g 0)=f:=by
 funext x;unfold z33 z32;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p));simp[mul_div_cancel_right₀ _ hp0]
lemma z185 {p n:NN} [NeZero p] (T:Finset (Fin n->ZM p))
  (f:(Fin n->ZM p)->CC) (k:NN) (x:Fin n->ZM p) :
  z33 f (z32 (muC T) k) x =(∑ t:Fin k->{a // a∈T},f (x - ∑ j:Fin k,(t j).val))/((T.card:CC)^k):=by
 induction k generalizing x with
 | zero =>
  rw[z176,sum_unique]
  simp
 | succ k ih =>
  rw[z32,<- z141]
  have hstep:∀ g:(Fin n->ZM p)->CC,∀ z,
    z33 g (muC T) z=(∑ a:{a // a∈T},g (z-a.val))/(T.card:CC):=by
   intro g z;unfold z33 muC;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr (NeZero.ne p));simp_rw[mul_ite,mul_zero,sum_ite_mem,univ_inter];simp_rw[mul_div_assoc',<- Finset.sum_div,<- sum_mul,div_div,mul_comm (T.card:CC),<- div_div,mul_div_cancel_right₀ _ hp0];rw[Finset.sum_coe_sort T (λ a=>g (z-a))]
  rw[hstep];simp_rw[ih,<- Finset.sum_div,div_div,<- pow_succ];congr 1
  let e:{a // a∈T} × (Fin k->{a // a∈T}) ≃ (Fin (k+1)->{a // a∈T}) :=
   Fin.consEquiv (λ _:Fin (k+1)=>{a // a∈T})
  rw[<- sum_comp e,sum_prod_type];refine scg rfl λ a _=>scg rfl λ t _=>?_;congr 1;rw[Fin.sum_univ_succ];simp only[e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ];abel
lemma z137 {p n:NN} (hp:p.Prime)
  (u v:(Fin n->ZM p)->CC) (uR vR:(Fin n->ZM p)->RR)
  (hu:∀ x,u x=Complex.ofReal (uR x)) (hv:∀ x,v x=Complex.ofReal (vR x))
  (hu0:∀ x,0<=uR x) (hv0:∀ x,0<=vR x) :
  let _:NeZero p:=⟨hp.ne_zero⟩
  ∃ wR:(Fin n->ZM p)->RR,(∀ x,z33 u v x=Complex.ofReal (wR x))/\(∀ x,0<=wR x):=by
 let _:NeZero p:=⟨hp.ne_zero⟩;have hp_pos:(0:RR) < (p:RR)^n:=pow_pos (ncp.mpr hp.pos) n;refine⟨λ x=>(∑ y,uR (x-y)*vR y)/((p:RR)^n),λ x=>?_,λ x=>?_⟩
 .
  unfold z33;simp_rw[hu,hv,<- Complex.ofReal_mul,<- Complex.ofReal_sum];push_cast;rfl
 . exact div_nonneg (Finset.sum_nonneg λ y _=>mul_nonneg (hu0 _) (hv0 _)) hp_pos.le
lemma z177 {p n:NN} (hp:p.Prime)
  (negA T:Finset (Fin n->ZM p)) (hTne:T.Nonempty) (k:NN) :
  let _:NeZero p:=⟨hp.ne_zero⟩
  ∃ qR:(Fin n->ZM p)->RR,(∀ x,z33 (indC negA) (z32 (muC T) k) x=Complex.ofReal (qR x)) /\(∀ x,0<=qR x)/\(∑ x:Fin n->ZM p,qR x)/((p:RR)^n)=(negA.card:RR)/((p:RR)^n):=by
 let _:NeZero p:=⟨hp.ne_zero⟩
 have hmuT_rn:∀ s:NN,∃ rR:(Fin n->ZM p)->RR,
   (∀ x,z32 (muC T) s x=Complex.ofReal (rR x))/\(∀ x,0<=rR x):=by
  intro s
  induction s with
  | zero =>
   refine⟨λ x=>if x=0 then (p:RR)^n else 0,λ x=>?_,λ x=>?_⟩
   . dsimp[z32];split_ifs <;> simp
   . dsimp;split_ifs <;> positivity
  | succ s ih =>
   obtain⟨rR,hr_eq,hr0⟩:=ih
   have hmu_eq:∀ x,muC T x=Complex.ofReal (if x∈T then ((p:RR)^n)/(T.card:RR) else 0):=by
    intro x;unfold muC;split_ifs <;> simp
   exact z137 hp _ _ _ _ hr_eq hmu_eq hr0 (λ x=>by split_ifs <;> positivity)
 obtain⟨rR,hr_eq,hr0⟩:=hmuT_rn k
 have hneg_eq:∀ x,indC negA x=Complex.ofReal (if x∈negA then 1 else 0):=by
  intro x;unfold indC;split_ifs <;> simp
 obtain⟨qR,hq_eq,hq0⟩:=z137 hp _ _ _ _ hneg_eq hr_eq
  (λ x=>by split_ifs <;> norm_num) hr0
 refine⟨qR,hq_eq,hq0,?_⟩;have hf0:=congrArg Complex.re (z79 (indC negA) (z32 (muC T) k) 0)
 have hlhs:(z11 (z33 (indC negA) (z32 (muC T) k)) 0).re =
   (∑ x:Fin n->ZM p,qR x)/((p:RR)^n):=by
  unfold z11;simp_rw[hq_eq,vdot,Pi.zero_apply,zero_mul,sum_const_zero,z31,star_one,mul_one,<- Complex.ofReal_sum]
  have hcast:Complex.ofReal (∑ x:Fin n->ZM p,qR x)/((p:CC)^n) =
    Complex.ofReal ((∑ x:Fin n->ZM p,qR x)/((p:RR)^n)):=by push_cast;rfl
  rw[hcast,ofReal_re]
 have hrhs:(z11 (indC negA) 0*z11 (z32 (muC T) k) 0).re =
   (negA.card:RR)/((p:RR)^n):=by
  rw[z136]
  have h1:z11 (indC negA) 0=Complex.ofReal ((negA.card:RR)/((p:RR)^n)):=by
   unfold z11 indC;simp_rw[vdot,Pi.zero_apply,zero_mul,sum_const_zero,z31,star_one,mul_one,Finset.sum_boole,Finset.filter_mem_eq_inter,univ_inter];push_cast;rfl
  have h2:z11 (muC T) 0=1:=by
   rw[z152];simp only[vdot,Pi.zero_apply,zero_mul,sum_const_zero,z31,star_one,scs,nsmul_eq_mul,mul_one];exact div_self (ncn.mpr (cp.mpr hTne).ne')
  rw[h1,h2,one_pow,mul_one,ofReal_re]
 linarith
lemma z181 {p n:NN} (hp:p.Prime)
  (T:Finset (Fin n->ZM p)) (hTne:T.Nonempty)
  (conv:(Fin n->ZM p)->RR) {k r:NN} (hk:1<=k) {ε:RR}
  (hT_ap:let _:NeZero p:=⟨hp.ne_zero⟩
   ∀ t∈T,(∑ x:Fin n->ZM p,(conv (x-t)-conv x)^(2*r))/((p:RR)^n) <=ε^(2*r)) :
  let _:NeZero p:=⟨hp.ne_zero⟩
  let convT:(Fin n->ZM p)->RR:=λ x =>
   (∑ t:Fin k->{a // a∈T},conv (x - ∑ j:Fin k,(t j).val))/((T.card:RR)^k)
  (∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/((p:RR)^n) <=((k:RR)*ε)^(2*r):=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only
 set convT:(Fin n->ZM p)->RR:=λ x =>
  (∑ t:Fin k->{a // a∈T},conv (x - ∑ j:Fin k,(t j).val))/((T.card:RR)^k)
 have hT_pos:(0:RR) < (T.card:RR):=ncp.mpr (cp.mpr hTne);have hk_pos:(0:RR) < (k:RR):=ncp.mpr (by omega)
 have hTk_ne:(FU:Finset (Fin k->{a // a∈T})).Nonempty :=
  ⟨λ _=>⟨hTne.choose,hTne.choose_spec⟩,mu _⟩
 have hpt1:∀ x:Fin n->ZM p,
   (convT x-conv x)^(2*r) <=(∑ t:Fin k->{a // a∈T},(conv (x - ∑ j:Fin k,(t j).val)-conv x)^(2*r)) / ((T.card:RR)^k):=by
  intro x
  have hcard_t:((FU:Finset (Fin k->{a // a∈T})).card:RR)=(T.card:RR)^k:=by
   simp[card_pi,card_coe]
  have hsub:convT x-conv x =
    (∑ t:Fin k->{a // a∈T},(conv (x - ∑ j:Fin k,(t j).val)-conv x)) / ((FU:Finset (Fin k->{a // a∈T})).card:RR):=by
   rw[hcard_t];simp only[convT,sum_sub_distrib,scs,card_univ,Fintype.card_pi_const,card_coe,nsmul_eq_mul];push_cast
   field_simp[(pow_pos hT_pos k).ne']
  rw[hsub,<- hcard_t];exact z68 FU hTk_ne r (λ t=>conv (x - ∑ j:Fin k,(t j).val)-conv x)
 have hpt2:∀ (x:Fin n->ZM p) (t:Fin k->{a // a∈T}),
   (conv (x - ∑ j:Fin k,(t j).val)-conv x)^(2*r) <=(k:RR)^(2*r) *((∑ j:Fin k,(conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)+1),(t i).val) - conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)),(t i).val))^(2*r)) / (k:RR)):=by
  intro x t
  let ps:NN->Fin n->ZM p:=λ s =>
   ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < s),(t i).val
  have htele:conv (x - ∑ j:Fin k,(t j).val)-conv x =
    ∑ j:Fin k,(conv (x-ps ((j:NN)+1))-conv (x-ps (j:NN))):=by
   have hgen:∀ s ≤ k,
     ∑ j∈Finset.range s,(conv (x-ps (j+1))-conv (x-ps j)) =conv (x-ps s)-conv (x-ps 0):=by
    intro s _
    induction s with
    | zero=>simp
    | succ s ih =>
     rw[sum_range_succ,ih (by omega)];ring
   have hfin_eq:∑ j:Fin k,(conv (x-ps ((j:NN)+1))-conv (x-ps (j:NN))) =
     ∑ j∈Finset.range k,(conv (x-ps (j+1))-conv (x-ps j)) :=
    Fin.sum_univ_eq_sum_range (λ j=>conv (x-ps (j+1))-conv (x-ps j)) k
   rw[hfin_eq,hgen k le_rfl]
   have hps0:ps 0=0:=by simp[ps]
   have hpsk:ps k=∑ j:Fin k,(t j).val:=by
    dsimp[ps]
    have hflt:FU.filter (λ i:Fin k=>(i:NN) < k)=FU:=by
     ext i;simp
    rw[hflt]
   rw[hps0,sub_zero,hpsk]
  have hk_ne:(FU:Finset (Fin k)).Nonempty:=⟨⟨0,by omega⟩,mu _⟩;have hj:=z68 (FU:Finset (Fin k)) hk_ne r
   (λ j=>conv (x-ps ((j:NN)+1))-conv (x-ps (j:NN)))
  simp only[card_univ,card_fin] at hj;rw[htele]
  have hmul:(∑ j:Fin k,(conv (x-ps ((j:NN)+1))-conv (x-ps (j:NN))))^(2*r) =
    (k:RR)^(2*r) *((∑ j:Fin k,(conv (x-ps ((j:NN)+1))-conv (x-ps (j:NN))))/(k:RR))^(2*r):=by
   rw[div_pow,mul_div_cancel₀ _ (pow_pos hk_pos _).ne']
  rw[hmul];exact mul_le_mul_of_nonneg_left hj (by positivity)
 calc
  (∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/((p:RR)^n)
   <= (∑ x:Fin n->ZM p,(∑ t:Fin k->{a // a∈T},(conv (x - ∑ j:Fin k,(t j).val)-conv x)^(2*r)) / ((T.card:RR)^k))/((p:RR)^n):=by
    gcongr with x
    exact hpt1 x
  _ =(∑ t:Fin k->{a // a∈T},(∑ x:Fin n->ZM p,(conv (x - ∑ j:Fin k,(t j).val)-conv x)^(2*r)) / ((p:RR)^n))/((T.card:RR)^k):=by
    rw[<- Finset.sum_div,sum_comm,div_right_comm,<- Finset.sum_div]
  _ <=(∑ t:Fin k->{a // a∈T},((k:RR)*ε)^(2*r))/((T.card:RR)^k):=by
    gcongr with t
    calc
     (∑ x:Fin n->ZM p,(conv (x - ∑ j:Fin k,(t j).val)-conv x)^(2*r)) / ((p:RR)^n)
      <= (∑ x:Fin n->ZM p,(k:RR)^(2*r) *((∑ j:Fin k,(conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)+1),(t i).val) - conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)),(t i).val))^(2*r)) / (k:RR)))/((p:RR)^n):=by
       gcongr with x
       exact hpt2 x t
     _ =(k:RR)^(2*r) *((∑ j:Fin k,(∑ x:Fin n->ZM p,(conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)+1),(t i).val) - conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)),(t i).val))^(2*r)) / ((p:RR)^n))/(k:RR)):=by
       rw[<- mul_sum,<- Finset.sum_div,sum_comm,<- Finset.sum_div];ring
     _ <=(k:RR)^(2*r)*((∑ _j:Fin k,ε^(2*r))/(k:RR)):=by
       gcongr with j
       set s_j:Fin n->ZM p :=∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)),(t i).val
       have hs_succ:∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)+1),(t i).val =
         s_j+(t j).val:=by
        have hflt:FU.filter (λ i:Fin k=>(i:NN) < (j:NN)+1) =
          insert j (FU.filter (λ i:Fin k=>(i:NN) < (j:NN))):=by
         ext i;simp only[mf,mu,true_and,mem_insert];constructor
         .
          intro h
          by_cases hij:i=j
          . exact Or.inl hij
          .
           refine Or.inr ?_
           have:(i:NN)≠(j:NN):=λ hval=>hij (Fin.ext hval)
           omega
         . rintro (rfl | h) <;> omega
        have hnot:j∉FU.filter (λ i:Fin k=>(i:NN) < (j:NN)):=by simp
        rw[hflt,sum_insert hnot,add_comm]
       have htrans:∑ x:Fin n->ZM p,
         (conv (x - ∑ i∈FU.filter (λ i:Fin k=>(i:NN) < (j:NN)+1),(t i).val) - conv (x-s_j))^(2*r) =
         ∑ y:Fin n->ZM p,(conv (y-(t j).val)-conv y)^(2*r):=by
        have hb:=sum_comp (Equiv.subRight s_j)
         (λ y=>(conv (y-(t j).val)-conv y)^(2*r))
        rw[<- hb];refine scg rfl λ x _=>?_;dsimp[Equiv.subRight];rw[hs_succ,sub_add_eq_sub_sub]
       rw[htrans];exact hT_ap (t j).val (t j).property
     _ =((k:RR)*ε)^(2*r):=by
       rw[scs,card_univ,card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hk_pos.ne',mul_pow]
  _ =((k:RR)*ε)^(2*r):=by
    rw[scs,card_univ,Fintype.card_pi_const,card_coe,nsmul_eq_mul];push_cast;exact mul_div_cancel_left₀ _ (pow_pos hT_pos k).ne'
lemma z150 {α δ η:RR} (hδ:0 < δ) (hα_ge:δ<=α) (hα_pos:0 < α)
  (hbig:α<=1/2) (hη_pos:0 < η) (hη_le1:η<=1)
  {k r m:NN}
  (hk:k=Nat.ceil (lB 2 (2/α))+3)
  (hr:r=Nat.ceil (lB 2 (2/α)))
  (hm:m=max 1 (Nat.ceil (16*(r:RR)^2/(1/(8*(k:RR)))^2)))
  (hη_lb:(1/2:RR)*α^m<=η) :
  32*(lB 2 (2/η))^2<=(10:RR)^11*(lB 2 (2/δ))^10:=by
 set L:RR:=lB 2 (2/α)
 have hL_ge2:2<=L:=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hα_pos];linarith
 have hL_le_δ:L<=lB 2 (2/δ) :=
  logb_le_logb_of_le (by norm_num:(1:RR) < 2) (by positivity)
   (div_le_div_of_nonneg_left (by norm_num) hδ hα_ge)
 have hk_pos:(0:RR) < (k:RR):=by rw[hk];positivity
 have h2_div_η:2/η<=(2/α)^(m+2):=by
  have h1:2/η<=4*(1/α)^m:=by
   rw[div_le_iff₀ hη_pos]
   have hmul2:4*(1/α)^m*((1/2:RR)*α^m)=2:=by
    rw[one_div,inv_pow]
    field_simp[(pow_pos hα_pos m).ne']
    ring
   have hnn:0<=4*(1/α)^m:=by positivity
   nlinarith only [hη_lb,hmul2,hnn]
  have h4:(4:RR)<=(2/α)^2:=by
   have h2a:(2:RR)<=2/α:=by rw[le_div_iff₀ hα_pos];linarith
   nlinarith only [h2a]
  have hαm:(1/α)^m<=(2/α)^m:=by gcongr;norm_num
  calc
   2/η<=4*(1/α)^m:=h1
   _ <=(2/α)^2*(2/α)^m:=by gcongr
   _ =(2/α)^(m+2):=by rw[<- pow_add,add_comm]
 have hlogη:lB 2 (2/η)<=((m:RR)+2)*L:=by
  have h1:=logb_le_logb_of_le (by norm_num:(1:RR) < 2) (by positivity) h2_div_η;rw[logb_pow] at h1;push_cast at h1;exact h1
 have hr_le:(r:RR)<=2*L:=by
  rw[hr];have hlt:=Nat.ceil_lt_add_one (show (0:RR)<=L by linarith);linarith
 have hk_le:(k:RR)<=3*L:=by
  rw[hk];have hlt:=Nat.ceil_lt_add_one (show (0:RR)<=L by linarith);push_cast;linarith
 have hm_le:(m:RR)+2<=37000*L^4:=by
  have harg:16*(r:RR)^2/(1/(8*(k:RR)))^2=1024*(r:RR)^2*(k:RR)^2:=by
   field_simp[hk_pos.ne'];ring
  have harg_le:16*(r:RR)^2/(1/(8*(k:RR)))^2<=36864*L^4:=by
   rw[harg];have hr2:(r:RR)^2<=(2*L)^2:=pow_le_pow_left₀ (ncg r) hr_le 2;have hk2:(k:RR)^2<=(3*L)^2:=pow_le_pow_left₀ (ncg k) hk_le 2
   calc
    1024*(r:RR)^2*(k:RR)^2
     <= 1024*(2*L)^2*(3*L)^2:=by gcongr
    _ =36864*L^4:=by ring
  have hceil_le:(Nat.ceil (16*(r:RR)^2/(1/(8*(k:RR)))^2):RR)<=36864*L^4+1:=by
   have hlt:=Nat.ceil_lt_add_one (show (0:RR)<=16*(r:RR)^2/(1/(8*(k:RR)))^2 by positivity);linarith
  have hL4:(16:RR)<=L^4:=by
   have h:=pow_le_pow_left₀ (by norm_num:(0:RR)<=2) hL_ge2 4;norm_num at h;exact h
  have hm_bound:(m:RR)<=36864*L^4+1:=by
   rw[hm,Nat.cast_max,Nat.cast_one];exact max_le (by linarith) hceil_le
  linarith
 have hlogη_nonneg:0<=lB 2 (2/η):=by
  apply logb_nonneg (by norm_num);rw[le_div_iff₀ hη_pos];linarith
 have hlogη_le:lB 2 (2/η)<=37000*L^5:=by
  calc
   lB 2 (2/η)<=((m:RR)+2)*L:=hlogη
   _ <=(37000*L^4)*L:=by gcongr
   _ =37000*L^5:=by ring
 calc
  32*(lB 2 (2/η))^2
   <= 32*(37000*L^5)^2:=by gcongr
  _ =32*37000^2*L^10:=by ring
  _ <=(10:RR)^11*L^10:=by
    have hL10:0<=L^10:=pow_nonneg (by linarith) 10;nlinarith only [hL10]
  _ <=(10:RR)^11*(lB 2 (2/δ))^10:=by gcongr
theorem z114 {p n:NN} (hp:p.Prime)
  (A:Finset (Fin n->ZM p)) {δ:RR} (hδ:0 < δ)
  (hA:δ*((p:RR)^n)<=(A.card:RR)) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ V:SM (ZM p) (Fin n->ZM p),(∀ v∈V,∃ a₁∈A,∃ a₂∈A,∃ a₃∈A,∃ a₄∈A,v=a₁+a₂-a₃-a₄) /\((n-FR (ZM p) V:NN):RR) <=(10:RR)^11*(lB 2 (2/δ))^10:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;have hp_pos:(0:RR) < (p:RR)^n:=pow_pos (ncp.mpr hp.pos) n;have hA_pos:(0:RR) < (A.card:RR):=lt_of_lt_of_le (mul_pos hδ hp_pos) hA;have hAne:A.Nonempty:=cp.mp (by exact_mod_cast hA_pos);set α:RR:=(A.card:RR)/((p:RR)^n);have hα_ge:δ<=α:=(le_div_iff₀ hp_pos).mpr hA;have hα_pos:0 < α:=lt_of_lt_of_le hδ hα_ge
 have hα_le1:α<=1:=by
  rw[div_le_one hp_pos];have hc:A.card<=FC (Fin n->ZM p):=card_le_univ A
  have hcard:FC (Fin n->ZM p)=p^n:=by simp[card_pi,ZMod.card]
  rw[hcard] at hc
  exact_mod_cast hc
 have hlogδ_ge:1<=lB 2 (2/δ):=by
  have hδ_le1:δ<=1:=hα_ge.trans hα_le1;rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];rw[Real.rpow_one,le_div_iff₀ hδ];linarith
 by_cases hbig:(1/2:RR) < α
 .
  refine⟨⊤,λ v _=>?_,?_⟩
  .
   have hcard_gt:p^n < 2*A.card:=by
    have h1:(p:RR)^n < 2*(A.card:RR):=by
     have:=(lt_div_iff₀ hp_pos).mp hbig
     linarith
    exact_mod_cast h1
   let Ashift:Finset (Fin n->ZM p):=A.image (λ a=>a+v)
   have hAs_card:Ashift.card=A.card :=
    card_image_of_injective A (λ x y h=>add_right_cancel h)
   have hinter_ne:(A ∩ Ashift).Nonempty:=by
    by_contra hempty
    rw[Finset.not_nonempty_iff_eq_empty] at hempty;have hdisj:Disjoint A Ashift:=Finset.disjoint_iff_inter_eq_empty.mpr hempty;have hu:=Finset.card_union_of_disjoint hdisj
    have hle:(A ∪ Ashift).card<=p^n:=by
     have:=card_le_univ (A ∪ Ashift)
     simpa[card_pi,ZMod.card] using this
    omega
   obtain⟨x,hx⟩:=hinter_ne;obtain⟨hxA,hxAs⟩:=Finset.mem_inter.mp hx;obtain⟨a₂,ha₂A,ha₂eq⟩:=mi.mp hxAs;obtain⟨a₀,ha₀A⟩:=hAne
   exact⟨x,hxA,a₀,ha₀A,a₂,ha₂A,a₀,ha₀A,by rw[<- ha₂eq];abel⟩
  .
   have hfr:FR (ZM p) (⊤:SM (ZM p) (Fin n->ZM p))=n:=by
    rw[finrank_top,Module.finrank_fin_fun]
   rw[hfr,Nat.sub_self,Nat.cast_zero];positivity
 push Not at hbig;set L:RR:=lB 2 (2/α)
 have hL_ge2:2<=L:=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hα_pos];linarith
 have hL_le_δ:L<=lB 2 (2/δ) :=
  logb_le_logb_of_le (by norm_num:(1:RR) < 2) (by positivity)
   (div_le_div_of_nonneg_left (by norm_num) hδ hα_ge)
 set B:Finset (Fin n->ZM p):=(A ×ˢ A).image (λ ab=>ab.1+ab.2);set negA:Finset (Fin n->ZM p):=A.image (λ a=>-a)
 have hnegA_card:negA.card=A.card :=
  card_image_of_injective A neg_injective
 have hnegA_ne:negA.Nonempty:=hAne.image _;let fR:(Fin n->ZM p)->RR:=λ x=>if x∈B then 1 else 0
 have hfR0:∀ x,0<=fR x:=λ x=>by dsimp[fR];split_ifs <;> norm_num
 have hfR1:∀ x,fR x<=1:=λ x=>by dsimp[fR];split_ifs <;> norm_num
 set conv:(Fin n->ZM p)->RR:=λ x=>(∑ b∈negA,fR (x-b))/(negA.card:RR)
 have hvConv_B_negA:∀ x,z33 (indC B) (indC negA) x=Complex.ofReal (α*conv x):=by
  intro x;unfold z33 indC
  have hsum:∑ y:Fin n->ZM p,(if x-y∈B then (1:CC) else 0)*(if y∈negA then 1 else 0) =
    Complex.ofReal (∑ b∈negA,fR (x-b)):=by
   have hterm:∀ y:Fin n->ZM p,
     (if x-y∈B then (1:CC) else 0)*(if y∈negA then 1 else 0) =if y∈negA then Complex.ofReal (fR (x-y)) else 0:=by
    intro y;dsimp[fR]
    split_ifs <;> simp
   simp_rw[hterm,sum_ite_mem,univ_inter,Complex.ofReal_sum]
  rw[hsum]
  have hcast:Complex.ofReal (∑ b∈negA,fR (x-b))/((p:CC)^n) =
    Complex.ofReal ((∑ b∈negA,fR (x-b))/((p:RR)^n)):=by
   push_cast;rfl
  rw[hcast];congr 1;dsimp[α,conv];rw[hnegA_card]
  field_simp[hp_pos.ne',hA_pos.ne']
 have hconv_one_on_A:∀ x∈A,conv x=1:=by
  intro x hx;dsimp[conv]
  have hterm:∀ b∈negA,fR (x-b)=1:=by
   intro b hb;obtain⟨a,haA,rfl⟩:=mi.mp hb
   have hmem:x+a∈B :=
    mi.mpr ⟨(x,a),mem_product.mpr ⟨hx,haA⟩,rfl⟩
   simp only[fR,sub_neg_eq_add,hmem,ite_true]
  rw[scg rfl hterm,scs,nsmul_eq_mul,mul_one,div_self (by rw[hnegA_card];exact hA_pos.ne')]
 set k:NN:=Nat.ceil L+3;set r:NN:=Nat.ceil L;set ε:RR:=1/(8*(k:RR))
 have hr1:1<=r:=by
  have:(1:RR)<=(r:RR):=(by linarith:(1:RR)<=L).trans (Nat.le_ceil L)
  exact_mod_cast this
 have hk_pos:(0:RR) < (k:RR):=by positivity
 have hε_pos:0 < ε:=by positivity
 obtain⟨T,hTne,hT_lb,hT_ap⟩:=z203 hp negA hnegA_ne fR hfR0 hfR1 hr1 hε_pos;set m:NN:=max 1 (Nat.ceil (16*(r:RR)^2/ε^2))
 let convT:(Fin n->ZM p)->RR:=λ x =>
  (∑ t:Fin k->{a // a∈T},conv (x - ∑ j:Fin k,(t j).val))/((T.card:RR)^k)
 have hT_pos:(0:RR) < (T.card:RR):=ncp.mpr (cp.mpr hTne)
 have hconvT_L2r:(∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/((p:RR)^n) <=
   ((k:RR)*ε)^(2*r) :=
  z181 hp T hTne conv (by omega:1<=k) hT_ap
 have havgA_diff:|(∑ x∈A,(convT x-conv x))/(A.card:RR)|<=1/4:=by
  have hpow_le:|(∑ x∈A,(convT x-conv x))/(A.card:RR)| ^ (2*r)<=(1/4:RR)^(2*r):=by
   have habs_pow:|(∑ x∈A,(convT x-conv x))/(A.card:RR)| ^ (2*r) =
     ((∑ x∈A,(convT x-conv x))/(A.card:RR))^(2*r):=by
    rw[<- abs_pow,abs_of_nonneg ((even_two_mul r).pow_nonneg _)]
   rw[habs_pow];have hj:=z68 A hAne r (λ x=>convT x-conv x)
   have h1:(∑ x∈A,(convT x-conv x)^(2*r))/(A.card:RR) <=
     (1/α)*((∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/((p:RR)^n)):=by
    have heq:(1/α)*((∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/((p:RR)^n)) =
      (∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/(A.card:RR):=by
     dsimp[α];field_simp[hp_pos.ne',hA_pos.ne']
    rw[heq];exact div_le_div_of_nonneg_right
     (sum_le_univ_sum_of_nonneg λ x=>(even_two_mul r).pow_nonneg _) hA_pos.le
   have h2r:1/α<=(2:RR)^(2*r):=by
    have hle:L<=(r:RR):=Nat.le_ceil L
    have h2:2/α<=(2:RR)^(r:RR) :=
     (Real.logb_le_iff_le_rpow (by norm_num:(1:RR) < 2) (by positivity)).mp hle
    rw[Real.rpow_natCast] at h2
    have hr_le:(2:RR)^r<=(2:RR)^(2*r) :=
     pow_le_pow_right₀ (by norm_num:(1:RR)<=2) (by omega)
    have h12:1/α<=2/α:=by gcongr;norm_num
    linarith
   have hkε:(k:RR)*ε=1/8:=by dsimp[ε];field_simp[hk_pos.ne']
   calc
    ((∑ x∈A,(convT x-conv x))/(A.card:RR))^(2*r)
     <= (1/α)*((∑ x:Fin n->ZM p,(convT x-conv x)^(2*r))/((p:RR)^n)) :=le_trans hj h1
    _ <=(1/α)*((k:RR)*ε)^(2*r) :=mul_le_mul_of_nonneg_left hconvT_L2r (by positivity)
    _ <=(2:RR)^(2*r)*(1/8:RR)^(2*r):=by
      rw[hkε];gcongr
    _ =(1/4:RR)^(2*r):=by rw[<- mul_pow];norm_num
  exact le_of_pow_le_pow_left₀ (by omega:2*r≠0) (by norm_num) hpow_le
 set g:(Fin n->ZM p)->CC:=z33 (z33 (indC B) (indC negA)) (z32 (muC T) k)
 have hg_real:∀ x,g x=Complex.ofReal (α*convT x):=by
  intro x;dsimp[g];rw[z185];simp_rw[hvConv_B_negA,<- Complex.ofReal_sum,<- mul_sum]
  have hcast:((T.card:CC)^k)=Complex.ofReal ((T.card:RR)^k):=by push_cast;rfl
  rw[hcast,<- Complex.ofReal_div];congr 1;dsimp[convT];ring
 have hg_inner:(3/4:RR)*α^2<=(z115 g (indC A)).re:=by
  have hinner_eq:(z115 g (indC A)).re=α^2*((∑ x∈A,convT x)/(A.card:RR)):=by
   unfold z115 indC
   have hterm:∀ x:Fin n->ZM p,
     g x*star (if x∈A then (1:CC) else 0)=if x∈A then Complex.ofReal (α*convT x) else 0:=by
    intro x;rw[hg_real x]
    split_ifs <;> simp
   simp_rw[hterm,sum_ite_mem,univ_inter,<- Complex.ofReal_sum]
   have hcast:Complex.ofReal (∑ x∈A,α*convT x)/((p:CC)^n) =
     Complex.ofReal ((∑ x∈A,α*convT x)/((p:RR)^n)):=by push_cast;rfl
   rw[hcast,ofReal_re,<- mul_sum];dsimp[α]
   field_simp[hp_pos.ne',hA_pos.ne']
  have hconv_sum:(∑ x∈A,conv x)/(A.card:RR)=1:=by
   rw[scg rfl hconv_one_on_A,scs,nsmul_eq_mul,mul_one,div_self hA_pos.ne']
  have hdiff:(∑ x∈A,convT x)/(A.card:RR)-1=(∑ x∈A,(convT x-conv x))/(A.card:RR):=by
   rw[sum_sub_distrib,sub_div,hconv_sum]
  have hge:3/4<=(∑ x∈A,convT x)/(A.card:RR):=by
   have habs:=abs_le.mp havgA_diff;linarith
  rw[hinner_eq];nlinarith [sq_nonneg α]
 set Spec:Finset (Fin n->ZM p) :=FU.filter (λ γ=>(1/2:RR)<=‖z11 (muC T) γ‖);set W:SM (ZM p) (Fin n->ZM p) :=Submodule.span (ZM p) (Spec:Set (Fin n->ZM p));set V:SM (ZM p) (Fin n->ZM p):=z204 W;set Vf:Finset (Fin n->ZM p):=FU.filter (λ x=>x∈V)
 have hVf:∀ x,x∈Vf<->x∈V:=λ x=>by simp[Vf]
 have hspec_orth:∀ γ:Fin n->ZM p,
   (¬ ∀ v∈V,vdot γ v=0)->‖z11 (muC T) γ‖ < 1/2:=by
  intro γ hnot
  by_contra hge
  push Not at hge;have hmemW:γ∈W:=Submodule.subset_span (mf.mpr ⟨mu _,hge⟩);exact hnot (λ v hv=>hv γ hmemW)
 have hFourier_negA:∀ γ,‖z11 (indC negA) γ‖=‖z11 (indC A) γ‖:=by
  intro γ
  have heq:z11 (indC negA) γ=star (z11 (indC A) γ):=by
   unfold z11 indC;simp_rw[ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter];rw[star_div₀,star_sum,star_pow,RCLike.star_def,conj_natCast];congr 1;refine Finset.sum_bij (λ y _=>-y) ?_ ?_ ?_ ?_
   .
    intro y hy;obtain⟨a,haA,rfl⟩:=mi.mp hy;simpa using haA
   . intro y₁ _ y₂ _ h;exact neg_injective h
   .
    intro a ha
    exact⟨-a,mi.mpr ⟨a,ha,rfl⟩,neg_neg a⟩
   .
    intro y _;simp[z169,z108]
  rw[heq,norm_star]
 have hparseval_err:‖z115 g (indC A)-z115 (z33 g (muC Vf)) (indC A)‖<=α^2/8:=by
  rw[z65,z65,<- sum_sub_distrib]
  have h2k:(2:RR)^(- (k:ℤ))<=α/8:=by
   have hk_ge:L+3<=(k:RR):=by
    have:=Nat.le_ceil L
    push_cast [k];linarith
   have h2:(2:RR)^(L+3)<=(2:RR)^(k:RR) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
   have h2L:(2:RR)^L=2/α :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
   have h2L3:(2:RR)^(L+3)=16/α:=by
    rw[Real.rpow_add (by norm_num),h2L];norm_num;ring
   rw[h2L3,Real.rpow_natCast] at h2;rw[zpow_neg,zpow_natCast,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
   have:16<=(2:RR)^k*α:=(div_le_iff₀ hα_pos).mp h2
   linarith
  calc
   ‖∑ γ:Fin n->ZM p,(z11 g γ*star (z11 (indC A) γ) - z11 (z33 g (muC Vf)) γ*star (z11 (indC A) γ))‖
    <= ∑ γ:Fin n->ZM p,‖z11 g γ*star (z11 (indC A) γ) - z11 (z33 g (muC Vf)) γ*star (z11 (indC A) γ)‖:=norm_sum_le _ _
   _ <=∑ γ:Fin n->ZM p,(1/2:RR)^k*‖z11 (indC A) γ‖ ^ 2:=by
     refine sum_le_sum λ γ _=>?_;rw[z79 g (muC Vf),z151 hp V Vf hVf γ]
     split_ifs with horth
     .
      simp only[mul_one,sub_self,norm_zero];positivity
     .
      simp only[mul_zero,zero_mul,sub_zero];dsimp[g];rw[z79,z79,z136,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_conj,hFourier_negA];have hB1:‖z11 (indC B) γ‖<=1:=z134 B γ;have hT_half:‖z11 (muC T) γ‖<=1/2:=(hspec_orth γ horth).le
      have hTpow:‖z11 (muC T) γ‖ ^ k<=(1/2:RR)^k :=
       pow_le_pow_left₀ (norm_nonneg _) hT_half k
      calc
       ‖z11 (indC B) γ‖*‖z11 (indC A) γ‖*‖z11 (muC T) γ‖ ^ k *‖z11 (indC A) γ‖
        <= 1*‖z11 (indC A) γ‖*(1/2:RR)^k*‖z11 (indC A) γ‖:=by gcongr
       _ =(1/2:RR)^k*‖z11 (indC A) γ‖ ^ 2:=by ring
   _ =(1/2:RR)^k*α:=by
     rw[<- mul_sum,z132]
   _ <=α^2/8:=by
     have hhalf:(1/2:RR)^k=(2:RR)^(- (k:ℤ)):=by
      rw[zpow_neg,zpow_natCast,one_div,inv_pow]
     rw[hhalf];nlinarith only [h2k,hα_pos]
 have hgV_inner:α^2/2 < (z115 (z33 g (muC Vf)) (indC A)).re:=by
  have hre:|(z115 g (indC A)).re-(z115 (z33 g (muC Vf)) (indC A)).re|<=α^2/8:=by
   have h1:=Complex.abs_re_le_norm (z115 g (indC A)-z115 (z33 g (muC Vf)) (indC A));rw[Complex.sub_re] at h1;exact le_trans h1 hparseval_err
  have habs:=abs_le.mp hre;nlinarith only [habs.1,habs.2,hg_inner,sq_pos_of_pos hα_pos]
 obtain⟨qR,hq_eq,hq0,hq_sum0⟩:=z177 hp negA T hTne k
 have hq_sum:(∑ x:Fin n->ZM p,qR x)/((p:RR)^n)=α:=by
  rw[hq_sum0,hnegA_card]
 let hR:(Fin n->ZM p)->RR:=λ z =>
  ((Vf.filter (λ v=>z-v∈B)).card:RR)/(Vf.card:RR)
 have hVne:Vf.Nonempty:=⟨0,(hVf 0).mpr V.zero_mem⟩;have hV_pos:(0:RR) < (Vf.card:RR):=ncp.mpr (cp.mpr hVne)
 have hh_eq:∀ z,z33 (indC B) (muC Vf) z=Complex.ofReal (hR z):=by
  intro z;unfold z33 indC muC;have hp0:(p:CC)^n≠0:=pow_ne_zero n (ncn.mpr hp.ne_zero)
  have hterm:∀ y:Fin n->ZM p,
    (if z-y∈B then (1:CC) else 0)*(if y∈Vf then ((p:CC)^n)/(Vf.card:CC) else 0) =if y∈Vf.filter (λ v=>z-v∈B) then ((p:CC)^n)/(Vf.card:CC) else 0:=by
   intro y
   by_cases hyV:y∈Vf <;> by_cases hyB:z-y∈B <;> simp[hyV,hyB]
  simp_rw[hterm,sum_ite_mem,univ_inter,scs,nsmul_eq_mul,mul_div_assoc',div_div,mul_comm (Vf.card:CC),<- div_div,mul_div_cancel_right₀ _ hp0];dsimp[hR];push_cast;rfl
 have hex_z0:∃ z₀:Fin n->ZM p,(1/2:RR) < hR z₀:=by
  by_contra hall
  push Not at hall
  have hrearr:z33 g (muC Vf) =
    z33 (z33 (indC B) (muC Vf)) (z33 (indC negA) (z32 (muC T) k)):=by
   dsimp[g]
   calc
    z33 (z33 (z33 (indC B) (indC negA)) (z32 (muC T) k)) (muC Vf)
     = z33 (z33 (indC B) (z33 (indC negA) (z32 (muC T) k))) (muC Vf):=by
       rw[z141 (indC B) (indC negA) (z32 (muC T) k)]
    _ =z33 (indC B) (z33 (z33 (indC negA) (z32 (muC T) k)) (muC Vf)):=by
       rw[z141]
    _ =z33 (indC B) (z33 (muC Vf) (z33 (indC negA) (z32 (muC T) k))):=by
       rw[z228 (z33 (indC negA) (z32 (muC T) k))]
    _ =z33 (z33 (indC B) (muC Vf)) (z33 (indC negA) (z32 (muC T) k)):=by
       rw[<- z141]
  have hpt_le:∀ x:Fin n->ZM p,(z33 g (muC Vf) x).re<=α/2:=by
   intro x;rw[hrearr];change ((∑ y:Fin n->ZM p,z33 (indC B) (muC Vf) (x-y) *z33 (indC negA) (z32 (muC T) k) y)/((p:CC)^n)).re<=α/2;simp_rw[hh_eq,hq_eq,<- Complex.ofReal_mul,<- Complex.ofReal_sum]
   have hcast:Complex.ofReal (∑ y:Fin n->ZM p,hR (x-y)*qR y)/((p:CC)^n) =
     Complex.ofReal ((∑ y:Fin n->ZM p,hR (x-y)*qR y)/((p:RR)^n)):=by
    push_cast;rfl
   rw[hcast,ofReal_re]
   calc
    (∑ y:Fin n->ZM p,hR (x-y)*qR y)/((p:RR)^n)
     <= (∑ y:Fin n->ZM p,(1/2:RR)*qR y)/((p:RR)^n) :=div_le_div_of_nonneg_right
       (sum_le_sum λ y _=>mul_le_mul_of_nonneg_right (hall (x-y)) (hq0 y))
       hp_pos.le
    _ =(1/2:RR)*((∑ y:Fin n->ZM p,qR y)/((p:RR)^n)):=by
      rw[<- mul_sum];ring
    _ =α/2:=by rw[hq_sum];ring
  have hinner_le:(z115 (z33 g (muC Vf)) (indC A)).re<=α^2/2:=by
   unfold z115 indC
   have hterm:∀ x:Fin n->ZM p,
     (z33 g (muC Vf) x*star (if x∈A then (1:CC) else 0)).re =if x∈A then (z33 g (muC Vf) x).re else 0:=by
    intro x;split_ifs <;> simp
   have hcast:(p:CC)^n=Complex.ofReal ((p:RR)^n):=by push_cast;rfl
   rw[hcast,div_ofReal_re,re_sum];simp_rw[hterm,sum_ite_mem,univ_inter]
   calc
    (∑ x∈A,(z33 g (muC Vf) x).re)/((p:RR)^n)
     <= (∑ _x∈A,α/2)/((p:RR)^n):=by
      gcongr with x
      exact hpt_le x
    _ =α^2/2:=by
      rw[scs,nsmul_eq_mul];dsimp[α];ring
  linarith [hgV_inner,hinner_le]
 obtain⟨z₀,hz₀⟩:=hex_z0;refine⟨V,λ w hw=>?_,?_⟩
 .
  set S₁:Finset (Fin n->ZM p):=Vf.filter (λ v=>z₀-v∈B);set S₂:Finset (Fin n->ZM p):=Vf.filter (λ v=>z₀-(v+w)∈B)
  have hS1_gt:Vf.card < 2*S₁.card:=by
   have h1:(Vf.card:RR) < 2*(S₁.card:RR):=by
    have:=(lt_div_iff₀ hV_pos).mp hz₀
    linarith
   exact_mod_cast h1
  have hS2_eq:S₂.card=S₁.card:=by
   refine card_bij (λ v _=>v+w) ?_ ?_ ?_
   .
    intro v hv;obtain⟨hvV,hvB⟩:=mf.mp hv;exact mf.mpr ⟨(hVf _).mpr (V.add_mem ((hVf v).mp hvV) hw),hvB⟩
   . intro v₁ _ v₂ _ h;exact add_right_cancel h
   .
    intro u hu;obtain⟨huV,huB⟩:=mf.mp hu;refine⟨u-w,mf.mpr ⟨(hVf _).mpr (V.sub_mem ((hVf u).mp huV) hw),?_⟩,sub_add_cancel u w⟩;rwa[sub_add_cancel]
  have hinter_ne:(S₁ ∩ S₂).Nonempty:=by
   by_contra hempty
   rw[Finset.not_nonempty_iff_eq_empty] at hempty;have hdisj:Disjoint S₁ S₂:=Finset.disjoint_iff_inter_eq_empty.mpr hempty;have hu:=Finset.card_union_of_disjoint hdisj;have hsub:S₁ ∪ S₂⊆Vf:=Finset.union_subset (filter_subset _ _) (filter_subset _ _);have hle:=clc hsub;omega
  obtain⟨v,hv⟩:=hinter_ne;have hv1:z₀-v∈B:=(mf.mp (Finset.mem_inter.mp hv).1).2;have hv2:z₀-(v+w)∈B:=(mf.mp (Finset.mem_inter.mp hv).2).2;obtain⟨⟨a₁,a₂⟩,ha12,h12⟩:=mi.mp hv1;obtain⟨⟨a₃,a₄⟩,ha34,h34⟩:=mi.mp hv2;obtain⟨ha₁,ha₂⟩:=mem_product.mp ha12;obtain⟨ha₃,ha₄⟩:=mem_product.mp ha34;refine⟨a₁,ha₁,a₂,ha₂,a₃,ha₃,a₄,ha₄,?_⟩
  have heq:w=(z₀-v)-(z₀-(v+w)):=by abel
  rw[heq,<- h12,<- h34];abel
 .
  have hfr:=z119 hp W;dsimp only at hfr;change FR (ZM p) V+FR (ZM p) W=n at hfr
  have hcodim:n-FR (ZM p) V=FR (ZM p) W:=by omega
  rw[hcodim];set η:RR:=(T.card:RR)/((p:RR)^n);have hchang:=z225 hp T hTne
  have hη_lb:(1/2:RR)*α^m<=η:=by
   dsimp[η,α];rw[hnegA_card] at hT_lb;exact (le_div_iff₀ hp_pos).mpr hT_lb
  have hη_pos:0 < η:=div_pos hT_pos hp_pos
  have hη_le1:η<=1:=by
   rw[div_le_one hp_pos];have hc:T.card<=FC (Fin n->ZM p):=card_le_univ T
   have hcard:FC (Fin n->ZM p)=p^n:=by simp[card_pi,ZMod.card]
   rw[hcard] at hc
   exact_mod_cast hc
  exact le_trans hchang (z150 hδ hα_ge hα_pos hbig hη_pos hη_le1 rfl rfl rfl hη_lb)
abbrev TI {α:Type*} (n:α->NN):=(i:α)->Fin (n i)
abbrev Tn (p:NN) {α:Type*} (n:α->NN):=TI n->ZM p
abbrev VT (p:NN) {α:Type*} (n:α->NN):=(i:α)->Fin (n i)->ZM p
def z4 {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  (u:VT p n):Tn p n :=
 λ idx=>∏ i:α,u i (idx i)
def z22 {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  (t:Tn p n):Prop :=
 ∃ u:VT p n,t=z4 u
def tdot {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r s:Tn p n):ZM p :=
 ∑ idx:TI n,r idx*s idx
lemma z187 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r₁ r₂ s:Tn p n):tdot (r₁+r₂) s=tdot r₁ s+tdot r₂ s:=by
 simp only[tdot,Pi.add_apply,add_mul,sum_add_distrib]
lemma z82 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r s₁ s₂:Tn p n):tdot r (s₁+s₂)=tdot r s₁+tdot r s₂:=by
 simp only[tdot,Pi.add_apply,mul_add,sum_add_distrib]
lemma z212 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r s:Tn p n):tdot r (-s)=-tdot r s:=by
 simp only[tdot,Pi.neg_apply,mul_neg,sum_neg_distrib]
lemma z211 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r s₁ s₂:Tn p n):tdot r (s₁-s₂)=tdot r s₁-tdot r s₂:=by
 rw[sub_eq_add_neg,z82,z212,<- sub_eq_add_neg]
lemma z172 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (c:ZM p) (r s:Tn p n):tdot (c•r) s=c*tdot r s:=by
 simp only[tdot,Pi.smul_apply,smul_eq_mul,mul_assoc,<- mul_sum]
lemma z124 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (c:ZM p) (r s:Tn p n):tdot r (c•s)=c*tdot r s:=by
 simp only[tdot,Pi.smul_apply,smul_eq_mul,mul_left_comm,<- mul_sum]
lemma z170 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (s:Tn p n):tdot (0:Tn p n) s=0:=by
 simp[tdot]
lemma z155 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r:Tn p n):tdot r (0:Tn p n)=0:=by
 simp[tdot]
lemma z221 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (r s:Tn p n):tdot r s=tdot s r:=by
 simp only[tdot,mul_comm]
lemma z186 {p:NN} {α ι:Type*} [Fintype α] [DE α] {n:α->NN}
  (S:Finset ι) (f:ι->Tn p n) (s:Tn p n) :
  tdot (∑ i∈S,f i) s=∑ i∈S,tdot (f i) s:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[z170]
 | insert a S ha ih=>rw[sum_insert ha,z187,ih,sum_insert ha]
lemma z171 {p:NN} {α ι:Type*} [Fintype α] [DE α] {n:α->NN}
  (r:Tn p n) (S:Finset ι) (f:ι->Tn p n) :
  tdot r (∑ i∈S,f i)=∑ i∈S,tdot r (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[z155]
 | insert a S ha ih=>rw[sum_insert ha,z82,ih,sum_insert ha]
def z60 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (W:SM (ZM p) (Tn p n)):SM (ZM p) (Tn p n) where
 carrier:={t | ∀ w∈W,tdot w t=0}
 add_mem' {x y} hx hy w hw:=by rw[z82,hx w hw,hy w hw,add_zero]
 zero_mem' w _:=z155 w
 smul_mem' c x hx w hw:=by rw[z124,hx w hw,mul_zero]
abbrev z2 {α:Type*} (n:α->NN) (I:Finset α):↥I->NN :=λ i=>n i.val
def z10 {α:Type*} [Fintype α] [DE α] {n:α->NN} (I:Finset α)
  (idx1:TI (z2 n I)) (idx2:TI (z2 n Iᶜ)):TI n :=
 λ i=>if hi:i∈I then idx1 ⟨i,hi⟩ else idx2 ⟨i,mc.mpr hi⟩
def z98 {α:Type*} [Fintype α] [DE α] {n:α->NN} (I:Finset α) :
  TI n ≃ TI (z2 n I) × TI (z2 n Iᶜ) where
 toFun idx:=(λ i=>idx i.val,λ i=>idx i.val)
 invFun p:=z10 I p.1 p.2
 left_inv idx:=by
  funext i;dsimp[z10]
  split_ifs <;> rfl
 right_inv p:=by
  ext i
  . simp[z10,i.property]
  .
   have hnot:i.val∉I:=mc.mp i.property;simp[z10,hnot]
def z7 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)):Tn p n :=
 λ idx=>s (λ i=>idx i.val)*t (λ i=>idx i.val)
lemma z86 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s₁ s₂:Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)) :
  z7 I (s₁+s₂) t=z7 I s₁ t+z7 I s₂ t:=by
 funext idx;simp only[z7,Pi.add_apply,add_mul]
lemma z55 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) (t₁ t₂:Tn p (z2 n Iᶜ)) :
  z7 I s (t₁+t₂)=z7 I s t₁+z7 I s t₂:=by
 funext idx;simp only[z7,Pi.add_apply,mul_add]
lemma z178 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s₁ s₂:Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)) :
  z7 I (s₁-s₂) t=z7 I s₁ t-z7 I s₂ t:=by
 funext idx;simp only[z7,Pi.sub_apply,sub_mul]
lemma z76 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) (t₁ t₂:Tn p (z2 n Iᶜ)) :
  z7 I s (t₁-t₂)=z7 I s t₁-z7 I s t₂:=by
 funext idx;simp only[z7,Pi.sub_apply,mul_sub]
lemma z116 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (c:ZM p) (s:Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)) :
  z7 I (c•s) t=c•z7 I s t:=by
 funext idx;simp only[z7,Pi.smul_apply,smul_eq_mul,mul_assoc]
lemma z154 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (c:ZM p) (s:Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)) :
  z7 I s (c•t)=c•z7 I s t:=by
 funext idx;simp only[z7,Pi.smul_apply,smul_eq_mul,mul_left_comm]
lemma z165 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (t:Tn p (z2 n Iᶜ)) :
  z7 I (0:Tn p (z2 n I)) t=0:=by
 funext idx;simp only[z7,Pi.zero_apply,zero_mul]
lemma z153 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) :
  z7 I s (0:Tn p (z2 n Iᶜ))=0:=by
 funext idx;simp only[z7,Pi.zero_apply,mul_zero]
lemma z122 {p:NN} {α ι:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (S:Finset ι) (f:ι->Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)) :
  z7 I (∑ i∈S,f i) t=∑ i∈S,z7 I (f i) t:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[z165]
 | insert a S ha ih=>rw[sum_insert ha,z86,ih,sum_insert ha]
lemma z54 {p:NN} {α ι:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) (S:Finset ι) (f:ι->Tn p (z2 n Iᶜ)) :
  z7 I s (∑ i∈S,f i)=∑ i∈S,z7 I s (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[z153]
 | insert a S ha ih=>rw[sum_insert ha,z55,ih,sum_insert ha]
lemma z91 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (u:VT p n) :
  z4 u=z7 I (z4 (λ i:↥I=>u i.val))
   (z4 (λ i:↥Iᶜ=>u i.val)):=by
 funext idx;simp only[z4,z7]
 have h1:∏ i:↥I,u i.val (idx i.val)=∏ i∈I,u i (idx i) :=
  Finset.prod_coe_sort I (λ i=>u i (idx i))
 have h2:∏ i:↥Iᶜ,u i.val (idx i.val)=∏ i∈Iᶜ,u i (idx i) :=
  Finset.prod_coe_sort Iᶜ (λ i=>u i (idx i))
 rw[h1,h2,Finset.prod_mul_prod_compl]
def z20 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN} (I:Finset α)
  (u₁:VT p (z2 n I)) (u₂:VT p (z2 n Iᶜ)):VT p n :=
 λ i=>if hi:i∈I then u₁ ⟨i,hi⟩ else u₂ ⟨i,mc.mpr hi⟩
lemma z29 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (u₁:VT p (z2 n I)) (u₂:VT p (z2 n Iᶜ)) :
  z7 I (z4 u₁) (z4 u₂)=z4 (z20 I u₁ u₂):=by
 rw[z91 I];congr 1
 . congr 1;funext i;simp[z20,i.property]
 . congr 1;funext i;simp[z20,mc.mp i.property]
def z97 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN} (I:Finset α) :
  VT p n ≃ VT p (z2 n I) × VT p (z2 n Iᶜ) where
 toFun u:=(λ i=>u i.val,λ i=>u i.val)
 invFun uv:=z20 I uv.1 uv.2
 left_inv u:=by funext i;dsimp[z20];split_ifs <;> rfl
 right_inv uv:=by
  ext i j
  . simp[z20,i.property]
  . simp[z20,mc.mp i.property]
def z5 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (r:Tn p n) (s:Tn p (z2 n I)) :
  Tn p (z2 n Iᶜ) :=
 λ idx2=>∑ idx1:TI (z2 n I),r (z10 I idx1 idx2)*s idx1
lemma z28 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (r₁ r₂:Tn p n) (s:Tn p (z2 n I)) :
  z5 I (r₁+r₂) s=z5 I r₁ s+z5 I r₂ s:=by
 funext idx2;simp only[z5,Pi.add_apply,add_mul,sum_add_distrib]
lemma z198 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (r₁ r₂:Tn p n) (s:Tn p (z2 n I)) :
  z5 I (r₁-r₂) s=z5 I r₁ s-z5 I r₂ s:=by
 funext idx2;simp only[z5,Pi.sub_apply,sub_mul,sum_sub_distrib]
lemma z131 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (c:ZM p) (r:Tn p n) (s:Tn p (z2 n I)) :
  z5 I (c•r) s=c•z5 I r s:=by
 funext idx2;simp only[z5,Pi.smul_apply,smul_eq_mul,mul_assoc,<- mul_sum]
lemma z192 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) :
  z5 I (0:Tn p n) s=0:=by
 funext idx2;simp[z5]
def z21 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) :
  Tn p n →ₗ[ZM p] Tn p (z2 n Iᶜ) where
 toFun r:=z5 I r s
 map_add' r₁ r₂:=z28 I r₁ r₂ s
 map_smul' c r:=z131 I c r s
lemma z123 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (r:Tn p n)
  (s:Tn p (z2 n I)) (t:Tn p (z2 n Iᶜ)) :
  tdot r (z7 I s t)=tdot (z5 I r s) t:=by
 unfold tdot z5;rw[<- sum_comp (z98 I).symm,sum_prod_type_right];refine scg rfl λ idx2 _=>?_;rw[sum_mul];refine scg rfl λ idx1 _=>?_;dsimp[z98,z7]
 have h1:(λ i:↥I=>z10 I idx1 idx2 i.val)=idx1:=by
  funext i;simp[z10,i.property]
 have h2:(λ i:↥Iᶜ=>z10 I idx1 idx2 i.val)=idx2:=by
  funext i;simp[z10,mc.mp i.property]
 rw[h1,h2,mul_assoc]
lemma z182 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (a s:Tn p (z2 n I)) (b:Tn p (z2 n Iᶜ)) :
  z5 I (z7 I a b) s=tdot a s•b:=by
 funext idx2;simp only[z5,z7,tdot,Pi.smul_apply,smul_eq_mul,sum_mul];refine scg rfl λ idx1 _=>?_
 have h1:(λ i:↥I=>z10 I idx1 idx2 i.val)=idx1:=by
  funext i;simp[z10,i.property]
 have h2:(λ i:↥Iᶜ=>z10 I idx1 idx2 i.val)=idx2:=by
  funext i;simp[z10,mc.mp i.property]
 rw[h1,h2];ring
def z17 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (r:Tn p n) (idx2:TI (z2 n Iᶜ)) :
  Tn p (z2 n I) :=
 λ idx1=>r (z10 I idx1 idx2)
def z3 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (V:SM (ZM p) (Tn p (z2 n I))) :
  SM (ZM p) (Tn p n) where
 carrier:={r | ∀ idx2,z17 I r idx2∈V}
 add_mem' {_ _} h₁ h₂ idx2:=V.add_mem (h₁ idx2) (h₂ idx2)
 zero_mem' _:=V.zero_mem
 smul_mem' c _ hr idx2:=V.smul_mem c (hr idx2)
lemma z167 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
 (I:Finset α) (V:SM (ZM p) (Tn p (z2 n I))) (r:Tn p n) :
 r∈z3 I V<->∀ idx2,z17 I r idx2∈V:=Iff.rfl
lemma z47 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) {V:SM (ZM p) (Tn p (z2 n I))}
  {s:Tn p (z2 n I)} (hs:s∈V) (t:Tn p (z2 n Iᶜ)) :
  z7 I s t∈z3 I V:=by
 intro idx2
 have hslice:z17 I (z7 I s t) idx2=t idx2•s:=by
  funext idx1;dsimp[z17,z7]
  have h1:(λ i:↥I=>z10 I idx1 idx2 i.val)=idx1:=by
   funext i;simp only[z10,i.property,dite_true]
  have h2:(λ i:↥Iᶜ=>z10 I idx1 idx2 i.val)=idx2:=by
   funext i;simp only[z10,mc.mp i.property,dite_false]
  rw[h1,h2,mul_comm]
 rw[hslice];exact V.smul_mem (t idx2) hs
lemma z30 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) {V₁ V₂:SM (ZM p) (Tn p (z2 n I))} (h:V₁<=V₂) :
  z3 I V₁<=z3 I V₂ :=
 λ _ hr idx2=>h (hr idx2)
lemma z57 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (r:Tn p n) :
  r=∑ idx2:TI (z2 n Iᶜ),z7 I (z17 I r idx2) (psg idx2 1):=by
 classical
 funext idx;rw[Finset.sum_apply]
 have hterm:∀ idx2:TI (z2 n Iᶜ),
   z7 I (z17 I r idx2) (psg idx2 (1:ZM p)) idx =if (λ i:↥Iᶜ=>idx i.val)=idx2 then r idx else 0:=by
  intro idx2;dsimp[z7,z17];rw[Pi.single_apply]
  split_ifs with h
  .
   rw[<- h,mul_one];congr 1;funext i;dsimp[z10];split_ifs <;> rfl
  . rw[mul_zero]
 simp_rw[hterm];rw[Finset.sum_ite_eq]
 simp
lemma z106 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (V:SM (ZM p) (Tn p (z2 n I))) :
  z3 I V=Submodule.span (ZM p) {r | ∃ s∈V,∃ t,r=z7 I s t}:=by
 apply le_antisymm
 .
  intro r hr;rw[z57 I r]
  exact Submodule.sum_mem _ λ idx2 _ =>
   Submodule.subset_span ⟨z17 I r idx2,hr idx2,psg idx2 1,rfl⟩
 .
  rw[Submodule.span_le];rintro r ⟨s,hs,t,rfl⟩;exact z47 I hs t
lemma z62 {p:NN} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I:Finset α) {V:SM (ZM p) (Tn p (z2 n I))}
  {r:Tn p n} (hr:r∈z3 I V)
  {s:Tn p (z2 n I)} (hs:s∈z60 V) :
  z5 I r s=0:=by
 funext idx2;change tdot (z17 I r idx2) s=0;exact hs (z17 I r idx2) (hr idx2)
def z63 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN} (I:Finset α) :
  Tn p (z2 n Iᶜᶜ) ≃ₗ[ZM p] Tn p (z2 n I) where
 toFun t idx:=t (λ i=>idx ⟨i.val,by simpa only [compl_compl] using i.property⟩)
 invFun t idx:=t (λ i=>idx ⟨i.val,by simpa only [compl_compl] using i.property⟩)
 left_inv t:=by funext idx;congr 1
 right_inv t:=by funext idx;congr 1
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma z53 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I:Finset α) {V:SM (ZM p) (Tn p (z2 n I))}
  {r:Tn p n} (hr:r∈z3 I V) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ W:SM (ZM p) (Tn p (z2 n Iᶜ)),FR (ZM p) W<=FR (ZM p) V /\r∈z3 Iᶜ W:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let b:=Module.finBasis (ZM p) V;set k:=FR (ZM p) V
 let coeff:Fin k->Tn p (z2 n Iᶜ) :=
  λ j idx2=>b.repr ⟨z17 I r idx2,hr idx2⟩ j
 let W:SM (ZM p) (Tn p (z2 n Iᶜ)) :=
  Submodule.span (ZM p) (Set.range coeff)
 refine⟨W,?_,?_⟩
 .
  have hle:FR (ZM p) W<=(Set.range coeff).toFinset.card :=
   finrank_span_le_card (R:=ZM p) (Set.range coeff)
  have hcard:(Set.range coeff).toFinset.card<=k:=by
   have heq:(Set.range coeff).toFinset=Finset.image coeff FU:=by
    ext x;simp
   rw[heq];exact Finset.card_image_le.trans (by simp)
  exact le_trans hle hcard
 .
  have hr_decomp:r=∑ j:Fin k,z7 I (b j).val (coeff j):=by
   funext idx;rw[Finset.sum_apply];let idx1:TI (z2 n I):=λ i=>idx i.val;let idx2:TI (z2 n Iᶜ):=λ i=>idx i.val
   have hmerge:z10 I idx1 idx2=idx:=by
    funext i;dsimp[z10,idx1,idx2];split_ifs <;> rfl
   have hrepr:=b.sum_repr ⟨z17 I r idx2,hr idx2⟩;have heval:=congrArg (λ x:V=>x.val idx1) hrepr;simp only[Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,z17,hmerge] at heval;rw[<- heval];refine scg rfl λ j _=>?_;dsimp[z7,coeff,idx1,idx2];ring
  intro idx1_cc
  have hslice_eq:z17 Iᶜ r idx1_cc =
    ∑ j:Fin k,((b j).val (λ i=>idx1_cc ⟨i.val,by simp[i.property]⟩))•coeff j:=by
   funext idx2;dsimp[z17];rw[hr_decomp,Finset.sum_apply,Finset.sum_apply];refine scg rfl λ j _=>?_;dsimp[z7]
   have h1:(λ i:↥I=>z10 Iᶜ idx2 idx1_cc i.val) =
     (λ i:↥I=>idx1_cc ⟨i.val,by simp[i.property]⟩):=by
    funext i;dsimp[z10]
    have hnot:i.val∉Iᶜ:=by simp[i.property]
    rw[dif_neg hnot]
   have h2:(λ i:↥Iᶜ=>z10 Iᶜ idx2 idx1_cc i.val)=idx2:=by
    funext i;simp only[z10,i.property,dite_true]
   rw[h1,h2]
  rw[hslice_eq];exact Submodule.sum_mem W λ j _=>W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
abbrev z12 {α:Type*} [Fintype α] [DE α] (I J:Finset α):Finset ↥I :=FU.filter (λ i:↥I=>i.val∈J)
def z18 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  {I J:Finset α} (hJI:J⊆I) :
  Tn p (z2 n J) ≃ₗ[ZM p] Tn p (z2 (z2 n I) (z12 I J)) where
 toFun t idx:=t (λ j=>idx ⟨⟨j.val,hJI j.property⟩,mf.mpr ⟨mu _,j.property⟩⟩)
 invFun t idx:=t (λ j=>idx ⟨j.val.val,(mf.mp j.property).2⟩)
 left_inv t:=by funext idx;rfl
 right_inv t:=by funext idx;rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma z66 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  {I J:Finset α} (hJI:J⊆I)
  (V:SM (ZM p) (Tn p (z2 n J))) :
  z3 J V=z3 I (z3 (z12 I J) (V.map (z18 hJI).toLinearMap)):=by
 ext r;simp only[z167,Submodule.mem_map,LinearEquiv.coe_coe];constructor
 .
  intro hr idx2 idx_IJ;refine⟨z17 J r (λ k=>if hk:k.val∈I then idx_IJ ⟨⟨k.val,hk⟩,mc.mpr (λ h=>mc.mp k.property (mf.mp h).2)⟩ else idx2 ⟨k.val,mc.mpr hk⟩),hr _,?_⟩;funext idx_J;dsimp[z18,z17];congr 1;funext i;unfold z10
  by_cases hiJ:i∈J
  .
   have hiI:i∈I:=hJI hiJ;have hiSub:(⟨i,hiI⟩:↥I)∈z12 I J:=mf.mpr ⟨mu _,hiJ⟩;rw[dif_pos hiJ,dif_pos hiI,dif_pos hiSub]
  .
   by_cases hiI:i∈I
   .
    have hiNotSub:(⟨i,hiI⟩:↥I)∉z12 I J:=λ h=>hiJ (mf.mp h).2;rw[dif_neg hiJ,dif_pos hiI];dsimp only;rw[dif_pos hiI,dif_neg hiNotSub]
   .
    rw[dif_neg hiJ,dif_neg hiI];dsimp only;rw[dif_neg hiI]
 .
  intro hr idx_Jc;have h:=hr (λ k=>idx_Jc ⟨k.val,mc.mpr (λ hkJ=>mc.mp k.property (hJI hkJ))⟩)
   (λ k=>idx_Jc ⟨k.val.val,mc.mpr (λ hkJ=>(mc.mp k.property) (mf.mpr ⟨mu _,hkJ⟩))⟩)
  obtain⟨v,hv,hveq⟩:=h
  have heq:z17 J r idx_Jc=v:=by
   funext idx_J;have hval:=congrFun hveq (λ k=>idx_J ⟨k.val.val,(mf.mp k.property).2⟩);dsimp[z18,z17,z10] at hval;change v idx_J=_ at hval;change r (z10 J idx_J idx_Jc)=v idx_J;rw[hval];congr 1;funext i
   by_cases hiJ:i∈J
   .
    have hiI:i∈I:=hJI hiJ;have hiSub:(⟨i,hiI⟩:↥I)∈z12 I J:=mf.mpr ⟨mu _,hiJ⟩;simp only[z10,hiJ,hiI,hiSub,dite_true]
   .
    by_cases hiI:i∈I
    .
     have hiNotSub:(⟨i,hiI⟩:↥I)∉z12 I J:=by simp[z12,hiJ]
     simp only[z10,hiJ,hiI,hiNotSub,dite_true,dite_false]
    . simp only[z10,hiJ,hiI,dite_false]
  rw[heq];exact hv
lemma z50 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I J:Finset α) (W:SM (ZM p) (Tn p (z2 n J)))
  (u:VT p (z2 n I)) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ W':SM (ZM p) (Tn p (z2 (z2 n Iᶜ) (z12 Iᶜ J))),FR (ZM p) W'<=FR (ZM p) W /\∀ r∈z3 J W,z5 I r (z4 u)∈z3 (z12 Iᶜ J) W':=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 let Φ:Tn p (z2 n J) →ₗ[ZM p] Tn p (z2 (z2 n Iᶜ) (z12 Iᶜ J)) :=
  {
   toFun:=λ w idx_J2 =>
    ∑ idx_J1:TI (z2 n (J ∩ I)),w (λ j=>if hjI:j.val∈I then idx_J1 ⟨j.val,Finset.mem_inter.mpr ⟨j.property,hjI⟩⟩ else idx_J2 ⟨⟨j.val,mc.mpr hjI⟩,mf.mpr ⟨mu _,j.property⟩⟩) *∏ k:↥(J ∩ I),u ⟨k.val,(Finset.mem_inter.mp k.property).2⟩ (idx_J1 k)
   map_add':=λ w₁ w₂=>by
    funext idx_J2;simp only[Pi.add_apply,add_mul,sum_add_distrib]
   map_smul':=λ c w=>by
    funext idx_J2;simp only[Pi.smul_apply,smul_eq_mul,mul_assoc,<- mul_sum,RingHom.id_apply] }
 refine⟨W.map Φ,Submodule.finrank_map_le Φ W,λ r hr=>?_⟩;rw[z106] at hr
 induction hr using Submodule.span_induction with
 | mem x hx =>
  obtain⟨w,hw,t,rfl⟩:=hx;intro idx_out
  let c:ZM p:=∑ idx_I2:TI (z2 n (I \ J)),
   t (λ k=>if hkI:k.val∈I then idx_I2 ⟨k.val,ms.mpr ⟨hkI,mc.mp k.property⟩⟩ else idx_out ⟨⟨k.val,mc.mpr hkI⟩,mc.mpr (by simp[z12,mc.mp k.property])⟩) *
   ∏ k:↥(I \ J),u ⟨k.val,(ms.mp k.property).1⟩ (idx_I2 k)
  have hslice:z17 (z12 Iᶜ J) (z5 I (z7 J w t) (z4 u)) idx_out =
    c•Φ w:=by
   funext idx_J2;dsimp only[z17,z5,z7,z4,Φ,c,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
   let eI:TI (z2 n I) ≃ TI (z2 n (J ∩ I)) × TI (z2 n (I \ J)) :=
    {
     toFun:=λ idx1 =>
      (λ k=>idx1 ⟨k.val,(Finset.mem_inter.mp k.property).2⟩,λ k=>idx1 ⟨k.val,(ms.mp k.property).1⟩)
     invFun:=λ p k =>
      if hkJ:k.val∈J then p.1 ⟨k.val,Finset.mem_inter.mpr ⟨hkJ,k.property⟩⟩
      else p.2 ⟨k.val,ms.mpr ⟨k.property,hkJ⟩⟩
     left_inv:=λ idx1=>by funext k;dsimp;split_ifs <;> rfl
     right_inv:=λ p=>by
      ext k
      . simp[(Finset.mem_inter.mp k.property).1]
      . simp[(ms.mp k.property).2] }
   rw[<- sum_comp eI.symm,sum_prod_type_right,sum_mul];refine scg rfl λ idx_I2 _=>?_;rw[mul_sum];refine scg rfl λ idx_J1 _=>?_
   have hw_arg:(λ j:↥J=>z10 I (eI.symm (idx_J1,idx_I2))
      (z10 (z12 Iᶜ J) idx_J2 idx_out) j.val) =
     (λ j:↥J=>if hjI:j.val∈I then idx_J1 ⟨j.val,Finset.mem_inter.mpr ⟨j.property,hjI⟩⟩ else idx_J2 ⟨⟨j.val,mc.mpr hjI⟩,mf.mpr ⟨mu _,j.property⟩⟩):=by
    funext j;dsimp[z10,eI]
    by_cases hjI:j.val∈I
    . simp[hjI,j.property]
    .
     have hjSub:(⟨j.val,mc.mpr hjI⟩:↥Iᶜ)∈z12 Iᶜ J :=
      mf.mpr ⟨mu _,j.property⟩
     simp[hjI,hjSub]
   have ht_arg:(λ k:↥Jᶜ=>z10 I (eI.symm (idx_J1,idx_I2))
      (z10 (z12 Iᶜ J) idx_J2 idx_out) k.val) =
     (λ k:↥Jᶜ=>if hkI:k.val∈I then idx_I2 ⟨k.val,ms.mpr ⟨hkI,mc.mp k.property⟩⟩ else idx_out ⟨⟨k.val,mc.mpr hkI⟩,mc.mpr (by simp[z12,mc.mp k.property])⟩):=by
    funext k;dsimp[z10,eI];have hkNotJ:k.val∉J:=mc.mp k.property
    by_cases hkI:k.val∈I
    . simp[hkI,hkNotJ]
    .
     have hkNotSub:(⟨k.val,mc.mpr hkI⟩:↥Iᶜ)∉z12 Iᶜ J:=by
      simp[z12,hkNotJ]
     simp[hkI,hkNotSub]
   have hprod:∏ i:↥I,u i (eI.symm (idx_J1,idx_I2) i) =
     (∏ k:↥(J ∩ I),u ⟨k.val,(Finset.mem_inter.mp k.property).2⟩ (idx_J1 k)) *
     (∏ k:↥(I \ J),u ⟨k.val,(ms.mp k.property).1⟩ (idx_I2 k)):=by
    have hdisj:Disjoint (J ∩ I) (I \ J) :=
     disjoint_left.mpr λ x hx1 hx2=>(ms.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hunion:(J ∩ I) ∪ (I \ J)=I:=by
     ext x;simp only[mem_union,Finset.mem_inter,ms]
     tauto
    let g:α->ZM p:=λ x =>
     if hx:x∈I then u ⟨x,hx⟩ (eI.symm (idx_J1,idx_I2) ⟨x,hx⟩) else 1
    have hL:∏ i:↥I,u i (eI.symm (idx_J1,idx_I2) i)=∏ x∈I,g x:=by
     rw[<- Finset.prod_coe_sort I g];refine prod_congr rfl λ i _=>?_;simp[g,i.property]
    have hR1:∏ k:↥(J ∩ I),u ⟨k.val,(Finset.mem_inter.mp k.property).2⟩ (idx_J1 k) =
      ∏ x∈J ∩ I,g x:=by
     rw[<- Finset.prod_coe_sort (J ∩ I) g];refine prod_congr rfl λ k _=>?_;have hkJ:k.val∈J:=(Finset.mem_inter.mp k.property).1;have hkI:k.val∈I:=(Finset.mem_inter.mp k.property).2;simp[g,eI,hkJ,hkI]
    have hR2:∏ k:↥(I \ J),u ⟨k.val,(ms.mp k.property).1⟩ (idx_I2 k) =
      ∏ x∈I \ J,g x:=by
     rw[<- Finset.prod_coe_sort (I \ J) g];refine prod_congr rfl λ k _=>?_;have hkI:k.val∈I:=(ms.mp k.property).1;have hkNotJ:k.val∉J:=(ms.mp k.property).2;simp[g,eI,hkI,hkNotJ]
    rw[hL,hR1,hR2,<- Finset.prod_union hdisj,hunion]
   rw[hw_arg,ht_arg,hprod];ring
  rw[hslice];exact (W.map Φ).smul_mem c ⟨w,hw,rfl⟩
 | zero =>
  rw[z192];exact (z3 _ _).zero_mem
 | add x y _ _ ihx ihy =>
  rw[z28];exact (z3 _ _).add_mem ihx ihy
 | smul c x _ ihx =>
  rw[z131];exact (z3 _ _).smul_mem c ihx
def KD {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  (K:NN) (S:Set (Tn p n)) (t:Tn p n):Prop :=
 ∃ (a b:NN) (f:Fin a->Tn p n) (g:Fin b->Tn p n),a<=K/\b<=K/\(∀ i,f i∈S)/\(∀ j,g j∈S) /\t=(∑ i,f i)-(∑ j,g j)
lemma KD.mono {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {K₁ K₂:NN} (hK:K₁<=K₂) {S:Set (Tn p n)} {t:Tn p n}
  (ht:KD K₁ S t):KD K₂ S t:=by
 obtain⟨a,b,f,g,ha,hb,hf,hg,heq⟩:=ht
 exact⟨a,b,f,g,ha.trans hK,hb.trans hK,hf,hg,heq⟩
lemma KD.of_mem {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {K:NN} (hK:1<=K) {S:Set (Tn p n)} {t:Tn p n} (ht:t∈S) :
  KD K S t :=
 ⟨1,0,λ _=>t,Fin.elim0,hK,zero_le _,λ _=>ht,λ j=>j.elim0,by simp⟩
lemma KD.zero {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  (K:NN) (S:Set (Tn p n)):KD K S 0 :=
 ⟨0,0,Fin.elim0,Fin.elim0,zero_le _,zero_le _,λ i=>i.elim0,λ j=>j.elim0,by simp⟩
lemma KD.neg {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {K:NN} {S:Set (Tn p n)} {t:Tn p n} (ht:KD K S t) :
  KD K S (-t):=by
 obtain⟨a,b,f,g,ha,hb,hf,hg,heq⟩:=ht
 exact⟨b,a,g,f,hb,ha,hg,hf,by rw[heq,neg_sub]⟩
lemma KD.add {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {K₁ K₂:NN} {S:Set (Tn p n)} {t₁ t₂:Tn p n}
  (h₁:KD K₁ S t₁) (h₂:KD K₂ S t₂) :
  KD (K₁+K₂) S (t₁+t₂):=by
 obtain⟨a₁,b₁,f₁,g₁,ha₁,hb₁,hf₁,hg₁,heq₁⟩:=h₁;obtain⟨a₂,b₂,f₂,g₂,ha₂,hb₂,hf₂,hg₂,heq₂⟩:=h₂;refine⟨a₁+a₂,b₁+b₂,Fin.addCases f₁ f₂,Fin.addCases g₁ g₂,by omega,by omega,?_,?_,?_⟩
 .
  intro i;refine Fin.addCases (λ i₁=>?_) (λ i₂=>?_) i
  . simpa using hf₁ i₁
  . simpa using hf₂ i₂
 .
  intro j;refine Fin.addCases (λ j₁=>?_) (λ j₂=>?_) j
  . simpa using hg₁ j₁
  . simpa using hg₂ j₂
 .
  rw[Fin.sum_univ_add,Fin.sum_univ_add];simp only[Fin.addCases_left,Fin.addCases_right];rw[heq₁,heq₂];abel
lemma KD.sub {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {K₁ K₂:NN} {S:Set (Tn p n)} {t₁ t₂:Tn p n}
  (h₁:KD K₁ S t₁) (h₂:KD K₂ S t₂) :
  KD (K₁+K₂) S (t₁-t₂):=by
 rw[sub_eq_add_neg];exact h₁.add h₂.neg
lemma KD.sum {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {m K:NN} {S:Set (Tn p n)} {f:Fin m->Tn p n}
  (hf:∀ i,KD K S (f i)) :
  KD (m*K) S (∑ i:Fin m,f i):=by
 induction m with
 | zero=>simp[KD.zero]
 | succ m ih =>
  rw[Fin.sum_univ_succ,Nat.succ_mul,add_comm];exact (hf 0).add (ih λ i=>hf i.succ)
lemma KD.trans {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {K₁ K₂:NN} {S:Set (Tn p n)} {t:Tn p n}
  (ht:KD K₁ {x | KD K₂ S x} t) :
  KD (2*K₁*K₂) S t:=by
 obtain⟨a,b,f,g,ha,hb,hf,hg,heq⟩:=ht;rw[heq];have h1:KD (a*K₂) S (∑ i,f i):=KD.sum hf;have h2:KD (b*K₂) S (∑ j,g j):=KD.sum hg
 exact (h1.sub h2).mono (by
  calc
   a*K₂+b*K₂=(a+b)*K₂:=by ring
   _ <=(K₁+K₁)*K₂:=mul_le_mul_right K₂ (by omega)
   _ =2*K₁*K₂:=by ring)
lemma KD.tensorProd_right {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) {K₁ K₂:NN}
  {S₂:Set (Tn p (z2 n Iᶜ))} {B:Set (Tn p n)}
  {s:Tn p (z2 n I)} {t:Tn p (z2 n Iᶜ)}
  (ht:KD K₁ S₂ t) (hB:∀ t'∈S₂,KD K₂ B (z7 I s t')) :
  KD (2*K₁*K₂) B (z7 I s t):=by
 obtain⟨a,b,f,g,ha,hb,hf,hg,heq⟩:=ht;rw[heq,z76,z54,z54];have h1:KD (a*K₂) B (∑ i,z7 I s (f i)):=KD.sum (λ i=>hB (f i) (hf i));have h2:KD (b*K₂) B (∑ j,z7 I s (g j)):=KD.sum (λ j=>hB (g j) (hg j))
 exact (h1.sub h2).mono (by
  calc
   a*K₂+b*K₂=(a+b)*K₂:=by ring
   _ <=(K₁+K₁)*K₂:=mul_le_mul_right K₂ (by omega)
   _ =2*K₁*K₂:=by ring)
lemma z96 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  {K:NN} {S:Set (Tn p n)} {r t:Tn p n}
  (hS:∀ s∈S,tdot r s=0) (ht:KD K S t):tdot r t=0:=by
 obtain⟨a,b,f,g,_,_,hf,hg,rfl⟩:=ht;rw[z211,z171,z171,sum_eq_zero (λ i _=>hS (f i) (hf i)),sum_eq_zero (λ j _=>hS (g j) (hg j)),sub_self]
inductive LS (p:NN) (hp:p.Prime):∀ {d:NN} (_n:Fin d->NN) (_l:NN),Type
 | nil (n:Fin 0->NN) (l:NN):LS p hp n l
 | cons {d:NN} {n:Fin (d+1)->NN} {l:NN}
  (U:SM (ZM p) (Fin (n 0)->ZM p))
  (hU:let _:Fact p.Prime:=⟨hp⟩;n 0-FR (ZM p) U<=l)
  (rest:(Fin (n 0)->ZM p)->LS p hp (λ i:Fin d=>n i.succ) l) :
  LS p hp n l
def LS.mem {p:NN} {hp:p.Prime}:∀ {d:NN} {n:Fin d->NN} {l:NN},LS p hp n l->VT p n->Prop
 | 0,_,_,.nil _ _,_=>True
 | _+1,_,_,.cons U _ rest,u=>u 0∈U/\(rest (u 0)).mem (λ i=>u i.succ)
def LS.weaken {p:NN} {hp:p.Prime}:∀ {d:NN} {n:Fin d->NN} {l l':NN},l<=l'->LS p hp n l->LS p hp n l'
 | 0,n,_,l',_,.nil _ _=>.nil n l'
 | _+1,_,_,_,hll,.cons U hU rest =>
  .cons U (hU.trans hll) (λ v=>(rest v).weaken hll)
lemma LS.mem_weaken {p:NN} {hp:p.Prime}:∀ {d:NN} {n:Fin d->NN} {l l':NN}
  (hll:l<=l') (S:LS p hp n l) (u:VT p n),
  (S.weaken hll).mem u<->S.mem u
 | 0,_,_,_,_,.nil _ _,_=>Iff.rfl
 | _+1,_,_,_,hll,.cons _ _ rest,u =>
  and_congr Iff.rfl (LS.mem_weaken hll (rest (u 0)) _)
lemma z199 {p m:NN} (hp:p.Prime)
  (U₁ U₂:SM (ZM p) (Fin m->ZM p)) :
  let _:Fact p.Prime:=⟨hp⟩
  m-FR (ZM p) ↥(U₁ ⊓ U₂) <=(m-FR (ZM p) U₁)+(m-FR (ZM p) U₂):=by
 let _:Fact p.Prime:=⟨hp⟩;have h1:=Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
 have hsup:FR (ZM p) ↥(U₁ ⊔ U₂)<=m:=by
  have:=Submodule.finrank_mono (le_top:U₁ ⊔ U₂<=⊤)
  rwa[finrank_top,Module.finrank_fin_fun] at this
 have hle1:FR (ZM p) U₁<=m:=by
  have:=Submodule.finrank_mono (le_top:U₁<=⊤)
  rwa[finrank_top,Module.finrank_fin_fun] at this
 have hle2:FR (ZM p) U₂<=m:=by
  have:=Submodule.finrank_mono (le_top:U₂<=⊤)
  rwa[finrank_top,Module.finrank_fin_fun] at this
 omega
def LS.inter {p:NN} {hp:p.Prime}:∀ {d:NN} {n:Fin d->NN} {l₁ l₂:NN},LS p hp n l₁->LS p hp n l₂->LS p hp n (l₁+l₂)
 | 0,n,l₁,l₂,.nil _ _,.nil _ _=>.nil n (l₁+l₂)
 | _+1,_,_,_,.cons U₁ hU₁ rest₁,.cons U₂ hU₂ rest₂ =>
  .cons (U₁ ⊓ U₂) ((z199 hp U₁ U₂).trans (Nat.add_le_add hU₁ hU₂))
   (λ v=>(rest₁ v).inter (rest₂ v))
lemma LS.mem_inter {p:NN} {hp:p.Prime}:∀ {d:NN} {n:Fin d->NN} {l₁ l₂:NN}
  (S₁:LS p hp n l₁) (S₂:LS p hp n l₂) (u:VT p n),
  (S₁.inter S₂).mem u<->S₁.mem u/\S₂.mem u
 | 0,_,_,_,.nil _ _,.nil _ _,_=>by simp[LS.inter,LS.mem]
 | _+1,_,_,_,.cons _ _ rest₁,.cons _ _ rest₂,u=>by
  simp only[LS.inter,LS.mem,Submodule.mem_inf,LS.mem_inter]
  tauto
noncomputable def LS.interFin {p:NN} {hp:p.Prime} {d:NN} {n:Fin d->NN} {l:NN} :
  ∀ {m:NN} (_:0 < m),(Fin m->LS p hp n l)->LS p hp n (m*l)
 | 0,hm,_=>absurd hm (lt_irrefl 0)
 | 1,_,f=>(f 0).weaken (by omega)
 | m+2,_,f =>
  ((f 0).inter (LS.interFin (Nat.succ_pos m) (λ i=>f i.succ))).weaken (by
   simp only[Nat.succ_eq_add_one];apply Nat.le_of_eq;ring)
lemma LS.mem_interFin {p:NN} {hp:p.Prime} {d:NN} {n:Fin d->NN} {l:NN} :
  ∀ {m:NN} (hm:0 < m) (f:Fin m->LS p hp n l) (u:VT p n),
  (LS.interFin hm f).mem u<->∀ i:Fin m,(f i).mem u
 | 0,hm,_,_=>absurd hm (lt_irrefl 0)
 | 1,_,f,u=>by
  simp only[LS.interFin,LS.mem_weaken,Fin.forall_fin_one]
 | m+2,_,f,u=>by
  simp only[LS.interFin,LS.mem_weaken,LS.mem_inter,LS.mem_interFin (Nat.succ_pos m),Fin.forall_fin_succ]
lemma LS.card_ge {p:NN} {hp:p.Prime}:∀ {d:NN} {n:Fin d->NN} {l:NN}
  (S:LS p hp n l),
  let _:NeZero p:=⟨hp.ne_zero⟩
  letI:=Classical.decPred S.mem
  FC (VT p n)<=p^(d*l)*(FU.filter (λ u=>S.mem u)).card
 | 0,_,_,.nil _ _=>by
  classical
  let _:NeZero p:=⟨hp.ne_zero⟩;simp[LS.mem]
 | d+1,n,l,.cons U hU rest=>by
  classical
  let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only
  let e:(Fin (n 0)->ZM p) × VT p (λ i:Fin d=>n i.succ) ≃ VT p n :=
   Fin.consEquiv (λ i:Fin (d+1)=>Fin (n i)->ZM p)
  have hcard_tot:FC (VT p n) =
    p^n 0*FC (VT p (λ i:Fin d=>n i.succ)):=by
   rw[<- card_congr e,card_prod];simp[card_pi,ZMod.card]
  let Uf:Finset (Fin (n 0)->ZM p):=FU.filter (λ v=>v∈U)
  have hUf:∀ v,v∈Uf<->v∈U:=λ v=>by simp[Uf]
  have hUf_card:p^n 0<=p^l*Uf.card:=by
   have hcardU:FC U=p^FR (ZM p) U:=by
    have h1:=Module.card_eq_pow_finrank (K:=ZM p) (V:=U);simpa[ZMod.card] using h1
   have hUf_eq:Uf.card=p^FR (ZM p) U:=by
    rw[<- hcardU]
    have:Uf.card=FC {v:Fin (n 0)->ZM p // v∈U}:=by
     rw[<- card_coe];exact card_congr (Equiv.subtypeEquivRight hUf)
    exact this
   rw[hUf_eq,<- pow_add];exact pow_le_pow_right hp.pos (by omega)
  have hfilter_eq:(FU.filter (λ u:VT p n=>(LS.cons U hU rest).mem u)).card =
    ∑ v∈Uf,(FU.filter (λ u':VT p (λ i:Fin d=>n i.succ) =>(rest v).mem u')).card:=by
   have hbij:(FU.filter (λ u:VT p n=>(LS.cons U hU rest).mem u)).card =
     (FU.filter (λ p:(Fin (n 0)->ZM p) × VT p (λ i:Fin d=>n i.succ) =>p.1∈Uf/\(rest p.1).mem p.2)).card:=by
    refine card_bij (λ u _=>e.symm u) ?_ ?_ ?_
    .
     intro u hu;have hmem:=(mf.mp hu).2;refine mf.mpr ⟨mu _,?_⟩;have h1:(e.symm u).1=u 0:=rfl;have h2:(e.symm u).2=(λ i:Fin d=>u i.succ):=rfl;rw[h1,h2]
     exact⟨(hUf _).mpr hmem.1,hmem.2⟩
    . intro u₁ _ u₂ _ h;exact e.symm.injective h
    .
     intro p hp_mem;have ⟨hp1,hp2⟩:=(mf.mp hp_mem).2;refine⟨e p,mf.mpr ⟨mu _,?_⟩,e.symm_apply_apply p⟩;change (e p) 0∈U/\(rest ((e p) 0)).mem (λ i=>(e p) i.succ)
     have h1:(e p) 0=p.1:=by simp[e]
     have h2:(λ i:Fin d=>(e p) i.succ)=p.2:=by funext i;simp[e]
     rw[h1,h2]
     exact⟨(hUf _).mp hp1,hp2⟩
   rw[hbij]
   have hsigma:(FU.filter (λ p:(Fin (n 0)->ZM p) × VT p (λ i:Fin d=>n i.succ) =>
      p.1∈Uf/\(rest p.1).mem p.2)).card =
     (Uf.sigma (λ v=>FU.filter (λ u'=>(rest v).mem u'))).card:=by
    refine card_bij (λ p _=>⟨p.1,p.2⟩) ?_ ?_ ?_
    .
     intro p hp_mem;have ⟨hp1,hp2⟩:=(mf.mp hp_mem).2;exact mem_sigma.mpr ⟨hp1,mf.mpr ⟨mu _,hp2⟩⟩
    .
     intro p₁ _ p₂ _ h
     cases p₁;cases p₂;cases h;rfl
    .
     intro s hs;obtain⟨hs1,hs2⟩:=mem_sigma.mp hs
     exact⟨(s.1,s.2),mf.mpr ⟨mu _,hs1,(mf.mp hs2).2⟩,rfl⟩
   rw[hsigma,card_sigma]
  rw[hcard_tot,hfilter_eq]
  have hpow:p^((d+1)*l)=p^l*p^(d*l):=by
   rw[Nat.succ_mul,add_comm,pow_add]
  rw[hpow,mul_assoc,mul_sum]
  calc
   p^n 0*FC (VT p (λ i:Fin d=>n i.succ))
    <= (p^l*Uf.card)*FC (VT p (λ i:Fin d=>n i.succ)) :=mul_le_mul_right _ hUf_card
   _ =p^l*(∑ _v∈Uf,FC (VT p (λ i:Fin d=>n i.succ))):=by
     rw[scs,smul_eq_mul,mul_assoc]
   _ <=p^l*(∑ v∈Uf,p^(d*l)*(FU.filter (λ u'=>(rest v).mem u')).card):=by
     exact mul_le_mul_left _ (sum_le_sum λ v _=>(rest v).card_ge)
lemma z59 {p:NN} (hp:p.Prime) :
  ∀ {d:NN} (n:Fin d->NN) (B':Finset (VT p n))
   {δ:RR} (_hδ:0 < δ) (_hδ1:δ<=1)
   (_hB':let _:NeZero p:=⟨hp.ne_zero⟩;δ*(FC (VT p n):RR)<=(B'.card:RR)),
  ∃ S:LS p hp n (Nat.floor ((4:RR)^d*(10:RR)^11 *(lB 2 ((2:RR)^(d+1)/δ))^10)),∀ u:VT p n,S.mem u ->KD (4^d) (z4 '' (B':Set (VT p n))) (z4 u)
 | 0,n,B',δ,hδ,_,hB'=>by
  classical
  let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only at hB';refine⟨LS.nil n _,λ u _=>?_⟩
  have hcard_pos:(0:RR) < (FC (VT p n):RR):=by
   have:FC (VT p n)=1:=Fintype.card_unique
   rw[this];norm_num
  have hpos:(0:RR) < (B'.card:RR):=lt_of_lt_of_le (mul_pos hδ hcard_pos) hB';have hne:B'.Nonempty:=cp.mp (by exact_mod_cast hpos);obtain⟨b,hb⟩:=hne;have hbu:b=u:=funext λ i=>i.elim0;subst hbu;exact KD.of_mem (by norm_num) ⟨b,hb,rfl⟩
 | d+1,n,B',δ,hδ,hδ1,hB'=>by
  classical
  let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only at hB';let n':Fin d->NN:=λ i=>n i.succ
  let e:(Fin (n 0)->ZM p) × VT p n' ≃ VT p n :=
   Fin.consEquiv (λ i:Fin (d+1)=>Fin (n i)->ZM p)
  have hcard_tot:(FC (VT p n):RR) =
    ((p:RR)^n 0)*(FC (VT p n'):RR):=by
   rw[<- card_congr e,card_prod];simp[card_pi,ZMod.card]
  let fib:(Fin (n 0)->ZM p)->Finset (VT p n') :=
   λ v=>FU.filter (λ u'=>e (v,u')∈B')
  let T:Finset (Fin (n 0)->ZM p) :=
   FU.filter (λ v=>(δ/2)*(FC (VT p n'):RR)<=((fib v).card:RR))
  have hB'_sum:(B'.card:RR)=∑ v:Fin (n 0)->ZM p,((fib v).card:RR):=by
   have hcard_eq:B'.card=∑ v:Fin (n 0)->ZM p,(fib v).card:=by
    rw[<- card_sigma];refine card_bij (λ u _=>⟨u 0,λ i=>u i.succ⟩) ?_ ?_ ?_
    .
     intro u hu;refine mem_sigma.mpr ⟨mu _,mf.mpr ⟨mu _,?_⟩⟩
     have heq:e (u 0,λ i=>u i.succ)=u:=by
      funext i;refine Fin.cases ?_ ?_ i <;> simp[e]
     rwa[heq]
    .
     intro u₁ _ u₂ _ h;have h0:u₁ 0=u₂ 0:=congrArg Sigma.fst h
     have hrest:(λ i:Fin d=>u₁ i.succ)=(λ i:Fin d=>u₂ i.succ):=by
      have:=Sigma.mk.inj_iff.mp h
      exact eq_of_heq this.2
     funext i;refine Fin.cases h0 (λ j=>congrFun hrest j) i
    .
     intro s hs;have hmem:=(mf.mp (mem_sigma.mp hs).2).2;refine⟨e (s.1,s.2),hmem,?_⟩;refine Sigma.ext ?_ (heq_of_eq ?_)
     . simp[e]
     . funext i;simp[e]
   exact_mod_cast hcard_eq
  have hT_lb:(δ/2)*((p:RR)^n 0)<=(T.card:RR):=by
   have hfib_le:∀ v:Fin (n 0)->ZM p,((fib v).card:RR)<=(FC (VT p n'):RR) :=
    λ v=>by exact_mod_cast card_le_univ (fib v)
   have hsplit:∑ v:Fin (n 0)->ZM p,((fib v).card:RR) =
     (∑ v∈T,((fib v).card:RR))+(∑ v∈Tᶜ,((fib v).card:RR)):=by
    rw[Finset.sum_add_sum_compl]
   have hT_sum:∑ v∈T,((fib v).card:RR)<=(T.card:RR)*(FC (VT p n'):RR):=by
    calc
     ∑ v∈T,((fib v).card:RR)
      <= ∑ _v∈T,(FC (VT p n'):RR):=sum_le_sum λ v _=>hfib_le v
     _ =(T.card:RR)*(FC (VT p n'):RR):=by rw[scs,nsmul_eq_mul]
   have hTc_sum:∑ v∈Tᶜ,((fib v).card:RR) <=
     ((p:RR)^n 0)*((δ/2)*(FC (VT p n'):RR)):=by
    calc
     ∑ v∈Tᶜ,((fib v).card:RR)
      <= ∑ _v∈Tᶜ,((δ/2)*(FC (VT p n'):RR)):=by
       refine sum_le_sum λ v hv=>?_;have hnot:v∉T:=mc.mp hv;simp only[T,mf,mu,true_and,not_le] at hnot;exact hnot.le
     _ =(Tᶜ.card:RR)*((δ/2)*(FC (VT p n'):RR)):=by
       rw[scs,nsmul_eq_mul]
     _ <=((p:RR)^n 0)*((δ/2)*(FC (VT p n'):RR)):=by
       gcongr
       have hc:Tᶜ.card<=p^n 0:=by
        have:=card_le_univ Tᶜ
        simpa[card_pi,ZMod.card] using this
       exact_mod_cast hc
   have htot_pos:(0:RR) < (FC (VT p n'):RR):=by
    have hne:Nonempty (VT p n'):=⟨λ _ _=>0⟩;exact ncp.mpr card_pos
   rw[hcard_tot,<- mul_assoc] at hB'
   have hineq:δ*((p:RR)^n 0)*(FC (VT p n'):RR) <=
     ((T.card:RR)+(δ/2)*((p:RR)^n 0))*(FC (VT p n'):RR):=by
    linarith [hB',hB'_sum,hsplit,hT_sum,hTc_sum]
   nlinarith
  obtain⟨U,hU_sub,hU_codim⟩:=z114 hp T (by positivity:0 < δ/2) hT_lb;set l_prev:=Nat.floor ((4:RR)^d*(10:RR)^11 *(lB 2 ((2:RR)^(d+1)/(δ/2)))^10);set l_cur:=Nat.floor ((4:RR)^(d+1)*(10:RR)^11 *(lB 2 ((2:RR)^(d+1+1)/δ))^10)
  have hlog_eq:(2:RR)^(d+1)/(δ/2)=(2:RR)^(d+1+1)/δ:=by
   rw[pow_succ];ring
  have hlog_nonneg:0<=lB 2 ((2:RR)^(d+1+1)/δ):=by
   apply logb_nonneg (by norm_num);have h1:(1:RR)<=(2:RR)^(d+1+1):=one_le_pow₀ (by norm_num);rw[one_le_div hδ];linarith
  have hU_codim_le:n 0-FR (ZM p) U<=l_cur:=by
   apply Nat.le_floor
   have h2_le:2/(δ/2)<=(2:RR)^(d+1+1)/δ:=by
    have h4:(4:RR)<=(2:RR)^(d+1+1):=by
     calc
      (4:RR)=(2:RR)^2:=by norm_num
      _ <=(2:RR)^(d+1+1):=pow_le_pow_right₀ (by norm_num) (by omega)
    have heq:2/(δ/2)=4/δ:=by ring
    rw[heq];exact div_le_div_of_nonneg_right h4 hδ.le
   have hlog_le:lB 2 (2/(δ/2))<=lB 2 ((2:RR)^(d+1+1)/δ) :=
    logb_le_logb_of_le (by norm_num) (by positivity) h2_le
   have hlog2_nn:0<=lB 2 (2/(δ/2)):=by
    apply logb_nonneg (by norm_num)
    have:2/(δ/2)=4/δ:=by ring
    rw[this,one_le_div hδ];linarith
   have h4pow:(1:RR)<=(4:RR)^(d+1):=one_le_pow₀ (by norm_num)
   calc
    ((n 0-FR (ZM p) U:NN):RR)
     <= (10:RR)^11*(lB 2 (2/(δ/2)))^10:=hU_codim
    _ <=(10:RR)^11*(lB 2 ((2:RR)^(d+1+1)/δ))^10:=by gcongr
    _ <=(4:RR)^(d+1)*((10:RR)^11*(lB 2 ((2:RR)^(d+1+1)/δ))^10):=by
      nlinarith [pow_nonneg hlog_nonneg 10]
    _ =(4:RR)^(d+1)*(10:RR)^11*(lB 2 ((2:RR)^(d+1+1)/δ))^10:=by ring
  have h4l_le:4*l_prev<=l_cur:=by
   apply Nat.le_floor
   have hfl:(l_prev:RR)<=(4:RR)^d*(10:RR)^11 *
     (lB 2 ((2:RR)^(d+1+1)/δ))^10:=by
    rw[<- hlog_eq];exact Nat.floor_le (by rw[hlog_eq];positivity)
   calc
    ((4*l_prev:NN):RR)=4*(l_prev:RR):=by push_cast;ring
    _ <=4*((4:RR)^d*(10:RR)^11*(lB 2 ((2:RR)^(d+1+1)/δ))^10):=by
      linarith
    _ =(4:RR)^(d+1)*(10:RR)^11*(lB 2 ((2:RR)^(d+1+1)/δ))^10:=by
      rw[pow_succ];ring
  have hIH:∀ t:{v // v∈T},∃ P:LS p hp n' l_prev,
    ∀ u':VT p n',P.mem u' ->KD (4^d) (z4 '' (fib t.val:Set (VT p n'))) (z4 u'):=by
   intro t
   have ht_lb:(δ/2)*(FC (VT p n'):RR)<=((fib t.val).card:RR) :=
    (mf.mp t.property).2
   exact z59 hp n' (fib t.val) (by positivity) (by linarith) ht_lb
  choose P hP using hIH
  have hTne:T.Nonempty:=by
   have hp0_pos:(0:RR) < (p:RR)^n 0:=pow_pos (ncp.mpr hp.pos) _;have hpos:(0:RR) < (T.card:RR):=lt_of_lt_of_le (by positivity) hT_lb;exact cp.mp (by exact_mod_cast hpos)
  let t0:{v // v∈T}:=⟨hTne.choose,hTne.choose_spec⟩
  have hdecomp:∀ v:Fin (n 0)->ZM p,
    ∃ q:Fin 4->{w // w∈T},v∈U->v=(q 0).val+(q 1).val-(q 2).val-(q 3).val:=by
   intro v
   by_cases hv:v∈U
   .
    obtain⟨a₁,ha₁,a₂,ha₂,a₃,ha₃,a₄,ha₄,heq⟩:=hU_sub v hv
    exact⟨![⟨a₁,ha₁⟩,⟨a₂,ha₂⟩,⟨a₃,ha₃⟩,⟨a₄,ha₄⟩],λ _=>heq⟩
   . exact⟨λ _=>t0,λ h=>absurd h hv⟩
  choose q hq using hdecomp
  let rest:(Fin (n 0)->ZM p)->LS p hp n' l_cur :=
   λ v=>(LS.interFin (by norm_num:0 < 4) (λ i=>P (q v i))).weaken h4l_le
  refine⟨LS.cons U hU_codim_le rest,λ u hu=>?_⟩;obtain⟨hu0,hurest⟩:=hu
  have hu_all:∀ i:Fin 4,(P (q (u 0) i)).mem (λ j=>u j.succ) :=
   (LS.mem_interFin (by norm_num:0 < 4) _ _).mp ((LS.mem_weaken h4l_le _ _).mp hurest)
  have hu0_eq:u 0=(q (u 0) 0).val+(q (u 0) 1).val-(q (u 0) 2).val-(q (u 0) 3).val :=
   hq (u 0) hu0
  have hterm:∀ i:Fin 4,
    KD (4^d) (z4 '' (B':Set (VT p n)))
     (z4 (e ((q (u 0) i).val,λ j=>u j.succ))):=by
   intro i;have hkd:=hP (q (u 0) i) (λ j=>u j.succ) (hu_all i);obtain⟨a,b,f,g,ha,hb,hf,hg,heq⟩:=hkd
   let lift0:Tn p n'->Tn p n:=λ t' idx =>
    (q (u 0) i).val (idx 0)*t' (λ j=>idx j.succ)
   have hlift_pure:∀ w:VT p n',
     lift0 (z4 w)=z4 (e ((q (u 0) i).val,w)):=by
    intro w;funext idx;simp only[lift0,z4,Fin.prod_univ_succ,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
   have hlift_sub:∀ x y:Tn p n',lift0 (x-y)=lift0 x-lift0 y:=by
    intro x y;funext idx;simp[lift0,mul_sub]
   have hlift_sum:∀ {m:NN} (h:Fin m->Tn p n'),lift0 (∑ j,h j)=∑ j,lift0 (h j):=by
    intro m h;funext idx;simp only[lift0,Finset.sum_apply,mul_sum]
   refine⟨a,b,λ j=>lift0 (f j),λ j=>lift0 (g j),ha,hb,?_,?_,?_⟩
   .
    intro j;dsimp only;obtain⟨w,hw,hfw⟩:=hf j;rw[<- hfw,hlift_pure]
    exact⟨e ((q (u 0) i).val,w),(mf.mp hw).2,rfl⟩
   .
    intro j;dsimp only;obtain⟨w,hw,hgw⟩:=hg j;rw[<- hgw,hlift_pure]
    exact⟨e ((q (u 0) i).val,w),(mf.mp hw).2,rfl⟩
   . rw[<- hlift_pure,heq,hlift_sub,hlift_sum,hlift_sum]
  have hlin:z4 u =
    z4 (e ((q (u 0) 0).val,λ j=>u j.succ)) +
    z4 (e ((q (u 0) 1).val,λ j=>u j.succ)) -
    z4 (e ((q (u 0) 2).val,λ j=>u j.succ)) -
    z4 (e ((q (u 0) 3).val,λ j=>u j.succ)):=by
   funext idx;simp only[z4,Fin.prod_univ_succ,e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Pi.add_apply,Pi.sub_apply]
   conv_lhs=>rw[hu0_eq]
   simp only[Pi.add_apply,Pi.sub_apply];ring
  rw[hlin];have hcomb:=(((hterm 0).add (hterm 1)).sub (hterm 2)).sub (hterm 3);exact hcomb.mono (by rw[pow_succ];omega)
lemma LS.inter_orth {p:NN} (hp:p.Prime) :
  ∀ {d:NN} {n:Fin d->NN} {k l:NN} (S:LS p hp n k)
   (W:∀ J:Finset (Fin d),J.Nonempty->SM (ZM p) (Tn p (z2 n J)))
   (_hW:let _:Fact p.Prime:=⟨hp⟩;∀ J hJ,FR (ZM p) (W J hJ)<=l),
  ∃ S':LS p hp n (k+2^d*l),(∀ u:VT p n,S'.mem u->S.mem u) /\(∀ u:VT p n,S'.mem u ->∀ (J:Finset (Fin d)) (hJ:J.Nonempty),∀ w∈W J hJ,tdot w (z4 (λ j:↥J=>u j.val))=0)
 | 0,n,k,l,.nil _ _,_,_=>by
  refine⟨LS.nil n (k+2^0*l),λ _ _=>trivial,λ _ _ J hJ=>?_⟩;obtain⟨x,_⟩:=hJ;exact x.elim0
 | d+1,n,k,l,.cons U hU rest,W,hW=>by
  classical
  let _:Fact p.Prime:=⟨hp⟩;let n':Fin d->NN:=λ i=>n i.succ;let J0:Finset (Fin (d+1)):={0};have hJ0:J0.Nonempty:=⟨0,by simp[J0]⟩
  let embed0:(Fin (n 0)->ZM p)->VT p (z2 n J0) :=
   λ v j a=>v (Fin.cast (congrArg n (mem_singleton.mp j.property)) a)
  have hembed0_pure:∀ (v:Fin (n 0)->ZM p) (idx:TI (z2 n J0)),
    z4 (embed0 v) idx=v (idx ⟨0,mem_singleton_self 0⟩):=by
   intro v idx
   have huniv:(FU:Finset ↥J0)={⟨0,mem_singleton_self 0⟩}:=by
    ext x;simp only[mu,mem_singleton,Subtype.ext_iff,true_iff];exact mem_singleton.mp x.property
   simp only[z4,huniv,Finset.prod_singleton,embed0,Fin.cast_eq_self]
  let Φ0:(Fin (n 0)->ZM p) →ₗ[ZM p] Module.Dual (ZM p) (W J0 hJ0) :=
   {
    toFun:=λ v =>
     {
      toFun:=λ w=>tdot w.val (z4 (embed0 v))
      map_add':=λ w₁ w₂=>z187 w₁.val w₂.val _
      map_smul':=λ c w=>by simp[z172] }
    map_add':=λ v₁ v₂=>by
     ext w
     have hp_add:z4 (embed0 (v₁+v₂)) =
       z4 (embed0 v₁)+z4 (embed0 v₂):=by
      funext idx;simp only[hembed0_pure,Pi.add_apply]
     change tdot w.val (z4 (embed0 (v₁+v₂))) =tdot w.val (z4 (embed0 v₁))+tdot w.val (z4 (embed0 v₂));rw[hp_add,z82]
    map_smul':=λ c v=>by
     ext w
     have hp_smul:z4 (embed0 (c•v))=c•z4 (embed0 v):=by
      funext idx;simp only[hembed0_pure,Pi.smul_apply,smul_eq_mul]
     change tdot w.val (z4 (embed0 (c•v))) =c*tdot w.val (z4 (embed0 v))
     rw[hp_smul,z124] }
  have hker_codim:n 0-FR (ZM p) (LinearMap.ker Φ0)<=l:=by
   have hrn:=LinearMap.finrank_range_add_finrank_ker Φ0;rw[Module.finrank_fin_fun] at hrn
   have hrng:FR (ZM p) (LinearMap.range Φ0)<=l:=by
    calc
     FR (ZM p) (LinearMap.range Φ0)
      <= FR (ZM p) (Module.Dual (ZM p) (W J0 hJ0)):=Submodule.finrank_le _
     _ =FR (ZM p) (W J0 hJ0):=Subspace.dual_finrank_eq
     _ <=l:=hW J0 hJ0
   omega
  let U':SM (ZM p) (Fin (n 0)->ZM p):=U ⊓ LinearMap.ker Φ0
  have hU'_codim:n 0-FR (ZM p) U'<=k+2^(d+1)*l:=by
   have h1:=(z199 hp U (LinearMap.ker Φ0)).trans (Nat.add_le_add hU hker_codim);have h2:1<=2^(d+1):=Nat.one_le_pow _ _ (by norm_num)
   have h3:l<=2^(d+1)*l:=by nlinarith
   dsimp only[U'];omega
  have hpred_mem:∀ {J':Finset (Fin d)} (j:↥(J'.image Fin.succ)),
    ∃ (h0:j.val≠0),j.val.pred h0∈J':=by
   intro J' j;obtain⟨a,haJ,ha⟩:=mi.mp j.property
   have h0:j.val≠0:=by rw[<- ha];exact Fin.succ_ne_zero a
   refine⟨h0,?_⟩
   have hpa:j.val.pred h0=a:=by simp[<- ha]
   rwa[hpa]
  let liftNo0:∀ (J':Finset (Fin d)),
    Tn p (z2 n (J'.image Fin.succ)) →ₗ[ZM p] Tn p (z2 n' J') :=
   λ J' =>
    {
     toFun:=λ w idx' =>
      w (λ j =>
       have h0:j.val≠0:=(hpred_mem j).1
       Fin.cast (congrArg n (Fin.succ_pred j.val h0)) (idx' ⟨j.val.pred h0,(hpred_mem j).2⟩))
     map_add':=λ _ _=>rfl
     map_smul':=λ _ _=>rfl }
  have hpred_ins:∀ {J':Finset (Fin d)} (j:↥(insert 0 (J'.image Fin.succ))) (hj0:j.val≠0),
    j.val.pred hj0∈J':=by
   intro J' j hj0;have himg:j.val∈J'.image Fin.succ:=(mem_insert.mp j.property).resolve_left hj0;obtain⟨b,hbJ,hb⟩:=mi.mp himg
   have hpb:j.val.pred hj0=b:=by simp[<- hb]
   rwa[hpb]
  let contract0:∀ (v:Fin (n 0)->ZM p) (J':Finset (Fin d)),
    Tn p (z2 n (insert 0 (J'.image Fin.succ))) →ₗ[ZM p] Tn p (z2 n' J') :=
   λ v J' =>
    {
     toFun:=λ w idx' =>
      ∑ a:Fin (n 0),w (λ j=>if hj0:j.val=0 then Fin.cast (congrArg n hj0.symm) a else Fin.cast (congrArg n (Fin.succ_pred j.val hj0)) (idx' ⟨j.val.pred hj0,hpred_ins j hj0⟩))*v a
     map_add':=λ w₁ w₂=>by
      funext idx';simp only[Pi.add_apply,add_mul,sum_add_distrib]
     map_smul':=λ c w=>by
      funext idx';simp only[Pi.smul_apply,smul_eq_mul,mul_assoc,<- mul_sum,RingHom.id_apply] }
  let W_next:(Fin (n 0)->ZM p)->∀ J':Finset (Fin d),J'.Nonempty ->
    SM (ZM p) (Tn p (z2 n' J')) :=
   λ v J' hJ' =>
    (W (J'.image Fin.succ) (hJ'.image _)).map (liftNo0 J') ⊔
    (W (insert 0 (J'.image Fin.succ)) ⟨0,mem_insert_self _ _⟩).map (contract0 v J')
  have hW_next:∀ v J' hJ',FR (ZM p) (W_next v J' hJ')<=2*l:=by
   intro v J' hJ';have hsup:=Submodule.finrank_sup_add_finrank_inf_eq
    ((W (J'.image Fin.succ) (hJ'.image _)).map (liftNo0 J'))
    ((W (insert 0 (J'.image Fin.succ)) ⟨0,mem_insert_self _ _⟩).map (contract0 v J'))
   have h1:=(Submodule.finrank_map_le (liftNo0 J') (W (J'.image Fin.succ) (hJ'.image _))).trans
    (hW (J'.image Fin.succ) (hJ'.image _))
   have h2:=(Submodule.finrank_map_le (contract0 v J')
    (W (insert 0 (J'.image Fin.succ)) ⟨0,mem_insert_self _ _⟩)).trans
    (hW (insert 0 (J'.image Fin.succ)) ⟨0,mem_insert_self _ _⟩)
   dsimp only[W_next];omega
  have hIH:∀ v:Fin (n 0)->ZM p,
    ∃ R:LS p hp n' (k+2^d*(2*l)),(∀ u',R.mem u'->(rest v).mem u') /\(∀ u',R.mem u'->∀ J' hJ',∀ w'∈W_next v J' hJ',tdot w' (z4 (λ j:↥J'=>u' j.val))=0) :=
   λ v=>LS.inter_orth hp (rest v) (W_next v) (hW_next v)
  choose R hR_sub hR_orth using hIH
  have heq_param:k+2^d*(2*l)<=k+2^(d+1)*l:=by
   rw[pow_succ];apply Nat.le_of_eq;ring
  let S':LS p hp n (k+2^(d+1)*l) :=
   LS.cons U' hU'_codim (λ v=>(R v).weaken heq_param)
  have hfin_cast_apply:∀ {ι:Type} {m:ι->NN} (f:(i:ι)->Fin (m i))
    {a b:ι} (h:a=b),Fin.cast (congrArg m h) (f a)=f b:=by
   intro ι m f a b h;subst h;rfl
  have hcase_ins:∀ (u:VT p n) (J':Finset (Fin d)) (hJ'ne:J'.Nonempty)
    (w:Tn p (z2 n (insert 0 (J'.image Fin.succ)))),
    tdot w (z4 (λ j:↥(insert 0 (J'.image Fin.succ))=>u j.val)) =tdot (contract0 (u 0) J' w) (z4 (λ j:↥J'=>u j.val.succ)):=by
   intro u J' _ w;unfold tdot contract0 z4;dsimp only[LinearMap.coe_mk,AddHom.coe_mk];let eIdx:Fin (n 0) × TI (z2 n' J') ≃
     TI (z2 n (insert 0 (J'.image Fin.succ))) :=
    {
     toFun:=λ p j =>
      if hj0:j.val=0 then Fin.cast (congrArg n hj0.symm) p.1 else
       Fin.cast (congrArg n (Fin.succ_pred j.val hj0)) (p.2 ⟨j.val.pred hj0,hpred_ins j hj0⟩)
     invFun:=λ idx =>
      (idx ⟨0,mem_insert_self _ _⟩,λ j=>idx ⟨j.val.succ,mem_insert_of_mem (mem_image_of_mem _ j.property)⟩)
     left_inv:=λ p=>by
      apply Prod.ext
      . simp
      .
       funext j;have hne:j.val.succ≠0:=Fin.succ_ne_zero j.val;dsimp only;rw[dif_neg hne];exact hfin_cast_apply (m:=λ x:↥J'=>n x.val.succ) p.2
        (a:=⟨j.val.succ.pred hne,hpred_ins ⟨j.val.succ,mem_insert_of_mem (mem_image_of_mem _ j.property)⟩ hne⟩)
        (b:=j) (Subtype.ext (@Fin.pred_succ d j.val hne))
     right_inv:=λ idx=>by
      funext j;dsimp only
      split_ifs with hj0
      .
       exact hfin_cast_apply (m:=λ x:↥(insert 0 (J'.image Fin.succ))=>n x.val) idx
        (a:=⟨0,mem_insert_self _ _⟩) (b:=j) (Subtype.ext hj0.symm)
      .
       exact hfin_cast_apply (m:=λ x:↥(insert 0 (J'.image Fin.succ))=>n x.val) idx
        (a:=⟨(j.val.pred hj0).succ,mem_insert_of_mem (mem_image_of_mem _ (hpred_ins j hj0))⟩)
        (b:=j) (Subtype.ext (Fin.succ_pred j.val hj0)) }
   rw[<- sum_comp eIdx,sum_prod_type_right];refine scg rfl λ idx' _=>?_;rw[sum_mul];refine scg rfl λ a _=>?_
   have hprod:∏ j:↥(insert 0 (J'.image Fin.succ)),u j.val (eIdx (a,idx') j) =
     u 0 a*∏ j:↥J',u j.val.succ (idx' j):=by
    let j0:↥(insert 0 (J'.image Fin.succ)):=⟨0,mem_insert_self _ _⟩;rw[<- Finset.mul_prod_erase _ _ (mu j0)]
    have hfirst:u j0.val (eIdx (a,idx') j0)=u 0 a:=by
     dsimp only[j0,eIdx,Equiv.coe_fn_mk];rw[dif_pos rfl];rfl
    rw[hfirst];congr 1;refine (Finset.prod_bij (λ (j:↥J') _ =>(⟨j.val.succ,mem_insert_of_mem (mem_image_of_mem _ j.property)⟩ :↥(insert 0 (J'.image Fin.succ)))) ?_ ?_ ?_ ?_).symm
    .
     intro j _;refine me.mpr ⟨?_,mu _⟩;intro h;exact Fin.succ_ne_zero j.val (congrArg Subtype.val h)
    .
     intro j₁ _ j₂ _ h;exact Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h))
    .
     intro x hx;have hx0:x.val≠0:=λ h=>(me.mp hx).1 (Subtype.ext h);have hximg:x.val∈J'.image Fin.succ:=(mem_insert.mp x.property).resolve_left hx0;obtain⟨b,hbJ,hb⟩:=mi.mp hximg
     exact⟨⟨b,hbJ⟩,mu _,Subtype.ext hb⟩
    .
     intro j _;have hne:j.val.succ≠0:=Fin.succ_ne_zero j.val;dsimp only[eIdx,Equiv.coe_fn_mk];rw[dif_neg hne];congr 1
   rw[hprod];dsimp only[eIdx,Equiv.coe_fn_mk];ring
  have hcase_no0:∀ (u:VT p n) (J':Finset (Fin d))
    (w:Tn p (z2 n (J'.image Fin.succ))),
    tdot w (z4 (λ j:↥(J'.image Fin.succ)=>u j.val)) =tdot (liftNo0 J' w) (z4 (λ j:↥J'=>u j.val.succ)):=by
   intro u J' w;unfold tdot liftNo0 z4;dsimp only[LinearMap.coe_mk,AddHom.coe_mk]
   let eIdx:TI (z2 n' J') ≃ TI (z2 n (J'.image Fin.succ)) :=
    {
     toFun:=λ idx' j =>
      have h0:j.val≠0:=(hpred_mem j).1
      Fin.cast (congrArg n (Fin.succ_pred j.val h0)) (idx' ⟨j.val.pred h0,(hpred_mem j).2⟩)
     invFun:=λ idx j=>idx ⟨j.val.succ,mem_image_of_mem _ j.property⟩
     left_inv:=λ idx'=>by
      funext j;dsimp only
      generalize_proofs h1 h2 h3 pf1 pf2
      have heq:(⟨j.val.succ.pred h3,pf2⟩:↥J')=j:=Subtype.ext (@Fin.pred_succ d j.val h3);exact hfin_cast_apply (m:=λ x:↥J'=>n x.val.succ) idx' heq
     right_inv:=λ idx=>by
      funext j;exact hfin_cast_apply (m:=λ x:↥(J'.image Fin.succ)=>n x.val) idx
       (a:=⟨(j.val.pred (hpred_mem j).1).succ,mem_image_of_mem _ (hpred_mem j).2⟩)
       (b:=j) (Subtype.ext (Fin.succ_pred j.val (hpred_mem j).1)) }
   rw[<- sum_comp eIdx];refine scg rfl λ idx' _=>?_;congr 1
   refine (Finset.prod_bij (λ (j:↥J') _ =>(⟨j.val.succ,mem_image_of_mem _ j.property⟩:↥(J'.image Fin.succ))) (λ _ _=>mu _) (λ j₁ _ j₂ _ h=>Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h))) (λ x _=>by
     obtain⟨b,hbJ,hb⟩:=mi.mp x.property
     exact⟨⟨b,hbJ⟩,mu _,Subtype.ext hb⟩)
    (λ j _=>by
     dsimp only[eIdx,Equiv.coe_fn_mk]
     congr 1)).symm
  refine⟨S',?_,?_⟩
  .
   intro u hu
   exact⟨hu.1.1,hR_sub (u 0) _ ((LS.mem_weaken heq_param _ _).mp hu.2)⟩
  .
   intro u hu J hJ w hw;have hu0_ker:u 0∈LinearMap.ker Φ0:=hu.1.2;have hR_u:(R (u 0)).mem (λ i=>u i.succ):=(LS.mem_weaken heq_param _ _).mp hu.2
   have htr:∀ (K:Finset (Fin (d+1))) (_:J=K) (hK:K.Nonempty),
     ∃ wK:Tn p (z2 n K),wK∈W K hK /\tdot w (z4 (λ j:↥J=>u j.val)) =tdot wK (z4 (λ j:↥K=>u j.val)):=by
    rintro K rfl _
    exact⟨w,hw,rfl⟩
   let J':Finset (Fin d):=FU.filter (λ i:Fin d=>i.succ∈J)
   by_cases h0J:(0:Fin (d+1))∈J
   .
    by_cases hJ'ne:J'.Nonempty
    .
     have hJ_eq:J=insert 0 (J'.image Fin.succ):=by
      ext x;simp only[mem_insert,mi,mf,mu,true_and,J'];constructor
      .
       intro hx
       refine Fin.cases (λ _=>Or.inl rfl) (λ y hy=>Or.inr ⟨y,hy,rfl⟩) x hx
      .
       rintro (rfl | ⟨y,hy,rfl⟩)
       . exact h0J
       . exact hy
     obtain⟨w1,hw1,htdot_tr⟩:=htr (insert 0 (J'.image Fin.succ)) hJ_eq ⟨0,mem_insert_self _ _⟩;rw[htdot_tr,hcase_ins u J' hJ'ne w1];exact hR_orth (u 0) _ hR_u J' hJ'ne _ (Submodule.mem_sup_right ⟨w1,hw1,rfl⟩)
    .
     have hJ_eq:J=J0:=by
      ext x;simp only[J0,mem_singleton]
      refine Fin.cases (by simp[h0J]) (λ y=>?_) x
      simp only[Fin.succ_ne_zero,iff_false];intro hy;exact hJ'ne ⟨y,mf.mpr ⟨mu _,hy⟩⟩
     obtain⟨w0,hw0,htdot_tr⟩:=htr J0 hJ_eq hJ0;rw[htdot_tr]
     have hfun:(λ j:↥J0=>u j.val)=embed0 (u 0):=by
      funext j a
      cases j with
      | mk x hx =>
       have hx0:x=0:=mem_singleton.mp hx;subst hx0;rfl
     rw[hfun];exact LinearMap.ext_iff.mp (LinearMap.mem_ker.mp hu0_ker) ⟨w0,hw0⟩
   .
    have hJ'ne:J'.Nonempty:=by
     obtain⟨x,hx⟩:=hJ
     refine Fin.cases (λ h=>absurd h h0J) (λ y hy=>⟨y,mf.mpr ⟨mu _,hy⟩⟩) x hx
    have hJ_eq:J=J'.image Fin.succ:=by
     ext x;simp only[mi,mf,mu,true_and,J']
     refine Fin.cases (by simp[h0J]) (λ y=>by simp) x
    obtain⟨w2,hw2,htdot_tr⟩:=htr (J'.image Fin.succ) hJ_eq (hJ'ne.image _);rw[htdot_tr,hcase_no0 u J' w2];exact hR_orth (u 0) _ hR_u J' hJ'ne _ (Submodule.mem_sup_left ⟨w2,hw2,rfl⟩)
structure TS (p:NN) {α:Type*} [Fintype α] (n:α->NN) where
 size:NN
 pos:0 < size
 val:Fin size->Tn p n
open Classical in
noncomputable def TS.zeroCount {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (Q:TS p n) (r:Tn p n):NN :=
 (FU.filter (λ i:Fin Q.size=>tdot r (Q.val i)=0)).card
noncomputable def TS.ofFinset {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  (S:Finset (Tn p n)) (hS:S.Nonempty):TS p n where
 size:=S.card
 pos:=cp.mpr hS
 val i:=((equivFinOfCardEq (card_coe S)).symm i).val
def TS.rep {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  (Q:TS p n) (c:NN) (hc:0 < c):TS p n where
 size:=c*Q.size
 pos:=Nat.mul_pos hc Q.pos
 val i:=Q.val ⟨i.val % Q.size,Nat.mod_lt _ Q.pos⟩
lemma TS.zeroCount_rep {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (Q:TS p n) (c:NN) (hc:0 < c) (r:Tn p n) :
  (Q.rep c hc).zeroCount r=c*Q.zeroCount r:=by
 classical
 unfold TS.zeroCount TS.rep;dsimp only;let e:Fin c × Fin Q.size ≃ Fin (c*Q.size):=finProdFinEquiv
 have hbij:(FU.filter (λ i:Fin (c*Q.size) =>
    tdot r (Q.val ⟨i.val % Q.size,Nat.mod_lt _ Q.pos⟩)=0)).card =
   ((FU:Finset (Fin c)) ×ˢ FU.filter (λ j:Fin Q.size=>tdot r (Q.val j)=0)).card:=by
  refine card_bij (λ i _=>e.symm i) ?_ ?_ ?_
  .
   intro i hi;have h0:=(mf.mp hi).2;refine mem_product.mpr ⟨mu _,mf.mpr ⟨mu _,?_⟩⟩
   have hmod:(e.symm i).2=⟨i.val % Q.size,Nat.mod_lt _ Q.pos⟩:=by
    apply Fin.ext;simp[e,finProdFinEquiv]
   rwa[hmod]
  . intro i₁ _ i₂ _ h;exact e.symm.injective h
  .
   intro p hp;have h0:=(mf.mp (mem_product.mp hp).2).2;refine⟨e p,mf.mpr ⟨mu _,?_⟩,e.symm_apply_apply p⟩
   have hmod:(⟨(e p).val % Q.size,Nat.mod_lt _ Q.pos⟩:Fin Q.size)=p.2:=by
    apply Fin.ext;simp only[e,finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_mk];rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]
   rwa[hmod]
 rw[hbij,card_product,card_univ,card_fin]
noncomputable def TS.equalizeUnion {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {m:NN} (hm:0 < m) (F:Fin m->TS p n):TS p n :=
 let L:NN:=∏ i:Fin m,(F i).size;have hL:0 < L:=Finset.prod_pos λ i _=>(F i).pos
 {
  size:=m*L
  pos:=Nat.mul_pos hm hL
  val:=λ idx =>
   let ij:=finProdFinEquiv.symm idx
   (F ij.1).val ⟨ij.2.val % (F ij.1).size,Nat.mod_lt _ (F ij.1).pos⟩ }
lemma TS.equalizeUnion_val_mem {p:NN} {α:Type*} [Fintype α] {n:α->NN}
  {m:NN} (hm:0 < m) (F:Fin m->TS p n) (idx:Fin (equalizeUnion hm F).size) :
  ∃ (i:Fin m) (j:Fin (F i).size),(equalizeUnion hm F).val idx=(F i).val j:=by
 let ij:=finProdFinEquiv.symm idx
 exact⟨ij.1,⟨ij.2.val % (F ij.1).size,Nat.mod_lt _ (F ij.1).pos⟩,rfl⟩
lemma TS.zeroCount_equalizeUnion {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  {m:NN} (hm:0 < m) (F:Fin m->TS p n) (r:Tn p n) :
  ((equalizeUnion hm F).zeroCount r:RR)/((equalizeUnion hm F).size:RR) =(∑ i:Fin m,((F i).zeroCount r:RR)/((F i).size:RR))/(m:RR):=by
 classical
 set L:NN:=∏ i:Fin m,(F i).size;have hL:0 < L:=Finset.prod_pos λ i _=>(F i).pos;have hdiv:∀ i:Fin m,(F i).size ∣ L:=λ i=>Finset.dvd_prod_of_mem _ (mu i)
 have hcount:(equalizeUnion hm F).zeroCount r =
   ∑ i:Fin m,(L/(F i).size)*(F i).zeroCount r:=by
  unfold TS.zeroCount TS.equalizeUnion;dsimp only;let e:Fin m × Fin L ≃ Fin (m*L):=finProdFinEquiv
  have hbij:(FU.filter (λ idx:Fin (m*L) =>
     tdot r ((F (finProdFinEquiv.symm idx).1).val ⟨(finProdFinEquiv.symm idx).2.val % (F (finProdFinEquiv.symm idx).1).size,Nat.mod_lt _ (F (finProdFinEquiv.symm idx).1).pos⟩)=0)).card =
    ((FU:Finset (Fin m)).sigma (λ i =>FU.filter (λ t:Fin L =>tdot r ((F i).val ⟨t.val % (F i).size,Nat.mod_lt _ (F i).pos⟩)=0))).card:=by
   refine card_bij (λ idx _=>⟨(e.symm idx).1,(e.symm idx).2⟩) ?_ ?_ ?_
   .
    intro idx hidx;exact mem_sigma.mpr ⟨mu _,mf.mpr ⟨mu _,(mf.mp hidx).2⟩⟩
   .
    intro idx₁ _ idx₂ _ h;have h1:(e.symm idx₁).1=(e.symm idx₂).1:=congrArg Sigma.fst h;have h2:(e.symm idx₁).2=(e.symm idx₂).2:=eq_of_heq (Sigma.mk.inj_iff.mp h).2;exact e.symm.injective (Prod.ext h1 h2)
   .
    intro s hs;have h0:=(mf.mp (mem_sigma.mp hs).2).2;refine⟨e (s.1,s.2),mf.mpr ⟨mu _,?_⟩,?_⟩
    .
     change tdot r ((F (e.symm (e (s.1,s.2))).1).val _)=0;rw[e.symm_apply_apply];exact h0
    . simp[e.symm_apply_apply]
  rw[hbij,card_sigma];refine scg rfl λ i _=>?_;set c:=L/(F i).size;have hLeq:c*(F i).size=L:=Nat.div_mul_cancel (hdiv i);have hc:0 < c:=Nat.div_pos (Nat.le_of_dvd hL (hdiv i)) (F i).pos;have hrep:=(F i).zeroCount_rep c hc r;unfold TS.zeroCount TS.rep at hrep;dsimp only at hrep;rw[<- hrep];refine card_bij (λ t _=>⟨t.val,hLeq.symm ▸ t.isLt⟩) ?_ ?_ ?_
  .
   intro t ht;exact mf.mpr ⟨mu _,(mf.mp ht).2⟩
  .
   intro t₁ _ t₂ _ h;exact Fin.ext (Fin.mk.inj h)
  .
   intro t ht
   exact⟨⟨t.val,hLeq ▸ t.isLt⟩,mf.mpr ⟨mu _,(mf.mp ht).2⟩,Fin.ext rfl⟩
 have hLpos:(0:RR) < (L:RR):=by exact_mod_cast hL
 have hmpos:(0:RR) < (m:RR):=by exact_mod_cast hm
 have hsize:((equalizeUnion hm F).size:RR)=(m:RR)*(L:RR):=by
  dsimp[TS.equalizeUnion,L];push_cast;rfl
 rw[hcount,hsize,Nat.cast_sum];rw[div_eq_div_iff (mul_ne_zero hmpos.ne' hLpos.ne') hmpos.ne']
 have hrhs:(∑ i:Fin m,((F i).zeroCount r:RR)/((F i).size:RR))*((m:RR)*(L:RR)) =
   (∑ i:Fin m,((L/(F i).size:NN):RR)*((F i).zeroCount r:RR))*(m:RR):=by
  rw[mul_comm (m:RR) (L:RR),<- mul_assoc,sum_mul];congr 1;refine scg rfl λ i _=>?_
  have hFpos:(0:RR) < ((F i).size:RR):=by exact_mod_cast (F i).pos
  have hmul:((L/(F i).size:NN):RR)*((F i).size:RR)=(L:RR):=by
   exact_mod_cast Nat.div_mul_cancel (hdiv i)
  field_simp[hFpos.ne']
  rw[<- hmul];ring
 push_cast;exact hrhs.symm
noncomputable def TS.tensorFamily {p:NN} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I:Finset α)
  (Q':TS p (z2 n I))
  (Qs:Fin Q'.size->TS p (z2 n Iᶜ)):TS p n :=
 TS.equalizeUnion Q'.pos λ i =>
  {
   size:=(Qs i).size
   pos:=(Qs i).pos
   val:=λ j=>z7 I (Q'.val i) ((Qs i).val j) }
lemma TS.zeroCount_tensorFamily {p:NN} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I:Finset α)
  (Q':TS p (z2 n I))
  (Qs:Fin Q'.size->TS p (z2 n Iᶜ))
  (r:Tn p n) :
  ((tensorFamily I Q' Qs).zeroCount r:RR)/((tensorFamily I Q' Qs).size:RR) =(∑ i:Fin Q'.size,((Qs i).zeroCount (z5 I r (Q'.val i)):RR)/((Qs i).size:RR)) / (Q'.size:RR):=by
 classical
 rw[tensorFamily,zeroCount_equalizeUnion];congr 1;refine scg rfl λ i _=>?_
 have hzc:TS.zeroCount (TS.mk (Qs i).size (Qs i).pos
   (λ j=>z7 I (Q'.val i) ((Qs i).val j))) r =
   (Qs i).zeroCount (z5 I r (Q'.val i)):=by
  unfold TS.zeroCount;dsimp only;simp_rw[z123]
 rw[hzc]
lemma z14 {R M:Type*} [DivisionRing R] [AddCommGroup M] [Module R M]
  {A B:SM R M} (h:A=B):FR R A=FR R B:=by
 subst h;rfl
def ID {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (d₀:α) (k:NN) (r:Tn p n):Prop :=
 let _:Fact p.Prime:=⟨hp⟩
 ∃ H:∀ I:Finset α,I.Nonempty->d₀∉I->SM (ZM p) (Tn p (z2 n Iᶜ)),(∀ I hI hd,FR (ZM p) (H I hI hd)<=k) /\r∈⨆ (I:Finset α) (hI:I.Nonempty) (hd:d₀∉I),z3 Iᶜ (H I hI hd)
lemma ID.zero {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (d₀:α) (k:NN):ID hp (n:=n) d₀ k 0:=by
 let _:Fact p.Prime:=⟨hp⟩;refine⟨λ _ _ _=>⊥,λ _ _ _=>by simp,Submodule.zero_mem _⟩
lemma ID.mono {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {d₀:α} {k₁ k₂:NN} {r:Tn p n}
  (hk:k₁<=k₂) (hr:ID hp d₀ k₁ r):ID hp d₀ k₂ r:=by
 obtain⟨H,hH,hmem⟩:=hr
 exact⟨H,λ I hI hd=>(hH I hI hd).trans hk,hmem⟩
lemma ID.smul {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {d₀:α} {k:NN} {r:Tn p n}
  (c:ZM p) (hr:ID hp d₀ k r):ID hp d₀ k (c•r):=by
 obtain⟨H,hH,hmem⟩:=hr
 exact⟨H,hH,Submodule.smul_mem _ c hmem⟩
lemma ID.neg {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {d₀:α} {k:NN} {r:Tn p n}
  (hr:ID hp d₀ k r):ID hp d₀ k (-r):=by
 obtain⟨H,hH,hmem⟩:=hr
 exact⟨H,hH,Submodule.neg_mem _ hmem⟩
lemma ID.add {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {d₀:α} {k₁ k₂:NN} {r₁ r₂:Tn p n}
  (h₁:ID hp d₀ k₁ r₁) (h₂:ID hp d₀ k₂ r₂) :
  ID hp d₀ (k₁+k₂) (r₁+r₂):=by
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨H₁,hH₁,hm₁⟩:=h₁;obtain⟨H₂,hH₂,hm₂⟩:=h₂;refine⟨λ I hI hd=>H₁ I hI hd ⊔ H₂ I hI hd,λ I hI hd=>?_,?_⟩
 .
  have hsup:=Submodule.finrank_sup_add_finrank_inf_eq (H₁ I hI hd) (H₂ I hI hd);have h1:=hH₁ I hI hd;have h2:=hH₂ I hI hd;dsimp only;omega
 .
  have hle1:(⨆ (I:Finset α) (hI:I.Nonempty) (hd:d₀∉I),z3 Iᶜ (H₁ I hI hd)) <=
    (⨆ (I:Finset α) (hI:I.Nonempty) (hd:d₀∉I),z3 Iᶜ (H₁ I hI hd ⊔ H₂ I hI hd)) :=
   iSup_mono λ I=>iSup_mono λ hI=>iSup_mono λ hd=>z30 Iᶜ le_sup_left
  have hle2:(⨆ (I:Finset α) (hI:I.Nonempty) (hd:d₀∉I),z3 Iᶜ (H₂ I hI hd)) <=
    (⨆ (I:Finset α) (hI:I.Nonempty) (hd:d₀∉I),z3 Iᶜ (H₁ I hI hd ⊔ H₂ I hI hd)) :=
   iSup_mono λ I=>iSup_mono λ hI=>iSup_mono λ hd=>z30 Iᶜ le_sup_right
  exact Submodule.add_mem _ (hle1 hm₁) (hle2 hm₂)
lemma ID.sub {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {d₀:α} {k₁ k₂:NN} {r₁ r₂:Tn p n}
  (h₁:ID hp d₀ k₁ r₁) (h₂:ID hp d₀ k₂ r₂) :
  ID hp d₀ (k₁+k₂) (r₁-r₂):=by
 rw[sub_eq_add_neg];exact h₁.add h₂.neg
lemma ID.sum {p:NN} (hp:p.Prime) {α ι:Type*} [Fintype α] [DE α]
  {n:α->NN} {d₀:α} {k:NN} (S:Finset ι) (f:ι->Tn p n)
  (hf:∀ i∈S,ID hp d₀ k (f i)) :
  ID hp d₀ (S.card*k) (∑ i∈S,f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[ID.zero]
 | insert a S ha ih =>
  rw[sum_insert ha,card_insert_of_notMem ha,Nat.succ_mul,add_comm];exact (hf a (mem_insert_self _ _)).add
   (ih λ i hi=>hf i (mem_insert_of_mem hi))
lemma ID.of_liftSubspace {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (d₀:α) {J:Finset α} (hJne:J.Nonempty) (hJprop:J≠FU)
  {W:SM (ZM p) (Tn p (z2 n J))} {k:NN}
  (hW:let _:Fact p.Prime:=⟨hp⟩;FR (ZM p) W<=k)
  {r:Tn p n} (hr:r∈z3 J W) :
  ID hp d₀ k r:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 by_cases hd:d₀∉J
 .
  obtain⟨W',hW',hr'⟩:=z53 hp J hr;refine⟨λ I _ _=>if h:I=J then h ▸ W' else ⊥,λ I _ _=>?_,?_⟩
  .
   dsimp only
   by_cases h:I=J
   .
    rw[z14 (dif_pos h)];subst h;exact hW'.trans hW
   . rw[z14 (dif_neg h)];simp
  .
   have hle:z3 Jᶜ W' <=
     ⨆ (I:Finset α) (hI:I.Nonempty) (hd':d₀∉I),z3 Iᶜ (if h:I=J then h ▸ W' else ⊥):=by
    refine le_trans ?_ (le_iSup_of_le J (le_iSup_of_le hJne (le_iSup_of_le hd le_rfl)))
    simp
   exact hle hr'
 .
  push Not at hd
  have hJc_ne:Jᶜ.Nonempty:=by
   rw[nonempty_iff_ne_empty];intro hempty;apply hJprop;ext x
   have:x∉Jᶜ:=by simp[hempty]
   simpa using this
  have hd_not:d₀∉Jᶜ:=by simp[hd]
  let W':SM (ZM p) (Tn p (z2 n Jᶜᶜ)) :=
   W.map (z63 J).symm.toLinearMap
  have hW'_le:FR (ZM p) W'<=k:=by
   calc
    FR (ZM p) W'<=FR (ZM p) W:=Submodule.finrank_map_le _ _
    _ <=k:=hW
  have hr':r∈z3 Jᶜᶜ W':=by
   intro idx_Jc;have hmem:z17 J r (λ i=>idx_Jc ⟨i.val,by simp[i.property]⟩)∈W:=hr _;refine⟨z17 J r (λ i=>idx_Jc ⟨i.val,by simp[i.property]⟩),hmem,?_⟩;funext idx_Jcc;dsimp[z63,z17];congr 1;funext i;dsimp[z10]
   by_cases hi:i∈J
   . simp[hi]
   . simp[hi]
  refine⟨λ I _ _=>if h:I=Jᶜ then h ▸ W' else ⊥,λ I _ _=>?_,?_⟩
  .
   dsimp only
   by_cases h:I=Jᶜ
   .
    rw[z14 (dif_pos h)];subst h;exact hW'_le
   . rw[z14 (dif_neg h)];simp
  .
   have hle:z3 Jᶜᶜ W' <=
     ⨆ (I:Finset α) (hI:I.Nonempty) (hd':d₀∉I),z3 Iᶜ (if h:I=Jᶜ then h ▸ W' else ⊥):=by
    refine le_trans ?_ (le_iSup_of_le Jᶜ (le_iSup_of_le hJc_ne (le_iSup_of_le hd_not le_rfl)))
    simp
   exact hle hr'
def IF {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (k:NN) (η:RR) (Q:TS p n):Prop :=
 let _:Fact p.Prime:=⟨hp⟩
 ∃ V:∀ I:Finset α,I.Nonempty->SM (ZM p) (Tn p (z2 n I)),(∀ I hI,FR (ZM p) (V I hI)<=k) /\∀ r:Tn p n,(1-η)*(Q.size:RR)<=(Q.zeroCount r:RR) ->r∈⨆ (I:Finset α) (hI:I.Nonempty),z3 I (V I hI)
lemma IF.mono_k {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {k₁ k₂:NN} {η:RR} {Q:TS p n}
  (hk:k₁<=k₂) (hQ:IF hp k₁ η Q):IF hp k₂ η Q:=by
 obtain⟨V,hV,hF⟩:=hQ
 exact⟨V,λ I hI=>(hV I hI).trans hk,hF⟩
lemma IF.mono_η {p:NN} {hp:p.Prime} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} {k:NN} {η₁ η₂:RR} {Q:TS p n}
  (hη:η₂<=η₁) (hQ:IF hp k η₁ Q):IF hp k η₂ Q:=by
 obtain⟨V,hV,hF⟩:=hQ;refine⟨V,hV,λ r hr=>hF r ?_⟩;have hpos:(0:RR)<=(Q.size:RR):=ncg _;nlinarith
def z74 (p d:NN) (hp:p.Prime):Prop :=
 let _:NeZero p:=⟨hp.ne_zero⟩
 ∃ (K:NN) (η C:RR) (e:NN),0 < K/\0 < η/\η<=1/4/\1<=C /\∀ {α:Type} [Fintype α] [DE α],FC α=d ->∀ (n:α->NN) (B':Finset (VT p n)) {δ:RR},0 < δ->δ<=1/2 ->δ*(FC (VT p n):RR)<=(B'.card:RR) ->∃ Q:TS p n,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K (z4 '' (B':Set (VT p n))) (Q.val i)) /\IF hp (Nat.floor (C*(lB 2 (2/δ))^e)) η Q
lemma z130 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (S:Finset (Tn p n)) (hS:S.Nonempty) (r:Tn p n) :
  (TS.ofFinset S hS).zeroCount r =(S.filter (λ u=>tdot r u=0)).card:=by
 classical
 unfold TS.zeroCount TS.ofFinset;dsimp only;let eqv:=(equivFinOfCardEq (card_coe S)).symm;refine card_bij (λ i _=>(eqv i).val) ?_ ?_ ?_
 .
  intro i hi;exact mf.mpr ⟨(eqv i).property,(mf.mp hi).2⟩
 .
  intro i₁ _ i₂ _ h;exact eqv.injective (Subtype.ext h)
 .
  intro u hu;obtain⟨huS,hu0⟩:=mf.mp hu;refine⟨eqv.symm ⟨u,huS⟩,mf.mpr ⟨mu _,?_⟩,?_⟩
  .
   change tdot r (eqv (eqv.symm ⟨u,huS⟩)).val=0;rw[eqv.apply_symm_apply];exact hu0
  . exact congrArg Subtype.val (eqv.apply_symm_apply ⟨u,huS⟩)
lemma z61 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (U:SM (ZM p) (Tn p n))
  (Uf:Finset (Tn p n)) (hUf:∀ u,u∈Uf<->u∈U)
  (r:Tn p n)
  (hgt:Uf.card < 2*(Uf.filter (λ u=>tdot r u=0)).card) :
  ∀ u∈U,tdot r u=0:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;intro u hu
 by_contra hne
 set K:Finset (Tn p n):=Uf.filter (λ w=>tdot r w=0)
 have hK_shift:∀ c:ZM p,(K.image (λ w=>w+c•u)).card=K.card:=λ c =>
  card_image_of_injective K (λ a b h=>add_right_cancel h)
 have hdisj:Disjoint K (K.image (λ w=>w+(1:ZM p)•u)):=by
  rw[disjoint_left];intro x hxK hxImg;obtain⟨w,hwK,rfl⟩:=mi.mp hxImg;have h1:tdot r (w+(1:ZM p)•u)=0:=(mf.mp hxK).2;have h2:tdot r w=0:=(mf.mp hwK).2;rw[z82,z124,h2,zero_add,one_mul] at h1;exact hne h1
 have hsub1:K⊆Uf:=filter_subset _ _
 have hsub2:K.image (λ w=>w+(1:ZM p)•u)⊆Uf:=by
  intro x hx;obtain⟨w,hwK,rfl⟩:=mi.mp hx;exact (hUf _).mpr (U.add_mem ((hUf w).mp (mf.mp hwK).1) (U.smul_mem 1 hu))
 have hle:=clc (Finset.union_subset hsub1 hsub2);rw[Finset.card_union_of_disjoint hdisj,hK_shift 1] at hle;omega
lemma z220 {p:NN} (hp:p.Prime):z74 p 1 hp:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;refine⟨2,1/4,(10:RR)^11,10,by norm_num,by norm_num,le_rfl,by norm_num,?_⟩;intro α _ _ hcard n B' δ hδ hδ_le hB';have hcard1:FC α=1:=hcard;have hnonempty:Nonempty α:=Fintype.card_pos_iff.mp (by omega);let a₀:α:=Classical.arbitrary α
 have huniq:∀ x:α,x=a₀:=λ x =>
  Fintype.card_le_one_iff.mp (by omega) x a₀
 let eVec:VT p n ≃ (Fin (n a₀)->ZM p) :=
  {
   toFun:=λ u=>u a₀
   invFun:=λ v x=>(huniq x) ▸ v
   left_inv:=λ u=>by
    funext x;cases huniq x;rfl
   right_inv:=λ v=>by
    dsimp }
 let A:Finset (Fin (n a₀)->ZM p):=B'.image eVec;have hA_card:A.card=B'.card:=card_image_of_injective B' eVec.injective
 have htot_card:FC (VT p n)=p^n a₀:=by
  rw[card_congr eVec];simp[card_pi,ZMod.card]
 have hA_lb:δ*((p:RR)^n a₀)<=(A.card:RR):=by
  have htot_r:(FC (VT p n):RR)=(p:RR)^n a₀:=by exact_mod_cast htot_card
  rw[hA_card,<- htot_r];exact hB'
 obtain⟨U,hU_sub,hU_codim⟩:=z114 hp A hδ hA_lb
 let emb:(Fin (n a₀)->ZM p) ≃ₗ[ZM p] Tn p n :=
  {
   toFun:=λ v idx=>v (idx a₀)
   invFun:=λ t j=>t (λ x=>(huniq x) ▸ j)
   left_inv:=λ v=>by funext j;dsimp
   right_inv:=λ t=>by
    funext idx;dsimp;congr 1;funext x;cases huniq x;rfl
   map_add':=λ _ _=>rfl
   map_smul':=λ _ _=>rfl }
 have hemb_pure:∀ v:Fin (n a₀)->ZM p,emb v=z4 (eVec.symm v):=by
  intro v;funext idx
  have huniv:(FU:Finset α)={a₀}:=by ext x;simp[huniq x]
  simp only[emb,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,z4,huniv,Finset.prod_singleton,eVec,Equiv.coe_fn_symm_mk]
 let U_t:SM (ZM p) (Tn p n):=U.map emb.toLinearMap;let Uf:Finset (Tn p n):=FU.filter (λ t=>t∈U_t)
 have hUf:∀ t,t∈Uf<->t∈U_t:=λ t=>by simp[Uf]
 have hUf_ne:Uf.Nonempty:=⟨0,(hUf 0).mpr U_t.zero_mem⟩;let Q:TS p n:=TS.ofFinset Uf hUf_ne;refine⟨Q,?_,?_⟩
 .
  intro i;have hmem:Q.val i∈Uf:=((equivFinOfCardEq (card_coe Uf)).symm i).property;obtain⟨v,hvU,hveq⟩:=(hUf _).mp hmem;dsimp only[LinearEquiv.coe_coe] at hveq;rw[<- hveq,hemb_pure];refine⟨⟨eVec.symm v,rfl⟩,?_⟩;obtain⟨a₁,ha₁,a₂,ha₂,a₃,ha₃,a₄,ha₄,hv4⟩:=hU_sub v hvU
  have hmem_im:∀ a∈A,z4 (eVec.symm a)∈z4 '' (B':Set (VT p n)):=by
   intro a ha;obtain⟨b,hbB',rfl⟩:=mi.mp ha
   exact⟨b,hbB',by rw[eVec.symm_apply_apply]⟩
  have hlin:z4 (eVec.symm v) =
    z4 (eVec.symm a₁)+z4 (eVec.symm a₂) -
    z4 (eVec.symm a₃)-z4 (eVec.symm a₄):=by
   simp_rw[<- hemb_pure,hv4,map_sub,map_add]
  rw[hlin];refine⟨2,2,![z4 (eVec.symm a₁),z4 (eVec.symm a₂)],![z4 (eVec.symm a₃),z4 (eVec.symm a₄)],le_rfl,le_rfl,?_,?_,?_⟩
  . intro j;fin_cases j <;> exact hmem_im _ ‹_›
  . intro j;fin_cases j <;> exact hmem_im _ ‹_›
  .
   simp only[Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one];abel
 .
  have hU_t_orth_dim:FR (ZM p) (z60 U_t) <=
    Nat.floor ((10:RR)^11*(lB 2 (2/δ))^10):=by
   have horth_eq:(z60 U_t).map emb.symm.toLinearMap=z204 U:=by
    ext v;simp only[Submodule.mem_map,LinearEquiv.coe_coe,z204,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,Set.mem_ofPred_eq];constructor
    .
     rintro⟨r,hr,rfl⟩ w hw;have h0:=hr (emb w) ⟨w,hw,rfl⟩
     have hdot:tdot (emb w) r=vdot w (emb.symm r):=by
      unfold tdot vdot
      let eIdx:Fin (n a₀) ≃ TI n :=
       {
        toFun:=λ j x=>(huniq x) ▸ j
        invFun:=λ idx=>idx a₀
        left_inv:=λ j=>by dsimp
        right_inv:=λ idx=>by funext x;cases huniq x;rfl }
      rw[<- sum_comp eIdx];refine scg rfl λ j _=>?_;simp[emb,eIdx]
     rwa[<- hdot]
    .
     intro hv;refine⟨emb v,λ w hw=>?_,emb.symm_apply_apply v⟩;obtain⟨u,huU,rfl⟩:=hw
     have hdot:tdot (emb u) (emb v)=vdot u v:=by
      unfold tdot vdot
      let eIdx:Fin (n a₀) ≃ TI n :=
       {
        toFun:=λ j x=>(huniq x) ▸ j
        invFun:=λ idx=>idx a₀
        left_inv:=λ j=>by dsimp
        right_inv:=λ idx=>by funext x;cases huniq x;rfl }
      rw[<- sum_comp eIdx];refine scg rfl λ j _=>?_;simp[emb,eIdx]
     dsimp only[LinearEquiv.coe_coe];rw[hdot];exact hv u huU
   have hfr_eq:FR (ZM p) (z60 U_t)=FR (ZM p) (z204 U):=by
    rw[<- horth_eq];exact (LinearEquiv.finrank_map_eq emb.symm (z60 U_t)).symm
   have hvorth:=z119 hp U;dsimp only at hvorth
   have hdim_eq:FR (ZM p) (z60 U_t)=n a₀-FR (ZM p) U:=by
    omega
   rw[hdim_eq];exact Nat.le_floor hU_codim
  let eUniv:Tn p n ≃ₗ[ZM p] Tn p (z2 n FU) :=
   {
    toFun:=λ r idx=>r (λ i=>idx ⟨i,mu i⟩)
    invFun:=λ r idx=>r (λ i=>idx i.val)
    left_inv:=λ _=>rfl
    right_inv:=λ _=>rfl
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  refine⟨λ I _=>if h:I=FU then h ▸ (z60 U_t).map eUniv.toLinearMap else ⊥,λ I _=>?_,λ r hr=>?_⟩
  .
   dsimp only
   by_cases h:I=FU
   .
    rw[z14 (dif_pos h)];subst h;rw[LinearEquiv.finrank_map_eq];exact hU_t_orth_dim
   . rw[z14 (dif_neg h)];simp
  .
   have hfilt_eq:(Uf.filter (λ u=>tdot r u=0)).card=Q.zeroCount r :=
    (z130 Uf hUf_ne r).symm
   have hQsize:Q.size=Uf.card:=rfl
   have hgt:Uf.card < 2*(Uf.filter (λ u=>tdot r u=0)).card:=by
    rw[hfilt_eq];have hpos:(0:RR) < (Uf.card:RR):=ncp.mpr (cp.mpr hUf_ne)
    have hreal:(Uf.card:RR) < 2*(Q.zeroCount r:RR):=by
     rw[hQsize] at hr;linarith
    exact_mod_cast hreal
   have hr_orth:r∈z60 U_t:=λ u hu=>by
    rw[z221];exact z61 hp U_t Uf hUf r hgt u hu
   have hmem_lift:r∈z3 FU ((z60 U_t).map eUniv.toLinearMap):=by
    intro idx2;refine⟨r,hr_orth,?_⟩;funext idx1;dsimp[eUniv,z17];congr 1;funext i;unfold z10;rw[dif_pos (mu i)]
   have hle:z3 FU ((z60 U_t).map eUniv.toLinearMap) <=
     ⨆ (I:Finset α) (hI:I.Nonempty),z3 I (if h:I=FU then h ▸ (z60 U_t).map eUniv.toLinearMap else ⊥):=by
    refine le_trans ?_ (le_iSup_of_le FU (le_iSup_of_le ⟨a₀,mu a₀⟩ le_rfl))
    simp
   exact hle hmem_lift
lemma z138 {p d:NN} (hp:p.Prime) (_hd:2<=d)
  {K:NN} {η C:RR} {e:NN} (hη:0 < η)
  (hIH:∀ {β:Type} [Fintype β] [DE β],FC β=d-1 ->∀ (m:β->NN) (B':Finset (VT p m)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p m):RR)<=(B'.card:RR)) ->
    ∃ Q:TS p m,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K (z4 '' (B':Set (VT p m))) (Q.val i)) /\IF hp (Nat.floor (C*(lB 2 (2/δ))^e)) η Q)
  {α:Type} [Fintype α] [DE α] (hcard:FC α=d)
  (d₀:α) (n:α->NN) (r:Tn p n) {δ:RR} (hδ:0 < δ) (hδ_le:δ<=1/2)
  (hzero:let _:NeZero p:=⟨hp.ne_zero⟩
   δ*(FC (VT p (z2 n {d₀}ᶜ)):RR) <=
   ((FU.filter (λ u:VT p (z2 n {d₀}ᶜ) =>z5 ({d₀}ᶜ) r (z4 u)=0)).card:RR)) :
  ID hp d₀ (Nat.floor (C*(lB 2 (2/δ))^e)) r:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only at hzero;set I0:Finset α:={d₀}ᶜ
 have hcard_I0:FC ↥I0=d-1:=by
  rw[card_coe,card_compl,Finset.card_singleton,hcard]
 set B':Finset (VT p (z2 n I0)) :=FU.filter (λ u=>z5 I0 r (z4 u)=0);obtain⟨Q,hQ_diff,V,hV_dim,hV_force⟩:=hIH hcard_I0 (z2 n I0) B' hδ hδ_le hzero
 have hslice_mem:∀ idx2:TI (z2 n I0ᶜ),
   z17 I0 r idx2∈⨆ (J:Finset ↥I0) (hJ:J.Nonempty),z3 J (V J hJ):=by
  intro idx2;refine hV_force (z17 I0 r idx2) ?_
  have hall:∀ i:Fin Q.size,tdot (z17 I0 r idx2) (Q.val i)=0:=by
   intro i;refine z96 (λ w hw=>?_) (hQ_diff i).2;obtain⟨u,huB',rfl⟩:=hw;have hcon0:z5 I0 r (z4 u)=0:=(mf.mp huB').2;exact congrFun hcon0 idx2
  have hzc:Q.zeroCount (z17 I0 r idx2)=Q.size:=by
   unfold TS.zeroCount
   have hflt:FU.filter (λ i:Fin Q.size=>tdot (z17 I0 r idx2) (Q.val i)=0) =
      FU:=by ext i;simp[hall i]
   rw[hflt,card_univ,card_fin]
  rw[hzc];have hpos:(0:RR)<=(Q.size:RR):=ncg _;nlinarith
 let liftV:∀ (I:Finset α),I.Nonempty->d₀∉I ->
   SM (ZM p) (Tn p (z2 n I)) :=
  λ I hI hdI =>
   have hI_sub:I⊆I0:=λ x hx=>mc.mpr (by
    simp only[mem_singleton];rintro rfl;exact hdI hx)
   have hsub_ne:(z12 I0 I).Nonempty:=by
    obtain⟨x,hx⟩:=hI
    exact⟨⟨x,hI_sub hx⟩,mf.mpr ⟨mu _,hx⟩⟩
   (V (z12 I0 I) hsub_ne).map (z18 hI_sub).symm.toLinearMap
 have hliftV_dim:∀ I hI hdI,
   FR (ZM p) (liftV I hI hdI)<=Nat.floor (C*(lB 2 (2/δ))^e):=by
  intro I hI hdI;dsimp[liftV];rw[LinearEquiv.finrank_map_eq];exact hV_dim _ _
 have hr_mem:r∈⨆ (I:Finset α) (hI:I.Nonempty) (hdI:d₀∉I),
   z3 I (liftV I hI hdI):=by
  rw[z57 I0 r];refine Submodule.sum_mem _ λ idx2 _=>?_;have hs:=hslice_mem idx2
  have hmap:∀ s∈⨆ (J:Finset ↥I0) (hJ:J.Nonempty),z3 J (V J hJ),
    z7 I0 s (psg idx2 1) ∈
      ⨆ (I:Finset α) (hI:I.Nonempty) (hdI:d₀∉I),z3 I (liftV I hI hdI):=by
   intro s hs_mem
   let Φ:Tn p (z2 n I0) →ₗ[ZM p] Tn p n :=
    {
      toFun:=λ s=>z7 I0 s (psg idx2 1)
      map_add':=λ s₁ s₂=>z86 I0 s₁ s₂ _
      map_smul':=λ c s=>z116 I0 c s _ }
   have hle_comap:(⨆ (J:Finset ↥I0) (hJ:J.Nonempty),z3 J (V J hJ)) <=
      (⨆ (I:Finset α) (hI:I.Nonempty) (hdI:d₀∉I),z3 I (liftV I hI hdI)).comap Φ:=by
    refine iSup₂_le λ J hJ=>?_;intro x hx;change z7 I0 x (psg idx2 1) ∈
      ⨆ (I:Finset α) (hI:I.Nonempty) (hdI:d₀∉I),z3 I (liftV I hI hdI)
    let I:Finset α:=J.image Subtype.val;have hIne:I.Nonempty:=hJ.image _
    have hdI:d₀∉I:=by
      intro hmem;obtain⟨y,_,hy⟩:=mi.mp hmem
      have:y.val∉({d₀}:Finset α):=mc.mp y.property
      exact this (by simp[hy])
    have hI_sub:I⊆I0:=λ z hz=>by
      obtain⟨y,_,rfl⟩:=mi.mp hz;exact y.property
    have hsub_eq:z12 I0 I=J:=by
      ext y;simp only[z12,mf,mu,true_and,I,mi]
      exact⟨λ ⟨z,hz,hzy⟩=>by rwa[<- Subtype.ext hzy],λ hy=>⟨y,hy,rfl⟩⟩
    have hmem_I:z7 I0 x (psg idx2 1)∈z3 I (liftV I hIne hdI):=by
      rw[z66 hI_sub];refine z47 I0 ?_ _
      have hsub_ne:(z12 I0 I).Nonempty:=by
       obtain⟨y,hy⟩:=hIne
       exact⟨⟨y,hI_sub hy⟩,mf.mpr ⟨mu _,hy⟩⟩
      have heq_map:(liftV I hIne hdI).map (z18 hI_sub).toLinearMap =
        V (z12 I0 I) hsub_ne:=by
       ext y;simp only[liftV,Submodule.mem_map,LinearEquiv.coe_coe];constructor
       .
        rintro⟨z,⟨w,hw,rfl⟩,rfl⟩;simpa only [LinearEquiv.apply_symm_apply] using hw
       .
        intro hy
        exact⟨(z18 hI_sub).symm y,⟨y,hy,rfl⟩,(z18 hI_sub).apply_symm_apply y⟩
      rw[heq_map]
      have htr:∀ (K:Finset ↥I0) (_:K=J) (hK:K.Nonempty),x∈z3 K (V K hK):=by
       rintro K rfl _;exact hx
      exact htr (z12 I0 I) hsub_eq hsub_ne
    have hle_I:z3 I (liftV I hIne hdI) <=
       ⨆ (I':Finset α) (hI':I'.Nonempty) (hdI':d₀∉I'),z3 I' (liftV I' hI' hdI') :=
      le_iSup_of_le I (le_iSup_of_le hIne (le_iSup_of_le hdI le_rfl))
    exact hle_I hmem_I
   exact hle_comap hs_mem
  exact hmap _ hs
 have hdecomp:∃ f:(I:Finset α)->Tn p n,
   (∀ I,(hI:I.Nonempty)->(hdI:d₀∉I)->f I∈z3 I (liftV I hI hdI)) /\
   (∀ I,¬ (I.Nonempty/\d₀∉I)->f I=0) /\
   r=∑ I:Finset α,f I:=by
  let M:Finset α->SM (ZM p) (Tn p n):=λ I =>
   if h:I.Nonempty/\d₀∉I then z3 I (liftV I h.1 h.2) else ⊥
  have hr_M:r∈⨆ I:Finset α,M I:=by
   have hle_M:(⨆ (I:Finset α) (hI:I.Nonempty) (hdI:d₀∉I),
      z3 I (liftV I hI hdI))<=⨆ I:Finset α,M I:=by
    refine iSup_mono λ I=>iSup_le λ hI=>iSup_le λ hdI=>?_;simp[M,hI,hdI]
   exact hle_M hr_mem
  rw[Submodule.mem_iSup_iff_exists_finsupp] at hr_M;obtain⟨g,hg_mem,hg_sum⟩:=hr_M;refine⟨λ I=>g I,λ I hI hdI=>?_,λ I hnot=>?_,?_⟩
  . have:=hg_mem I;dsimp only[M] at this;rwa[dif_pos ⟨hI,hdI⟩] at this
  . have:=hg_mem I;dsimp only[M] at this;rw[dif_neg hnot,Submodule.mem_bot] at this;exact this
  .
   rw[<- hg_sum,Finsupp.sum_fintype];intro _;rfl
 obtain⟨f,hf_mem,hf_zero,hr_sum⟩:=hdecomp
 have hH_ex:∀ (I:Finset α) (hI:I.Nonempty) (hdI:d₀∉I),
   ∃ W:SM (ZM p) (Tn p (z2 n Iᶜ)),FR (ZM p) W<=Nat.floor (C*(lB 2 (2/δ))^e) /\f I∈z3 Iᶜ W:=by
  intro I hI hdI;obtain⟨W,hW_le,hfW⟩:=z53 hp I (hf_mem I hI hdI)
  exact⟨W,hW_le.trans (hliftV_dim I hI hdI),hfW⟩
 choose H hH_dim hfH using hH_ex
 refine⟨H,hH_dim,?_⟩;rw[hr_sum];refine Submodule.sum_mem _ λ I _=>?_
 by_cases hI:I.Nonempty/\d₀∉I
 .
  have hle_H:z3 Iᶜ (H I hI.1 hI.2) <=
    ⨆ (I':Finset α) (hI':I'.Nonempty) (hdI':d₀∉I'),z3 I'ᶜ (H I' hI' hdI') :=
   le_iSup_of_le I (le_iSup_of_le hI.1 (le_iSup_of_le hI.2 le_rfl))
  exact hle_H (hfH I hI.1 hI.2)
 . rw[hf_zero I hI];exact Submodule.zero_mem _
lemma z103 {p:NN} (hp:p.Prime) {E:Type*} [AddCommGroup E] [Module (ZM p) E]
  (Φ:SM (ZM p) E->NN) (M k Δ:NN) (hΔ:0 < Δ)
  (hΦ_le:∀ V,Φ V<=M)
  (Stop:SM (ZM p) E->Prop)
  (hstep:∀ V,¬ Stop V ->∃ V':SM (ZM p) E,(let _:Fact p.Prime:=⟨hp⟩;FR (ZM p) V'<=FR (ZM p) V+k) /\
    Φ V+Δ<=Φ V') :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ V:SM (ZM p) E,Stop V/\Δ*FR (ZM p) V<=k*M:=by
 let _:Fact p.Prime:=⟨hp⟩
 suffices h:∀ (m:NN) (V:SM (ZM p) E),M-Φ V<=m->Δ*FR (ZM p) V<=k*Φ V ->∃ W:SM (ZM p) E,Stop W/\Δ*FR (ZM p) W<=k*M by
  exact h M ⊥ (Nat.sub_le _ _) (by simp)
 intro m
 induction m with
 | zero =>
  intro V hm hinv
  by_cases hS:Stop V
  . exact⟨V,hS,hinv.trans (mul_le_mul_left k (hΦ_le V))⟩
  .
   obtain⟨V',_,hinc⟩:=hstep V hS;have hle:=hΦ_le V';omega
 | succ m ih =>
  intro V hm hinv
  by_cases hS:Stop V
  . exact⟨V,hS,hinv.trans (mul_le_mul_left k (hΦ_le V))⟩
  .
   obtain⟨V',hfr',hinc⟩:=hstep V hS;have hle:=hΦ_le V';refine ih V' (by omega) ?_
   have h1:Δ*FR (ZM p) V'<=Δ*(FR (ZM p) V+k) :=
    mul_le_mul_left Δ hfr'
   have h2:Δ*(FR (ZM p) V+k)=Δ*FR (ZM p) V+Δ*k:=by ring
   have h3:k*(Φ V+Δ)=k*Φ V+Δ*k:=by ring
   have h4:k*(Φ V+Δ)<=k*Φ V':=mul_le_mul_left k hinc;omega
open Classical in
lemma z147 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I0:Finset α)
  (Q_D':TS p (z2 n I0))
  (Ut:Fin Q_D'.size->SM (ZM p) (Tn p (z2 n I0ᶜ)))
  (Uf:Fin Q_D'.size->Finset (Tn p (z2 n I0ᶜ)))
  (hUf:∀ i w,w∈Uf i<->w∈Ut i)
  (hUf_ne:∀ i,(Uf i).Nonempty)
  (r:Tn p n)
  (hr:(7/8:RR)*((TS.tensorFamily I0 Q_D' (λ i=>TS.ofFinset (Uf i) (hUf_ne i))).size:RR) <=((TS.tensorFamily I0 Q_D' (λ i=>TS.ofFinset (Uf i) (hUf_ne i))).zeroCount r:RR)) :
  3*Q_D'.size<=4*(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈z60 (Ut i))).card:=by
 classical
 let Qs:Fin Q_D'.size->TS p (z2 n I0ᶜ) :=
  λ i=>TS.ofFinset (Uf i) (hUf_ne i)
 let Q₀:TS p n:=TS.tensorFamily I0 Q_D' Qs;have havg:=TS.zeroCount_tensorFamily I0 Q_D' Qs r
 have hge78:(7/8:RR)<=((Q₀.zeroCount r:RR)/(Q₀.size:RR)) :=
  (le_div_iff₀ (ncp.mpr Q₀.pos)).mpr hr
 rw[havg] at hge78;set Good:=FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈z60 (Ut i))
 have hbad_le:∀ i∉Good,
   ((Qs i).zeroCount (z5 I0 r (Q_D'.val i)):RR)/((Qs i).size:RR)<=1/2:=by
  intro i hi
  have hnot:z5 I0 r (Q_D'.val i)∉z60 (Ut i):=by simpa[Good] using hi
  have hfilt_eq:((Uf i).filter (λ w=>tdot (z5 I0 r (Q_D'.val i)) w=0)).card =
    (Qs i).zeroCount (z5 I0 r (Q_D'.val i)) :=
   (z130 (Uf i) (hUf_ne i) (z5 I0 r (Q_D'.val i))).symm
  have hle_half:2*((Uf i).filter (λ w=>tdot (z5 I0 r (Q_D'.val i)) w=0)).card<=(Uf i).card:=by
   by_contra hgt
   push Not at hgt;apply hnot;intro w hw;rw[z221];exact z61 hp (Ut i) (Uf i) (hUf i) _ hgt w hw
  have hQsize:(Qs i).size=(Uf i).card:=rfl;have hpos:(0:RR) < ((Qs i).size:RR):=ncp.mpr (Qs i).pos;rw[div_le_iff₀ hpos,hQsize,<- hfilt_eq]
  have hreal:2*(((Uf i).filter (λ w=>tdot (z5 I0 r (Q_D'.val i)) w=0)).card:RR) <=
    ((Uf i).card:RR):=by exact_mod_cast hle_half
  linarith
 have hgood_le:∀ i:Fin Q_D'.size,
   ((Qs i).zeroCount (z5 I0 r (Q_D'.val i)):RR)/((Qs i).size:RR)<=1:=by
  intro i;rw[div_le_one (ncp.mpr (Qs i).pos)]
  have hc:(Qs i).zeroCount (z5 I0 r (Q_D'.val i))<=(Qs i).size:=by
   unfold TS.zeroCount;exact (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast hc
 have hsum_le:∑ i:Fin Q_D'.size,
   ((Qs i).zeroCount (z5 I0 r (Q_D'.val i)):RR)/((Qs i).size:RR) <=
   (Good.card:RR)+(1/2:RR)*((Q_D'.size-Good.card:NN):RR):=by
  rw[<- Finset.sum_add_sum_compl Good]
  have h1:∑ i∈Good,((Qs i).zeroCount (z5 I0 r (Q_D'.val i)):RR)/((Qs i).size:RR) <=
    (Good.card:RR):=by
   calc
    _ <=∑ _i∈Good,(1:RR):=sum_le_sum λ i _=>hgood_le i
    _ =(Good.card:RR):=by simp
  have h2:∑ i∈Goodᶜ,((Qs i).zeroCount (z5 I0 r (Q_D'.val i)):RR)/((Qs i).size:RR) <=
    (1/2:RR)*((Q_D'.size-Good.card:NN):RR):=by
   calc
    _ <=∑ _i∈Goodᶜ,(1/2:RR):=sum_le_sum λ i hi=>hbad_le i (mc.mp hi)
    _ =(Goodᶜ.card:RR)*(1/2:RR):=by rw[scs,nsmul_eq_mul]
    _ =(1/2:RR)*((Q_D'.size-Good.card:NN):RR):=by
     rw[card_compl,card_fin];ring
  linarith
 have hD_pos:(0:RR) < (Q_D'.size:RR):=ncp.mpr Q_D'.pos
 have hge_sum:(7/8:RR)*(Q_D'.size:RR) <=
   ∑ i:Fin Q_D'.size,((Qs i).zeroCount (z5 I0 r (Q_D'.val i)):RR)/((Qs i).size:RR) :=
  (le_div_iff₀ hD_pos).mp hge78
 have hG_le:Good.card<=Q_D'.size:=(card_le_univ Good).trans (by simp)
 have hsub_cast:((Q_D'.size-Good.card:NN):RR)=(Q_D'.size:RR)-(Good.card:RR) :=
  Nat.cast_sub hG_le
 rw[hsub_cast] at hsum_le
 have hreal:(3:RR)*(Q_D'.size:RR)<=4*(Good.card:RR):=by linarith
 exact_mod_cast hreal
open Classical in
lemma z163 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I0:Finset α)
  (Q_D':TS p (z2 n I0))
  (Ut:Fin Q_D'.size->SM (ZM p) (Tn p (z2 n I0ᶜ)))
  (R:Set (Tn p n))
  (hR_orth:∀ r∈R,3*Q_D'.size<=4*(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈z60 (Ut i))).card) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ V_all:SM (ZM p) (Tn p n),(∀ r∈R,Q_D'.size<=2*(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈V_all.map (z21 I0 (Q_D'.val i)))).card) /\Q_D'.size*FR (ZM p) V_all <=4*∑ i:Fin Q_D'.size,FR (ZM p) (z60 (Ut i)):=by
 let _:Fact p.Prime:=⟨hp⟩
 let Φ:SM (ZM p) (Tn p n)->NN:=λ V =>
  ∑ i:Fin Q_D'.size,FR (ZM p) ↥(z60 (Ut i) ⊓ V.map (z21 I0 (Q_D'.val i)))
 let M:NN:=∑ i:Fin Q_D'.size,FR (ZM p) (z60 (Ut i))
 have hΦ_le:∀ V,Φ V<=M:=λ V =>
  sum_le_sum λ i _=>Submodule.finrank_mono inf_le_left
 let Stop:SM (ZM p) (Tn p n)->Prop:=λ V =>
  ∀ r∈R,Q_D'.size<=2*(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈V.map (z21 I0 (Q_D'.val i)))).card
 let Φ4:SM (ZM p) (Tn p n)->NN:=λ V=>4*Φ V;have hgreedy:=z103 hp Φ4 (4*M) 1 Q_D'.size Q_D'.pos
  (λ V=>mul_le_mul_left 4 (hΦ_le V)) Stop (λ V hnot=>by
   dsimp only[Stop] at hnot;push Not at hnot;obtain⟨r,hrR,hr_lt⟩:=hnot;let V':SM (ZM p) (Tn p n):=V ⊔ Submodule.span (ZM p) {r};refine⟨V',?_,?_⟩
   .
    have hsup:=Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span (ZM p) {r})
    have hspan:FR (ZM p) (Submodule.span (ZM p) {r})<=1 :=
     (finrank_span_le_card ({r}:Set (Tn p n))).trans (by simp)
    dsimp only[V'];omega
   .
    set S1:=FU.filter (λ i:Fin Q_D'.size=>z5 I0 r (Q_D'.val i)∈z60 (Ut i));set S2:=FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈V.map (z21 I0 (Q_D'.val i)));have hS1:3*Q_D'.size<=4*S1.card:=hR_orth r hrR
    have hdiff_card:Q_D'.size<=4*(S1 \ S2).card:=by
     have h1:S1.card<=(S1 \ S2).card+S2.card:=by
      have:=Finset.card_sdiff_add_card_inter S1 S2
      have hle:=clc (Finset.inter_subset_right (s₁:=S1) (s₂:=S2));omega
     omega
    have hinc_i:∀ i:Fin Q_D'.size,
      FR (ZM p) ↥(z60 (Ut i) ⊓ V.map (z21 I0 (Q_D'.val i))) +(if i∈S1 \ S2 then 1 else 0) <=
      FR (ZM p) ↥(z60 (Ut i) ⊓ V'.map (z21 I0 (Q_D'.val i))):=by
     intro i
     have hle:z60 (Ut i) ⊓ V.map (z21 I0 (Q_D'.val i)) <=
       z60 (Ut i) ⊓ V'.map (z21 I0 (Q_D'.val i)) :=
      inf_le_inf_left _ (Submodule.map_mono le_sup_left)
     split_ifs with hi
     .
      have hlt:z60 (Ut i) ⊓ V.map (z21 I0 (Q_D'.val i)) <
        z60 (Ut i) ⊓ V'.map (z21 I0 (Q_D'.val i)):=by
       rw[lt_iff_le_and_ne];refine⟨hle,λ heq=>?_⟩
       have hi1:z5 I0 r (Q_D'.val i)∈z60 (Ut i) :=
        (mf.mp (ms.mp hi).1).2
       have hi2:z5 I0 r (Q_D'.val i)∉V.map (z21 I0 (Q_D'.val i)):=by
        intro hm;exact (ms.mp hi).2 (mf.mpr ⟨mu _,hm⟩)
       have hmemV':z5 I0 r (Q_D'.val i)∈V'.map (z21 I0 (Q_D'.val i)) :=
        ⟨r,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton r)),rfl⟩
       have hmem_inf:z5 I0 r (Q_D'.val i) ∈
         z60 (Ut i) ⊓ V'.map (z21 I0 (Q_D'.val i)):=⟨hi1,hmemV'⟩
       rw[<- heq] at hmem_inf;exact hi2 hmem_inf.2
      exact Submodule.finrank_lt_finrank_of_lt hlt
     . simpa using Submodule.finrank_mono hle
    have hsum_inc:Φ V+(S1 \ S2).card<=Φ V':=by
     have hs:=sum_le_sum λ i (_:i∈FU)=>hinc_i i;rw[sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,univ_inter] at hs;exact hs
    dsimp[Φ4]
    omega)
 obtain⟨V_all,hV_stop,hV_dim_raw⟩:=hgreedy
 exact⟨V_all,hV_stop,by simpa using hV_dim_raw⟩
open Classical in
lemma z162 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I0:Finset α)
  (Q_D':TS p (z2 n I0))
  (V_all:SM (ZM p) (Tn p n))
  (r:Tn p n)
  (hS_hit:Q_D'.size<=2*(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈V_all.map (z21 I0 (Q_D'.val i)))).card) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ x∈V_all,Q_D'.size<=2*(p^FR (ZM p) V_all) *(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)=z5 I0 x (Q_D'.val i))).card:=by
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;set S_hit:=FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)∈V_all.map (z21 I0 (Q_D'.val i)))
 have hVcard:FC V_all=p^FR (ZM p) V_all:=by
  have:=Module.card_eq_pow_finrank (K:=ZM p) (V:=V_all)
  simpa[ZMod.card] using this
 have hex_x:∃ x:V_all,
   S_hit.card<=(FC V_all) *(S_hit.filter (λ i=>z5 I0 r (Q_D'.val i)=z5 I0 x.val (Q_D'.val i))).card:=by
  have hcov:∀ i∈S_hit,∃ x:V_all,z5 I0 r (Q_D'.val i)=z5 I0 x.val (Q_D'.val i):=by
   intro i hi;obtain⟨x,hxV,hxeq⟩:=(mf.mp hi).2
   exact⟨⟨x,hxV⟩,hxeq.symm⟩
  have hsum_ge:S_hit.card<=∑ x:V_all,
    (S_hit.filter (λ i=>z5 I0 r (Q_D'.val i)=z5 I0 x.val (Q_D'.val i))).card:=by
   calc
    S_hit.card
     = ∑ _i∈S_hit,1:=by simp
    _ <=∑ i∈S_hit,(FU.filter (λ x:V_all =>z5 I0 r (Q_D'.val i)=z5 I0 x.val (Q_D'.val i))).card:=by
      refine sum_le_sum λ i hi=>cp.mpr ?_;obtain⟨x,hx⟩:=hcov i hi
      exact⟨x,mf.mpr ⟨mu _,hx⟩⟩
    _ =∑ x:V_all,(S_hit.filter (λ i =>z5 I0 r (Q_D'.val i)=z5 I0 x.val (Q_D'.val i))).card:=by
      simp_rw[card_filter];exact sum_comm
  by_contra hall
  push Not at hall;have hVne:(FU:Finset V_all).Nonempty:=⟨⟨0,V_all.zero_mem⟩,mu _⟩
  have hlt:∑ x:V_all,
     (FC V_all) *(S_hit.filter (λ i=>z5 I0 r (Q_D'.val i)=z5 I0 x.val (Q_D'.val i))).card <
    ∑ _x:V_all,S_hit.card :=
   sum_lt_sum_of_nonempty hVne (λ x _=>hall x)
  rw[<- mul_sum,scs,card_univ,smul_eq_mul] at hlt;have hposV:0 < FC V_all:=Fintype.card_pos_iff.mpr ⟨⟨0,V_all.zero_mem⟩⟩;have hmul:=mul_le_mul_left (FC V_all) hsum_ge;omega
 obtain⟨⟨x,hxV⟩,hx_cnt⟩:=hex_x;refine⟨x,hxV,?_⟩;rw[hVcard] at hx_cnt
 have hsub:(S_hit.filter (λ i=>z5 I0 r (Q_D'.val i)=z5 I0 x (Q_D'.val i))).card <=
   (FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)=z5 I0 x (Q_D'.val i))).card :=
  clc (λ i hi=>mf.mpr ⟨mu _,(mf.mp hi).2⟩)
 calc
  Q_D'.size<=2*S_hit.card:=hS_hit
  _ <=2*(p^FR (ZM p) V_all *(S_hit.filter (λ i=>z5 I0 r (Q_D'.val i)=z5 I0 x (Q_D'.val i))).card) :=mul_le_mul_left 2 hx_cnt
  _ <=2*(p^FR (ZM p) V_all *(FU.filter (λ i:Fin Q_D'.size =>z5 I0 r (Q_D'.val i)=z5 I0 x (Q_D'.val i))).card) :=mul_le_mul_left 2 (mul_le_mul_left _ hsub)
  _ =2*(p^FR (ZM p) V_all)*_:=by ring
lemma z139 {p:NN} (hp:p.Prime) {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (d₀:α)
  (embLast:(Fin (n d₀)->ZM p) ≃ₗ[ZM p] Tn p (z2 n ({d₀}ᶜ:Finset α)ᶜ))
  (hdot_eq:∀ u v,tdot (embLast u) (embLast v)=vdot u v)
  (U:SM (ZM p) (Fin (n d₀)->ZM p)) :
  let _:Fact p.Prime:=⟨hp⟩
  FR (ZM p) (z60 (U.map embLast.toLinearMap))=n d₀-FR (ZM p) U:=by
 let _:Fact p.Prime:=⟨hp⟩
 have horth_eq:(z60 (U.map embLast.toLinearMap)).map embLast.symm.toLinearMap=z204 U:=by
  ext v;simp only[Submodule.mem_map,LinearEquiv.coe_coe,z204,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,Set.mem_ofPred_eq];constructor
  .
   rintro⟨w,hw,rfl⟩ u hu;have h0:=hw (embLast u) ⟨u,hu,rfl⟩
   have h1:tdot (embLast u) w=vdot u (embLast.symm w):=by
    have:=hdot_eq u (embLast.symm w)
    rwa[embLast.apply_symm_apply] at this
   rwa[<- h1]
  .
   intro hv;refine⟨embLast v,λ w hw=>?_,embLast.symm_apply_apply v⟩;obtain⟨u,huU,rfl⟩:=hw;dsimp only[LinearEquiv.coe_coe];rw[hdot_eq];exact hv u huU
 have hfr_eq:FR (ZM p) (z60 (U.map embLast.toLinearMap)) =
   FR (ZM p) (z204 U):=by
  rw[<- horth_eq];exact (LinearEquiv.finrank_map_eq embLast.symm _).symm
 have hvorth:=z119 hp U;dsimp only at hvorth;omega
lemma z180 {p:NN} (hp:p.Prime)
  {α:Type} [Fintype α] [DE α]
  (d₀:α) (n:α->NN) (B':Finset (VT p n)) {δ:RR} (hδ:0 < δ) (_hδ_le:δ<=1/2)
  (hB':let _:NeZero p:=⟨hp.ne_zero⟩
   δ*(FC (VT p n):RR)<=(B'.card:RR)) :
  let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;let I0:Finset α:={d₀}ᶜ
  ∃ (Q_D':TS p (z2 n I0))
   (eD:Fin Q_D'.size->VT p (z2 n I0))
   (Ut:Fin Q_D'.size->SM (ZM p) (Tn p (z2 n I0ᶜ)))
   (Uf:Fin Q_D'.size->Finset (Tn p (z2 n I0ᶜ))),
   (∀ i w,w∈Uf i<->w∈Ut i) /\
   (∀ i,(Uf i).Nonempty) /\
   Function.Injective eD /\
   (∀ i,Q_D'.val i=z4 (eD i)) /\
   (δ/2)*(FC (VT p (z2 n I0)):RR)<=(Q_D'.size:RR) /\
   (∀ (hUf_ne:∀ i,(Uf i).Nonempty),∀ idx:Fin (TS.tensorFamily I0 Q_D' (λ i=>TS.ofFinset (Uf i) (hUf_ne i))).size,z22 ((TS.tensorFamily I0 Q_D' (λ i=>TS.ofFinset (Uf i) (hUf_ne i))).val idx) /\KD 2 (z4 '' (B':Set (VT p n))) ((TS.tensorFamily I0 Q_D' (λ i=>TS.ofFinset (Uf i) (hUf_ne i))).val idx)) /\
   ((∑ i:Fin Q_D'.size,FR (ZM p) (z60 (Ut i)):NN):RR) <=(Q_D'.size:RR)*((10:RR)^11*(lB 2 (4/δ))^10):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only at hB';set I0:Finset α:={d₀}ᶜ
 have hI0c_uniq:∀ x:↥I0ᶜ,x.val=d₀:=λ x=>by
  have:x.val∈({d₀}:Finset α):=by simpa[I0] using x.property
  exact mem_singleton.mp this
 let eLast:VT p (z2 n I0ᶜ) ≃ (Fin (n d₀)->ZM p) :=
  {
   toFun:=λ u=>u ⟨d₀,by simp[I0]⟩
   invFun:=λ v x j=>v (Fin.cast (congrArg n (hI0c_uniq x)) j)
   left_inv:=λ u=>by
    funext x j;have hx:x=⟨d₀,by simp[I0]⟩:=Subtype.ext (hI0c_uniq x);subst hx;rfl
   right_inv:=λ v=>by funext j;rfl }
 let embLast:(Fin (n d₀)->ZM p) ≃ₗ[ZM p] Tn p (z2 n I0ᶜ) :=
  {
   toFun:=λ v idx=>v (idx ⟨d₀,by simp[I0]⟩)
   invFun:=λ t j=>t (λ x=>Fin.cast (congrArg n (hI0c_uniq x)).symm j)
   left_inv:=λ v=>by funext j;rfl
   right_inv:=λ t=>by
    funext idx;dsimp;congr 1;funext x;have hx:x=⟨d₀,by simp[I0]⟩:=Subtype.ext (hI0c_uniq x);subst hx;rfl
   map_add':=λ _ _=>rfl
   map_smul':=λ _ _=>rfl }
 have hemb_pure:∀ v:Fin (n d₀)->ZM p,embLast v=z4 (eLast.symm v):=by
  intro v;funext idx
  have huniv:(FU:Finset ↥I0ᶜ)={⟨d₀,by simp[I0]⟩}:=by
   ext x;simp[Subtype.ext_iff,hI0c_uniq x]
  simp only[embLast,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,z4,huniv,Finset.prod_singleton,eLast,Equiv.coe_fn_symm_mk,Fin.cast_eq_self]
 let fib:VT p (z2 n I0)->Finset (Fin (n d₀)->ZM p) :=
  λ u'=>FU.filter (λ v=>z20 I0 u' (eLast.symm v)∈B')
 let D':Finset (VT p (z2 n I0)) :=
  FU.filter (λ u'=>(δ/2)*((p:RR)^n d₀)<=((fib u').card:RR))
 have hcard_tot:(FC (VT p n):RR) =
   (FC (VT p (z2 n I0)):RR)*((p:RR)^n d₀):=by
  have h1:=card_congr (z97 (p:=p) (n:=n) I0);rw[card_prod,card_congr eLast] at h1
  have h2:FC (Fin (n d₀)->ZM p)=p^n d₀:=by
   simp[card_pi,ZMod.card]
  rw[h2] at h1
  exact_mod_cast h1
 have hD'_lb:(δ/2)*(FC (VT p (z2 n I0)):RR)<=(D'.card:RR):=by
  have hB'_sum:(B'.card:RR)=∑ u':VT p (z2 n I0),((fib u').card:RR):=by
   have hcard_eq:B'.card=∑ u':VT p (z2 n I0),(fib u').card:=by
    rw[<- card_sigma];refine card_bij (λ u _=>⟨λ i:↥I0=>u i.val,u d₀⟩) ?_ ?_ ?_
    .
     intro u hu;refine mem_sigma.mpr ⟨mu _,mf.mpr ⟨mu _,?_⟩⟩
     have heq:z20 I0 (λ i:↥I0=>u i.val) (eLast.symm (u d₀))=u:=by
      funext i;dsimp[z20,eLast]
      split_ifs with hi
      . rfl
      .
       have hi_eq:i=d₀:=by simpa[I0] using hi
       subst hi_eq;funext j;rfl
     rwa[heq]
    .
     intro u₁ _ u₂ _ h;have h1:(λ i:↥I0=>u₁ i.val)=(λ i:↥I0=>u₂ i.val):=congrArg Sigma.fst h;have h2:u₁ d₀=u₂ d₀:=eq_of_heq (Sigma.mk.inj_iff.mp h).2;funext i
     by_cases hi:i=d₀
     . subst hi;exact h2
     . exact congrFun h1 ⟨i,mc.mpr (by simpa[I0] using hi)⟩
    .
     intro s hs;have hmem:=(mf.mp (mem_sigma.mp hs).2).2;refine⟨z20 I0 s.1 (eLast.symm s.2),hmem,?_⟩;refine Sigma.ext ?_ (heq_of_eq ?_)
     . funext i;simp[z20,i.property]
     . funext j;simp[z20,eLast,I0]
   exact_mod_cast hcard_eq
  have hsplit:∑ u',((fib u').card:RR)=(∑ u'∈D',((fib u').card:RR)) +
    (∑ u'∈D'ᶜ,((fib u').card:RR)):=(Finset.sum_add_sum_compl _ _).symm
  have h1:∑ u'∈D',((fib u').card:RR)<=(D'.card:RR)*((p:RR)^n d₀):=by
   calc
    ∑ u'∈D',((fib u').card:RR)
     <= ∑ _u'∈D',((p:RR)^n d₀):=sum_le_sum λ u' _=>by
      have hc:(fib u').card<=p^n d₀:=by
       have:=card_le_univ (fib u')
       simpa[card_pi,ZMod.card] using this
      exact_mod_cast hc
    _ =(D'.card:RR)*((p:RR)^n d₀):=by rw[scs,nsmul_eq_mul]
  have h2:∑ u'∈D'ᶜ,((fib u').card:RR) <=
    (FC (VT p (z2 n I0)):RR)*((δ/2)*((p:RR)^n d₀)):=by
   calc
    ∑ u'∈D'ᶜ,((fib u').card:RR)
     <= ∑ _u'∈D'ᶜ,((δ/2)*((p:RR)^n d₀)):=sum_le_sum λ u' hu'=>by
      have hnot:u'∉D':=mc.mp hu';simp only[D',mf,mu,true_and,not_le] at hnot;exact hnot.le
    _ =(D'ᶜ.card:RR)*((δ/2)*((p:RR)^n d₀)):=by rw[scs,nsmul_eq_mul]
    _ <=(FC (VT p (z2 n I0)):RR)*((δ/2)*((p:RR)^n d₀)):=by
      gcongr;exact_mod_cast card_le_univ D'ᶜ
  have hpd_pos:(0:RR) < (p:RR)^n d₀:=pow_pos (ncp.mpr hp.pos) _;nlinarith [hB',hcard_tot,hB'_sum,hsplit,h1,h2,hpd_pos]
 have hD'_ne:D'.Nonempty:=by
  have hpos:(0:RR) < (D'.card:RR):=lt_of_lt_of_le (by positivity) hD'_lb;exact cp.mp (by exact_mod_cast hpos)
 have hBR:∀ t:{u' // u'∈D'},∃ U:SM (ZM p) (Fin (n d₀)->ZM p),
   (∀ v∈U,∃ a₁∈fib t.val,∃ a₂∈fib t.val,∃ a₃∈fib t.val,∃ a₄∈fib t.val,v=a₁+a₂-a₃-a₄) /\
   ((n d₀-FR (ZM p) U:NN):RR)<=(10:RR)^11*(lB 2 (4/δ))^10:=by
  intro t;have hlb:(δ/2)*((p:RR)^n d₀)<=((fib t.val).card:RR):=(mf.mp t.property).2;have h:=z114 hp (fib t.val) (by positivity:0 < δ/2) hlb
  have heq:2/(δ/2)=4/δ:=by ring
  rwa[heq] at h
 choose U hU_sub hU_codim using hBR
 let eD:Fin D'.card ≃ {u' // u'∈D'}:=(equivFinOfCardEq (card_coe D')).symm
 let Q_D':TS p (z2 n I0) :=
  {
   size:=D'.card
   pos:=cp.mpr hD'_ne
   val:=λ i=>z4 (eD i).val }
 let Ut:Fin Q_D'.size->SM (ZM p) (Tn p (z2 n I0ᶜ)) :=
  λ i=>(U (eD i)).map embLast.toLinearMap
 let Uf:Fin Q_D'.size->Finset (Tn p (z2 n I0ᶜ)) :=
  λ i=>FU.filter (λ w=>w∈Ut i)
 have hUf:∀ i w,w∈Uf i<->w∈Ut i:=λ i w=>by simp[Uf]
 have hUf_ne:∀ i,(Uf i).Nonempty:=λ i=>⟨0,(hUf i 0).mpr (Ut i).zero_mem⟩
 have hdot_emb:∀ u v:Fin (n d₀)->ZM p,tdot (embLast u) (embLast v)=vdot u v:=by
  intro u v;unfold tdot vdot
  let eIdx:Fin (n d₀) ≃ TI (z2 n I0ᶜ) :=
   {
    toFun:=λ j x=>Fin.cast (congrArg n (hI0c_uniq x)).symm j
    invFun:=λ idx=>idx ⟨d₀,by simp[I0]⟩
    left_inv:=λ j=>rfl
    right_inv:=λ idx=>by
     funext x;have hx:x=⟨d₀,by simp[I0]⟩:=Subtype.ext (hI0c_uniq x);subst hx;rfl }
  rw[<- sum_comp eIdx];refine scg rfl λ j _=>?_;simp[embLast,eIdx]
 refine⟨Q_D',λ i=>(eD i).val,Ut,Uf,hUf,hUf_ne,λ i₁ i₂ h=>eD.injective (Subtype.ext h),λ _=>rfl,hD'_lb,λ hne idx=>?_,?_⟩
 .
  obtain⟨i,j,hij⟩:=TS.equalizeUnion_val_mem Q_D'.pos _ idx;dsimp only[TS.tensorFamily];rw[hij];dsimp only[Q_D',TS.ofFinset];set w:=((equivFinOfCardEq (card_coe (Uf i))).symm j).val;have hwUf:w∈Uf i:=((equivFinOfCardEq (card_coe (Uf i))).symm j).property;obtain⟨v,hvU,hveq⟩:=(hUf i w).mp hwUf;dsimp only[LinearEquiv.coe_coe] at hveq;rw[<- hveq,hemb_pure,z29];refine⟨⟨z20 I0 (eD i).val (eLast.symm v),rfl⟩,?_⟩;obtain⟨a₁,ha₁,a₂,ha₂,a₃,ha₃,a₄,ha₄,hv4⟩:=hU_sub (eD i) v hvU
  have hlin:z4 (z20 I0 (eD i).val (eLast.symm v)) =
    z4 (z20 I0 (eD i).val (eLast.symm a₁)) +
    z4 (z20 I0 (eD i).val (eLast.symm a₂)) -
    z4 (z20 I0 (eD i).val (eLast.symm a₃)) -
    z4 (z20 I0 (eD i).val (eLast.symm a₄)):=by
   simp_rw[<- z29,<- hemb_pure,hv4,map_sub,map_add,z76,z55]
  rw[hlin]
  have hmem:∀ a∈fib (eD i).val,
    z4 (z20 I0 (eD i).val (eLast.symm a))∈z4 '' (B':Set (VT p n)) :=
   λ a ha=>⟨z20 I0 (eD i).val (eLast.symm a),(mf.mp ha).2,rfl⟩
  refine⟨2,2,![z4 (z20 I0 (eD i).val (eLast.symm a₁)),z4 (z20 I0 (eD i).val (eLast.symm a₂))],![z4 (z20 I0 (eD i).val (eLast.symm a₃)),z4 (z20 I0 (eD i).val (eLast.symm a₄))],le_rfl,le_rfl,?_,?_,?_⟩
  . intro k;fin_cases k <;> exact hmem _ ‹_›
  . intro k;fin_cases k <;> exact hmem _ ‹_›
  .
   simp only[Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one];abel
 .
  have hterm:∀ i:Fin Q_D'.size,
    (FR (ZM p) (z60 (Ut i)):RR)<=(10:RR)^11*(lB 2 (4/δ))^10:=by
   intro i;have hdim_eq:=z139 hp d₀ embLast hdot_emb (U (eD i));rw[show Ut i=(U (eD i)).map embLast.toLinearMap from rfl,hdim_eq];exact hU_codim (eD i)
  calc
   ((∑ i:Fin Q_D'.size,FR (ZM p) (z60 (Ut i)):NN):RR)
    = ∑ i:Fin Q_D'.size,(FR (ZM p) (z60 (Ut i)):RR):=by push_cast;rfl
   _ <=∑ _i:Fin Q_D'.size,((10:RR)^11*(lB 2 (4/δ))^10) :=sum_le_sum λ i _=>hterm i
   _ =(Q_D'.size:RR)*((10:RR)^11*(lB 2 (4/δ))^10):=by
     rw[scs,card_univ,card_fin,nsmul_eq_mul]
lemma z196 {p d:NN} (hp:p.Prime) (hd:2<=d)
  {K:NN} {η C:RR} {e:NN} (hη:0 < η) (hC:1<=C)
  (hIH:∀ {β:Type} [Fintype β] [DE β],FC β=d-1 ->∀ (m:β->NN) (B':Finset (VT p m)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p m):RR)<=(B'.card:RR)) ->
    ∃ Q:TS p m,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K (z4 '' (B':Set (VT p m))) (Q.val i)) /\IF hp (Nat.floor (C*(lB 2 (2/δ))^e)) η Q) :
  ∃ (C_f:RR) (e_f:NN),1<=C_f /\∀ {α:Type} [Fintype α] [DE α],FC α=d ->∀ (d₀:α) (n:α->NN) (B':Finset (VT p n)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p n):RR)<=(B'.card:RR)) ->
    ∃ (Q₀:TS p n) (V_all:SM (ZM p) (Tn p n)),(∀ i:Fin Q₀.size,z22 (Q₀.val i) /\KD 2 (z4 '' (B':Set (VT p n))) (Q₀.val i)) /\(let _:Fact p.Prime:=⟨hp⟩
       FR (ZM p) V_all <=Nat.floor (C_f*(lB 2 (2/δ))^e_f)) /\
      ∀ r:Tn p n,(7/8:RR)*(Q₀.size:RR)<=(Q₀.zeroCount r:RR) ->∃ x∈V_all,ID hp d₀ (Nat.floor (C_f*(lB 2 (2/δ))^e_f)) (r-x):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;set B_dim:RR:=(4096:RR)*(10:RR)^11;set B_log:RR:=3+B_dim*lB 2 (p:RR);set C_f:RR:=max B_dim (C*B_log^e);set e_f:NN:=max 10 (10*e)
 have hlogp_pos:0 < lB 2 (p:RR):=by
  apply logb_pos (by norm_num)
  exact_mod_cast hp.one_lt
 have hB_log_ge:1<=B_log:=by
  have:0<=B_dim*lB 2 (p:RR):=by positivity
  dsimp[B_log];linarith
 have hC_f_ge:1<=C_f:=le_trans (by norm_num:(1:RR)<=B_dim) (le_max_left _ _);refine⟨C_f,e_f,hC_f_ge,?_⟩;intro α _ _ hcard d₀ n B' δ hδ hδ_le hB';set L:RR:=lB 2 (2/δ)
 have hL_ge2:2<=L:=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hδ];linarith
 have hlog4_le:lB 2 (4/δ)<=2*L:=by
  have h4eq:4/δ=2*(2/δ):=by ring
  rw[h4eq,logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)];linarith
 set I0:Finset α:={d₀}ᶜ;obtain⟨Q_D',eD,Ut,Uf,hUf,hUf_ne,heD_inj,hQ_D'_val,hD'_lb,hQ₀_prop_all,hM_le⟩ :=z180 hp d₀ n B' hδ hδ_le hB';have hQ₀_prop:=hQ₀_prop_all hUf_ne
 let Q₀:TS p n :=
  TS.tensorFamily I0 Q_D' (λ i=>TS.ofFinset (Uf i) (hUf_ne i))
 let R:Set (Tn p n):={r | (7/8:RR)*(Q₀.size:RR)<=(Q₀.zeroCount r:RR)}
 have hR_orth:∀ r∈R,3*Q_D'.size<=4*(FU.filter (λ i:Fin Q_D'.size =>
   z5 I0 r (Q_D'.val i)∈z60 (Ut i))).card :=
  λ r hr=>z147 hp I0 Q_D' Ut Uf hUf hUf_ne r hr
 obtain⟨V_all,hV_stop,hV_dim_raw⟩:=z163 hp I0 Q_D' Ut R hR_orth
 have hV_dim_B:(FR (ZM p) V_all:RR)<=B_dim*L^10:=by
  have hD_pos:(0:RR) < (Q_D'.size:RR):=ncp.mpr Q_D'.pos
  have hraw_r:(Q_D'.size:RR)*(FR (ZM p) V_all:RR) <=
    4*((∑ i:Fin Q_D'.size,FR (ZM p) (z60 (Ut i)):NN):RR):=by
   exact_mod_cast hV_dim_raw
  have h1:(FR (ZM p) V_all:RR)<=4*(10:RR)^11*(lB 2 (4/δ))^10:=by
   have h2:(Q_D'.size:RR)*(FR (ZM p) V_all:RR) <=
      (Q_D'.size:RR)*(4*(10:RR)^11*(lB 2 (4/δ))^10):=by
    nlinarith [hraw_r,hM_le]
   exact le_of_mul_le_mul_left h2 hD_pos
  have hlog4_nn:0<=lB 2 (4/δ):=by
   apply logb_nonneg (by norm_num);rw[one_le_div hδ];linarith
  calc
   (FR (ZM p) V_all:RR)
    <= 4*(10:RR)^11*(lB 2 (4/δ))^10:=h1
   _ <=4*(10:RR)^11*(2*L)^10:=by gcongr
   _ =B_dim*L^10:=by dsimp[B_dim];ring
 have hL_pow_mono:L^10<=L^e_f:=pow_le_pow_right₀ (by linarith) (le_max_left 10 (10*e))
 have hV_dim_Cf:FR (ZM p) V_all<=Nat.floor (C_f*L^e_f):=by
  apply Nat.le_floor
  calc
   (FR (ZM p) V_all:RR)<=B_dim*L^10:=hV_dim_B
   _ <=C_f*L^10:=mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) 10)
   _ <=C_f*L^e_f:=mul_le_mul_of_nonneg_left hL_pow_mono (by positivity)
 refine⟨Q₀,V_all,hQ₀_prop,hV_dim_Cf,λ r hr=>?_⟩;obtain⟨x,hxV,hx_nat⟩:=z162 hp I0 Q_D' V_all r (hV_stop r hr);refine⟨x,hxV,?_⟩;have hp_pos_r:(0:RR) < (p:RR):=ncp.mpr hp.pos;set δ':RR:=δ/(4*((p:RR)^FR (ZM p) V_all))
 have hδ'_pos:0 < δ':=by positivity
 have hδ'_le:δ'<=1/2:=by
  have hp1:(1:RR)<=(p:RR)^FR (ZM p) V_all :=
   one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  dsimp[δ'];rw[div_le_iff₀ (by positivity)];linarith
 have hcard_zero:(FU.filter (λ i:Fin Q_D'.size =>
    z5 I0 r (Q_D'.val i)=z5 I0 x (Q_D'.val i))).card <=
   (FU.filter (λ u:VT p (z2 n I0) =>z5 I0 (r-x) (z4 u)=0)).card:=by
  refine card_le_card_of_injOn eD ?_ ?_
  .
   intro i hi;have heq:=(mf.mp hi).2;refine mf.mpr ⟨mu _,?_⟩;rw[<- hQ_D'_val i,z198];exact sub_eq_zero.mpr heq
  .
   intro i₁ _ i₂ _ h;exact heD_inj h
 have hzero_lb:δ'*(FC (VT p (z2 n I0)):RR) <=
   ((FU.filter (λ u:VT p (z2 n I0) =>z5 I0 (r-x) (z4 u)=0)).card:RR):=by
  have h1:(Q_D'.size:RR)<=2*((p:RR)^FR (ZM p) V_all) *
    ((FU.filter (λ u:VT p (z2 n I0) =>z5 I0 (r-x) (z4 u)=0)).card:RR):=by
   have hnat:Q_D'.size<=2*(p^FR (ZM p) V_all) *
      (FU.filter (λ u:VT p (z2 n I0) =>z5 I0 (r-x) (z4 u)=0)).card :=
    hx_nat.trans (mul_le_mul_left _ hcard_zero)
   exact_mod_cast hnat
  dsimp[δ']
  have hp_pos:(0:RR) < 4*(p:RR)^FR (ZM p) V_all:=by positivity
  rw[div_mul_eq_mul_div,div_le_iff₀ hp_pos];nlinarith [hD'_lb,h1]
 have hdeg_raw:=z138 hp hd hη hIH hcard d₀ n (r-x) hδ'_pos hδ'_le hzero_lb;refine hdeg_raw.mono (Nat.floor_mono ?_)
 have hlogδ'_le:lB 2 (2/δ')<=B_log*L^10:=by
  have heq:2/δ'=4*(2/δ)*((p:RR)^FR (ZM p) V_all):=by
   dsimp[δ'];field_simp[hδ.ne']
  rw[heq,logb_mul (by positivity) (by positivity),logb_mul (by norm_num) (by positivity),logb_pow]
  have h4:lB 2 4=2:=by
   have:(4:RR)=2^(2:NN):=by norm_num
   rw[this,logb_pow,logb_self_eq_one (by norm_num)];ring
  rw[h4]
  have hL10_ge:L<=L^10:=by
   have:(1:RR)<=L^9:=one_le_pow₀ (by linarith)
   nlinarith
  have h1_le:(1:RR)<=L^10:=one_le_pow₀ (by linarith);dsimp[B_log];nlinarith [hV_dim_B,hlogp_pos]
 have hlogδ'_nn:0<=lB 2 (2/δ'):=by
  apply logb_nonneg (by norm_num);rw[one_le_div hδ'_pos];linarith
 calc
  C*(lB 2 (2/δ'))^e
   <= C*(B_log*L^10)^e:=by gcongr
  _ =(C*B_log^e)*L^(10*e):=by rw[mul_pow,<- pow_mul];ring
  _ <=C_f*L^(10*e):=by gcongr;exact le_max_right _ _
  _ <=C_f*L^e_f :=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (le_max_right 10 (10*e))) (by positivity)
def z36 {p:NN} {α β:Type*} {n:β->NN} (e:α ≃ β) :
  Tn p (n ∘ e) ≃ₗ[ZM p] Tn p n where
 toFun t idx:=t (λ a=>idx (e a))
 invFun t idx:=t (λ b=>Fin.cast (congrArg n (e.apply_symm_apply b)) (idx (e.symm b)))
 left_inv t:=by
  funext idx;dsimp;congr 1;funext a
  have hcast:∀ {a₁ a₂:α} (h:a₁=a₂),Fin.cast (congrArg (n ∘ e) h) (idx a₁)=idx a₂ :=
   λ h=>by subst h;rfl
  exact hcast (e.symm_apply_apply a)
 right_inv t:=by
  funext idx;dsimp;congr 1;funext b
  have hcast:∀ {b₁ b₂:β} (h:b₁=b₂),Fin.cast (congrArg n h) (idx b₁)=idx b₂ :=
   λ h=>by subst h;rfl
  exact hcast (e.apply_symm_apply b)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def z51 {p:NN} {α β:Type*} {n:β->NN} (e:α ≃ β) :
  VT p (n ∘ e) ≃ VT p n where
 toFun u b j:=u (e.symm b) (Fin.cast (congrArg n (e.apply_symm_apply b)).symm j)
 invFun u a:=u (e a)
 left_inv u:=by
  funext a j;dsimp
  have hcast:∀ {a₁ a₂:α} (h:a₁=a₂) (j:Fin ((n ∘ e) a₂)),
   u a₁ (Fin.cast (congrArg (n ∘ e) h).symm j)=u a₂ j:=λ h j=>by subst h;rfl
  exact hcast (e.symm_apply_apply a) j
 right_inv u:=by
  funext b j;dsimp
  have hcast:∀ {b₁ b₂:β} (h:b₁=b₂) (j:Fin (n b₂)),
   u b₁ (Fin.cast (congrArg n h).symm j)=u b₂ j:=λ h j=>by subst h;rfl
  exact hcast (e.apply_symm_apply b) j
lemma z25 {p:NN} {α β:Type*} [Fintype α] [Fintype β] {n:β->NN}
  (e:α ≃ β) (u:VT p (n ∘ e)) :
  z36 e (z4 u)=z4 (z51 e u):=by
 funext idx;dsimp[z36,z4,z51];rw[<- prod_comp e];refine prod_congr rfl λ a _=>?_
 have hcast:∀ {a₁ a₂:α} (h:a₁=a₂) (j:Fin ((n ∘ e) a₂)),
   u a₁ (Fin.cast (congrArg (n ∘ e) h).symm j)=u a₂ j:=λ h j=>by subst h;rfl
 exact (hcast (e.symm_apply_apply a) (idx (e a))).symm
lemma z202 {p:NN} {α β:Type*} [Fintype α] [DE α] [Fintype β] [DE β]
  {n:β->NN} (e:α ≃ β) (r s:Tn p (n ∘ e)) :
  tdot (z36 e r) (z36 e s)=tdot r s:=by
 unfold tdot
 let eIdx:TI (n ∘ e) ≃ TI n :=
  {
   toFun:=λ idx b=>Fin.cast (congrArg n (e.apply_symm_apply b)) (idx (e.symm b))
   invFun:=λ idx a=>idx (e a)
   left_inv:=λ idx=>by
    funext a;dsimp
    have hcast:∀ {a₁ a₂:α} (h:a₁=a₂),Fin.cast (congrArg (n ∘ e) h) (idx a₁)=idx a₂ :=
     λ h=>by subst h;rfl
    exact hcast (e.symm_apply_apply a)
   right_inv:=λ idx=>by
    funext b;dsimp
    have hcast:∀ {b₁ b₂:β} (h:b₁=b₂),Fin.cast (congrArg n h) (idx b₁)=idx b₂ :=
     λ h=>by subst h;rfl
    exact hcast (e.apply_symm_apply b) }
 rw[<- sum_comp eIdx];refine scg rfl λ idx _=>?_;have h1:(λ a:α=>eIdx idx (e a))=idx:=eIdx.left_inv idx;dsimp[z36];rw[h1]
lemma z140 {p:NN} (hp:p.Prime)
  {β:Type} [Fintype β] [DE β] (m:β->NN)
  (C':Finset (VT p m)) {δ:RR} (hδ:0 < δ) (hδ1:δ<=1)
  (hC':let _:NeZero p:=⟨hp.ne_zero⟩
   δ*(FC (VT p m):RR)<=(C'.card:RR))
  {k:NN}
  (W:∀ J:Finset β,J.Nonempty->J≠FU->SM (ZM p) (Tn p (z2 m J)))
  (hW:let _:Fact p.Prime:=⟨hp⟩;∀ J hJ hJp,FR (ZM p) (W J hJ hJp)<=k) :
  let _:NeZero p:=⟨hp.ne_zero⟩;let a:NN:=FC β
  let l:NN:=Nat.floor ((4:RR)^a*(10:RR)^11 *
   (lB 2 ((2:RR)^(a+1)/δ))^10)+2^a*k
  ∃ T':Finset (VT p m),(∀ u∈T',KD (4^a) (z4 '' (C':Set (VT p m))) (z4 u)) /\(∀ u∈T',∀ (J:Finset β) (hJ:J.Nonempty) (hJp:J≠FU),∀ w∈W J hJ hJp,tdot w (z4 (λ j:↥J=>u j.val))=0) /\FC (VT p m)<=p^(a*l)*T'.card:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only at hC';set a:NN:=FC β;let e:Fin a ≃ β:=(equivFinOfCardEq rfl).symm;let m0:Fin a->NN:=m ∘ e;let C0:Finset (VT p m0):=C'.image (z51 e).symm;have hC0_card:C0.card=C'.card:=card_image_of_injective C' (z51 e).symm.injective
 have hC0_lb:δ*(FC (VT p m0):RR)<=(C0.card:RR):=by
  rw[hC0_card,card_congr (z51 e)];exact hC'
 obtain⟨S0,hS0_diff⟩:=z59 hp m0 C0 hδ hδ1 hC0_lb
 let eJ:∀ (J0:Finset (Fin a)),↥J0 ≃ ↥(J0.image e):=λ J0 =>
  {
   toFun:=λ i=>⟨e i.val,mem_image_of_mem e i.property⟩
   invFun:=λ j=>⟨e.symm j.val,by
    obtain⟨i,hi,hij⟩:=mi.mp j.property
    rwa[<- hij,e.symm_apply_apply]⟩
   left_inv:=λ i=>Subtype.ext (e.symm_apply_apply i.val)
   right_inv:=λ j=>Subtype.ext (e.apply_symm_apply j.val) }
 let W0:∀ J0:Finset (Fin a),J0.Nonempty->SM (ZM p) (Tn p (z2 m0 J0)) :=
  λ J0 hJ0 =>
   if hprop:J0.image e≠FU then
    (W (J0.image e) (hJ0.image e) hprop).map (z36 (eJ J0)).symm.toLinearMap
   else ⊥
 have hW0:∀ J0 hJ0,FR (ZM p) (W0 J0 hJ0)<=k:=by
  intro J0 hJ0;dsimp only[W0]
  by_cases hprop:J0.image e≠FU
  .
   rw[z14 (dif_pos hprop),LinearEquiv.finrank_map_eq];exact hW _ _ hprop
  . rw[z14 (dif_neg hprop)];simp
 obtain⟨S',hS'_sub,hS'_orth⟩:=LS.inter_orth hp S0 W0 hW0;let T0:Finset (VT p m0):=FU.filter (λ u=>S'.mem u);let T':Finset (VT p m):=T0.image (z51 e);refine⟨T',?_,?_,?_⟩
 .
  intro u hu;obtain⟨u0,hu0,rfl⟩:=mi.mp hu;have hmemS0:S0.mem u0:=hS'_sub u0 (mf.mp hu0).2;have hkd:=hS0_diff u0 hmemS0;obtain⟨a1,b1,f,g,ha1,hb1,hf,hg,heq⟩:=hkd;rw[<- z25,heq,map_sub,map_sum,map_sum];refine⟨a1,b1,λ i=>z36 e (f i),λ j=>z36 e (g j),ha1,hb1,?_,?_,rfl⟩
  .
   intro i;obtain⟨w0,hw0,hfw⟩:=hf i;obtain⟨w,hwC',rfl⟩:=mi.mp hw0;refine⟨w,hwC',?_⟩;dsimp only;rw[<- hfw,z25,apply_symm_apply]
  .
   intro j;obtain⟨w0,hw0,hgw⟩:=hg j;obtain⟨w,hwC',rfl⟩:=mi.mp hw0;refine⟨w,hwC',?_⟩;dsimp only;rw[<- hgw,z25,apply_symm_apply]
 .
  intro u hu J hJ hJp w hw;obtain⟨u0,hu0,rfl⟩:=mi.mp hu;have hmemS':S'.mem u0:=(mf.mp hu0).2;let J0:Finset (Fin a):=J.image e.symm;have hJ0_ne:J0.Nonempty:=hJ.image _
  have hJ0_img:J0.image e=J:=by
   ext b;simp[J0]
  have htr:∀ (K:Finset β) (_:K=J) (hKne:K.Nonempty) (hKp:K≠FU),
    ∃ w':Tn p (z2 m K),w'∈W K hKne hKp /\tdot w (z4 (λ j:↥J=>z51 e u0 j.val)) =tdot w' (z4 (λ j:↥K=>z51 e u0 j.val)):=by
   rintro K rfl _ _;exact⟨w,hw,rfl⟩
  have hJ0_prop:J0.image e≠FU:=by rwa[hJ0_img]
  obtain⟨w',hw',htdot1⟩:=htr (J0.image e) hJ0_img (hJ0_ne.image e) hJ0_prop;let w0:Tn p (z2 m0 J0):=(z36 (eJ J0)).symm w'
  have hw0:w0∈W0 J0 hJ0_ne:=by
   dsimp only[W0];rw[dif_pos hJ0_prop]
   exact⟨w',hw',rfl⟩
  have h0:=hS'_orth u0 hmemS' J0 hJ0_ne w0 hw0
  have htdot2:tdot w' (z4 (λ j:↥(J0.image e)=>z51 e u0 j.val)) =
    tdot w0 (z4 (λ j:↥J0=>u0 j.val)):=by
   have h2:=z202 (n:=z2 m (J0.image e)) (eJ J0) w0 (z4 (λ j:↥J0=>u0 j.val));rw[<- h2];have hw0_eq:z36 (eJ J0) w0=w':=(z36 (eJ J0)).apply_symm_apply w';rw[hw0_eq,z25];congr 2
  rw[htdot1,htdot2,h0]
 .
  have hcard_T':T'.card=T0.card:=card_image_of_injective T0 (z51 e).injective;rw[hcard_T',<- card_congr (z51 e)];exact S'.card_ge
lemma z135 {p:NN} (hp:p.Prime)
  {β:Type} [Fintype β] [DE β] (m:β->NN)
  {M:NN} (hM:0 < M) (Ds:Fin M->Finset (VT p m))
  {δ:RR} (hδ:0 < δ) (hδ1:δ<=1)
  (hDs:let _:NeZero p:=⟨hp.ne_zero⟩
   ∀ i:Fin M,δ*(FC (VT p m):RR)<=((Ds i).card:RR)) :
  let _:NeZero p:=⟨hp.ne_zero⟩;let b:NN:=FC β
  let l:NN:=M*Nat.floor ((4:RR)^b*(10:RR)^11 *
   (lB 2 ((2:RR)^(b+1)/δ))^10)
  ∃ P:Finset (VT p m),(∀ i:Fin M,∀ u∈P,KD (4^b) (z4 '' (Ds i:Set (VT p m))) (z4 u)) /\FC (VT p m)<=p^(b*l)*P.card:=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;dsimp only at hDs;set b:NN:=FC β;let e:Fin b ≃ β:=(equivFinOfCardEq rfl).symm;let m0:Fin b->NN:=m ∘ e;let D0:Fin M->Finset (VT p m0):=λ i=>(Ds i).image (z51 e).symm
 have hD0_lb:∀ i:Fin M,δ*(FC (VT p m0):RR)<=((D0 i).card:RR):=by
  intro i;have hc:(D0 i).card=(Ds i).card:=card_image_of_injective (Ds i) (z51 e).symm.injective;rw[hc,card_congr (z51 e)];exact hDs i
 have hex:∀ i:Fin M,∃ S:LS p hp m0 (Nat.floor ((4:RR)^b*(10:RR)^11 *
   (lB 2 ((2:RR)^(b+1)/δ))^10)),
   ∀ u0:VT p m0,S.mem u0 ->KD (4^b) (z4 '' (D0 i:Set (VT p m0))) (z4 u0) :=
  λ i=>z59 hp m0 (D0 i) hδ hδ1 (hD0_lb i)
 choose S hS using hex
 let S_all:=LS.interFin hM S;let P0:Finset (VT p m0):=FU.filter (λ u0=>S_all.mem u0);let P:Finset (VT p m):=P0.image (z51 e);refine⟨P,?_,?_⟩
 .
  intro i u hu;obtain⟨u0,hu0,rfl⟩:=mi.mp hu;have hmem:(S i).mem u0:=(LS.mem_interFin hM S u0).mp (mf.mp hu0).2 i;obtain⟨a1,b1,f,g,ha1,hb1,hf,hg,heq⟩:=hS i u0 hmem;rw[<- z25,heq,map_sub,map_sum,map_sum];refine⟨a1,b1,λ j=>z36 e (f j),λ j=>z36 e (g j),ha1,hb1,?_,?_,rfl⟩
  .
   intro j;obtain⟨w0,hw0,hfw⟩:=hf j;obtain⟨w,hwD,rfl⟩:=mi.mp hw0;refine⟨w,hwD,?_⟩;dsimp only;rw[<- hfw,z25,apply_symm_apply]
  .
   intro j;obtain⟨w0,hw0,hgw⟩:=hg j;obtain⟨w,hwD,rfl⟩:=mi.mp hw0;refine⟨w,hwD,?_⟩;dsimp only;rw[<- hgw,z25,apply_symm_apply]
 .
  have hcard:P.card=P0.card:=card_image_of_injective P0 (z51 e).injective;rw[hcard,<- card_congr (z51 e)];exact S_all.card_ge
lemma z197 {p d:NN} (hp:p.Prime) (hd:2<=d)
  (hIH:∀ d',1<=d'->d' < d->z74 p d' hp) :
  ∃ (K:NN) (η C:RR) (e:NN),0 < K/\0 < η/\η<=1/4/\1<=C /\∀ {d':NN},1<=d'->d' < d ->∀ {β:Type} [Fintype β] [DE β],FC β=d' ->∀ (m:β->NN) (B':Finset (VT p m)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p m):RR)<=(B'.card:RR)) ->
    ∃ Q:TS p m,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K (z4 '' (B':Set (VT p m))) (Q.val i)) /\IF hp (Nat.floor (C*(lB 2 (2/δ))^e)) η Q:=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩
 have h1:∀ i:Fin (d-1),z74 p (i.val+1) hp :=
  λ i=>hIH (i.val+1) (by omega) (by omega)
 choose Ks ηs Cs es hKpos hηpos hηle hCge hprop using h1
 have hne:(FU:Finset (Fin (d-1))).Nonempty:=⟨⟨0,by omega⟩,mu _⟩;let K:NN:=FU.sup Ks;let e:NN:=FU.sup es;let η:RR:=FU.inf' hne ηs;let C:RR:=FU.sup' hne Cs;have h0:(⟨0,by omega⟩:Fin (d-1))∈FU:=mu _;have hK_ge:∀ i,Ks i<=K:=λ i=>le_sup (mu i);have he_ge:∀ i,es i<=e:=λ i=>le_sup (mu i);have hη_le:∀ i,η<=ηs i:=λ i=>Finset.inf'_le ηs (mu i);have hC_ge:∀ i,Cs i<=C:=λ i=>Finset.le_sup' Cs (mu i);have hK_pos:0 < K:=lt_of_lt_of_le (hKpos ⟨0,by omega⟩) (hK_ge _)
 have hη_pos:0 < η:=(Finset.lt_inf'_iff hne).mpr (λ i _=>hηpos i);have hη_le14:η<=1/4:=(hη_le ⟨0,by omega⟩).trans (hηle _);have hC_ge1:1<=C:=(hCge ⟨0,by omega⟩).trans (hC_ge _);refine⟨K,η,C,e,hK_pos,hη_pos,hη_le14,hC_ge1,?_⟩;intro d' hd'1 hd'lt β _ _ hcard m B' δ hδ hδ_le hB';let idx:Fin (d-1):=⟨d'-1,by omega⟩
 have hcard':FC β=idx.val+1:=by dsimp[idx];omega
 obtain⟨Q,hQ_pure,hQ_force⟩:=hprop idx hcard' m B' hδ hδ_le hB';refine⟨Q,λ i=>⟨(hQ_pure i).1,(hQ_pure i).2.mono (hK_ge idx)⟩,?_⟩
 have hL_ge2:2<=lB 2 (2/δ):=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hδ];linarith
 have hmono_k:Nat.floor (Cs idx*(lB 2 (2/δ))^es idx) <=
   Nat.floor (C*(lB 2 (2/δ))^e):=by
  apply Nat.floor_mono
  have hpow:(lB 2 (2/δ))^es idx<=(lB 2 (2/δ))^e :=
   pow_le_pow_right₀ (by linarith) (he_ge idx)
  calc
   Cs idx*(lB 2 (2/δ))^es idx
    <= C*(lB 2 (2/δ))^es idx :=mul_le_mul_of_nonneg_right (hC_ge idx) (pow_nonneg (by linarith) _)
   _ <=C*(lB 2 (2/δ))^e :=mul_le_mul_of_nonneg_left hpow (by linarith)
 exact (hQ_force.mono_k hmono_k).mono_η (hη_le idx)
private lemma z168 {p d b M_a e_sub:NN} {C_sub δ:RR}
  (hp:p.Prime) (hb_lt:b < d) (hδ:0 < δ) (hδ_le:δ<=1/2) (hCge:1<=C_sub) :
  let logp:RR:=lB 2 (p:RR);let B_sys:RR:=(4:RR)^d*(10:RR)^11*((d:RR)+2)^10;let B_cl:RR:=2+(d:RR)*logp*(2*(M_a:RR)*B_sys+(2:RR)^d);let C_cl:RR:=C_sub*B_cl^e_sub;let L:RR:=lB 2 (2/δ)
  let l_b:NN:=Nat.floor ((4:RR)^b*(10:RR)^11 *
    (lB 2 ((2:RR)^(b+1)/(δ/2)))^10)
  let δ₂:RR:=min (1/2) ((p:RR)^(- ((b*(2*M_a*l_b):NN):ℤ)))
  C_sub*(lB 2 (2/δ₂))^e_sub<=C_cl*(L^10)^e_sub:=by
 intro logp B_sys B_cl C_cl L l_b δ₂
 have hp1:(1:RR) < (p:RR):=by exact_mod_cast hp.one_lt
 have hlogp_pos:0 < logp:=logb_pos (by norm_num) hp1
 have hL_ge2:2<=L:=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hδ];linarith
 have hδ₂_pos:0 < δ₂:=lt_min (by norm_num) (by positivity);have hδ₂_le:δ₂<=1/2:=min_le_left _ _
 have hlogδ₂:lB 2 (2/δ₂)<=B_cl*L^10:=by
  have h1:2/δ₂<=4*((p:RR)^(b*(2*M_a*l_b))):=by
   dsimp only[δ₂]
   by_cases hcmp:(1/2:RR)<=(p:RR)^(- ((b*(2*M_a*l_b):NN):ℤ))
   .
    rw[min_eq_left hcmp]
    have:(1:RR)<=(p:RR)^(b*(2*M_a*l_b)):=one_le_pow₀ hp1.le
    linarith
   .
    rw[min_eq_right (le_of_not_ge hcmp),zpow_neg,zpow_natCast,div_inv_eq_mul]
    have:(0:RR)<=(p:RR)^(b*(2*M_a*l_b)):=by positivity
    linarith
  have h2:=logb_le_logb_of_le (by norm_num:(1:RR) < 2) (by positivity) h1;rw[logb_mul (by norm_num) (by positivity),logb_pow] at h2
  have h4:lB 2 4=2:=by
   have:(4:RR)=2^(2:NN):=by norm_num
   rw[this,logb_pow,logb_self_eq_one (by norm_num)];ring
  rw[h4] at h2
  have hls:lB 2 ((2:RR)^(b+1)/(δ/2))<=((d:RR)+2)*L:=by
   have hrew:(2:RR)^(b+1)/(δ/2)=(2:RR)^(b+1)*(2/δ):=by ring
   rw[hrew,logb_mul (by positivity) (by positivity),logb_pow,logb_self_eq_one (by norm_num),mul_one];change ((b+1:NN):RR)+L<=((d:RR)+2)*L;push_cast
   have hbr:(b:RR)<=(d:RR):=by exact_mod_cast hb_lt.le
   nlinarith
  have hls_nn:0<=lB 2 ((2:RR)^(b+1)/(δ/2)):=by
   apply logb_nonneg (by norm_num)
   have:(1:RR)<=(2:RR)^(b+1):=one_le_pow₀ (by norm_num)
   rw[one_le_div (by positivity)];linarith
  have hlb_le:(l_b:RR)<=B_sys*L^10:=by
   dsimp only[l_b]
   have hfl:=Nat.floor_le (show (0:RR)<=(4:RR)^b*(10:RR)^11 *
    (lB 2 ((2:RR)^(b+1)/(δ/2)))^10 by positivity)
   have h4b:(4:RR)^b<=(4:RR)^d:=pow_le_pow_right₀ (by norm_num) hb_lt.le
   have hls10:(lB 2 ((2:RR)^(b+1)/(δ/2)))^10<=(((d:RR)+2)*L)^10 :=
    pow_le_pow_left₀ hls_nn hls 10
   dsimp only[B_sys]
   calc
    (l_b:RR)<=(4:RR)^b*(10:RR)^11*(lB 2 ((2:RR)^(b+1)/(δ/2)))^10:=hfl
    _ <=(4:RR)^d*(10:RR)^11*(((d:RR)+2)*L)^10:=by gcongr
    _ =(4:RR)^d*(10:RR)^11*((d:RR)+2)^10*L^10:=by rw[mul_pow];ring
  have hb_r:(b:RR)<=(d:RR):=by exact_mod_cast hb_lt.le
  have h1_le:(1:RR)<=L^10:=one_le_pow₀ (by linarith);have hL10_nn:0<=L^10:=pow_nonneg (by linarith) 10
  have hbound:2+((b*(2*M_a*l_b):NN):RR)*logp<=B_cl*L^10:=by
   push_cast
   have h_bl:(b:RR)*(2*(M_a:RR)*(l_b:RR))<=(d:RR)*(2*(M_a:RR)*(B_sys*L^10)):=by
    have h1:2*(M_a:RR)*(l_b:RR)<=2*(M_a:RR)*(B_sys*L^10):=by gcongr
    calc
     (b:RR)*(2*(M_a:RR)*(l_b:RR))
      <= (d:RR)*(2*(M_a:RR)*(l_b:RR)):=by gcongr
     _ <=(d:RR)*(2*(M_a:RR)*(B_sys*L^10)):=by gcongr
   have hmul:=mul_le_mul_of_nonneg_right h_bl hlogp_pos.le
   have h2d_term:0<=(d:RR)*logp*(2:RR)^d*L^10:=by positivity
   dsimp only[B_cl];linarith [hmul,h1_le,h2d_term]
  exact h2.trans hbound
 have hlogδ₂_nn:0<=lB 2 (2/δ₂):=by
  apply logb_nonneg (by norm_num);rw[one_le_div hδ₂_pos];linarith
 dsimp only[C_cl]
 calc
  C_sub*(lB 2 (2/δ₂))^e_sub
   <= C_sub*(B_cl*L^10)^e_sub:=by gcongr
  _ =C_sub*B_cl^e_sub*(L^10)^e_sub:=by rw[mul_pow];ring
private lemma z191 {p d K_sub e_sub:NN} {η_sub C_sub:RR}
  (hp:p.Prime) [NeZero p] (hKpos:0 < K_sub) (hCge:1<=C_sub)
  (hIH:∀ {d':NN},1<=d'->d' < d ->∀ {β:Type} [Fintype β] [DE β],FC β=d' ->∀ (m:β->NN) (B':Finset (VT p m)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p m):RR)<=(B'.card:RR)) ->
    ∃ Q:TS p m,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K_sub (z4 '' (B':Set (VT p m))) (Q.val i)) /\IF hp (Nat.floor (C_sub*(lB 2 (2/δ))^e_sub)) η_sub Q)
  {α:Type} [Fintype α] [DE α] (n:α->NN) (B':Finset (VT p n))
  {δ:RR} (hδ:0 < δ) (hδ_le:δ<=1/2)
  (I:Finset α) (hb1:1<=Iᶜ.card) (hb_lt:Iᶜ.card < d)
  (Ds:VT p (z2 n I)->Finset (VT p (z2 n Iᶜ)))
  (hDs_def:∀ u₁ u₂,u₂∈Ds u₁->z20 I u₁ u₂∈B')
  (C':Finset (VT p (z2 n I))) (hC'_ne:C'.Nonempty)
  (hC'_lb:∀ u₁∈C',(δ/2)*(FC (VT p (z2 n Iᶜ)):RR)<=((Ds u₁).card:RR))
  (q:Tn p (z2 n I))
  (hq_in:KD (2*K_sub*4^d) (z4 '' (C':Set (VT p (z2 n I)))) q) :
  let logp:RR:=lB 2 (p:RR);let M_a:NN:=2*K_sub*4^d;let K_cl:NN:=4*M_a*(2*K_sub*4^d);let B_sys:RR:=(4:RR)^d*(10:RR)^11*((d:RR)+2)^10;let B_cl:RR:=2+(d:RR)*logp*(2*(M_a:RR)*B_sys+(2:RR)^d);let C_cl:RR:=C_sub*B_cl^e_sub
  ∃ Qs_i:TS p (z2 n Iᶜ),(∀ j:Fin Qs_i.size,z22 (Qs_i.val j)) /\IF hp (Nat.floor (C_cl*((lB 2 (2/δ))^10)^e_sub)) η_sub Qs_i /\(∀ j:Fin Qs_i.size,KD K_cl (z4 '' (B':Set (VT p n))) (z7 I q (Qs_i.val j))):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;intro logp M_a K_cl B_sys B_cl C_cl;set b:NN:=Iᶜ.card;have hcard_Ic:FC ↥Iᶜ=b:=card_coe Iᶜ
 have hMa_pos:0 < M_a:=by positivity
 have hp_pos_r:(0:RR) < (p:RR):=ncp.mpr hp.pos;set l_b:NN:=Nat.floor ((4:RR)^b*(10:RR)^11 *(lB 2 ((2:RR)^(b+1)/(δ/2)))^10);set δ₂:RR:=min (1/2) ((p:RR)^(- ((b*(2*M_a*l_b):NN):ℤ)));have hδ₂_pos:0 < δ₂:=lt_min (by norm_num) (by positivity);have hδ₂_le:δ₂<=1/2:=min_le_left _ _
 obtain⟨a1,b1,f,g,ha1',hb1',hf,hg,hQeq⟩:=hq_in
 have hf':∀ j:Fin a1,∃ u∈C',z4 u=f j:=λ j=>hf j;have hg':∀ j:Fin b1,∃ u∈C',z4 u=g j:=λ j=>hg j
 choose cf hcf_mem hcf_eq using hf'
 choose cg hcg_mem hcg_eq using hg'
 let c₀:VT p (z2 n I):=hC'_ne.choose;have hc₀:c₀∈C':=hC'_ne.choose_spec
 let cs:Fin (2*M_a)->VT p (z2 n I):=λ t =>
  if h1:t.val < a1 then cf ⟨t.val,h1⟩
  else if h2:t.val < M_a+b1/\M_a<=t.val then cg ⟨t.val-M_a,by omega⟩
  else c₀
 have hcs_mem:∀ t:Fin (2*M_a),cs t∈C':=by
  intro t;dsimp[cs];split_ifs with h1 h2
  . exact hcf_mem _
  . exact hcg_mem _
  . exact hc₀
 have hDs_lb:∀ t:Fin (2*M_a),
   (δ/2)*(FC (VT p (z2 n Iᶜ)):RR)<=((Ds (cs t)).card:RR) :=
  λ t=>hC'_lb (cs t) (hcs_mem t)
 obtain⟨P_i,hP_diff,hP_card⟩ :=z135 hp (z2 n Iᶜ) (by omega:0 < 2*M_a)
   (λ t=>Ds (cs t)) (by positivity:0 < δ/2) (by linarith) hDs_lb
 have hP_lb:δ₂*(FC (VT p (z2 n Iᶜ)):RR)<=(P_i.card:RR):=by
  have hpow:(FC (VT p (z2 n Iᶜ)):RR) <=
    ((p:RR)^(b*(2*M_a*l_b)))*(P_i.card:RR):=by
   have hc:FC (VT p (z2 n Iᶜ))<=p^(b*(2*M_a*l_b))*P_i.card:=by
    simpa only [hcard_Ic,l_b] using hP_card
   exact_mod_cast hc
  have hle:(p:RR)^(- ((b*(2*M_a*l_b):NN):ℤ)) *
    (FC (VT p (z2 n Iᶜ)):RR)<=(P_i.card:RR):=by
   rw[zpow_neg,zpow_natCast,inv_mul_eq_div,div_le_iff₀ (by positivity)];linarith
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (ncg _)) hle
 obtain⟨Qs_i,hQs_prop,hQs_force⟩:=hIH hb1 hb_lt hcard_Ic (z2 n Iᶜ) P_i hδ₂_pos hδ₂_le hP_lb;refine⟨Qs_i,λ j=>(hQs_prop j).1,?_,λ j=>?_⟩
 .
  exact hQs_force.mono_k (Nat.floor_mono (z168 (M_a:=M_a) (e_sub:=e_sub) hp hb_lt hδ hδ_le hCge))
 .
  have hcs_P:∀ t:Fin (2*M_a),∀ u∈P_i,
    KD (4^d) (z4 '' (B':Set (VT p n)))
      (z7 I (z4 (cs t)) (z4 u)):=by
   intro t u hu;obtain⟨a2,b2,f2,g2,ha2,hb2,hf2,hg2,heq2⟩:=hP_diff t u hu
   have h4le:4^FC ↥Iᶜ<=4^d:=by
    rw[hcard_Ic];exact pow_le_pow_right (by norm_num) hb_lt.le
   rw[heq2,z76,z54,z54];refine⟨a2,b2,λ m=>z7 I (z4 (cs t)) (f2 m),λ m=>z7 I (z4 (cs t)) (g2 m),ha2.trans h4le,hb2.trans h4le,?_,?_,rfl⟩
   .
    intro m;obtain⟨w,hwDs,hfw⟩:=hf2 m;dsimp only;rw[<- hfw,z29]
    exact⟨z20 I (cs t) w,hDs_def (cs t) w hwDs,rfl⟩
   .
    intro m;obtain⟨w,hwDs,hgw⟩:=hg2 m;dsimp only;rw[<- hgw,z29]
    exact⟨z20 I (cs t) w,hDs_def (cs t) w hwDs,rfl⟩
  have hcs_Q:∀ t:Fin (2*M_a),
    KD (2*K_sub*4^d) (z4 '' (B':Set (VT p n)))
      (z7 I (z4 (cs t)) (Qs_i.val j)):=λ t =>
   KD.tensorProd_right I (hQs_prop j).2 λ s' ⟨u,huP,hs'⟩=>hs' ▸ hcs_P t u huP
  rw[hQeq,z178,z122,z122];have hsum_f:KD (a1*(2*K_sub*4^d)) (z4 '' (B':Set (VT p n)))
    (∑ m:Fin a1,z7 I (f m) (Qs_i.val j)):=by
   refine KD.sum λ m=>?_;rw[<- hcf_eq m]
   have hcs_m:cs ⟨m.val,by omega⟩=cf m:=by simp[cs,m.isLt]
   rw[<- hcs_m];exact hcs_Q ⟨m.val,by omega⟩
  have hsum_g:KD (b1*(2*K_sub*4^d)) (z4 '' (B':Set (VT p n)))
    (∑ m:Fin b1,z7 I (g m) (Qs_i.val j)):=by
   refine KD.sum λ m=>?_;rw[<- hcg_eq m]
   have hcs_m:cs ⟨M_a+m.val,by omega⟩=cg m:=by
    have hnot:¬ (M_a+m.val < a1):=by omega
    have hlt:M_a+m.val < M_a+b1:=by omega
    have hge:M_a<=M_a+m.val:=le_add_right _ _;have hsub:M_a+m.val-M_a=m.val:=Nat.add_sub_cancel_left _ _;simp only[cs,hnot,dite_false,hlt,hge,and_self,dite_true,hsub]
   rw[<- hcs_m];exact hcs_Q ⟨M_a+m.val,by omega⟩
  exact (hsum_f.sub hsum_g).mono (by
   dsimp only[K_cl]
   have h1:a1+b1<=4*M_a:=by omega
   calc
    a1*(2*K_sub*4^d)+b1*(2*K_sub*4^d)
      = (a1+b1)*(2*K_sub*4^d):=by ring
    _ <=(4*M_a)*(2*K_sub*4^d):=mul_le_mul_right _ h1
    _ =4*M_a*(2*K_sub*4^d):=by ring)
lemma z222 {p d:NN} (hp:p.Prime) (hd:2<=d)
  {K_sub:NN} {η_sub C_sub:RR} {e_sub:NN}
  (hKpos:0 < K_sub) (hηpos:0 < η_sub) (hηle:η_sub<=1/4) (hCge:1<=C_sub)
  (hIH:∀ {d':NN},1<=d'->d' < d ->∀ {β:Type} [Fintype β] [DE β],FC β=d' ->∀ (m:β->NN) (B':Finset (VT p m)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p m):RR)<=(B'.card:RR)) ->
    ∃ Q:TS p m,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K_sub (z4 '' (B':Set (VT p m))) (Q.val i)) /\IF hp (Nat.floor (C_sub*(lB 2 (2/δ))^e_sub)) η_sub Q) :
  ∃ (K_cl:NN) (C_cl:RR),0 < K_cl/\1<=C_cl /\∀ {α:Type} [Fintype α] [DE α],FC α=d ->∀ (n:α->NN) (B':Finset (VT p n)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p n):RR)<=(B'.card:RR)) ->
   ∀ (I:Finset α),I.Nonempty->I≠FU ->
   ∀ (k:NN)
    (W:∀ J:Finset α,J.Nonempty->J ⊂ I->SM (ZM p) (Tn p (z2 n J))),
    (let _:Fact p.Prime:=⟨hp⟩;∀ J hJ hJI,FR (ZM p) (W J hJ hJI)<=k) ->
    ∃ (Q':TS p (z2 n I))
      (Qs:Fin Q'.size->TS p (z2 n Iᶜ)),
      (∀ i:Fin Q'.size,z22 (Q'.val i)) /\
      (∀ i:Fin Q'.size,∀ (J:Finset α) (hJ:J.Nonempty) (hJI:J ⊂ I),∀ r∈z3 J (W J hJ hJI),z5 I r (Q'.val i)=0) /\
      IF hp (Nat.floor (C_cl*((k:RR)+(lB 2 (2/δ))^10)^e_sub)) η_sub Q' /\
      (∀ i:Fin Q'.size,∀ j:Fin (Qs i).size,z22 ((Qs i).val j)) /\
      (∀ i:Fin Q'.size,IF hp (Nat.floor (C_cl*((lB 2 (2/δ))^10)^e_sub)) η_sub (Qs i)) /\
      (∀ idx:Fin (TS.tensorFamily I Q' Qs).size,z22 ((TS.tensorFamily I Q' Qs).val idx) /\KD K_cl (z4 '' (B':Set (VT p n))) ((TS.tensorFamily I Q' Qs).val idx)):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;set M_a:NN:=2*K_sub*4^d;set K_cl:NN:=4*M_a*(2*K_sub*4^d)
 have hMa_pos:0 < M_a:=by positivity
 have hKcl_pos:0 < K_cl:=by positivity
 set logp:RR:=lB 2 (p:RR);have hlogp_pos:0 < logp:=logb_pos (by norm_num) (by exact_mod_cast hp.one_lt);set B_sys:RR:=(4:RR)^d*(10:RR)^11*((d:RR)+2)^10;set B_cl:RR:=2+(d:RR)*logp*(2*(M_a:RR)*B_sys+(2:RR)^d);set C_cl:RR:=C_sub*B_cl^e_sub
 have hBcl_ge:1<=B_cl:=by
  have:0<=(d:RR)*logp*(2*(M_a:RR)*B_sys+(2:RR)^d):=by positivity
  dsimp[B_cl];linarith
 have hCcl_ge:1<=C_cl:=by
  have:1<=B_cl^e_sub:=one_le_pow₀ hBcl_ge
  dsimp[C_cl];nlinarith
 refine⟨K_cl,C_cl,hKcl_pos,hCcl_ge,?_⟩;intro α _ _ hcard n B' δ hδ hδ_le hB' I hIne hIprop k W hW;dsimp only at hB' hW;set a:NN:=I.card;set b:NN:=Iᶜ.card;have ha1:1<=a:=cp.mpr hIne
 have hab:a+b=d:=by
  dsimp[a,b];rw[card_add_card_compl,hcard]
 have hb1:1<=b:=by
  have hIc_ne:Iᶜ.Nonempty:=by
   rw[nonempty_iff_ne_empty];intro hempty;apply hIprop;ext x
   have:x∉Iᶜ:=by simp[hempty]
   simpa using this
  exact cp.mpr hIc_ne
 have ha_lt:a < d:=by omega
 have hb_lt:b < d:=by omega
 set L:RR:=lB 2 (2/δ)
 have hL_ge2:2<=L:=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hδ];linarith
 let Ds:VT p (z2 n I)->Finset (VT p (z2 n Iᶜ)) :=
  λ u₁=>FU.filter (λ u₂=>z20 I u₁ u₂∈B')
 let C':Finset (VT p (z2 n I)) :=
  FU.filter (λ u₁=>(δ/2)*(FC (VT p (z2 n Iᶜ)):RR)<=((Ds u₁).card:RR))
 have hcard_tot:(FC (VT p n):RR) =
   (FC (VT p (z2 n I)):RR)*(FC (VT p (z2 n Iᶜ)):RR):=by
  have h1:=card_congr (z97 (p:=p) (n:=n) I);rw[card_prod] at h1
  exact_mod_cast h1
 have hC'_lb:(δ/2)*(FC (VT p (z2 n I)):RR)<=(C'.card:RR):=by
  have hB'_sum:(B'.card:RR)=∑ u₁:VT p (z2 n I),((Ds u₁).card:RR):=by
   have hcard_eq:B'.card=∑ u₁:VT p (z2 n I),(Ds u₁).card:=by
    rw[<- card_sigma];refine card_bij (λ u _=>⟨λ i:↥I=>u i.val,λ i:↥Iᶜ=>u i.val⟩) ?_ ?_ ?_
    .
      intro u hu;refine mem_sigma.mpr ⟨mu _,mf.mpr ⟨mu _,?_⟩⟩
      have heq:z20 I (λ i:↥I=>u i.val) (λ i:↥Iᶜ=>u i.val)=u :=
       (z97 I).left_inv u
      rwa[heq]
    .
      intro u₁ _ u₂ _ h;have h1:=congrArg Sigma.fst h;have h2:=eq_of_heq (Sigma.mk.inj_iff.mp h).2;exact (z97 I).injective (Prod.ext h1 h2)
    .
      intro s hs;have hmem:=(mf.mp (mem_sigma.mp hs).2).2;refine⟨z20 I s.1 s.2,hmem,?_⟩;have hinv:=(z97 I).right_inv (s.1,s.2);exact Sigma.ext (congrArg Prod.fst hinv) (heq_of_eq (congrArg Prod.snd hinv))
   exact_mod_cast hcard_eq
  have hsplit:∑ u₁,((Ds u₁).card:RR)=(∑ u₁∈C',((Ds u₁).card:RR)) +
    (∑ u₁∈C'ᶜ,((Ds u₁).card:RR)):=(Finset.sum_add_sum_compl _ _).symm
  have h1:∑ u₁∈C',((Ds u₁).card:RR)<=(C'.card:RR)*(FC (VT p (z2 n Iᶜ)):RR):=by
   calc
    _ <=∑ _u₁∈C',(FC (VT p (z2 n Iᶜ)):RR) :=sum_le_sum λ u₁ _=>by exact_mod_cast card_le_univ (Ds u₁)
    _ =_:=by rw[scs,nsmul_eq_mul]
  have h2:∑ u₁∈C'ᶜ,((Ds u₁).card:RR) <=
    (FC (VT p (z2 n I)):RR) *((δ/2)*(FC (VT p (z2 n Iᶜ)):RR)):=by
   calc
    _ <=∑ _u₁∈C'ᶜ,((δ/2)*(FC (VT p (z2 n Iᶜ)):RR)) :=sum_le_sum λ u₁ hu₁=>by
        have hnot:u₁∉C':=mc.mp hu₁;simp only[C',mf,mu,true_and,not_le] at hnot;exact hnot.le
    _ =(C'ᶜ.card:RR)*_:=by rw[scs,nsmul_eq_mul]
    _ <=_:=by gcongr;exact_mod_cast card_le_univ C'ᶜ
  have hIc_pos:(0:RR) < (FC (VT p (z2 n Iᶜ)):RR):=by positivity
  nlinarith [hB',hcard_tot,hB'_sum,hsplit,h1,h2,hIc_pos]
 have hC'_ne:C'.Nonempty:=by
  have hpos:(0:RR) < (C'.card:RR):=lt_of_lt_of_le (by positivity) hC'_lb;exact cp.mp (by exact_mod_cast hpos)
 let eW_in_I:∀ (J':Finset ↥I),
   Tn p (z2 n (J'.image Subtype.val)) ≃ₗ[ZM p]
    Tn p (z2 (z2 n I) J'):=λ J' =>
  {
   toFun:=λ t idx=>t (λ x =>
    have hxI:x.val∈I:=by
      obtain⟨y,_,hy⟩:=mi.mp x.property;exact hy ▸ y.property
    have hxJ':(⟨x.val,hxI⟩:↥I)∈J':=by
      obtain⟨y,hyJ',hy⟩:=mi.mp x.property;have heq:(⟨x.val,hxI⟩:↥I)=y:=Subtype.ext hy.symm;rwa[heq]
    idx ⟨⟨x.val,hxI⟩,hxJ'⟩)
   invFun:=λ t idx=>t (λ x=>idx ⟨x.val.val,mem_image_of_mem _ x.property⟩)
   left_inv:=λ _=>rfl
   right_inv:=λ _=>rfl
   map_add':=λ _ _=>rfl
   map_smul':=λ _ _=>rfl }
 let W_in_I:∀ (J':Finset ↥I),J'.Nonempty->J'≠FU ->
   SM (ZM p) (Tn p (z2 (z2 n I) J')) :=
  λ J' hJ' hJ'p =>
   let J:Finset α:=J'.image Subtype.val
   have hJI_sub:J⊆I:=λ x hx=>by
    obtain⟨y,_,rfl⟩:=mi.mp hx;exact y.property
   have hJI_ssub:J ⊂ I:=by
    rw[Finset.ssubset_iff_subset_ne];refine⟨hJI_sub,λ heq=>hJ'p ?_⟩;ext y;simp only[mu,iff_true];have hyJ:y.val∈J:=heq.symm ▸ y.property;obtain⟨z,hzJ',hzy⟩:=mi.mp hyJ;rwa[<- Subtype.ext hzy]
   (W J (hJ'.image _) hJI_ssub).map (eW_in_I J').toLinearMap
 have hW_in_I:∀ (J':Finset ↥I) (hJ':J'.Nonempty) (hJ'p:J'≠FU),
   FR (ZM p) (W_in_I J' hJ' hJ'p)<=k:=by
  intro J' hJ' hJ'p;dsimp only[W_in_I];rw[LinearEquiv.finrank_map_eq];exact hW _ _ _
 obtain⟨T',hT'_diff,hT'_orth,hT'_card⟩ :=z140 hp (z2 n I) C' (by positivity:0 < δ/2) (by linarith) hC'_lb
   W_in_I hW_in_I
 have hcard_I:FC ↥I=a:=card_coe I;set l_I:NN:=Nat.floor ((4:RR)^a*(10:RR)^11 *(lB 2 ((2:RR)^(a+1)/(δ/2)))^10)+2^a*k;have hp_pos_r:(0:RR) < (p:RR):=ncp.mpr hp.pos;set δ₁:RR:=min (1/2) ((p:RR)^(- ((a*l_I:NN):ℤ)));have hδ₁_pos:0 < δ₁:=lt_min (by norm_num) (by positivity);have hδ₁_le:δ₁<=1/2:=min_le_left _ _
 have hT'_lb:δ₁*(FC (VT p (z2 n I)):RR)<=(T'.card:RR):=by
  have hpow:(FC (VT p (z2 n I)):RR)<=((p:RR)^(a*l_I))*(T'.card:RR):=by
   have hc:FC (VT p (z2 n I))<=p^(a*l_I)*T'.card:=by
    simpa[hcard_I,l_I] using hT'_card
   exact_mod_cast hc
  have hle:(p:RR)^(- ((a*l_I:NN):ℤ))*(FC (VT p (z2 n I)):RR) <=
    (T'.card:RR):=by
   rw[zpow_neg,zpow_natCast,inv_mul_eq_div,div_le_iff₀ (by positivity)];linarith
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (ncg _)) hle
 obtain⟨Q',hQ'_prop,hQ'_force⟩:=hIH ha1 ha_lt hcard_I (z2 n I) T' hδ₁_pos hδ₁_le hT'_lb
 have hlog_shift:∀ m ≤ d,lB 2 ((2:RR)^(m+1)/(δ/2))<=((d:RR)+2)*L:=by
  intro m hm
  have heq:(2:RR)^(m+1)/(δ/2)=(2:RR)^(m+1)*(2/δ):=by ring
  rw[heq,logb_mul (by positivity) (by positivity),logb_pow,logb_self_eq_one (by norm_num),mul_one]
  have hm_r:(m:RR)<=(d:RR):=by exact_mod_cast hm
  have:(m:RR)+1+L<=((d:RR)+2)*L:=by nlinarith [hL_ge2]
  push_cast;linarith
 have hQ'_force':IF hp (Nat.floor (C_cl*((k:RR)+L^10)^e_sub)) η_sub Q':=by
  refine hQ'_force.mono_k (Nat.floor_mono ?_)
  have hlogδ₁:lB 2 (2/δ₁)<=B_cl*((k:RR)+L^10):=by
   have h1:2/δ₁<=4*((p:RR)^(a*l_I)):=by
    dsimp only[δ₁]
    by_cases hcmp:(1/2:RR)<=(p:RR)^(- ((a*l_I:NN):ℤ))
    .
      rw[min_eq_left hcmp];have hp1:(1:RR)<=(p:RR)^(a*l_I):=one_le_pow₀ (by exact_mod_cast hp.one_lt.le);linarith
    .
      rw[min_eq_right (le_of_not_ge hcmp),zpow_neg,zpow_natCast,div_inv_eq_mul]
      have:(0:RR)<=(p:RR)^(a*l_I):=by positivity
      linarith
   have h2:=logb_le_logb_of_le (by norm_num:(1:RR) < 2) (by positivity) h1;rw[logb_mul (by norm_num) (by positivity),logb_pow] at h2
   have h4:lB 2 4=2:=by
    have:(4:RR)=2^(2:NN):=by norm_num
    rw[this,logb_pow,logb_self_eq_one (by norm_num)];ring
   rw[h4] at h2
   have hlI_le:(l_I:RR)<=B_sys*L^10+(2:RR)^d*(k:RR):=by
    dsimp[l_I];push_cast
    have hfl:(Nat.floor ((4:RR)^a*(10:RR)^11 *
       (lB 2 ((2:RR)^(a+1)/(δ/2)))^10):RR) <=
       (4:RR)^a*(10:RR)^11*(lB 2 ((2:RR)^(a+1)/(δ/2)))^10 :=
      Nat.floor_le (by
       have hnn:0<=lB 2 ((2:RR)^(a+1)/(δ/2)):=by
        apply logb_nonneg (by norm_num);have h1:(1:RR)<=(2:RR)^(a+1):=one_le_pow₀ (by norm_num);rw[one_le_div (by positivity)];linarith
       positivity)
    have h4a:(4:RR)^a<=(4:RR)^d:=pow_le_pow_right₀ (by norm_num) ha_lt.le;have h2a:(2:RR)^a<=(2:RR)^d:=pow_le_pow_right₀ (by norm_num) ha_lt.le;have hls:=hlog_shift a ha_lt.le
    have hls_nn:0<=lB 2 ((2:RR)^(a+1)/(δ/2)):=by
      apply logb_nonneg (by norm_num);have h1:(1:RR)<=(2:RR)^(a+1):=one_le_pow₀ (by norm_num);rw[one_le_div (by positivity)];linarith
    have hls10:(lB 2 ((2:RR)^(a+1)/(δ/2)))^10<=(((d:RR)+2)*L)^10 :=
      pow_le_pow_left₀ hls_nn hls 10
    have hpart1:(4:RR)^a*(10:RR)^11*(lB 2 ((2:RR)^(a+1)/(δ/2)))^10 <=
       B_sys*L^10:=by
      dsimp[B_sys]
      calc
       (4:RR)^a*(10:RR)^11*(lB 2 ((2:RR)^(a+1)/(δ/2)))^10
        <= (4:RR)^d*(10:RR)^11*(((d:RR)+2)*L)^10:=by gcongr
       _ =(4:RR)^d*(10:RR)^11*((d:RR)+2)^10*L^10:=by rw[mul_pow];ring
    have hpart2:(2:RR)^a*(k:RR)<=(2:RR)^d*(k:RR):=by gcongr
    linarith
   have ha_r:(a:RR)<=(d:RR):=by exact_mod_cast ha_lt.le
   have h1_le:(1:RR)<=(k:RR)+L^10:=by
    have:(1:RR)<=L^10:=one_le_pow₀ (by linarith)
    linarith [ncg (α:=RR) k]
   have hMa_ge1:(1:RR)<=(M_a:RR):=by exact_mod_cast hMa_pos
   have hBsys_nn:0<=B_sys:=by positivity
   have hL10_nn:0<=L^10:=pow_nonneg (by linarith) 10;have hk_nn:(0:RR)<=(k:RR):=ncg k
   have hbound:2+((a*l_I:NN):RR)*logp<=B_cl*((k:RR)+L^10):=by
    push_cast
    have h_al:(a:RR)*(l_I:RR)<=(d:RR)*(B_sys*L^10+(2:RR)^d*(k:RR)):=by
      calc
       (a:RR)*(l_I:RR)<=(d:RR)*(l_I:RR):=by gcongr
       _ <=(d:RR)*(B_sys*L^10+(2:RR)^d*(k:RR)):=by gcongr
    have hcoeff1:B_sys<=2*(M_a:RR)*B_sys+(2:RR)^d:=by
      have h1:B_sys<=2*(M_a:RR)*B_sys:=by
       have:(1:RR)<=2*(M_a:RR):=by linarith
       calc
        B_sys=1*B_sys:=(one_mul _).symm
        _ <=(2*(M_a:RR))*B_sys:=mul_le_mul_of_nonneg_right this hBsys_nn
      have h2:(0:RR)<=(2:RR)^d:=by positivity
      linarith
    have hcoeff2:(2:RR)^d<=2*(M_a:RR)*B_sys+(2:RR)^d:=by
      have:0<=2*(M_a:RR)*B_sys:=by positivity
      linarith
    set C_big:RR:=2*(M_a:RR)*B_sys+(2:RR)^d
    have hsum_le:B_sys*L^10+(2:RR)^d*(k:RR)<=C_big*((k:RR)+L^10):=by
      have h1:B_sys*L^10<=C_big*L^10:=mul_le_mul_of_nonneg_right hcoeff1 hL10_nn;have h2:(2:RR)^d*(k:RR)<=C_big*(k:RR):=mul_le_mul_of_nonneg_right hcoeff2 hk_nn;linarith
    have hterm_le:(a:RR)*(l_I:RR)*logp<=(d:RR)*logp*C_big*((k:RR)+L^10):=by
      calc
       (a:RR)*(l_I:RR)*logp
        <= (d:RR)*(B_sys*L^10+(2:RR)^d*(k:RR))*logp :=mul_le_mul_of_nonneg_right h_al hlogp_pos.le
       _ <=(d:RR)*(C_big*((k:RR)+L^10))*logp:=by gcongr
       _ =(d:RR)*logp*C_big*((k:RR)+L^10):=by ring
    dsimp only[B_cl];linarith
   exact h2.trans hbound
  have hlogδ₁_nn:0<=lB 2 (2/δ₁):=by
   apply logb_nonneg (by norm_num);rw[one_le_div hδ₁_pos];linarith
  dsimp[C_cl]
  calc
   C_sub*(lB 2 (2/δ₁))^e_sub
    <= C_sub*(B_cl*((k:RR)+L^10))^e_sub:=by gcongr
   _ =C_sub*B_cl^e_sub*((k:RR)+L^10)^e_sub:=by rw[mul_pow];ring
 have hQ'_orth:∀ i:Fin Q'.size,∀ (J:Finset α) (hJ:J.Nonempty) (hJI:J ⊂ I),
   ∀ r∈z3 J (W J hJ hJI),z5 I r (Q'.val i)=0:=by
  intro i J hJ hJI r hr;have hJI_sub:J⊆I:=hJI.subset;set J':Finset ↥I:=z12 I J
  have hJ'_ne:J'.Nonempty:=by
   obtain⟨x,hxJ⟩:=hJ
   exact⟨⟨x,hJI_sub hxJ⟩,mf.mpr ⟨mu _,hxJ⟩⟩
  have hJ'_prop:J'≠FU:=by
   intro huniv;apply hJI.ne;apply Finset.Subset.antisymm hJI_sub;intro x hxI
   have hmem:(⟨x,hxI⟩:↥I)∈J':=by rw[huniv];exact mu _
   exact (mf.mp hmem).2
  have hT'_sub_orth:∀ u∈T',
    z4 u∈z60 (z3 J' (W_in_I J' hJ'_ne hJ'_prop)):=by
   intro u hu w hw;rw[z91 J' u,z123]
   have hcon0:z5 J' w (z4 (λ j:↥J'=>u j.val))=0:=by
    funext idx2;exact hT'_orth u hu J' hJ'_ne hJ'_prop (z17 J' w idx2) (hw idx2)
   rw[hcon0,z170]
  have hQi_orth:Q'.val i∈z60 (z3 J' (W_in_I J' hJ'_ne hJ'_prop)):=by
   intro w hw
   exact z96 (λ s hs=>by
    obtain⟨u,huT',rfl⟩:=hs
    exact hT'_sub_orth u huT' w hw) (hQ'_prop i).2
  have hr_nested:r∈z3 I (z3 J' (W_in_I J' hJ'_ne hJ'_prop)):=by
   rw[z66 hJI_sub] at hr
   have hW_eq:W_in_I J' hJ'_ne hJ'_prop=(W J hJ hJI).map (z18 hJI_sub).toLinearMap:=by
    dsimp only[W_in_I]
    have hJ_img:J'.image Subtype.val=J:=by
      ext x;simp only[mi,J',z12,mf,mu,true_and]
      exact⟨λ ⟨y,hy,hyx⟩=>hyx ▸ hy,λ hx=>⟨⟨x,hJI_sub hx⟩,hx,rfl⟩⟩
    have hcast:∀ (K:Finset α) (hK:K=J) (hK1:K.Nonempty) (hK3:K ⊂ I)
       (e:Tn p (z2 n K) ≃ₗ[ZM p] Tn p (z2 (z2 n I) J')),
       (∀ t idx,e t idx=t (λ x=>idx ⟨⟨x.val,hJI_sub (hK ▸ x.property)⟩,mf.mpr ⟨mu _,hK ▸ x.property⟩⟩)) ->
       (W K hK1 hK3).map e.toLinearMap =(W J hJ hJI).map (z18 hJI_sub).toLinearMap:=by
      rintro K rfl _ _ e he;congr 1;exact LinearMap.ext λ t=>funext λ idx=>he t idx
    exact hcast (J'.image Subtype.val) hJ_img _ _ (eW_in_I J') (λ _ _=>rfl)
   rwa[hW_eq]
  exact z62 I hr_nested hQi_orth
 have hQ'_in_C':∀ i:Fin Q'.size,
   KD M_a (z4 '' (C':Set (VT p (z2 n I)))) (Q'.val i):=by
  intro i;have h1:KD K_sub {x | KD (4^a) (z4 '' (C':Set (VT p (z2 n I)))) x}
    (Q'.val i):=by
   obtain⟨a1,b1,f,g,ha1,hb1,hf,hg,heq⟩:=(hQ'_prop i).2;refine⟨a1,b1,f,g,ha1,hb1,?_,?_,heq⟩
   . intro j;obtain⟨u,huT',hfu⟩:=hf j;rw[<- hfu];simpa only [Set.mem_ofPred_eq,<- hcard_I] using hT'_diff u huT'
   . intro j;obtain⟨u,huT',hgu⟩:=hg j;rw[<- hgu];simpa only [Set.mem_ofPred_eq,<- hcard_I] using hT'_diff u huT'
  have h4le:4^a<=4^d:=pow_le_pow_right (by norm_num) ha_lt.le;exact h1.trans.mono (mul_le_mul_left (2*K_sub) h4le)
 have hQs_ex:∀ i:Fin Q'.size,∃ Qs_i:TS p (z2 n Iᶜ),
   (∀ j:Fin Qs_i.size,z22 (Qs_i.val j)) /\
   IF hp (Nat.floor (C_cl*(L^10)^e_sub)) η_sub Qs_i /\
   (∀ j:Fin Qs_i.size,KD K_cl (z4 '' (B':Set (VT p n))) (z7 I (Q'.val i) (Qs_i.val j))):=λ i =>
  z191 hp hKpos hCge hIH n B' hδ hδ_le I hb1 hb_lt Ds
   (λ _ _ hw=>(mf.mp hw).2) C' hC'_ne
   (λ _ hu=>(mf.mp hu).2) (Q'.val i) (hQ'_in_C' i)
 choose Qs hQs_pure hQs_force hQs_diff using hQs_ex
 refine⟨Q',Qs,λ i=>(hQ'_prop i).1,hQ'_orth,hQ'_force',hQs_pure,hQs_force,λ idx=>?_⟩;dsimp only[TS.tensorFamily];obtain⟨i,j,hij⟩:=TS.equalizeUnion_val_mem Q'.pos _ idx;rw[hij];refine⟨?_,hQs_diff i j⟩;obtain⟨u₁,hu₁⟩:=(hQ'_prop i).1;obtain⟨u₂,hu₂⟩:=hQs_pure i j;dsimp only;rw[hu₁,hu₂,z29]
 exact⟨z20 I u₁ u₂,rfl⟩
lemma z93 {p:NN} (hp:p.Prime)
  {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (d₀:α) {I J:Finset α} (hdI:d₀∉I) (hdJ:d₀∉J) (hnot:¬ J⊆I)
  (W:SM (ZM p) (Tn p (z2 n J))) {k:NN}
  (hW:let _:Fact p.Prime:=⟨hp⟩;FR (ZM p) W<=k)
  (u:VT p (z2 n I)) {r:Tn p n} (hr:r∈z3 J W) :
  ID hp (⟨d₀,mc.mpr hdI⟩:↥Iᶜ) k (z5 I r (z4 u)):=by
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨W',hW'_le,hmem⟩:=z50 hp I J W u
 have hne:(z12 Iᶜ J).Nonempty:=by
  rw[not_subset] at hnot;obtain⟨x,hxJ,hxI⟩:=hnot
  exact⟨⟨x,mc.mpr hxI⟩,mf.mpr ⟨mu _,hxJ⟩⟩
 have hprop:z12 Iᶜ J≠FU:=by
  intro huniv
  have hmem_d0:(⟨d₀,mc.mpr hdI⟩:↥Iᶜ)∈z12 Iᶜ J:=by
   rw[huniv];exact mu _
  exact hdJ (mf.mp hmem_d0).2
 exact ID.of_liftSubspace hp ⟨d₀,mc.mpr hdI⟩ hne hprop
  (hW'_le.trans hW) (hmem r hr)
lemma z38 {p:NN} (hp:p.Prime)
  {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (d₀:α) {I J:Finset α} (hdI:d₀∉I) (hdJ:d₀∉J) (hnot:¬ J⊆I)
  (W:SM (ZM p) (Tn p (z2 n Jᶜ))) {k:NN}
  (hW:let _:Fact p.Prime:=⟨hp⟩;FR (ZM p) W<=k)
  (u:VT p (z2 n I)) {r:Tn p n} (hr:r∈z3 Jᶜ W) :
  ID hp (⟨d₀,mc.mpr hdI⟩:↥Iᶜ) k (z5 I r (z4 u)):=by
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨W',hW'_le,hmem⟩:=z50 hp I Jᶜ W u
 have hne:(z12 Iᶜ Jᶜ).Nonempty :=
  ⟨⟨d₀,mc.mpr hdI⟩,mf.mpr ⟨mu _,mc.mpr hdJ⟩⟩
 have hprop:z12 Iᶜ Jᶜ≠FU:=by
  intro huniv;rw[not_subset] at hnot;obtain⟨x,hxJ,hxI⟩:=hnot
  have hmem_x:(⟨x,mc.mpr hxI⟩:↥Iᶜ)∈z12 Iᶜ Jᶜ:=by
   rw[huniv];exact mu _
  exact mc.mp (mf.mp hmem_x).2 hxJ
 exact ID.of_liftSubspace hp ⟨d₀,mc.mpr hdI⟩ hne hprop
  (hW'_le.trans hW) (hmem r hr)
lemma z94 {p:NN} (hp:p.Prime)
  {α:Type*} [Fintype α] [DE α] {n:α->NN}
  {I J:Finset α} (hJI:J⊆I)
  (W:SM (ZM p) (Tn p (z2 n Jᶜ)))
  (u:VT p (z2 n I)) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ T:SM (ZM p) (Tn p (z2 n Iᶜ)),FR (ZM p) T<=FR (ZM p) W /\∀ r∈z3 Jᶜ W,z5 I r (z4 u)∈T:=by
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨W',hW'_le,hmem⟩:=z50 hp I Jᶜ W u
 have huniv:z12 Iᶜ Jᶜ=FU:=by
  ext x;simp only[z12,mf,mu,true_and,mc,iff_true];intro hxJ;exact mc.mp x.property (hJI hxJ)
 let eU:Tn p (z2 (z2 n Iᶜ) (z12 Iᶜ Jᶜ)) ≃ₗ[ZM p] Tn p (z2 n Iᶜ) :=
  {
   toFun:=λ t idx=>t (λ x=>idx x.val)
   invFun:=λ t idx=>t (λ x=>idx ⟨x,by rw[huniv];exact mu x⟩)
   left_inv:=λ t=>by funext idx;congr 1
   right_inv:=λ t=>by funext idx;congr 1
   map_add':=λ _ _=>rfl
   map_smul':=λ _ _=>rfl }
 refine⟨W'.map eU.toLinearMap,by rw[LinearEquiv.finrank_map_eq];exact hW'_le,λ r hr=>?_⟩;have h1:=hmem r hr (λ x=>(mc.mp x.property (by simpa only [huniv] using mu x.val)).elim);refine⟨z17 (z12 Iᶜ Jᶜ) (z5 I r (z4 u)) _,h1,?_⟩;funext idx;dsimp only[eU,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,z17];congr 1;funext x;unfold z10
 have hx:x∈z12 Iᶜ Jᶜ:=by rw[huniv];exact mu x
 rw[dif_pos hx]
lemma z105 {p:NN} (hp:p.Prime)
  {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (d₀:α) {I:Finset α} (hdI:d₀∉I) {m:NN}
  (s:Tn p (z2 n I)) {y:Tn p (z2 n Iᶜ)}
  (hy:ID hp (⟨d₀,mc.mpr hdI⟩:↥Iᶜ) m y) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ K':∀ J:Finset α,I ⊂ J->d₀∉J->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hIJ hdJ,FR (ZM p) (K' J hIJ hdJ)<=m) /\z7 I s y∈⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),z3 Jᶜ (K' J hIJ hdJ):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;set d₀':↥Iᶜ:=⟨d₀,mc.mpr hdI⟩;obtain⟨H,hH_dim,hy_mem⟩:=hy
 let eAc:∀ (J:Finset α),I ⊂ J ->
   Tn p (z2 (z2 n Iᶜ) (z12 Iᶜ J)ᶜ) ≃ₗ[ZM p] Tn p (z2 n Jᶜ) :=
  λ J hIJ =>
   {
    toFun:=λ t idx=>t (λ x=>idx ⟨x.val.val,mc.mpr (by
     intro hxJ
     exact mc.mp x.property (mf.mpr ⟨mu _,hxJ⟩))⟩)
    invFun:=λ t idx=>t (λ x=>idx ⟨⟨x.val,mc.mpr (λ hxI =>mc.mp x.property (hIJ.subset hxI))⟩,mc.mpr (λ h =>mc.mp x.property (mf.mp h).2)⟩)
    left_inv:=λ _=>rfl
    right_inv:=λ _=>rfl
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
 let K':∀ J:Finset α,I ⊂ J->d₀∉J->SM (ZM p) (Tn p (z2 n Jᶜ)) :=
  λ J hIJ hdJ =>
   have hAne:(z12 Iᶜ J).Nonempty:=by
    obtain⟨x,hxJ,hxI⟩:=Finset.exists_of_ssubset hIJ
    exact⟨⟨x,mc.mpr hxI⟩,mf.mpr ⟨mu _,hxJ⟩⟩
   have hdA:d₀'∉z12 Iᶜ J:=by simp[d₀',z12,hdJ]
   (H (z12 Iᶜ J) hAne hdA).map (eAc J hIJ).toLinearMap
 refine⟨K',λ J hIJ hdJ=>?_,?_⟩
 . dsimp[K'];rw[LinearEquiv.finrank_map_eq];exact hH_dim _ _ _
 .
  let Φ:Tn p (z2 n Iᶜ) →ₗ[ZM p] Tn p n :=
   {
    toFun:=λ z=>z7 I s z
    map_add':=λ z₁ z₂=>z55 I s z₁ z₂
    map_smul':=λ c z=>z154 I c s z }
  change y∈(⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),z3 Jᶜ (K' J hIJ hdJ)).comap Φ
  have hle_sup:(⨆ (A:Finset ↥Iᶜ) (hAne:A.Nonempty) (hdA:d₀'∉A),z3 Aᶜ (H A hAne hdA)) <=
    (⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),z3 Jᶜ (K' J hIJ hdJ)).comap Φ:=by
   refine iSup_le λ A=>iSup_le λ hAne=>iSup_le λ hdA=>?_;intro z hz;change z7 I s z ∈
    ⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),z3 Jᶜ (K' J hIJ hdJ)
   let J:Finset α:=I ∪ A.image Subtype.val
   have hIJ:I ⊂ J:=by
    rw[Finset.ssubset_iff_subset_ne];refine⟨Finset.subset_union_left,λ heq=>?_⟩;obtain⟨x,hxA⟩:=hAne;have hxJ:x.val∈J:=Finset.mem_union_right _ (mem_image_of_mem _ hxA);exact mc.mp x.property ((Finset.ext_iff.mp heq x.val).mpr hxJ)
   have hdJ:d₀∉J:=by
    simp only[J,mem_union,mi,not_or];refine⟨hdI,λ h=>?_⟩;obtain⟨x,hxA,hxd⟩:=h;exact hdA ((Subtype.ext hxd:x=d₀') ▸ hxA)
   have hsubA:z12 Iᶜ J=A:=by
    ext x;simp only[z12,mf,mu,true_and,J,mem_union,mi];constructor
    .
     rintro (hxI | ⟨y,hyA,hyx⟩)
     . exact absurd hxI (mc.mp x.property)
     . rwa[<- Subtype.ext hyx]
    . intro hxA;exact Or.inr ⟨x,hxA,rfl⟩
   have hmem_J:z7 I s z∈z3 Jᶜ (K' J hIJ hdJ):=by
    intro idx_Jcc
    let c:ZM p:=s (λ i=>idx_Jcc ⟨i.val,by
     rw[compl_compl];exact hIJ.subset i.property⟩)
    let idx_Acc:TI (z2 (z2 n Iᶜ) Aᶜᶜ) :=
     λ x=>idx_Jcc ⟨x.val.val,by
      rw[compl_compl]
      have hxA:x.val∈A:=by simpa only [compl_compl] using x.property
      exact Finset.mem_union_right _ (mem_image_of_mem _ hxA)⟩
    have hslice_z:z17 Aᶜ z idx_Acc∈H A hAne hdA:=hz idx_Acc
    let wA:Tn p (z2 (z2 n Iᶜ) (z12 Iᶜ J)ᶜ) :=
     λ idx=>z17 Aᶜ z idx_Acc (λ x=>idx ⟨x.val,by simpa only [hsubA] using x.property⟩)
    have hwA:wA∈H (z12 Iᶜ J) (by rwa[hsubA]) (by rwa[hsubA]):=by
     have htr:∀ (B:Finset ↥Iᶜ) (hBA:B=A) (hBne:B.Nonempty) (hdB:d₀'∉B),
       (λ idx=>z17 Aᶜ z idx_Acc (λ x=>idx ⟨x.val,by simpa only [hBA] using x.property⟩))∈H B hBne hdB:=by
      rintro B rfl _ _;exact hslice_z
     exact htr (z12 Iᶜ J) hsubA _ _
    have heq_slice:z17 Jᶜ (z7 I s z) idx_Jcc=c•eAc J hIJ wA:=by
     funext idx_Jc;dsimp[z17,z7,c,eAc,wA,idx_Acc];congr 1
     .
      congr 1;funext i;dsimp[z10]
      have hnot:i.val∉Jᶜ:=by simp[hIJ.subset i.property]
      simp only[hnot,dite_false]
     .
      congr 1;funext x;dsimp[z10]
      by_cases hxJ:x.val∈J
      .
       have hnotJc:x.val∉Jᶜ:=by simp[hxJ]
       have hxA:x∈A:=by rw[<- hsubA];exact mf.mpr ⟨mu _,hxJ⟩
       have hnotAc:x∉Aᶜ:=by simp[hxA]
       simp only[hnotJc,hnotAc,dite_false]
      .
       have hxJc:x.val∈Jᶜ:=mc.mpr hxJ
       have hxNotA:x∉A:=by
        rw[<- hsubA];intro h;exact hxJ (mf.mp h).2
       have hxAc:x∈Aᶜ:=mc.mpr hxNotA;simp only[hxJc,hxAc,dite_true]
    rw[heq_slice];exact (K' J hIJ hdJ).smul_mem c ⟨wA,hwA,rfl⟩
   have hle_J:z3 Jᶜ (K' J hIJ hdJ) <=
     ⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),z3 Jᶜ (K' J hIJ hdJ) :=
    le_iSup_of_le J (le_iSup_of_le hIJ (le_iSup_of_le hdJ le_rfl))
   exact hle_J hmem_J
  exact hle_sup hy_mem
lemma z19 {p:NN} {α:Type*} [Fintype α] [DE α]
  {n:α->NN} (I:Finset α) (H:SM (ZM p) (Tn p (z2 n Iᶜ)))
  {r:Tn p n} (hr:r∈z3 Iᶜ H) (s:Tn p (z2 n I)) :
  z5 I r s∈H:=by
 have heq:z5 I r s =
   ∑ idx1:TI (z2 n I),s idx1•z17 Iᶜ r (λ i=>idx1 ⟨i.val,by simpa only [compl_compl] using i.property⟩):=by
  funext idx2;rw[Finset.sum_apply];simp only[Pi.smul_apply,smul_eq_mul,z5,z17];refine scg rfl λ idx1 _=>?_;rw[mul_comm];congr 2;funext i;unfold z10
  by_cases hi:i∈I
  .
   have hi':i∉Iᶜ:=by simp[hi]
   rw[dif_pos hi,dif_neg hi']
  .
   have hi':i∈Iᶜ:=mc.mpr hi;rw[dif_neg hi,dif_pos hi']
 rw[heq];exact Submodule.sum_mem H λ idx1 _=>H.smul_mem _ (hr _)
lemma z128 {p:NN} (hp:p.Prime) {E:Type*} [AddCommGroup E] [Module (ZM p) E]
  [Finite E] (T:SM (ZM p) E) {S:Set E} (hST:S⊆(T:Set E))
  {x:E} (hx:x∈Submodule.span (ZM p) S) :
  let _:Fact p.Prime:=⟨hp⟩
  ∃ (m:NN) (c:Fin m->ZM p) (v:Fin m->E),m<=FR (ZM p) T/\(∀ i,v i∈S)/\x=∑ i:Fin m,c i•v i:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨B,hBS,hBspan,hBli⟩:=exists_linearIndependent (ZM p) S;have hB_fin:B.Finite:=Set.toFinite B;let _:Fintype B:=hB_fin.fintype;let b:=Module.Basis.span hBli
 have hxB:x∈Submodule.span (ZM p) (Set.range (Subtype.val:B->E)):=by
  rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hBspan];exact hx
 have hcard:FC B<=FR (ZM p) T:=by
  have h1:FR (ZM p) (Submodule.span (ZM p) (Set.range (Subtype.val:B->E))) =
    FC B:=by
   rw[Module.finrank_eq_card_basis b]
  have h2:Submodule.span (ZM p) (Set.range (Subtype.val:B->E))<=T:=by
   rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,Submodule.span_le];exact hBS.trans hST
  rw[<- h1];exact Submodule.finrank_mono h2
 let eB:Fin (FC B) ≃ B:=(equivFin B).symm;refine⟨FC B,λ i=>b.repr ⟨x,hxB⟩ (eB i),λ i=>(eB i).val,hcard,λ i=>hBS (eB i).property,?_⟩;have hsum:=b.sum_repr ⟨x,hxB⟩;have hval:=congrArg Subtype.val hsum;simp only[AddSubmonoidClass.coe_finsetSum,SetLike.val_smul] at hval
 conv_lhs=>rw[<- hval]
 rw[<- sum_comp eB];refine scg rfl λ i _=>?_;congr 1;exact congrArg Subtype.val (Module.Basis.span_apply hBli (eB i))
lemma z41 {R E ι:Type*} [Ring R] [AddCommGroup E] [Module R E] [Fintype ι]
  [DE ι] (S:Finset ι) (M:ι->SM R E) {r:E}
  (hr:r∈⨆ i∈S,M i) :
  ∃ f:ι->E,(∀ i∈S,f i∈M i)/\r=∑ i∈S,f i:=by
 classical
 let M':ι->SM R E:=λ i=>if i∈S then M i else ⊥
 have hr':r∈⨆ i:ι,M' i:=by
  have hle:(⨆ i∈S,M i)<=⨆ i:ι,M' i :=
   iSup_mono λ i=>iSup_le λ hi=>by simp[M',hi]
  exact hle hr
 rw[Submodule.mem_iSup_iff_exists_finsupp] at hr';obtain⟨g,hg_mem,hg_sum⟩:=hr';refine⟨λ i=>g i,λ i hi=>?_,?_⟩
 . have:=hg_mem i;simp only[M',hi,↓reduceIte] at this;exact this
 .
  rw[<- hg_sum,Finsupp.sum_fintype _ _ (λ _=>rfl)]
  symm
  refine sum_subset (subset_univ S) λ i _ hi=>?_
  have:=hg_mem i;simp only[M',hi,↓reduceIte,Submodule.mem_bot] at this;exact this
private lemma z142 {p:NN} {α:Type*} [Fintype α] [DE α] {n:α->NN}
  (I:Finset α) (s:Tn p (z2 n I)) (z:Tn p (z2 n Iᶜ))
  (idx_Icc:TI (z2 n Iᶜᶜ)) :
  z17 Iᶜ (z7 I s z) idx_Icc =(s (λ i=>idx_Icc ⟨i.val,by simpa only [compl_compl] using i.property⟩))•z:=by
 funext idx_Ic;change s (λ i=>z10 Iᶜ idx_Ic idx_Icc i.val) *z (λ i=>z10 Iᶜ idx_Ic idx_Icc i.val) =s (λ i=>idx_Icc ⟨i.val,_⟩)*z idx_Ic;congr 1
 .
  congr 1;funext i;unfold z10
  have hi:i.val∉Iᶜ:=by simp[i.property]
  rw[dif_neg hi]
 . congr 1;funext i;unfold z10;rw[dif_pos i.property]
open Classical in
private lemma z161 {p d:NN} (hp:p.Prime) (hd:2<=d)
  {α:Type} [Fintype α] [DE α] (hcard:FC α=d)
  (d₀:α) (n:α->NN)
  (I:Finset α) (hIne:I.Nonempty) (hdI:d₀∉I)
  (Prev:Finset (Finset α))
  (hPrev_sub:∀ J∈Prev,J.Nonempty/\d₀∉J)
  (hI_not_Prev:I∉Prev)
  (hPrev_down:∀ J:Finset α,J.Nonempty->J ⊂ I->J∈Prev)
  {η_sub:RR} (hηpos:0 < η_sub)
  {k g₁:NN}
  (W_all:SM (ZM p) (Tn p n))
  (hW_all:let _:Fact p.Prime:=⟨hp⟩;FR (ZM p) W_all<=k)
  (W_L:∀ J:Finset α,J∈Prev->SM (ZM p) (Tn p (z2 n J)))
  (hW_L:let _:Fact p.Prime:=⟨hp⟩;∀ J hJ,FR (ZM p) (W_L J hJ)<=k)
  (W_R:∀ J:Finset α,J∈Prev->SM (ZM p) (Tn p (z2 n Jᶜ)))
  (hW_R:let _:Fact p.Prime:=⟨hp⟩;∀ J hJ,FR (ZM p) (W_R J hJ)<=k)
  (Q':TS p (z2 n I))
  (Qs:Fin Q'.size->TS p (z2 n Iᶜ))
  (hQ'_pure:∀ i:Fin Q'.size,z22 (Q'.val i))
  (hQ'_orth:∀ i:Fin Q'.size,∀ (J:Finset α) (hJ:J.Nonempty) (hJI:J ⊂ I),∀ r∈z3 J (W_L J (hPrev_down J hJ hJI)),z5 I r (Q'.val i)=0)
  (hQs_force:∀ i:Fin Q'.size,IF hp g₁ η_sub (Qs i)) :
  let _:Fact p.Prime:=⟨hp⟩;let g₄:NN:=2^d*g₁+2*2^d*k;let N_η:NN:=Nat.ceil (2/η_sub);let Q_I:=TS.tensorFamily I Q' Qs;let d₀':↥Iᶜ:=⟨d₀,mc.mpr hdI⟩
  ∃ Z:SM (ZM p) (Tn p (z2 n Iᶜ)),FR (ZM p) Z<=k*N_η*g₄ /\∀ r:Tn p n,(1-η_sub^2/2)*(Q_I.size:RR)<=(Q_I.zeroCount r:RR) ->(∃ H:∀ J:Finset α,J.Nonempty->d₀∉J->J∉Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hJ hdJ hJn,FR (ZM p) (H J hJ hdJ hJn)<=k) /\r∈W_all ⊔ (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔ (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉Prev),z3 Jᶜ (H J hJ hdJ hJn))) ->∃ (H:∀ J:Finset α,J.Nonempty->d₀∉J->J∉Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)))
     (r_rest r₄:Tn p n),
     (∀ J hJ hdJ hJn,FR (ZM p) (H J hJ hdJ hJn)<=k) /\
     r=r_rest+r₄ /\
     r_rest∈W_all ⊔
      (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔
      (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h)))) /\
     r₄∈z3 Iᶜ (H I hIne hdI hI_not_Prev) /\
     (1-η_sub)*(Q'.size:RR) <=((FU.filter (λ i:Fin Q'.size =>∃ z∈Z,ID hp d₀' ((g₄+1)*g₄) (z5 I r₄ (Q'.val i)-z))).card:RR):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;set g₄:NN:=2^d*g₁+2*2^d*k;set N_η:NN:=Nat.ceil (2/η_sub);set Q_I:TS p n:=TS.tensorFamily I Q' Qs;set d₀':↥Iᶜ:=⟨d₀,mc.mpr hdI⟩
 have h2d_ge4:4<=2^d:=by
  calc
   4=2^2:=by norm_num
   _ <=2^d:=pow_le_pow_right (by norm_num) hd
 have hN_η_pos:0 < N_η:=Nat.ceil_pos.mpr (by positivity);have hN_η_ge:2/η_sub<=(N_η:RR):=Nat.le_ceil _
 choose V_s hV_s_dim hV_s_force using hQs_force
 choose uQ' huQ' using hQ'_pure
 let eTop:Tn p (z2 (z2 n Iᶜ) FU) ≃ₗ[ZM p] Tn p (z2 n Iᶜ) :=
  {
   toFun:=λ t idx=>t (λ x=>idx x.val)
   invFun:=λ t idx=>t (λ x=>idx ⟨x,mu x⟩)
   left_inv:=λ _=>rfl
   right_inv:=λ _=>rfl
   map_add':=λ _ _=>rfl
   map_smul':=λ _ _=>rfl }
 let V_top:Fin Q'.size->SM (ZM p) (Tn p (z2 n Iᶜ)) :=
  λ i=>(V_s i FU ⟨d₀',mu _⟩).map eTop.toLinearMap
 have hV_top_dim:∀ i,FR (ZM p) (V_top i)<=g₁:=λ i=>by
  dsimp only[V_top];rw[LinearEquiv.finrank_map_eq];exact hV_s_dim i _ _
 let SubPrev:Finset (Finset α):=Prev.filter (λ J=>J ⊂ I)
 have hT_J_ex:∀ (i:Fin Q'.size) (J:Finset α) (hJ:J∈SubPrev),
   ∃ T_J:SM (ZM p) (Tn p (z2 n Iᶜ)),FR (ZM p) T_J<=k /\∀ r∈z3 Jᶜ (W_R J (mf.mp hJ).1),z5 I r (Q'.val i)∈T_J:=by
  intro i J hJ;have hJP:J∈Prev:=(mf.mp hJ).1;have hJI:J⊆I:=(mf.mp hJ).2.subset;obtain⟨T_J,hT_dim,hT_mem⟩:=z94 hp hJI (W_R J hJP) (uQ' i);refine⟨T_J,hT_dim.trans (hW_R J hJP),λ r hr=>?_⟩;rw[huQ' i];exact hT_mem r hr
 choose T_J hT_J_dim hT_J_mem using hT_J_ex
 let T:Fin Q'.size->SM (ZM p) (Tn p (z2 n Iᶜ)):=λ i =>
  V_top i ⊔ W_all.map (z21 I (Q'.val i)) ⊔
   ⨆ (J:Finset α) (hJ:J∈SubPrev),T_J i J hJ
 have hSubPrev_card:SubPrev.card+1<=2^d:=by
  have hI_not:I∉SubPrev:=λ h=>hI_not_Prev (mf.mp h).1;have hle:(insert I SubPrev).card<=FC (Finset α):=card_le_univ _;rw[card_insert_of_notMem hI_not,card_finset,hcard] at hle;exact hle
 have hT_dim:∀ i:Fin Q'.size,FR (ZM p) (T i)<=g₄:=by
  intro i
  have hbiSup_dim:∀ (S:Finset (Finset α)) (M:Finset α->SM (ZM p) (Tn p (z2 n Iᶜ))),
    (∀ J∈S,FR (ZM p) (M J)<=k) ->
    FR (ZM p) ↥(⨆ J∈S,M J)<=S.card*k:=by
   intro S M hM
   induction S using Finset.induction_on with
   | empty=>simp
   | insert a S ha ih =>
    have hsup_eq:(⨆ J∈insert a S,M J)=M a ⊔ ⨆ J∈S,M J:=by
     refine le_antisymm
      (iSup₂_le λ J hJ=>by
       rcases mem_insert.mp hJ with rfl | hJ
       . exact le_sup_left
       . exact le_trans (le_iSup₂_of_le J hJ le_rfl) le_sup_right)
      (sup_le (le_iSup₂_of_le a (mem_insert_self _ _) le_rfl) (iSup₂_le λ J hJ=>le_iSup₂_of_le J (mem_insert_of_mem hJ) le_rfl))
    rw[hsup_eq,card_insert_of_notMem ha,Nat.succ_mul];have h1:=Submodule.finrank_sup_add_finrank_inf_eq (M a) (⨆ J∈S,M J);have h2:=hM a (mem_insert_self _ _);have h3:=ih λ J hJ=>hM J (mem_insert_of_mem hJ);omega
  let M_J:Finset α->SM (ZM p) (Tn p (z2 n Iᶜ)) :=
   λ J=>if h:J∈SubPrev then T_J i J h else ⊥
  have hMJ_eq:(⨆ (J:Finset α) (hJ:J∈SubPrev),T_J i J hJ)=⨆ J∈SubPrev,M_J J:=by
   refine le_antisymm ?_ ?_
   . exact iSup₂_le λ J hJ=>le_iSup₂_of_le J hJ (by simp[M_J,hJ])
   . exact iSup₂_le λ J hJ=>le_iSup₂_of_le J hJ (by simp[M_J,hJ])
  have hbig:FR (ZM p) ↥(⨆ (J:Finset α) (hJ:J∈SubPrev),T_J i J hJ) <=
    SubPrev.card*k:=by
   rw[hMJ_eq];refine hbiSup_dim SubPrev M_J λ J hJ=>?_;rw[z14 (dif_pos hJ)];exact hT_J_dim i J hJ
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq (V_top i ⊔ W_all.map (z21 I (Q'.val i)))
   (⨆ (J:Finset α) (hJ:J∈SubPrev),T_J i J hJ)
  have h2:=Submodule.finrank_sup_add_finrank_inf_eq (V_top i) (W_all.map (z21 I (Q'.val i)));have h3:FR (ZM p) (V_top i)<=g₁:=hV_top_dim i
  have h4:FR (ZM p) (W_all.map (z21 I (Q'.val i)))<=k :=
   (Submodule.finrank_map_le _ _).trans hW_all
  have h5:(SubPrev.card+1)*k<=2^d*k:=mul_le_mul_right k hSubPrev_card;have h6:g₁<=2^d*g₁:=Nat.le_mul_of_pos_left g₁ (by positivity)
  have h7:k+SubPrev.card*k=(SubPrev.card+1)*k:=by ring
  have h8:2^d*k<=2*2^d*k:=by
   have:2*2^d*k=2^d*k+2^d*k:=by ring
   omega
  dsimp only[T,g₄];omega
 let IsValidPair:Tn p n->SM (ZM p) (Tn p (z2 n Iᶜ))->Prop :=
  λ r₄ H_I =>
   FR (ZM p) H_I<=k /\
   r₄∈z3 Iᶜ H_I /\
   (1-η_sub/2)*(Q'.size:RR) <=((FU.filter (λ i:Fin Q'.size =>∃ t∈T i,ID hp d₀' g₄ (z5 I r₄ (Q'.val i)-t))).card:RR)
 have hex_split:∀ r:Tn p n,
   (1-η_sub^2/2)*(Q_I.size:RR)<=(Q_I.zeroCount r:RR) ->
   (∃ H:∀ J:Finset α,J.Nonempty->d₀∉J->J∉Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hJ hdJ hJn,FR (ZM p) (H J hJ hdJ hJn)<=k) /\r∈W_all ⊔ (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔ (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉Prev),z3 Jᶜ (H J hJ hdJ hJn))) ->
   ∃ (H:∀ J:Finset α,J.Nonempty->d₀∉J->J∉Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)))
    (r_rest r₄:Tn p n),
    (∀ J hJ hdJ hJn,FR (ZM p) (H J hJ hdJ hJn)<=k) /\
    r=r_rest+r₄ /\
    r_rest∈W_all ⊔
     (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔
     (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h)))) /\
    IsValidPair r₄ (H I hIne hdI hI_not_Prev):=by
  intro r hr_zc ⟨H,hH_dim,hr_mem⟩;rw[Submodule.mem_sup] at hr_mem;obtain⟨r_ap,hr_ap,r_open,hr_open,rfl⟩:=hr_mem;rw[Submodule.mem_sup] at hr_ap;obtain⟨r_all,hr_all,r_prev,hr_prev,rfl⟩:=hr_ap
  let M_prev:Finset α->SM (ZM p) (Tn p n):=λ J =>
   if h:J∈Prev then z3 J (W_L J h) ⊔ z3 Jᶜ (W_R J h) else ⊥
  have hr_prev':r_prev∈⨆ J∈Prev,M_prev J:=by
   have hle:(⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) <=
     ⨆ J∈Prev,M_prev J :=
    iSup₂_le λ J hJ=>le_iSup₂_of_le J hJ (by simp[M_prev,hJ])
   exact hle hr_prev
  obtain⟨f_prev,hf_prev_mem,hf_prev_sum⟩:=z41 Prev M_prev hr_prev'
  have hf_prev_split:∀ J (hJ:J∈Prev),
    ∃ (a b:Tn p n),a∈z3 J (W_L J hJ)/\b∈z3 Jᶜ (W_R J hJ) /\f_prev J=a+b:=by
   intro J hJ;have hm:=hf_prev_mem J hJ;simp only[M_prev,hJ,↓reduceDIte,Submodule.mem_sup] at hm;obtain⟨a,ha,b,hb,hab⟩:=hm
   exact⟨a,b,ha,hb,hab.symm⟩
  choose fL fR hfL hfR hfLR using hf_prev_split
  let OpenSet:Finset (Finset α):=FU.filter (λ J=>J.Nonempty/\d₀∉J/\J∉Prev)
  let M_open:Finset α->SM (ZM p) (Tn p n):=λ J =>
   if h:J.Nonempty/\d₀∉J/\J∉Prev then z3 Jᶜ (H J h.1 h.2.1 h.2.2) else ⊥
  have hr_open':r_open∈⨆ J∈OpenSet,M_open J:=by
   have hle:(⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉Prev),
     z3 Jᶜ (H J hJ hdJ hJn))<=⨆ J∈OpenSet,M_open J:=by
    refine iSup_le λ J=>iSup_le λ hJ=>iSup_le λ hdJ=>iSup_le λ hJn=>?_;have hmem:J∈OpenSet:=mf.mpr ⟨mu _,hJ,hdJ,hJn⟩;exact le_iSup₂_of_le J hmem (by simp[M_open,hJ,hdJ,hJn])
   exact hle hr_open
  obtain⟨f_open,hf_open_mem,hf_open_sum⟩:=z41 OpenSet M_open hr_open';have hI_open:I∈OpenSet:=mf.mpr ⟨mu _,hIne,hdI,hI_not_Prev⟩;let r₄:Tn p n:=f_open I
  have hr₄_mem:r₄∈z3 Iᶜ (H I hIne hdI hI_not_Prev):=by
   have hm:=hf_open_mem I hI_open;simp only[M_open,hIne,hdI,hI_not_Prev,and_self] at hm;exact hm
  let r_open_rest:Tn p n:=∑ J∈OpenSet.erase I,f_open J
  have hr_open_eq:r_open=r_open_rest+r₄:=by
   rw[hf_open_sum,<- add_sum_erase OpenSet f_open hI_open,add_comm]
  let r_rest:Tn p n:=r_all+r_prev+r_open_rest;refine⟨H,r_rest,r₄,hH_dim,?_,?_,hH_dim I hIne hdI hI_not_Prev,hr₄_mem,?_⟩
  . dsimp[r_rest];rw[hr_open_eq];abel
  .
   refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hr_all)) (Submodule.mem_sup_left (Submodule.mem_sup_right hr_prev)))
    (Submodule.mem_sup_right ?_)
   refine Submodule.sum_mem _ λ J hJ=>?_;have hJne_I:J≠I:=(me.mp hJ).1;have hJopen:=(mf.mp (me.mp hJ).2).2
   have hJnot:J∉insert I Prev:=by
    simp[mem_insert,hJne_I,hJopen.2.2]
   have hm:=hf_open_mem J (me.mp hJ).2;simp only[M_open,hJopen.1,hJopen.2.1,hJopen.2.2,and_self] at hm
   have hle:z3 Jᶜ (H J hJopen.1 hJopen.2.1 hJopen.2.2) <=
     ⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h))) :=
    le_iSup_of_le J (le_iSup_of_le hJopen.1 (le_iSup_of_le hJopen.2.1 (le_iSup_of_le hJnot le_rfl)))
   exact hle hm
  .
   set Good:=FU.filter (λ i:Fin Q'.size =>(1-η_sub)*((Qs i).size:RR)<=((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR))
   have hGood_lb:(1-η_sub/2)*(Q'.size:RR)<=(Good.card:RR):=by
    have havg:=TS.zeroCount_tensorFamily I Q' Qs (r_all+r_prev+r_open)
    have hge:1-η_sub^2/2 <=
      ((Q_I.zeroCount (r_all+r_prev+r_open):RR)/(Q_I.size:RR)) :=
     (le_div_iff₀ (ncp.mpr Q_I.pos)).mpr hr_zc
    rw[havg] at hge;have hQ'pos:(0:RR) < (Q'.size:RR):=ncp.mpr Q'.pos
    have hsum_ge:(1-η_sub^2/2)*(Q'.size:RR) <=
      ∑ i:Fin Q'.size,((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR)/((Qs i).size:RR) :=
     (le_div_iff₀ hQ'pos).mp hge
    have hgood_le:∀ i:Fin Q'.size,
      ((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR)/((Qs i).size:RR)<=1:=by
     intro i;rw[div_le_one (ncp.mpr (Qs i).pos)]
     exact_mod_cast (Finset.card_filter_le _ _).trans (by simp:(FU:Finset (Fin (Qs i).size)).card<=(Qs i).size)
    have hbad_le:∀ i∈Goodᶜ,
      ((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR)/((Qs i).size:RR)<=1-η_sub:=by
     intro i hi;have hnot:i∉Good:=mc.mp hi;simp only[Good,mf,mu,true_and,not_le] at hnot;exact (div_le_iff₀ (ncp.mpr (Qs i).pos)).mpr hnot.le
    have hsum_le:∑ i:Fin Q'.size,
       ((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR)/((Qs i).size:RR) <=
      (Good.card:RR)+(1-η_sub)*((Q'.size:RR)-(Good.card:RR)):=by
     rw[<- Finset.sum_add_sum_compl Good]
     have h1:∑ i∈Good,((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR) /
       ((Qs i).size:RR)<=(Good.card:RR):=by
      calc
       _ <=∑ _i∈Good,(1:RR):=sum_le_sum λ i _=>hgood_le i
       _ =(Good.card:RR):=by simp
     have h2:∑ i∈Goodᶜ,((Qs i).zeroCount (z5 I (r_all+r_prev+r_open) (Q'.val i)):RR) /
       ((Qs i).size:RR)<=(1-η_sub)*((Q'.size:RR)-(Good.card:RR)):=by
      calc
       _ <=∑ _i∈Goodᶜ,(1-η_sub):=sum_le_sum λ i hi=>hbad_le i hi
       _ =(Goodᶜ.card:RR)*(1-η_sub):=by rw[scs,nsmul_eq_mul]
       _ =(1-η_sub)*((Q'.size:RR)-(Good.card:RR)):=by
         have hle:Good.card<=Q'.size:=(card_le_univ Good).trans (by simp);rw[card_compl,card_fin,Nat.cast_sub hle];ring
     linarith
    have hmul:η_sub*((Q'.size:RR)-(Good.card:RR))<=η_sub*((η_sub/2)*(Q'.size:RR)):=by
     nlinarith [hsum_ge,hsum_le]
    have hsub:(Q'.size:RR)-(Good.card:RR)<=(η_sub/2)*(Q'.size:RR) :=
     le_of_mul_le_mul_left hmul hηpos
    linarith
   have hGood_sub:Good⊆FU.filter (λ i:Fin Q'.size =>
     ∃ t∈T i,ID hp d₀' g₄ (z5 I r₄ (Q'.val i)-t)):=by
    intro i hi;refine mf.mpr ⟨mu _,?_⟩;have hzc_i:=(mf.mp hi).2;have hforce_i:=hV_s_force i (z5 I (r_all+r_prev+r_open) (Q'.val i)) hzc_i
    let M_Vs:Finset ↥Iᶜ->SM (ZM p) (Tn p (z2 n Iᶜ)):=λ A =>
     if h:A.Nonempty then z3 A (V_s i A h) else ⊥
    have hf_all:z5 I (r_all+r_prev+r_open) (Q'.val i) ∈
      ⨆ A∈(FU:Finset (Finset ↥Iᶜ)),M_Vs A:=by
     have hle:(⨆ (A:Finset ↥Iᶜ) (hA:A.Nonempty),z3 A (V_s i A hA)) <=
       ⨆ A∈(FU:Finset (Finset ↥Iᶜ)),M_Vs A :=
      iSup₂_le λ A hA=>le_iSup₂_of_le A (mu A) (by simp[M_Vs,hA])
     exact hle hforce_i
    obtain⟨fv,hfv_mem,hfv_sum⟩:=z41 FU M_Vs hf_all;let v_top:Tn p (z2 n Iᶜ):=fv FU
    have hv_top_mem:v_top∈V_top i:=by
     have hm:=hfv_mem FU (mu _);have hne:(FU:Finset ↥Iᶜ).Nonempty:=⟨d₀',mu _⟩;simp only[M_Vs,hne,↓reduceDIte] at hm;have h1:=hm (λ x=>(mc.mp x.property (mu _)).elim);refine⟨z17 FU v_top _,h1,?_⟩;funext idx;change z17 FU v_top _ (λ x=>idx x.val)=v_top idx;dsimp only[z17];congr 1;funext x;unfold z10;rw[dif_pos (mu x)]
    let v_deg:Tn p (z2 n Iᶜ):=∑ A∈FU.erase FU,fv A
    have hv_split:z5 I (r_all+r_prev+r_open) (Q'.val i)=v_top+v_deg:=by
     rw[hfv_sum,<- add_sum_erase _ fv (mu FU)]
    have hv_deg:ID hp d₀' (2^d*g₁) v_deg:=by
     have hsum_deg:=ID.sum hp (FU.erase (FU:Finset ↥Iᶜ)) fv λ A hA=>by
      by_cases hAne:A.Nonempty
      .
       have hm:=hfv_mem A (mu _);simp only[M_Vs,hAne,↓reduceDIte] at hm;exact ID.of_liftSubspace hp d₀' hAne (me.mp hA).1
        (hV_s_dim i A hAne) hm
      .
       have hm:=hfv_mem A (mu _);simp only[M_Vs,hAne,↓reduceDIte,Submodule.mem_bot] at hm;rw[hm];exact ID.zero hp d₀' g₁
     have hcard_le:(FU.erase (FU:Finset ↥Iᶜ)).card<=2^d:=by
      calc
       (FU.erase (FU:Finset ↥Iᶜ)).card
        <= FC (Finset ↥Iᶜ):=card_le_univ _
       _ =2^Iᶜ.card:=by rw[card_finset,card_coe]
       _ <=2^d:=pow_le_pow_right (by norm_num) (by rw[<- hcard];exact card_le_univ Iᶜ)
     exact hsum_deg.mono (mul_le_mul_right g₁ hcard_le)
    let r₁:Tn p n:=∑ J∈SubPrev.attach,fL J.val (mf.mp J.property).1;let r₃:Tn p n:=r_all+∑ J∈SubPrev.attach,fR J.val (mf.mp J.property).1
    let r₂:Tn p n :=
     (∑ J∈(Prev \ SubPrev).attach,(fL J.val (ms.mp J.property).1+fR J.val (ms.mp J.property).1)) +
     r_open_rest
    have hr_4way:r_all+r_prev+r_open=r₁+r₂+r₃+r₄:=by
     have hprev_eq:r_prev =
       (∑ J∈SubPrev.attach,fL J.val (mf.mp J.property).1) +
       (∑ J∈SubPrev.attach,fR J.val (mf.mp J.property).1) +
       (∑ J∈(Prev \ SubPrev).attach,(fL J.val (ms.mp J.property).1+fR J.val (ms.mp J.property).1)):=by
      have hsub_le:SubPrev⊆Prev:=filter_subset _ _;rw[hf_prev_sum]
      conv_lhs=>rw[<- union_sdiff_of_subset hsub_le]
      rw[sum_union disjoint_sdiff,<- sum_attach SubPrev f_prev,<- sum_attach (Prev \ SubPrev) f_prev]
      have h1:∑ J∈SubPrev.attach,f_prev J.val =
        ∑ J∈SubPrev.attach,(fL J.val (mf.mp J.property).1 +fR J.val (mf.mp J.property).1) :=
       scg rfl λ J _=>hfLR J.val (mf.mp J.property).1
      have h2:∑ J∈(Prev \ SubPrev).attach,f_prev J.val =
        ∑ J∈(Prev \ SubPrev).attach,(fL J.val (ms.mp J.property).1 +fR J.val (ms.mp J.property).1) :=
       scg rfl λ J _=>hfLR J.val (ms.mp J.property).1
      rw[h1,h2,sum_add_distrib]
     dsimp[r₁,r₂,r₃];rw[hprev_eq,hr_open_eq];abel
    have hcs:∀ {ι:Type} (s:Finset ι) (f:ι->Tn p n),
      z5 I (∑ j∈s,f j) (Q'.val i)=∑ j∈s,z5 I (f j) (Q'.val i) :=
     λ s f=>map_sum (z21 I (Q'.val i)) f s
    have hr₁_zero:z5 I r₁ (Q'.val i)=0:=by
     dsimp[r₁];rw[hcs];refine sum_eq_zero λ J _=>?_;have hJP:=(mf.mp J.property).1;have hJI:=(mf.mp J.property).2;exact hQ'_orth i J.val (hPrev_sub J.val hJP).1 hJI _ (hfL J.val hJP)
    have hr₃_mem:z5 I r₃ (Q'.val i)∈T i:=by
     dsimp[r₃];rw[z28,hcs];refine (T i).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨r_all,hr_all,rfl⟩)) ?_;refine Submodule.sum_mem (T i) λ J _=>?_
     have hle:T_J i J.val J.property<=⨆ (J:Finset α) (hJ:J∈SubPrev),T_J i J hJ :=
      le_iSup_of_le J.val (le_iSup_of_le J.property le_rfl)
     exact Submodule.mem_sup_right (hle (hT_J_mem i J.val J.property _ (hfR J.val (mf.mp J.property).1)))
    have hr₂_deg:ID hp d₀' (2*2^d*k) (z5 I r₂ (Q'.val i)):=by
     dsimp[r₂,r_open_rest];rw[z28,hcs,hcs];have hpart1:ID hp d₀' ((Prev \ SubPrev).card*(k+k))
       (∑ J∈(Prev \ SubPrev).attach,z5 I (fL J.val (ms.mp J.property).1 +fR J.val (ms.mp J.property).1) (Q'.val i)):=by
      have hd1:=ID.sum hp (Prev \ SubPrev).attach
       (λ J:↥(Prev \ SubPrev) =>z5 I (fL J.val (ms.mp J.property).1 +fR J.val (ms.mp J.property).1) (Q'.val i))
       (λ J _=>by
        have hJP:=(ms.mp J.property).1
        have hnotSub:¬ (J.val ⊂ I):=λ h =>
         (ms.mp J.property).2 (mf.mpr ⟨hJP,h⟩)
        have hnotLe:¬ (J.val⊆I):=λ hle=>by
         by_cases heq:J.val=I
         . exact hI_not_Prev (heq ▸ hJP)
         . exact hnotSub (Finset.ssubset_iff_subset_ne.mpr ⟨hle,heq⟩)
        rw[z28,huQ' i];exact (z93 hp d₀ hdI (hPrev_sub J.val hJP).2 hnotLe (W_L J.val hJP) (hW_L J.val hJP) (uQ' i) (hfL J.val hJP)).add
         (z38 hp d₀ hdI (hPrev_sub J.val hJP).2 hnotLe (W_R J.val hJP) (hW_R J.val hJP) (uQ' i) (hfR J.val hJP)))
      simpa only [Finset.card_attach] using hd1
     have hpart2:ID hp d₀' ((OpenSet.erase I).card*k)
       (∑ J∈OpenSet.erase I,z5 I (f_open J) (Q'.val i)):=by
      refine ID.sum hp (OpenSet.erase I) _ λ J hJ=>?_;have hJneI:J≠I:=(me.mp hJ).1;have hJopen:=(mf.mp (me.mp hJ).2).2
      have hnotLe:¬ (J⊆I):=λ hle =>
       hJopen.2.2 (hPrev_down J hJopen.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hle,hJneI⟩))
      have hm:=hf_open_mem J (me.mp hJ).2;simp only[M_open,hJopen.1,hJopen.2.1,hJopen.2.2,and_self] at hm;rw[huQ' i];exact z38 hp d₀ hdI hJopen.2.1 hnotLe
       (H J hJopen.1 hJopen.2.1 hJopen.2.2) (hH_dim J hJopen.1 hJopen.2.1 hJopen.2.2)
       (uQ' i) hm
     have hdisj:Disjoint (Prev \ SubPrev) (OpenSet.erase I):=by
      rw[disjoint_left];intro J h1 h2;exact (mf.mp (me.mp h2).2).2.2.2 (ms.mp h1).1
     have hcard_sum:(Prev \ SubPrev).card+(OpenSet.erase I).card<=2^d:=by
      rw[<- Finset.card_union_of_disjoint hdisj]
      calc
       ((Prev \ SubPrev) ∪ (OpenSet.erase I)).card
        <= FC (Finset α):=card_le_univ _
       _ =2^d:=by rw[card_finset,hcard]
     refine (hpart1.add hpart2).mono ?_
     have h1:(Prev \ SubPrev).card*(k+k)+(OpenSet.erase I).card*k <=
       ((Prev \ SubPrev).card+(OpenSet.erase I).card)*(2*k):=by
      have:(OpenSet.erase I).card*k<=(OpenSet.erase I).card*(2*k) :=
       mul_le_mul_left _ (by omega)
      linarith
     have h2:((Prev \ SubPrev).card+(OpenSet.erase I).card)*(2*k)<=2^d*(2*k) :=
      mul_le_mul_right _ hcard_sum
     calc
      _ <=2^d*(2*k):=h1.trans h2
      _ =2*2^d*k:=by ring
    refine⟨v_top-z5 I r₃ (Q'.val i),(T i).sub_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hv_top_mem)) hr₃_mem,?_⟩
    have hdiff:z5 I r₄ (Q'.val i)-(v_top-z5 I r₃ (Q'.val i)) =
      v_deg-z5 I r₂ (Q'.val i):=by
     have hc:z5 I (r_all+r_prev+r_open) (Q'.val i) =
       z5 I r₁ (Q'.val i)+z5 I r₂ (Q'.val i) +
       z5 I r₃ (Q'.val i)+z5 I r₄ (Q'.val i):=by
      rw[hr_4way,z28,z28,z28]
     rw[hr₁_zero,zero_add,hv_split] at hc;rw[sub_sub_eq_add_sub,eq_sub_iff_add_eq,sub_add_eq_add_sub,sub_eq_iff_eq_add]
     calc
      z5 I r₄ (Q'.val i)+z5 I r₃ (Q'.val i)+z5 I r₂ (Q'.val i)
       = z5 I r₂ (Q'.val i)+z5 I r₃ (Q'.val i)+z5 I r₄ (Q'.val i):=by abel
      _ =v_top+v_deg:=hc.symm
      _ =v_deg+v_top:=by abel
    rw[hdiff];exact hv_deg.sub hr₂_deg
   have hcard_le:(Good.card:RR)<=((FU.filter (λ i:Fin Q'.size =>
     ∃ t∈T i,ID hp d₀' g₄ (z5 I r₄ (Q'.val i)-t))).card:RR):=by
    exact_mod_cast clc hGood_sub
   exact hGood_lb.trans hcard_le
 let K_sub:SM (ZM p) (Tn p (z2 n Iᶜ))->Fin Q'.size ->
   SM (ZM p) (Tn p (z2 n Iᶜ)):=λ Z i =>
  Submodule.span (ZM p) {t:Tn p (z2 n Iᶜ) |
   t∈T i/\∃ z∈Z,ID hp d₀' g₄ (z-t)}
 have hK_sub_le:∀ Z i,K_sub Z i<=T i:=λ Z i =>
  Submodule.span_le.mpr λ _ ht=>ht.1
 have hK_sub_mono:∀ {Z₁ Z₂} (_:Z₁<=Z₂) (i:Fin Q'.size),K_sub Z₁ i<=K_sub Z₂ i:=by
  intro Z₁ Z₂ hZ i;exact Submodule.span_mono λ t ⟨htT,z,hz,hdeg⟩=>⟨htT,z,hZ hz,hdeg⟩
 have hK_sub_deg:∀ Z i {t:Tn p (z2 n Iᶜ)},t∈K_sub Z i ->
   ∃ z∈Z,ID hp d₀' (g₄*g₄) (z-t):=by
  intro Z i t ht;obtain⟨m,c,v,hm_le,hv_mem,rfl⟩ :=z128 hp (T i) (λ _ h=>h.1) ht
  choose zv hzv_mem hzv_deg using λ j:Fin m=>(hv_mem j).2
  refine⟨∑ j:Fin m,c j•zv j,Submodule.sum_mem Z λ j _=>Z.smul_mem _ (hzv_mem j),?_⟩
  have hsub:(∑ j:Fin m,c j•zv j)-(∑ j:Fin m,c j•v j) =
    ∑ j:Fin m,c j•(zv j-v j):=by
   rw[<- sum_sub_distrib];refine scg rfl λ j _=>(smul_sub _ _ _).symm
  rw[hsub];have hsum_deg:=ID.sum hp FU (λ j:Fin m=>c j•(zv j-v j))
   (λ j _=>(hzv_deg j).smul (c j))
  rw[card_univ,card_fin] at hsum_deg;exact hsum_deg.mono (mul_le_mul_right g₄ (hm_le.trans (hT_dim i)))
 let Φ:SM (ZM p) (Tn p (z2 n Iᶜ))->NN:=λ Z =>
  N_η*∑ i:Fin Q'.size,FR (ZM p) (K_sub Z i)
 let M_pot:NN:=N_η*(Q'.size*g₄)
 have hΦ_le:∀ Z,Φ Z<=M_pot:=λ Z=>by
  refine mul_le_mul_left N_η ?_
  calc
   ∑ i:Fin Q'.size,FR (ZM p) (K_sub Z i)
    <= ∑ _i:Fin Q'.size,g₄:=sum_le_sum λ i _ =>
     (Submodule.finrank_mono (hK_sub_le Z i)).trans (hT_dim i)
   _ =Q'.size*g₄:=by simp
 let Stop:SM (ZM p) (Tn p (z2 n Iᶜ))->Prop:=λ Z =>
  ∀ (r₄:Tn p n) (H_I:SM (ZM p) (Tn p (z2 n Iᶜ))),IsValidPair r₄ H_I ->(1-η_sub)*(Q'.size:RR) <=((FU.filter (λ i:Fin Q'.size =>∃ z∈Z,ID hp d₀' ((g₄+1)*g₄) (z5 I r₄ (Q'.val i)-z))).card:RR)
 have hgreedy:=z103 hp Φ M_pot k Q'.size Q'.pos hΦ_le Stop (λ Z hnot=>by
  dsimp only[Stop] at hnot;push Not at hnot;obtain⟨r₄,H_I,⟨hH_dim,hr₄_H,hGood_r⟩,hBad_Z⟩:=hnot;let Z':SM (ZM p) (Tn p (z2 n Iᶜ)):=Z ⊔ H_I;refine⟨Z',?_,?_⟩
  .
   have hsup:=Submodule.finrank_sup_add_finrank_inf_eq Z H_I;dsimp only[Z'];omega
  .
   set S1:=FU.filter (λ i:Fin Q'.size =>∃ t∈T i,ID hp d₀' g₄ (z5 I r₄ (Q'.val i)-t));set S2:=FU.filter (λ i:Fin Q'.size =>∃ z∈Z,ID hp d₀' ((g₄+1)*g₄) (z5 I r₄ (Q'.val i)-z))
   have hdiff_r:(η_sub/2)*(Q'.size:RR)<=((S1 \ S2).card:RR):=by
    have h1:(S1.card:RR)<=((S1 \ S2).card:RR)+(S2.card:RR):=by
     have hnat:S1.card<=(S1 \ S2).card+S2.card:=by
      have:=Finset.card_sdiff_add_card_inter S1 S2
      have hle:=clc (Finset.inter_subset_right (s₁:=S1) (s₂:=S2));omega
     exact_mod_cast hnat
    linarith
   have hdiff_nat:Q'.size<=N_η*(S1 \ S2).card:=by
    have hreal:(Q'.size:RR)<=(N_η:RR)*((S1 \ S2).card:RR):=by
     have h1:(2/η_sub)*((η_sub/2)*(Q'.size:RR))=(Q'.size:RR):=by
      field_simp[hηpos.ne']
     have h2:(2/η_sub)*((η_sub/2)*(Q'.size:RR))<=(N_η:RR)*((S1 \ S2).card:RR) :=
      mul_le_mul hN_η_ge hdiff_r (by positivity) (by positivity)
     linarith
    exact_mod_cast hreal
   have hinc_i:∀ i:Fin Q'.size,
     FR (ZM p) (K_sub Z i)+(if i∈S1 \ S2 then 1 else 0) <=
     FR (ZM p) (K_sub Z' i):=by
    intro i;have hle:=hK_sub_mono (le_sup_left:Z<=Z') i
    split_ifs with hi
    .
     obtain⟨t,htT,ht_deg⟩:=(mf.mp (ms.mp hi).1).2
     have hnot_Z:¬ ∃ z∈Z,ID hp d₀' ((g₄+1)*g₄) (z5 I r₄ (Q'.val i)-z):=by
      intro h;exact (ms.mp hi).2 (mf.mpr ⟨mu _,h⟩)
     have ht_not:t∉K_sub Z i:=by
      intro htK;obtain⟨z,hzZ,hzt_deg⟩:=hK_sub_deg Z i htK;apply hnot_Z;refine⟨z,hzZ,?_⟩
      have hsum_eq:z5 I r₄ (Q'.val i)-z =
        (z5 I r₄ (Q'.val i)-t)-(z-t):=by abel
      rw[hsum_eq];exact (ht_deg.sub hzt_deg).mono (by apply Nat.le_of_eq;ring)
     have ht_in:t∈K_sub Z' i:=by
      refine Submodule.subset_span ⟨htT,z5 I r₄ (Q'.val i),?_,ht_deg⟩;exact Submodule.mem_sup_right (z19 I H_I hr₄_H (Q'.val i))
     have hlt:K_sub Z i < K_sub Z' i :=
      lt_of_le_of_ne hle λ heq=>ht_not (heq ▸ ht_in)
     exact Submodule.finrank_lt_finrank_of_lt hlt
    . simpa using Submodule.finrank_mono hle
   have hsum_inc:(∑ i:Fin Q'.size,FR (ZM p) (K_sub Z i))+(S1 \ S2).card <=
     ∑ i:Fin Q'.size,FR (ZM p) (K_sub Z' i):=by
    have hs:=sum_le_sum λ i (_:i∈FU)=>hinc_i i;rw[sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,univ_inter] at hs;exact hs
   dsimp only[Φ];have hmul:=mul_le_mul_left N_η hsum_inc;rw[Nat.mul_add] at hmul
   omega)
 obtain⟨Z,hZ_stop,hZ_dim_raw⟩:=hgreedy
 have hZ_dim:FR (ZM p) Z<=k*N_η*g₄:=by
  have h1:Q'.size*FR (ZM p) Z<=Q'.size*(k*N_η*g₄):=by
   calc
    Q'.size*FR (ZM p) Z<=k*(N_η*(Q'.size*g₄)):=hZ_dim_raw
    _ =Q'.size*(k*N_η*g₄):=by ring
  exact Nat.le_of_mul_le_mul_left h1 Q'.pos
 refine⟨Z,hZ_dim,λ r hr_zc hr_ex=>?_⟩;obtain⟨H,r_rest,r₄,hH_dim,hr_eq,hr_rest_mem,hr₄_valid⟩:=hex_split r hr_zc hr_ex
 exact⟨H,r_rest,r₄,hH_dim,hr_eq,hr_rest_mem,hr₄_valid.2.1,hZ_stop r₄ _ hr₄_valid⟩
open Classical in
lemma z206 {p d:NN} (hp:p.Prime) (hd:2<=d)
  {α:Type} [Fintype α] [DE α] (hcard:FC α=d)
  (d₀:α) (n:α->NN)
  (I:Finset α) (hIne:I.Nonempty) (hdI:d₀∉I)
  (Prev:Finset (Finset α))
  (hPrev_sub:∀ J∈Prev,J.Nonempty/\d₀∉J)
  (hI_not_Prev:I∉Prev)
  (hPrev_down:∀ J:Finset α,J.Nonempty->J ⊂ I->J∈Prev)
  (hPrev_no_super:∀ J∈Prev,¬ (I ⊂ J))
  {η_sub:RR} (hηpos:0 < η_sub) (_hηle:η_sub<=1/4)
  {k g₁ g_Q':NN}
  (W_all:SM (ZM p) (Tn p n))
  (hW_all:let _:Fact p.Prime:=⟨hp⟩;FR (ZM p) W_all<=k)
  (W_L:∀ J:Finset α,J∈Prev->SM (ZM p) (Tn p (z2 n J)))
  (hW_L:let _:Fact p.Prime:=⟨hp⟩;∀ J hJ,FR (ZM p) (W_L J hJ)<=k)
  (W_R:∀ J:Finset α,J∈Prev->SM (ZM p) (Tn p (z2 n Jᶜ)))
  (hW_R:let _:Fact p.Prime:=⟨hp⟩;∀ J hJ,FR (ZM p) (W_R J hJ)<=k)
  (Q':TS p (z2 n I))
  (Qs:Fin Q'.size->TS p (z2 n Iᶜ))
  (hQ'_pure:∀ i:Fin Q'.size,z22 (Q'.val i))
  (hQ'_orth:∀ i:Fin Q'.size,∀ (J:Finset α) (hJ:J.Nonempty) (hJI:J ⊂ I),∀ r∈z3 J (W_L J (hPrev_down J hJ hJI)),z5 I r (Q'.val i)=0)
  (hQ'_force:IF hp g_Q' η_sub Q')
  (hQs_force:∀ i:Fin Q'.size,IF hp g₁ η_sub (Qs i)) :
  let _:Fact p.Prime:=⟨hp⟩;let g₄:NN:=2^d*g₁+2*2^d*k;let N_η:NN:=Nat.ceil (2/η_sub);let k_next:NN:=max (k+g_Q') (max (k*N_η*g₄) (k+k*((g₄+1)*g₄)));let Q_I:=TS.tensorFamily I Q' Qs
  ∃ (U_L:∀ J:Finset α,J∈insert I Prev->SM (ZM p) (Tn p (z2 n J)))
   (U_R:∀ J:Finset α,J∈insert I Prev->SM (ZM p) (Tn p (z2 n Jᶜ))),
   (∀ J hJ,FR (ZM p) (U_L J hJ)<=k_next) /\
   (∀ J hJ,FR (ZM p) (U_R J hJ)<=k_next) /\
   ∀ r:Tn p n,(1-η_sub^2/2)*(Q_I.size:RR)<=(Q_I.zeroCount r:RR) ->(∃ H:∀ J:Finset α,J.Nonempty->d₀∉J->J∉Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hJ hdJ hJn,FR (ZM p) (H J hJ hdJ hJn)<=k) /\r∈W_all ⊔ (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔ (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉Prev),z3 Jᶜ (H J hJ hdJ hJn))) ->∃ K:∀ J:Finset α,J.Nonempty->d₀∉J->J∉insert I Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hJ hdJ hJn,FR (ZM p) (K J hJ hdJ hJn)<=k_next) /\r∈W_all ⊔
      (⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ)) ⊔
      (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (K J hJ hdJ hJn)):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;set g₄:NN:=2^d*g₁+2*2^d*k;set N_η:NN:=Nat.ceil (2/η_sub);set k_next:NN:=max (k+g_Q') (max (k*N_η*g₄) (k+k*((g₄+1)*g₄)));set d₀':↥Iᶜ:=⟨d₀,mc.mpr hdI⟩;obtain⟨Z,hZ_dim,hZ_split⟩ :=z161 hp hd hcard d₀ n I hIne hdI Prev hPrev_sub hI_not_Prev hPrev_down
   hηpos W_all hW_all W_L hW_L W_R hW_R Q' Qs hQ'_pure hQ'_orth hQs_force
 obtain⟨L_Q',hL_Q'_dim,hL_Q'_force⟩:=hQ'_force
 let L_lift:∀ J:Finset α,J.Nonempty->J⊆I->SM (ZM p) (Tn p (z2 n J)) :=
  λ J hJ hJI =>
   have hsub_ne:(z12 I J).Nonempty:=by
    obtain⟨x,hx⟩:=hJ
    exact⟨⟨x,hJI hx⟩,mf.mpr ⟨mu _,hx⟩⟩
   (L_Q' (z12 I J) hsub_ne).map (z18 hJI).symm.toLinearMap
 have hL_lift_dim:∀ J hJ hJI,FR (ZM p) (L_lift J hJ hJI)<=g_Q':=λ J hJ hJI=>by
  dsimp only[L_lift];rw[LinearEquiv.finrank_map_eq];exact hL_Q'_dim _ _
 let U_L:∀ J:Finset α,J∈insert I Prev->SM (ZM p) (Tn p (z2 n J)) :=
  λ J hJ =>
   if hJI:J=I then hJI ▸ L_lift I hIne (Finset.Subset.refl I)
   else
    have hJP:J∈Prev:=(mem_insert.mp hJ).resolve_left hJI
    if hsub:J⊆I then W_L J hJP ⊔ L_lift J (hPrev_sub J hJP).1 hsub
    else W_L J hJP
 let U_R:∀ J:Finset α,J∈insert I Prev->SM (ZM p) (Tn p (z2 n Jᶜ)) :=
  λ J hJ =>
   if hJI:J=I then hJI ▸ Z
   else W_R J ((mem_insert.mp hJ).resolve_left hJI)
 refine⟨U_L,U_R,?_,?_,?_⟩
 .
  intro J hJ
  by_cases hJI:J=I
  .
   subst hJI
   have heq:U_L J hJ=L_lift J hIne (Finset.Subset.refl J):=by simp[U_L]
   rw[z14 heq];exact (hL_lift_dim J hIne (Finset.Subset.refl J)).trans
    (le_trans (Nat.le_add_left _ _) (le_max_left _ _))
  .
   have hJP:J∈Prev:=(mem_insert.mp hJ).resolve_left hJI
   by_cases hsub:J⊆I
   .
    have heq:U_L J hJ=W_L J hJP ⊔ L_lift J (hPrev_sub J hJP).1 hsub:=by
     simp[U_L,hJI,hsub]
    rw[z14 heq];have hsup:=Submodule.finrank_sup_add_finrank_inf_eq (W_L J hJP) (L_lift J (hPrev_sub J hJP).1 hsub);have h1:=hW_L J hJP;have h2:=hL_lift_dim J (hPrev_sub J hJP).1 hsub;have h3:k+g_Q'<=k_next:=le_max_left _ _;omega
   .
    have heq:U_L J hJ=W_L J hJP:=by simp[U_L,hJI,hsub]
    rw[z14 heq];exact (hW_L J hJP).trans (le_trans (le_add_right _ _) (le_max_left _ _))
 .
  intro J hJ
  by_cases hJI:J=I
  .
   subst hJI
   have heq:U_R J hJ=Z:=by simp[U_R]
   rw[z14 heq];exact hZ_dim.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  .
   have hJP:J∈Prev:=(mem_insert.mp hJ).resolve_left hJI
   have heq:U_R J hJ=W_R J hJP:=by simp[U_R,hJI]
   rw[z14 heq];exact (hW_R J hJP).trans (le_trans (le_add_right _ _) (le_max_left _ _))
 .
  intro r hr_zc hr_ex;obtain⟨H,r_rest,r₄,hH_dim,hr_eq,hr_rest_mem,hr₄_mem,hGood_Z⟩:=hZ_split r hr_zc hr_ex;set H_I:=H I hIne hdI hI_not_Prev;have hH_I_dim:FR (ZM p) H_I<=k:=hH_dim I hIne hdI hI_not_Prev
  let X_r:Set (Tn p (z2 n Iᶜ)) :=
   {x | x∈H_I/\∃ z∈Z,ID hp d₀' ((g₄+1)*g₄) (x-z)}
  let H₁:SM (ZM p) (Tn p (z2 n Iᶜ)):=Submodule.span (ZM p) X_r;have hH₁_le:H₁<=H_I:=Submodule.span_le.mpr λ _ hx=>hx.1;let H₁_sub:SM (ZM p) H_I:=H₁.comap H_I.subtype;obtain⟨H₂_sub,hcompl⟩:=Submodule.exists_isCompl H₁_sub;let H₂:SM (ZM p) (Tn p (z2 n Iᶜ)):=H₂_sub.map H_I.subtype
  have hH_sup:∀ x∈H_I,∃ (x₁ x₂:Tn p (z2 n Iᶜ)),x₁∈H₁/\x₂∈H₂/\x=x₁+x₂:=by
   intro x hx
   have htop:(⟨x,hx⟩:H_I)∈H₁_sub ⊔ H₂_sub:=by rw[hcompl.sup_eq_top];trivial
   rw[Submodule.mem_sup] at htop;obtain⟨y₁,hy₁,y₂,hy₂,hy_eq⟩:=htop;refine⟨y₁.val,y₂.val,hy₁,⟨y₂,hy₂,rfl⟩,?_⟩;exact (congrArg Subtype.val hy_eq).symm
  have hH_disj:∀ x,x∈H₁->x∈H₂->x=0:=by
   intro x hx1 hx2;obtain⟨y,hy2,rfl⟩:=hx2;have hbot:y∈H₁_sub ⊓ H₂_sub:=⟨hx1,hy2⟩;rw[hcompl.inf_eq_bot,Submodule.mem_bot] at hbot;exact congrArg Subtype.val hbot
  choose f1 f2 hf1 hf2 hf12 using λ idx1:TI (z2 n Iᶜᶜ) =>
   hH_sup (z17 Iᶜ r₄ idx1) (hr₄_mem idx1)
  let r₄₁:Tn p n:=λ idx=>f1 (λ i=>idx i.val) (λ i=>idx i.val);let r₄₂:Tn p n:=λ idx=>f2 (λ i=>idx i.val) (λ i=>idx i.val)
  have hr₄₁_slice:∀ idx1:TI (z2 n Iᶜᶜ),z17 Iᶜ r₄₁ idx1=f1 idx1:=by
   intro idx1;funext idx2;dsimp[z17,r₄₁]
   have heq1:(λ i:↥Iᶜᶜ=>z10 Iᶜ idx2 idx1 i.val)=idx1:=by
    funext i;unfold z10;rw[dif_neg (mc.mp i.property)]
   have heq2:(λ i:↥Iᶜ=>z10 Iᶜ idx2 idx1 i.val)=idx2:=by
    funext i;unfold z10;rw[dif_pos i.property]
   rw[heq1,heq2]
  have hr₄₂_slice:∀ idx1:TI (z2 n Iᶜᶜ),z17 Iᶜ r₄₂ idx1=f2 idx1:=by
   intro idx1;funext idx2;dsimp[z17,r₄₂]
   have heq1:(λ i:↥Iᶜᶜ=>z10 Iᶜ idx2 idx1 i.val)=idx1:=by
    funext i;unfold z10;rw[dif_neg (mc.mp i.property)]
   have heq2:(λ i:↥Iᶜ=>z10 Iᶜ idx2 idx1 i.val)=idx2:=by
    funext i;unfold z10;rw[dif_pos i.property]
   rw[heq1,heq2]
  have hr₄₁_mem:r₄₁∈z3 Iᶜ H₁:=λ idx1=>by rw[hr₄₁_slice];exact hf1 idx1
  have hr₄₂_mem:r₄₂∈z3 Iᶜ H₂:=λ idx1=>by rw[hr₄₂_slice];exact hf2 idx1
  have hr₄_split:r₄=r₄₁+r₄₂:=by
   funext idx;have h1:=congrFun (hf12 (λ i=>idx i.val)) (λ i=>idx i.val)
   have h2:z17 Iᶜ r₄ (λ i=>idx i.val) (λ i=>idx i.val)=r₄ idx:=by
    dsimp[z17];congr 1;funext i;unfold z10
    by_cases hi:i∈Iᶜ
    . rw[dif_pos hi]
    . rw[dif_neg hi]
   rw[<- h2,h1];rfl
  have hr₄₂_forcing:∀ idx2:TI (z2 n Iᶜ),
    z17 I r₄₂ idx2∈⨆ (J':Finset ↥I) (hJ':J'.Nonempty),z3 J' (L_Q' J' hJ'):=by
   intro idx2;refine hL_Q'_force (z17 I r₄₂ idx2) (hGood_Z.trans ?_)
   exact_mod_cast clc (λ i hi=>by
    obtain⟨z,hzZ,hdeg⟩:=(mf.mp hi).2;refine mf.mpr ⟨mu _,?_⟩
    have hmem_H1:z5 I r₄ (Q'.val i)∈H₁ :=
     Submodule.subset_span ⟨z19 I H_I hr₄_mem (Q'.val i),z,hzZ,hdeg⟩
    have hmem_r41:z5 I r₄₁ (Q'.val i)∈H₁ :=
     z19 I H₁ hr₄₁_mem (Q'.val i)
    have hmem_r42:z5 I r₄₂ (Q'.val i)∈H₂ :=
     z19 I H₂ hr₄₂_mem (Q'.val i)
    have hsub_H1:z5 I r₄₂ (Q'.val i)∈H₁:=by
     have heq:z5 I r₄₂ (Q'.val i)=z5 I r₄ (Q'.val i)-z5 I r₄₁ (Q'.val i):=by
      rw[hr₄_split,z28];abel
     rw[heq];exact H₁.sub_mem hmem_H1 hmem_r41
    exact congrFun (hH_disj _ hsub_H1 hmem_r42) idx2)
  have hr₄₂_in_U:r₄₂∈⨆ (J:Finset α) (hJ:J∈insert I Prev),
    z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ):=by
   rw[z57 I r₄₂];refine Submodule.sum_mem _ λ idx2 _=>?_
   let Φ_s:Tn p (z2 n I) →ₗ[ZM p] Tn p n :=
    {
     toFun:=λ s=>z7 I s (psg idx2 1)
     map_add':=λ s₁ s₂=>z86 I s₁ s₂ _
     map_smul':=λ c s=>z116 I c s _ }
   change z17 I r₄₂ idx2∈(⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ)).comap Φ_s
   have hle_sup:(⨆ (J':Finset ↥I) (hJ':J'.Nonempty),z3 J' (L_Q' J' hJ')) <=
     (⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ)).comap Φ_s:=by
    refine iSup₂_le λ J' hJ'=>?_;intro x hx;change z7 I x (psg idx2 1) ∈
     ⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ)
    let J:Finset α:=J'.image Subtype.val;have hJne:J.Nonempty:=hJ'.image _
    have hJI:J⊆I:=λ z hz=>by obtain⟨y,_,rfl⟩:=mi.mp hz;exact y.property
    have hsub_eq:z12 I J=J':=by
     ext y;simp only[z12,mf,mu,true_and,J,mi]
     exact⟨λ ⟨z,hz,hzy⟩=>by rwa[<- Subtype.ext hzy],λ hy=>⟨y,hy,rfl⟩⟩
    have hJ_ins:J∈insert I Prev:=by
     by_cases heq:J=I
     . exact heq ▸ mem_insert_self I Prev
     . exact mem_insert_of_mem (hPrev_down J hJne (Finset.ssubset_iff_subset_ne.mpr ⟨hJI,heq⟩))
    have hmem_J:z7 I x (psg idx2 1)∈z3 J (L_lift J hJne hJI):=by
     rw[z66 hJI];refine z47 I ?_ _
     have hsub_ne:(z12 I J).Nonempty:=by rw[hsub_eq];exact hJ'
     have heq_map:(L_lift J hJne hJI).map (z18 hJI).toLinearMap =
       L_Q' (z12 I J) hsub_ne:=by
      ext t;simp only[L_lift,Submodule.mem_map,LinearEquiv.coe_coe];constructor
      .
       rintro⟨_,⟨s,hs,rfl⟩,rfl⟩;simpa using hs
      .
       intro ht
       exact⟨(z18 hJI).symm t,⟨t,ht,rfl⟩,(z18 hJI).apply_symm_apply t⟩
     rw[heq_map]
     have htr:∀ (K:Finset ↥I) (hKne:K.Nonempty),K=J' ->
       x∈z3 K (L_Q' K hKne):=by
      intro K hKne hK;subst hK;exact hx
     exact htr (z12 I J) hsub_ne hsub_eq
    have hle_UL:L_lift J hJne hJI<=U_L J hJ_ins:=by
     by_cases heq:J=I
     .
      have htr:∀ (K:Finset α) (hKe:K=I) (hKne:K.Nonempty) (hKI:K⊆I)
        (hK_ins:K∈insert I Prev),L_lift K hKne hKI<=U_L K hK_ins:=by
       rintro K rfl _ _ _;simp[U_L]
      exact htr J heq hJne hJI hJ_ins
     . dsimp only[U_L];simp only[heq,↓reduceDIte,hJI,le_sup_right]
    have hle_U:z3 J (U_L J hJ_ins) <=
      ⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ) :=
     le_iSup_of_le J (le_iSup_of_le hJ_ins le_sup_left)
    exact hle_U (z30 J hle_UL hmem_J)
   exact hle_sup (hr₄₂_forcing idx2)
  obtain⟨B,hBX,hBspan,hBli⟩:=exists_linearIndependent (ZM p) X_r;have hB_fin:B.Finite:=Set.toFinite B;let _:Fintype B:=hB_fin.fintype;let b:=Module.Basis.span hBli
  have hB_card:FC B<=k:=by
   have h1:FR (ZM p) (Submodule.span (ZM p) (Set.range (Subtype.val:B->Tn p (z2 n Iᶜ)))) =
     FC B:=Module.finrank_eq_card_basis b
   have h2:Submodule.span (ZM p) (Set.range (Subtype.val:B->Tn p (z2 n Iᶜ)))=H₁:=by
    rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hBspan]
   rw[h2] at h1;exact (h1 ▸ Submodule.finrank_mono hH₁_le).trans hH_I_dim
  have hH₁_eq:H₁=Submodule.span (ZM p) (Set.range (Subtype.val:B->Tn p (z2 n Iᶜ))):=by
   rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,hBspan]
  let coeff:B->Tn p (z2 n I):=λ x idx1 =>
   b.repr ⟨z17 Iᶜ r₄₁ (λ i=>idx1 ⟨i.val,by simpa only [compl_compl] using i.property⟩),hH₁_eq ▸ hr₄₁_mem _⟩ x
  have hr₄₁_eq:r₄₁=∑ x:B,z7 I (coeff x) x.val:=by
   funext idx;rw[Finset.sum_apply];set idx1:TI (z2 n I):=λ i=>idx i.val;set idx1cc:TI (z2 n Iᶜᶜ):=λ i=>idx i.val;set idx2:TI (z2 n Iᶜ):=λ i=>idx i.val;have hsum:=congrFun (congrArg Subtype.val (b.sum_repr ⟨z17 Iᶜ r₄₁ idx1cc,hH₁_eq ▸ hr₄₁_mem _⟩)) idx2;simp only[AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hsum
   have hval:z17 Iᶜ r₄₁ idx1cc idx2=r₄₁ idx:=by
    dsimp[z17,idx1cc,idx2];congr 1;funext i;unfold z10
    by_cases hi:i∈Iᶜ
    . rw[dif_pos hi]
    . rw[dif_neg hi]
   rw[<- hval,<- hsum];refine scg rfl λ x _=>?_;dsimp[z7,coeff,idx1,idx1cc,idx2];have hb_x:(b x).val=x.val:=congrArg Subtype.val (Module.Basis.span_apply hBli x);rw[hb_x]
  choose zB hzB_mem hzB_deg using λ x:B=>(hBX x.property).2
  have hK'_ex:∀ x:B,
    ∃ K':∀ J:Finset α,I ⊂ J->d₀∉J->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hIJ hdJ,FR (ZM p) (K' J hIJ hdJ)<=(g₄+1)*g₄) /\z7 I (coeff x) (x.val-zB x) ∈
      ⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),z3 Jᶜ (K' J hIJ hdJ) :=
   λ x=>z105 hp d₀ hdI (coeff x) (hzB_deg x)
  choose K'_x hK'_dim hK'_mem using hK'_ex
  let K_out:∀ J:Finset α,J.Nonempty->d₀∉J->J∉insert I Prev ->
    SM (ZM p) (Tn p (z2 n Jᶜ)) :=
   λ J hJ hdJ hJn =>
    have hJnP:J∉Prev:=λ h=>hJn (mem_insert_of_mem h)
    if hIJ:I ⊂ J then H J hJ hdJ hJnP ⊔ ⨆ x:B,K'_x x J hIJ hdJ
    else H J hJ hdJ hJnP
  refine⟨K_out,?_,?_⟩
  .
   intro J hJ hdJ hJn
   by_cases hIJ:I ⊂ J
   .
    have heq:K_out J hJ hdJ hJn =
      H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h)) ⊔ ⨆ x:B,K'_x x J hIJ hdJ:=by
     simp[K_out,hIJ]
    rw[z14 heq]
    have hbiSup_B:∀ (S:Finset B) (M:B->SM (ZM p) (Tn p (z2 n Jᶜ))),
      (∀ x∈S,FR (ZM p) (M x)<=(g₄+1)*g₄) ->
      FR (ZM p) ↥(⨆ x∈S,M x)<=S.card*((g₄+1)*g₄):=by
     intro S M hM
     induction S using Finset.induction_on with
     | empty=>simp
     | insert a S ha ih =>
      have hsup_eq:(⨆ x∈insert a S,M x)=M a ⊔ ⨆ x∈S,M x:=by
       refine le_antisymm
        (iSup₂_le λ x hx=>by
         rcases mem_insert.mp hx with rfl | hx
         . exact le_sup_left
         . exact le_trans (le_iSup₂_of_le x hx le_rfl) le_sup_right)
        (sup_le (le_iSup₂_of_le a (mem_insert_self _ _) le_rfl) (iSup₂_le λ x hx=>le_iSup₂_of_le x (mem_insert_of_mem hx) le_rfl))
      rw[hsup_eq,card_insert_of_notMem ha,Nat.succ_mul];have h1:=Submodule.finrank_sup_add_finrank_inf_eq (M a) (⨆ x∈S,M x);have h2:=hM a (mem_insert_self _ _);have h3:=ih λ x hx=>hM x (mem_insert_of_mem hx);omega
    have hK_sup:FR (ZM p) ↥(⨆ x:B,K'_x x J hIJ hdJ)<=k*((g₄+1)*g₄):=by
     have heq_u:(⨆ x:B,K'_x x J hIJ hdJ)=⨆ x∈(FU:Finset B),K'_x x J hIJ hdJ:=by
      simp
     rw[heq_u];exact (hbiSup_B FU _ λ x _=>hK'_dim x J hIJ hdJ).trans
      (by rw[card_univ];exact mul_le_mul_right _ hB_card)
    have hsup:=Submodule.finrank_sup_add_finrank_inf_eq
     (H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h))) (⨆ x:B,K'_x x J hIJ hdJ)
    have h1:=hH_dim J hJ hdJ (λ h=>hJn (mem_insert_of_mem h));have h2:k+k*((g₄+1)*g₄)<=k_next:=le_trans (le_max_right _ _) (le_max_right _ _);omega
   .
    have heq:K_out J hJ hdJ hJn=H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h)):=by
     simp[K_out,hIJ]
    rw[z14 heq];exact (hH_dim J hJ hdJ (λ h=>hJn (mem_insert_of_mem h))).trans
     (le_trans (le_add_right _ _) (le_max_left _ _))
  .
   set Target:=W_all ⊔
    (⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ)) ⊔
    (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (K_out J hJ hdJ hJn))
   have hr_rest_T:r_rest∈Target:=by
    have hle1:W_all<=Target:=le_trans le_sup_left le_sup_left
    have hle2:(⨆ (J:Finset α) (hJ:J∈Prev),
      z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ))<=Target:=by
     refine iSup₂_le λ J hJ=>?_;have hJI:J≠I:=λ h=>hI_not_Prev (h ▸ hJ);have hJ_ins:J∈insert I Prev:=mem_insert_of_mem hJ
     have hleL:W_L J hJ<=U_L J hJ_ins:=by
      dsimp[U_L];simp only[hJI,↓reduceDIte];split_ifs <;> [exact le_sup_left;exact le_rfl]
     have hleR:W_R J hJ<=U_R J hJ_ins:=by
      dsimp[U_R];simp only[hJI,↓reduceDIte];exact le_rfl
     have hle_ins:z3 J (U_L J hJ_ins) ⊔ z3 Jᶜ (U_R J hJ_ins) <=
       ⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ) :=
      le_iSup₂_of_le J hJ_ins le_rfl
     exact le_trans (sup_le_sup (z30 J hleL) (z30 Jᶜ hleR))
      (le_trans hle_ins (le_trans le_sup_right le_sup_left))
    have hle3:(⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),
      z3 Jᶜ (H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h))))<=Target:=by
     refine iSup_le λ J=>iSup_le λ hJ=>iSup_le λ hdJ=>iSup_le λ hJn=>?_
     have hleK:H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h))<=K_out J hJ hdJ hJn:=by
      dsimp[K_out];split_ifs <;> [exact le_sup_left;exact le_rfl]
     have hle_out:z3 Jᶜ (K_out J hJ hdJ hJn) <=
       ⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (K_out J hJ hdJ hJn) :=
      le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le hdJ (le_iSup_of_le hJn le_rfl)))
     exact le_trans (z30 Jᶜ hleK) (le_trans hle_out le_sup_right)
    have hle_all:W_all ⊔
      (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔
      (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (H J hJ hdJ (λ h=>hJn (mem_insert_of_mem h))))<=Target :=
     sup_le (sup_le hle1 hle2) hle3
    exact hle_all hr_rest_mem
   have hle_U_Target:(⨆ (J:Finset α) (hJ:J∈insert I Prev),
     z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ))<=Target :=
    le_trans le_sup_right le_sup_left
   have hr₄₂_T:r₄₂∈Target:=hle_U_Target hr₄₂_in_U
   have hr₄₁_T:r₄₁∈Target:=by
    rw[hr₄₁_eq];refine Submodule.sum_mem Target λ x _=>?_
    have hsplit:z7 I (coeff x) x.val =
      z7 I (coeff x) (zB x)+z7 I (coeff x) (x.val-zB x):=by
     rw[<- z55,add_sub_cancel]
    rw[hsplit];refine Target.add_mem ?_ ?_
    .
     have hmemZ:z7 I (coeff x) (zB x)∈z3 Iᶜ Z:=λ idx_Icc=>by
      rw[z142];exact Z.smul_mem _ (hzB_mem x)
     have hUR_I:Z<=U_R I (mem_insert_self I Prev):=by dsimp[U_R];simp
     have hle_I:z3 Iᶜ (U_R I (mem_insert_self I Prev))<=Target :=
      le_trans (le_iSup₂_of_le I (mem_insert_self I Prev) le_sup_right) hle_U_Target
     exact hle_I (z30 Iᶜ hUR_I hmemZ)
    .
     have hle_K:(⨆ (J:Finset α) (hIJ:I ⊂ J) (hdJ:d₀∉J),
       z3 Jᶜ (K'_x x J hIJ hdJ))<=Target:=by
      refine iSup_le λ J=>iSup_le λ hIJ=>iSup_le λ hdJ=>?_;have hJne:J.Nonempty:=hIne.mono hIJ.subset
      have hJn:J∉insert I Prev:=by
       intro hm
       rcases mem_insert.mp hm with rfl | hJP
       . exact hIJ.ne rfl
       . exact hPrev_no_super J hJP hIJ
      have hle_Kx:K'_x x J hIJ hdJ<=K_out J hJne hdJ hJn:=by
       dsimp[K_out];rw[dif_pos hIJ];exact le_trans (le_iSup (λ y:B=>K'_x y J hIJ hdJ) x) le_sup_right
      have hle_out:z3 Jᶜ (K_out J hJne hdJ hJn) <=
        ⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (K_out J hJ hdJ hJn) :=
       le_iSup_of_le J (le_iSup_of_le hJne (le_iSup_of_le hdJ (le_iSup_of_le hJn le_rfl)))
      exact le_trans (z30 Jᶜ hle_Kx) (le_trans hle_out le_sup_right)
     exact hle_K (hK'_mem x)
   rw[hr_eq,hr₄_split];exact Target.add_mem hr_rest_T (Target.add_mem hr₄₁_T hr₄₂_T)
private lemma z148 {α:Type} [Fintype α] [DE α] {d:NN}
  (hcard:FC α=d) (d₀:α) :
  ∃ L_ord:List (Finset α),L_ord.Nodup /\(∀ I:Finset α,I∈L_ord<->I.Nonempty/\d₀∉I) /\L_ord.Pairwise (λ A B=>A.card<=B.card) /\L_ord.length+1<=2^d:=by
 classical
 let f:NN->List (Finset α):=λ s=>(Finset.powersetCard (s+1) ({d₀}ᶜ:Finset α)).toList
 have hf_mem:∀ s I,I∈f s<->I⊆({d₀}ᶜ:Finset α)/\I.card=s+1:=λ s I=>by
  simp[f,Finset.mem_powersetCard]
 have hf_nodup:∀ s,(f s).Nodup:=λ s=>Finset.nodup_toList _
 have hprefix:∀ k:NN,
   ((List.range k).flatMap f).Nodup /\
   (∀ I∈(List.range k).flatMap f,I.card<=k) /\
   ((List.range k).flatMap f).Pairwise (λ A B=>A.card<=B.card):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih =>
   rw[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil];refine⟨?_,?_,?_⟩
   .
    rw[List.nodup_append];refine⟨ih.1,hf_nodup k,λ A hA B hB hAB=>?_⟩;subst hAB;have h1:=ih.2.1 A hA;have h2:=((hf_mem k A).mp hB).2;omega
   .
    intro I hI
    rcases List.mem_append.mp hI with h1 | h2
    . exact (ih.2.1 I h1).trans (Nat.le_succ k)
    . exact le_of_eq ((hf_mem k I).mp h2).2
   .
    rw[List.pairwise_append];refine⟨ih.2.2,?_,λ A hA B hB=>?_⟩
    .
     refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall λ _ _=>trivial);intro A B hA hB _;rw[((hf_mem k A).mp hA).2,((hf_mem k B).mp hB).2]
    .
     have h1:=ih.2.1 A hA;have h2:=((hf_mem k B).mp hB).2;omega
 let L_ord:=(List.range (d-1)).flatMap f;have hnd:L_ord.Nodup:=(hprefix (d-1)).1;have hpw:L_ord.Pairwise (λ A B=>A.card<=B.card):=(hprefix (d-1)).2.2
 have hmem:∀ I:Finset α,I∈L_ord<->I.Nonempty/\d₀∉I:=by
  intro I;simp only[L_ord,List.mem_flatMap,List.mem_range,hf_mem];constructor
  .
   rintro⟨s,_,hIsub,hIcard⟩;refine⟨cp.mp (by omega),λ hd0=>?_⟩;exact (mc.mp (hIsub hd0)) (mem_singleton_self d₀)
  .
   rintro⟨hIne,hdI⟩
   have hIsub:I⊆({d₀}ᶜ:Finset α):=λ x hx =>
    mc.mpr (by simp only[mem_singleton];rintro rfl;exact hdI hx)
   have hcard_pos:1<=I.card:=cp.mpr hIne
   have hcard_le:I.card<=d-1:=by
    have hle:=clc hIsub;rwa[card_compl,Finset.card_singleton,hcard] at hle
   exact⟨I.card-1,by omega,hIsub,by omega⟩
 have hlen:L_ord.length+1<=2^d:=by
  have hnot_empty:(∅:Finset α)∉L_ord.toFinset:=by
   rw[List.mem_toFinset,hmem];simp
  have h1:(insert (∅:Finset α) L_ord.toFinset).card<=FC (Finset α) :=
   card_le_univ _
  rw[card_insert_of_notMem hnot_empty,List.toFinset_card_of_nodup hnd,card_finset,hcard] at h1;exact h1
 exact⟨L_ord,hnd,hmem,hpw,hlen⟩
lemma z160 {p d:NN} (hp:p.Prime) (hd:2<=d)
  (hIH_all:∀ d',1<=d'->d' < d->z74 p d' hp) :
  z74 p d hp:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;obtain⟨K_sub,η_sub,C_sub,e_sub,hKpos,hηpos,hηle,hCge,hIH⟩ :=z197 hp hd hIH_all
 have hIH_dm1:∀ {β:Type} [Fintype β] [DE β],FC β=d-1 ->
   ∀ (m:β->NN) (B':Finset (VT p m)) {δ:RR},0 < δ->δ<=1/2 ->(let _:NeZero p:=⟨hp.ne_zero⟩
     δ*(FC (VT p m):RR)<=(B'.card:RR)) ->
    ∃ Q:TS p m,(∀ i:Fin Q.size,z22 (Q.val i) /\KD K_sub (z4 '' (B':Set (VT p m))) (Q.val i)) /\IF hp (Nat.floor (C_sub*(lB 2 (2/δ))^e_sub)) η_sub Q :=
  λ hcard=>hIH (by omega) (by omega) hcard
 obtain⟨C_f,e_f,hCf_ge,hfocus⟩:=z196 hp hd hηpos hCge hIH_dm1;obtain⟨K_cl,C_cl,hKcl_pos,hCcl_ge,hclaim⟩ :=z222 hp hd hKpos hηpos hηle hCge hIH;set K_tot:NN:=max 2 K_cl;set η_step:RR:=η_sub^2/2;set N_η:NN:=Nat.ceil (2/η_sub);have hKtot_pos:0 < K_tot:=lt_of_lt_of_le (by norm_num) (le_max_left 2 K_cl)
 have hηstep_pos:0 < η_step:=by positivity
 have hηstep_le18:η_step<=1/8:=by dsimp[η_step];nlinarith
 have hN_η_pos:0 < N_η:=Nat.ceil_pos.mpr (by positivity)
 have hstep_ind:∀ m:NN,
   ∃ (C_m:RR) (e_m:NN),1<=C_m /\∀ {α:Type} [Fintype α] [DE α],FC α=d ->∀ (d₀:α) (n:α->NN) (B':Finset (VT p n)) {δ:RR},0 < δ->δ<=1/2 ->δ*(FC (VT p n):RR)<=(B'.card:RR) ->∀ (L_ord:List (Finset α)),L_ord.Nodup ->(∀ I:Finset α,I∈L_ord<->I.Nonempty/\d₀∉I) ->L_ord.Pairwise (λ A B=>A.card<=B.card) ->m<=L_ord.length ->
      let Prev:Finset (Finset α):=(L_ord.take m).toFinset;let k_m:NN:=Nat.floor (C_m*(lB 2 (2/δ))^e_m)
      ∃ (Qs_m:Fin (m+1)->TS p n)
       (W_all:SM (ZM p) (Tn p n))
       (W_L:∀ J:Finset α,J∈Prev->SM (ZM p) (Tn p (z2 n J)))
       (W_R:∀ J:Finset α,J∈Prev->SM (ZM p) (Tn p (z2 n Jᶜ))),
       (∀ j:Fin (m+1),∀ i:Fin (Qs_m j).size,z22 ((Qs_m j).val i) /\KD K_tot (z4 '' (B':Set (VT p n))) ((Qs_m j).val i)) /\
       FR (ZM p) W_all<=k_m /\
       (∀ J hJ,FR (ZM p) (W_L J hJ)<=k_m) /\
       (∀ J hJ,FR (ZM p) (W_R J hJ)<=k_m) /\
       ∀ r:Tn p n,(∀ j:Fin (m+1),(1-η_step)*((Qs_m j).size:RR)<=((Qs_m j).zeroCount r:RR)) ->∃ H:∀ J:Finset α,J.Nonempty->d₀∉J->J∉Prev ->SM (ZM p) (Tn p (z2 n Jᶜ)),(∀ J hJ hdJ hJn,FR (ZM p) (H J hJ hdJ hJn)<=k_m) /\r∈W_all ⊔
          (⨆ (J:Finset α) (hJ:J∈Prev),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔
          (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉Prev),z3 Jᶜ (H J hJ hdJ hJn)):=by
  intro m
  induction m with
  | zero =>
   refine⟨C_f,e_f,hCf_ge,?_⟩;intro α _ _ hcard d₀ n B' δ hδ hδ_le hB' L_ord _ _ _ _;obtain⟨Q₀,V_all,hQ₀_prop,hV_dim,hV_deg⟩:=hfocus hcard d₀ n B' hδ hδ_le hB';refine⟨λ _=>Q₀,V_all,λ J hJ=>(by simp at hJ:False).elim,λ J hJ=>(by simp at hJ:False).elim,λ _ i=>⟨(hQ₀_prop i).1,(hQ₀_prop i).2.mono (le_max_left 2 K_cl)⟩,hV_dim,λ J hJ=>(by simp at hJ:False).elim,λ J hJ=>(by simp at hJ:False).elim,λ r hr=>?_⟩;have hr0:=hr 0
   have h78:(7/8:RR)*(Q₀.size:RR)<=(Q₀.zeroCount r:RR):=by
    have hpos:(0:RR)<=(Q₀.size:RR):=ncg _;nlinarith [hηstep_le18]
   obtain⟨x,hxV,H,hH_dim,hr_sub⟩:=hV_deg r h78;refine⟨λ J hJ hdJ _=>H J hJ hdJ,λ J hJ hdJ _=>hH_dim J hJ hdJ,?_⟩;have hmem_sub:r-x∈⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J)
      (hJn:J∉(L_ord.take 0).toFinset),z3 Jᶜ (H J hJ hdJ):=by
    have hle:(⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J),z3 Jᶜ (H J hJ hdJ)) <=
       ⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉(L_ord.take 0).toFinset),z3 Jᶜ (H J hJ hdJ):=by
      refine iSup_le λ J=>iSup_le λ hJ=>iSup_le λ hdJ=>?_;exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le hdJ (le_iSup_of_le (by simp) le_rfl)))
    exact hle hr_sub
   have hreq:r=x+(r-x):=by abel
   rw[hreq];exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hxV))
    (Submodule.mem_sup_right hmem_sub)
  | succ m ih =>
   obtain⟨C_m,e_m,hCm_ge,hprev⟩:=ih;set e_big:NN:=max e_m 10;set A_m:RR:=(2:RR)^d*C_cl+2*(2:RR)^d*C_m+1;set e_A:NN:=max (10*e_sub) e_m;set e_next:NN:=max e_m (max (e_big*e_sub) (e_m+2*e_A));set C_next:RR:=max (C_m+C_cl*(C_m+1)^e_sub)
    (max (C_m*(N_η:RR)*A_m) (C_m+C_m*A_m^2))
   have hCnext_ge:1<=C_next:=by
    have h1:(0:RR)<=C_cl*(C_m+1)^e_sub:=by positivity
    exact le_trans (by linarith) (le_max_left _ _)
   refine⟨C_next,e_next,hCnext_ge,?_⟩;intro α _ _ hcard d₀ n B' δ hδ hδ_le hB' L_ord hnd hmem hpw hm_succ;set L:RR:=lB 2 (2/δ)
   have hL_ge2:2<=L:=by
    rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hδ];linarith
   set Prev:Finset (Finset α):=(L_ord.take m).toFinset;obtain⟨Qs_m,W_all,W_L,W_R,hQs_prop,hW_all,hW_L,hW_R,hforce_m⟩ :=hprev hcard d₀ n B' hδ hδ_le hB' L_ord hnd hmem hpw (Nat.le_of_succ_le hm_succ);set I:Finset α:=L_ord[m]'(by omega);have hI_in_L:I∈L_ord:=List.getElem_mem (by omega);have hI_prop:=(hmem I).mp hI_in_L;have hIne:I.Nonempty:=hI_prop.1;have hdI:d₀∉I:=hI_prop.2;have hIprop:I≠FU:=λ hu=>hdI (hu ▸ mu d₀)
   have hPrev_sub:∀ J∈Prev,J.Nonempty/\d₀∉J:=λ J hJ =>
    (hmem J).mp (List.mem_of_mem_take (List.mem_toFinset.mp hJ))
   have hI_not_Prev:I∉Prev:=by
    intro hIin
    have hmem_take:L_ord[m]'(by omega)∈L_ord.take m:=List.mem_toFinset.mp hIin
    rw[List.mem_iff_getElem] at hmem_take;obtain⟨j,hj_lt,hj_eq⟩:=hmem_take;rw[List.length_take,Nat.min_eq_left (by omega)] at hj_lt;rw[List.getElem_take] at hj_eq;have heq_idx:j=m:=(List.Nodup.getElem_inj_iff hnd).mp hj_eq;omega
   have hPrev_down:∀ J:Finset α,J.Nonempty->J ⊂ I->J∈Prev:=by
    intro J hJne hJI;have hdJ:d₀∉J:=λ h=>hdI (hJI.subset h);have hJ_in:J∈L_ord:=(hmem J).mpr ⟨hJne,hdJ⟩
    rw[List.mem_iff_getElem] at hJ_in
    obtain⟨j,hj_lt,rfl⟩:=hJ_in
    have hjm:j < m:=by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hmj
      . exact hJI.ne rfl
      .
       have hcard_le:I.card<=L_ord[j].card:=(List.pairwise_iff_getElem.mp hpw) m j (by omega) hj_lt hmj;have hcard_lt:L_ord[j].card < I.card:=Finset.card_lt_card hJI;omega
    rw[List.mem_toFinset,List.mem_iff_getElem]
    exact⟨j,by rw[List.length_take,Nat.min_eq_left (by omega)];exact hjm,by rw[List.getElem_take]⟩
   have hPrev_no_super:∀ J∈Prev,¬ (I ⊂ J):=by
    intro J hJ hIJ;have hmem_take:J∈L_ord.take m:=List.mem_toFinset.mp hJ;rw[List.mem_iff_getElem] at hmem_take;obtain⟨j,hj_lt,rfl⟩:=hmem_take;rw[List.length_take,Nat.min_eq_left (by omega)] at hj_lt;rw[List.getElem_take] at hIJ;have hcard_le:L_ord[j].card<=I.card:=(List.pairwise_iff_getElem.mp hpw) j m (by omega) (by omega) hj_lt;have hcard_lt:I.card < L_ord[j].card:=Finset.card_lt_card hIJ;omega
   have htake_eq:(L_ord.take (m+1)).toFinset=insert I Prev:=by
    ext J;simp only[List.mem_toFinset,mem_insert,Prev];rw[List.take_succ_eq_append_getElem (by omega:m < L_ord.length),List.mem_append,List.mem_singleton]
    tauto
   set k_m:NN:=Nat.floor (C_m*L^e_m);obtain⟨Q',Qs,hQ'_pure,hQ'_orth,hQ'_force,_,hQs_force,hQI_prop⟩ :=hclaim hcard n B' hδ hδ_le hB' I hIne hIprop k_m
      (λ J hJ hJI=>W_L J (hPrev_down J hJ hJI))
      (λ J hJ hJI=>hW_L J (hPrev_down J hJ hJI))
   set Q_I:TS p n:=TS.tensorFamily I Q' Qs;obtain⟨U_L,U_R,hU_L,hU_R,hkey_force⟩ :=z206 hp hd hcard d₀ n I hIne hdI Prev hPrev_sub hI_not_Prev hPrev_down hPrev_no_super
      hηpos hηle W_all hW_all W_L hW_L W_R hW_R Q' Qs hQ'_pure hQ'_orth hQ'_force hQs_force
   set g₁:NN:=Nat.floor (C_cl*(L^10)^e_sub);set g_Q':NN:=Nat.floor (C_cl*((k_m:RR)+L^10)^e_sub);set g₄:NN:=2^d*g₁+2*2^d*k_m;set k_next:NN:=max (k_m+g_Q') (max (k_m*N_η*g₄) (k_m+k_m*((g₄+1)*g₄)))
   have hk_next_le:k_next<=Nat.floor (C_next*L^e_next):=by
    apply Nat.le_floor;have hkm_r:(k_m:RR)<=C_m*L^e_m:=Nat.floor_le (by positivity)
    have hg1_r:(g₁:RR)<=C_cl*L^(10*e_sub):=by
      have h1:(g₁:RR)<=C_cl*(L^10)^e_sub:=Nat.floor_le (by positivity);rwa[<- pow_mul] at h1
    have hgQ'_r:(g_Q':RR)<=C_cl*(C_m+1)^e_sub*L^(e_big*e_sub):=by
      have h1:(g_Q':RR)<=C_cl*((k_m:RR)+L^10)^e_sub:=Nat.floor_le (by positivity)
      have h2:(k_m:RR)+L^10<=(C_m+1)*L^e_big:=by
       have hL1:L^e_m<=L^e_big:=pow_le_pow_right₀ (by linarith) (le_max_left _ _);have hL2:L^10<=L^e_big:=pow_le_pow_right₀ (by linarith) (le_max_right _ _);have h3:(k_m:RR)<=C_m*L^e_big:=hkm_r.trans (mul_le_mul_of_nonneg_left hL1 (by linarith));linarith
      calc
       (g_Q':RR)<=C_cl*((k_m:RR)+L^10)^e_sub:=h1
       _ <=C_cl*((C_m+1)*L^e_big)^e_sub:=by gcongr
       _ =C_cl*(C_m+1)^e_sub*L^(e_big*e_sub):=by rw[mul_pow,<- pow_mul];ring
    have hg4_r:(g₄:RR)+1<=A_m*L^e_A:=by
      have hL1:L^(10*e_sub)<=L^e_A:=pow_le_pow_right₀ (by linarith) (le_max_left _ _);have hL2:L^e_m<=L^e_A:=pow_le_pow_right₀ (by linarith) (le_max_right _ _);have hL3:(1:RR)<=L^e_A:=one_le_pow₀ (by linarith)
      have h1:(2:RR)^d*(g₁:RR)<=(2:RR)^d*C_cl*L^e_A:=by
       calc
        (2:RR)^d*(g₁:RR)<=(2:RR)^d*(C_cl*L^(10*e_sub)):=by gcongr
        _ <=(2:RR)^d*(C_cl*L^e_A):=by gcongr
        _ =(2:RR)^d*C_cl*L^e_A:=by ring
      have h2:2*(2:RR)^d*(k_m:RR)<=2*(2:RR)^d*C_m*L^e_A:=by
       calc
        2*(2:RR)^d*(k_m:RR)<=2*(2:RR)^d*(C_m*L^e_m):=by gcongr
        _ <=2*(2:RR)^d*(C_m*L^e_A):=by gcongr
        _ =2*(2:RR)^d*C_m*L^e_A:=by ring
      dsimp only[g₄,A_m];push_cast;linarith
    have hLe_m:L^e_m<=L^e_next:=pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    have hLe_Q:L^(e_big*e_sub)<=L^e_next :=
      pow_le_pow_right₀ (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hLe_A1:L^(e_m+e_A)<=L^e_next :=
      pow_le_pow_right₀ (by linarith) (le_trans (by omega:e_m+e_A<=e_m+2*e_A) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hLe_A2:L^(e_m+2*e_A)<=L^e_next :=
      pow_le_pow_right₀ (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hLnext_nn:0<=L^e_next:=by positivity
    have hbranch1:((k_m+g_Q':NN):RR)<=C_next*L^e_next:=by
      push_cast;have hC1:C_m+C_cl*(C_m+1)^e_sub<=C_next:=le_max_left _ _;have h1:(k_m:RR)<=C_m*L^e_next:=hkm_r.trans (mul_le_mul_of_nonneg_left hLe_m (by linarith))
      have h2:(g_Q':RR)<=C_cl*(C_m+1)^e_sub*L^e_next :=
       hgQ'_r.trans (mul_le_mul_of_nonneg_left hLe_Q (by positivity))
      have h3:(C_m+C_cl*(C_m+1)^e_sub)*L^e_next<=C_next*L^e_next :=
       mul_le_mul_of_nonneg_right hC1 hLnext_nn
      linarith
    have hbranch2:((k_m*N_η*g₄:NN):RR)<=C_next*L^e_next:=by
      push_cast;have hC2:C_m*(N_η:RR)*A_m<=C_next:=le_trans (le_max_left _ _) (le_max_right _ _)
      have hg4_le:(g₄:RR)<=A_m*L^e_A:=by linarith
      have hprod:(k_m:RR)*(N_η:RR)*(g₄:RR)<=(C_m*(N_η:RR)*A_m)*L^(e_m+e_A):=by
       calc
        (k_m:RR)*(N_η:RR)*(g₄:RR)
         <= (C_m*L^e_m)*(N_η:RR)*(A_m*L^e_A):=by gcongr
        _ =(C_m*(N_η:RR)*A_m)*L^(e_m+e_A):=by rw[pow_add];ring
      calc
       (k_m:RR)*(N_η:RR)*(g₄:RR)
        <= (C_m*(N_η:RR)*A_m)*L^(e_m+e_A):=hprod
       _ <=(C_m*(N_η:RR)*A_m)*L^e_next:=mul_le_mul_of_nonneg_left hLe_A1 (by positivity)
       _ <=C_next*L^e_next:=mul_le_mul_of_nonneg_right hC2 hLnext_nn
    have hbranch3:((k_m+k_m*((g₄+1)*g₄):NN):RR)<=C_next*L^e_next:=by
      push_cast;have hC3:C_m+C_m*A_m^2<=C_next:=le_trans (le_max_right _ _) (le_max_right _ _)
      have hg4_le:(g₄:RR)<=A_m*L^e_A:=by linarith
      have hsq:((g₄:RR)+1)*(g₄:RR)<=A_m^2*L^(2*e_A):=by
       calc
        ((g₄:RR)+1)*(g₄:RR)
         <= (A_m*L^e_A)*(A_m*L^e_A):=by gcongr
        _ =A_m^2*L^(2*e_A):=by rw[two_mul,pow_add];ring
      have hprod:(k_m:RR)*(((g₄:RR)+1)*(g₄:RR))<=C_m*A_m^2*L^(e_m+2*e_A):=by
       calc
        (k_m:RR)*(((g₄:RR)+1)*(g₄:RR))
         <= (C_m*L^e_m)*(A_m^2*L^(2*e_A)):=by gcongr
        _ =C_m*A_m^2*L^(e_m+2*e_A):=by rw[pow_add];ring
      have h1:(k_m:RR)<=C_m*L^e_next:=hkm_r.trans (mul_le_mul_of_nonneg_left hLe_m (by linarith))
      have h2:(k_m:RR)*(((g₄:RR)+1)*(g₄:RR))<=C_m*A_m^2*L^e_next :=
       hprod.trans (mul_le_mul_of_nonneg_left hLe_A2 (by positivity))
      have h3:(C_m+C_m*A_m^2)*L^e_next<=C_next*L^e_next :=
       mul_le_mul_of_nonneg_right hC3 hLnext_nn
      linarith
    dsimp only[k_next];rw[Nat.cast_max,Nat.cast_max];exact max_le hbranch1 (max_le hbranch2 hbranch3)
   let Qs_next:Fin (m+2)->TS p n:=λ j =>
    if h:j.val < m+1 then Qs_m ⟨j.val,h⟩ else Q_I
   refine⟨Qs_next,W_all,λ J hJ=>U_L J (htake_eq ▸ hJ),λ J hJ=>U_R J (htake_eq ▸ hJ),?_,hW_all.trans (le_trans (le_trans (le_add_right _ _) (le_max_left _ _)) hk_next_le),λ J hJ=>(hU_L J (htake_eq ▸ hJ)).trans hk_next_le,λ J hJ=>(hU_R J (htake_eq ▸ hJ)).trans hk_next_le,λ r hr=>?_⟩
   .
    intro j
    by_cases hj:j.val < m+1
    .
      have heq:Qs_next j=Qs_m ⟨j.val,hj⟩:=dif_pos hj;rw[heq];exact hQs_prop ⟨j.val,hj⟩
    .
      have heq:Qs_next j=Q_I:=dif_neg hj;rw[heq];intro i
      exact⟨(hQI_prop i).1,(hQI_prop i).2.mono (le_max_right 2 K_cl)⟩
   .
    have hr_prev:∀ j:Fin (m+1),(1-η_step)*((Qs_m j).size:RR)<=((Qs_m j).zeroCount r:RR):=by
      intro j
      have:=hr ⟨j.val,by omega⟩
      simpa only [Qs_next,j.isLt,↓reduceDIte] using this
    have hr_I:(1-η_step)*(Q_I.size:RR)<=(Q_I.zeroCount r:RR):=by
      have:=hr ⟨m+1,by omega⟩
      have hnot:¬ (m+1 < m+1):=by omega
      simpa only [Qs_next,hnot,↓reduceDIte] using this
    obtain⟨K_r,hK_r_dim,hK_r_mem⟩:=hkey_force r hr_I (hforce_m r hr_prev);refine⟨λ J hJ hdJ hJn=>K_r J hJ hdJ (by rwa[<- htake_eq]),λ J hJ hdJ hJn=>(hK_r_dim J hJ hdJ _).trans hk_next_le,?_⟩;have hle_trans:W_all ⊔
       (⨆ (J:Finset α) (hJ:J∈insert I Prev),z3 J (U_L J hJ) ⊔ z3 Jᶜ (U_R J hJ)) ⊔
       (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉insert I Prev),z3 Jᶜ (K_r J hJ hdJ hJn)) <=
       W_all ⊔
       (⨆ (J:Finset α) (hJ:J∈(L_ord.take (m+1)).toFinset),z3 J (U_L J (htake_eq ▸ hJ)) ⊔ z3 Jᶜ (U_R J (htake_eq ▸ hJ))) ⊔
       (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉(L_ord.take (m+1)).toFinset),z3 Jᶜ (K_r J hJ hdJ (by rwa[<- htake_eq]))):=by
      refine sup_le_sup (sup_le_sup le_rfl (iSup₂_le λ J hJ=>?_))
       (iSup_le λ J=>iSup_le λ hJ=>iSup_le λ hdJ=>iSup_le λ hJn=>?_)
      . exact le_iSup_of_le J (le_iSup_of_le (htake_eq.symm ▸ hJ) le_rfl)
      .
       exact le_iSup_of_le J (le_iSup_of_le hJ (le_iSup_of_le hdJ (le_iSup_of_le (by rwa[htake_eq]) le_rfl)))
    exact hle_trans hK_r_mem
 choose C_arr e_arr hCarr_ge hstep_arr using hstep_ind
 let C_fin:RR:=FU.sup' ⟨⟨0,by positivity⟩,mu _⟩ (λ m:Fin (2^d+1)=>C_arr m.val);let e_fin:NN:=FU.sup (λ m:Fin (2^d+1)=>e_arr m.val)
 have hCfin_ge:1<=C_fin :=
  (hCarr_ge 0).trans (Finset.le_sup' (λ m:Fin (2^d+1)=>C_arr m.val) (mu ⟨0,by positivity⟩))
 set η_fin:RR:=η_step/((2:RR)^d)
 have hηfin_pos:0 < η_fin:=by positivity
 have hηfin_le14:η_fin<=1/4:=by
  have h2d:(1:RR)<=(2:RR)^d:=one_le_pow₀ (by norm_num);dsimp[η_fin];rw[div_le_iff₀ (by positivity)];linarith [hηstep_le18]
 refine⟨K_tot,η_fin,C_fin,e_fin,hKtot_pos,hηfin_pos,hηfin_le14,hCfin_ge,?_⟩;intro α _ _ hcard n B' δ hδ hδ_le hB';have hne_α:Nonempty α:=Fintype.card_pos_iff.mp (by omega);let d₀:α:=Classical.arbitrary α;obtain⟨L_ord,hnd,hmem,hpw,hlen⟩:=z148 hcard d₀;set m:=L_ord.length
 have hm_lt:m < 2^d+1:=by omega
 obtain⟨Qs_m,W_all,W_L,W_R,hQs_prop,hW_all,hW_L,hW_R,hforce_m⟩ :=hstep_arr m hcard d₀ n B' hδ hδ_le hB' L_ord hnd hmem hpw le_rfl;let Q:TS p n:=TS.equalizeUnion (Nat.succ_pos m) Qs_m
 have hL_ge2:2<=lB 2 (2/δ):=by
  rw[le_logb_iff_rpow_le (by norm_num:(1:RR) < 2) (by positivity)];norm_num;rw[le_div_iff₀ hδ];linarith
 have hk_le:Nat.floor (C_arr m*(lB 2 (2/δ))^e_arr m) <=
   Nat.floor (C_fin*(lB 2 (2/δ))^e_fin):=by
  apply Nat.floor_mono
  have hC_le:C_arr m<=C_fin :=
   Finset.le_sup' (λ j:Fin (2^d+1)=>C_arr j.val) (mu ⟨m,hm_lt⟩)
  have he_le:e_arr m<=e_fin :=
   le_sup (f:=λ j:Fin (2^d+1)=>e_arr j.val) (mu ⟨m,hm_lt⟩)
  have hpow:(lB 2 (2/δ))^e_arr m<=(lB 2 (2/δ))^e_fin :=
   pow_le_pow_right₀ (by linarith) he_le
  calc
   C_arr m*(lB 2 (2/δ))^e_arr m
    <= C_fin*(lB 2 (2/δ))^e_arr m :=mul_le_mul_of_nonneg_right hC_le (pow_nonneg (by linarith) _)
   _ <=C_fin*(lB 2 (2/δ))^e_fin :=mul_le_mul_of_nonneg_left hpow (by linarith)
 refine⟨Q,?_,?_⟩
 .
  intro idx;obtain⟨j,i,hij⟩:=TS.equalizeUnion_val_mem (Nat.succ_pos m) Qs_m idx;dsimp only[Q];rw[hij];exact hQs_prop j i
 .
  have hPrev_eq:∀ J:Finset α,J∈(L_ord.take m).toFinset<->J.Nonempty/\d₀∉J:=λ J=>by
   rw[List.take_length,List.mem_toFinset,hmem]
  let eUniv:Tn p n ≃ₗ[ZM p] Tn p (z2 n FU) :=
   {
    toFun:=λ r idx=>r (λ i=>idx ⟨i,mu i⟩)
    invFun:=λ r idx=>r (λ i=>idx i.val)
    left_inv:=λ _=>rfl
    right_inv:=λ _=>rfl
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  let V:∀ I:Finset α,I.Nonempty->SM (ZM p) (Tn p (z2 n I)) :=
   λ I hI =>
    if hu:I=FU then hu ▸ W_all.map eUniv.toLinearMap
    else if hdI:d₀∉I then W_L I ((hPrev_eq I).mpr ⟨hI,hdI⟩)
    else
      have hIc_ne:Iᶜ.Nonempty:=by
       rw[nonempty_iff_ne_empty];intro hempty;apply hu;ext x
       have:x∉Iᶜ:=by simp[hempty]
       simpa using this
      have hdIc:d₀∉Iᶜ:=by simp only[mc,not_not];push Not at hdI;exact hdI
      (W_R Iᶜ ((hPrev_eq Iᶜ).mpr ⟨hIc_ne,hdIc⟩)).map (z63 I).toLinearMap
  refine⟨V,?_,?_⟩
  .
   intro I hI;dsimp only[V]
   by_cases hu:I=FU
   .
    rw[z14 (dif_pos hu)];subst hu;rw[LinearEquiv.finrank_map_eq];exact hW_all.trans hk_le
   .
    rw[z14 (dif_neg hu)]
    by_cases hdI:d₀∉I
    .
      rw[z14 (dif_pos hdI)];exact (hW_L I _).trans hk_le
    .
      rw[z14 (dif_neg hdI),LinearEquiv.finrank_map_eq];exact (hW_R Iᶜ _).trans hk_le
  .
   intro r hr
   have hr_each:∀ j:Fin (m+1),(1-η_step)*((Qs_m j).size:RR)<=((Qs_m j).zeroCount r:RR):=by
    intro j₀;have havg:=TS.zeroCount_equalizeUnion (Nat.succ_pos m) Qs_m r
    have hge:1-η_fin<=((Q.zeroCount r:RR)/(Q.size:RR)) :=
      (le_div_iff₀ (ncp.mpr Q.pos)).mpr hr
    rw[havg] at hge
    have hm1_pos:(0:RR) < ((m+1:NN):RR):=by positivity
    have hsum_ge:(1-η_fin)*((m+1:NN):RR) <=
       ∑ j:Fin (m+1),((Qs_m j).zeroCount r:RR)/((Qs_m j).size:RR) :=
      (le_div_iff₀ hm1_pos).mp hge
    have hterm_le1:∀ j:Fin (m+1),((Qs_m j).zeroCount r:RR)/((Qs_m j).size:RR)<=1:=by
      intro j;rw[div_le_one (ncp.mpr (Qs_m j).pos)]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp:(FU:Finset (Fin (Qs_m j).size)).card<=(Qs_m j).size)
    have hbad_sum:∑ j:Fin (m+1),(1-((Qs_m j).zeroCount r:RR)/((Qs_m j).size:RR)) <=
       ((m+1:NN):RR)*η_fin:=by
      rw[sum_sub_distrib,scs,card_univ,card_fin,nsmul_eq_mul,mul_one];linarith
    have hsingle:1-((Qs_m j₀).zeroCount r:RR)/((Qs_m j₀).size:RR) <=
       ∑ j:Fin (m+1),(1-((Qs_m j).zeroCount r:RR)/((Qs_m j).size:RR)) :=
      Finset.single_le_sum (λ j _=>sub_nonneg.mpr (hterm_le1 j)) (mu j₀)
    have hbound:((m+1:NN):RR)*η_fin<=η_step:=by
      have hm_le:((m+1:NN):RR)<=(2:RR)^d:=by exact_mod_cast hlen
      dsimp[η_fin];rw[mul_div_assoc',div_le_iff₀ (by positivity:(0:RR) < (2:RR)^d)];nlinarith [hηstep_pos]
    have h1:1-η_step<=((Qs_m j₀).zeroCount r:RR)/((Qs_m j₀).size:RR):=by linarith
    exact (le_div_iff₀ (ncp.mpr (Qs_m j₀).pos)).mp h1
   obtain⟨H,_,hr_mem⟩:=hforce_m r hr_each;set Target:=⨆ (I:Finset α) (hI:I.Nonempty),z3 I (V I hI)
   have hle_all:W_all<=Target:=by
    intro x hx
    have hmem_u:x∈z3 FU (W_all.map eUniv.toLinearMap):=by
      intro idx2;refine⟨x,hx,?_⟩;funext idx1;dsimp[eUniv,z17];congr 1;funext i;unfold z10;rw[dif_pos (mu i)]
    have hVu:V FU ⟨d₀,mu _⟩=W_all.map eUniv.toLinearMap:=by
      dsimp[V];rw[dif_pos rfl]
    have hle:z3 FU (V FU ⟨d₀,mu _⟩)<=Target :=
      le_iSup_of_le FU (le_iSup_of_le ⟨d₀,mu _⟩ le_rfl)
    exact hle (hVu.symm ▸ hmem_u)
   have hle_prev:(⨆ (J:Finset α) (hJ:J∈(L_ord.take m).toFinset),
      z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ))<=Target:=by
    refine iSup₂_le λ J hJ=>sup_le ?_ ?_
    .
      have ⟨hJne,hdJ⟩:=(hPrev_eq J).mp hJ;have hJprop:J≠FU:=λ hu=>hdJ (hu ▸ mu d₀)
      have hVJ:V J hJne=W_L J hJ:=by
       dsimp[V];rw[dif_neg hJprop,dif_pos hdJ]
      exact hVJ ▸ le_iSup_of_le J (le_iSup_of_le hJne le_rfl)
    .
      have ⟨hJne,hdJ⟩:=(hPrev_eq J).mp hJ;have hJc_ne:Jᶜ.Nonempty:=⟨d₀,mc.mpr hdJ⟩
      have hJc_prop:Jᶜ≠FU:=by
       obtain⟨x,hxJ⟩:=hJne;intro hu;have:x∈Jᶜ:=hu ▸ mu x;exact mc.mp this hxJ
      have hdJc:¬ (d₀∉Jᶜ):=by simp[hdJ]
      intro x hx
      have hmem_Jc:x∈z3 Jᶜ (V Jᶜ hJc_ne):=by
       intro idx_Jcc;have hslice:z17 Jᶜ x idx_Jcc∈W_R J hJ:=hx idx_Jcc
       have hVJc:V Jᶜ hJc_ne=(W_R Jᶜᶜ ((hPrev_eq Jᶜᶜ).mpr
         ⟨by simpa using hJne,by simpa using hdJ⟩)).map (z63 Jᶜ).toLinearMap:=by
        dsimp[V];rw[dif_neg hJc_prop,dif_neg hdJc]
       rw[hVJc];have htr:∀ (K:Finset α) (hKJ:K=J) (hK:K∈(L_ord.take m).toFinset)
         (e:Tn p (z2 n Kᶜ) ≃ₗ[ZM p] Tn p (z2 n Jᶜ)),
         (∀ w idx,e w idx=w (λ i=>idx ⟨i.val,by simpa only [hKJ] using i.property⟩)) ->
         z17 Jᶜ x idx_Jcc∈(W_R K hK).map e.toLinearMap:=by
        rintro K rfl _ e he
        exact⟨z17 Kᶜ x idx_Jcc,hslice,funext λ idx=>he _ idx⟩
       exact htr Jᶜᶜ (compl_compl J) _ (z63 Jᶜ) (λ _ _=>rfl)
      have hle_Jc:z3 Jᶜ (V Jᶜ hJc_ne)<=Target :=
       le_iSup_of_le Jᶜ (le_iSup_of_le hJc_ne le_rfl)
      exact hle_Jc hmem_Jc
   have hle_open:(⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J)
      (hJn:J∉(L_ord.take m).toFinset),z3 Jᶜ (H J hJ hdJ hJn))<=Target :=
    iSup_le λ J=>iSup_le λ hJ=>iSup_le λ hdJ=>iSup_le λ hJn =>
      (hJn ((hPrev_eq J).mpr ⟨hJ,hdJ⟩)).elim
   have hle_tot:W_all ⊔
      (⨆ (J:Finset α) (hJ:J∈(L_ord.take m).toFinset),z3 J (W_L J hJ) ⊔ z3 Jᶜ (W_R J hJ)) ⊔
      (⨆ (J:Finset α) (hJ:J.Nonempty) (hdJ:d₀∉J) (hJn:J∉(L_ord.take m).toFinset),z3 Jᶜ (H J hJ hdJ hJn))<=Target :=
    sup_le (sup_le hle_all hle_prev) hle_open
   exact hle_tot hr_mem
theorem z201 {p:NN} (hp:p.Prime) :
  ∀ d:NN,1<=d->z74 p d hp:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  intro hd
  by_cases h1:d=1
  . subst h1;exact z220 hp
  . exact z160 hp (by omega) (λ d' hd'1 hd'lt=>ih d' hd'lt hd'1)
noncomputable def z120 {p n d:NN} (J:Finset (Fin d))
  (t:Tn p (z2 (λ _:Fin d=>n) J)):MP (Fin n) (ZM p) :=
 ∑ idx:TI (z2 (λ _:Fin d=>n) J),mC (t idx)*∏ j:↥J,mX (idx j)
lemma z80 {p n d:NN} (J:Finset (Fin d))
  (t:Tn p (z2 (λ _:Fin d=>n) J)) :
  (z120 J t).totalDegree<=J.card:=by
 unfold z120;refine (totalDegree_finsetSum _ _).trans ?_;rw[Finset.sup_le_iff];intro idx _;refine (totalDegree_mul _ _).trans ?_;simp only[totalDegree_C,zero_add];refine (totalDegree_finsetProd _ _).trans ?_
 have hX:∀ k:Fin n,(mX (R:=ZM p) k).totalDegree<=1:=λ k=>by
  unfold tD;refine sup_le λ s hs=>?_;rw[mem_support_iff] at hs
  by_cases h:s=Finsupp.single k 1
  . subst h;simp
  . exfalso;exact hs (by simp[coeff_X,Ne.symm h])
 calc
  ∑ j:↥J,(mX (R:=ZM p) (idx j)).totalDegree
   <= ∑ _j:↥J,1:=sum_le_sum λ j _=>hX (idx j)
  _ =J.card:=by simp
lemma z164 {p n d:NN} (J:Finset (Fin d))
  (t:Tn p (z2 (λ _:Fin d=>n) J)) (x:Fin n->ZM p) :
  eval x (z120 J t)=tdot t (z4 (λ _:↥J=>x)):=by
 simp only[z120,map_sum,map_mul,eval_C,map_prod,eval_X,tdot,z4]
lemma z112 {p n d k:NN} (hp:p.Prime) (hd0:0 < d) (hdp:d < p)
  {P:MP (Fin n) (ZM p)} (hdeg:P.totalDegree<=d) (d₀:Fin d)
  (hdeg_r:ID hp d₀ k (λ idx:TI (λ _:Fin d=>n) =>z9 P (λ i:Fin d=>psg (idx i) (1:ZM p)))) :
  HasRankAtMost P d (2*(2^d*k)+1):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;let _:NeZero p:=⟨hp.ne_zero⟩;set m:Fin d->NN:=λ _=>n;set r_P:Tn p m:=λ idx=>z9 P (λ i=>psg (idx i) (1:ZM p));obtain⟨H,hH_dim,hr_mem⟩:=hdeg_r;let S_sub:Finset (Finset (Fin d)):=FU.filter (λ I=>I.Nonempty/\d₀∉I)
 let M_I:Finset (Fin d)->SM (ZM p) (Tn p m):=λ I =>
  if h:I.Nonempty/\d₀∉I then z3 Iᶜ (H I h.1 h.2) else ⊥
 have hr_sub:r_P∈⨆ I∈S_sub,M_I I:=by
  have hle:(⨆ (I:Finset (Fin d)) (hI:I.Nonempty) (hdI:d₀∉I),
      z3 Iᶜ (H I hI hdI))<=⨆ I∈S_sub,M_I I:=by
    refine iSup_le λ I=>iSup_le λ hI=>iSup_le λ hdI=>?_;have hIS:I∈S_sub:=mf.mpr ⟨mu _,hI,hdI⟩;refine le_iSup₂_of_le I hIS ?_;simp[M_I,hI,hdI]
  exact hle hr_mem
 obtain⟨f_I,hf_I_mem,hr_sum⟩:=z41 S_sub M_I hr_sub
 let HI:∀ I:↥S_sub,SM (ZM p) (Tn p (z2 m I.valᶜ)) :=
  λ I=>H I.val (mf.mp I.property).2.1 (mf.mp I.property).2.2
 let mI:↥S_sub->NN:=λ I=>FR (ZM p) (HI I)
 let bI:∀ I:↥S_sub,Module.Basis (Fin (mI I)) (ZM p) (HI I) :=
  λ I=>Module.finBasis (ZM p) (HI I)
 have hf_I_lift:∀ I:↥S_sub,f_I I.val∈z3 I.valᶜ (HI I):=by
  intro I;have hm:=hf_I_mem I.val I.property;have hprop:=(mf.mp I.property).2;dsimp only[M_I] at hm;rwa[dif_pos hprop] at hm
 let aI:∀ (I:↥S_sub) (j:Fin (mI I)),Tn p (z2 m I.val) :=
  λ I j idx1 =>
    (bI I).repr ⟨z17 I.valᶜ (f_I I.val) (λ i=>idx1 ⟨i.val,by simpa only [compl_compl] using i.property⟩),hf_I_lift I _⟩ j
 have hf_I_eq:∀ I:↥S_sub,f_I I.val=∑ j:Fin (mI I),z7 I.val (aI I j) ((bI I j).val):=by
  intro I;funext idx;rw[Finset.sum_apply];set idx1cc:TI (z2 m I.valᶜᶜ):=λ i=>idx i.val;set idx2:TI (z2 m I.valᶜ):=λ i=>idx i.val;have hsum:=congrFun (congrArg Subtype.val ((bI I).sum_repr ⟨z17 I.valᶜ (f_I I.val) idx1cc,hf_I_lift I _⟩)) idx2;simp only[AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hsum
  have hval:z17 I.valᶜ (f_I I.val) idx1cc idx2=f_I I.val idx:=by
    dsimp[z17,idx1cc,idx2];congr 1;funext i;unfold z10
    by_cases hi:i∈I.valᶜ
    . rw[dif_pos hi]
    . rw[dif_neg hi]
  rw[<- hval,<- hsum];refine scg rfl λ j _=>?_;rfl
 set r_tot:NN:=FC (Σ I:↥S_sub,Fin (mI I));let e_tot:Fin r_tot ≃ Σ I:↥S_sub,Fin (mI I):=(equivFin _).symm
 have hr_tot_le:r_tot<=2^d*k:=by
  dsimp[r_tot];rw[Fintype.card_sigma]
  calc
    ∑ I:↥S_sub,FC (Fin (mI I))
      <= ∑ _I:↥S_sub,k:=sum_le_sum λ I _=>by
        rw[card_fin];exact hH_dim I.val _ _
    _ =S_sub.card*k:=by simp
    _ <=2^d*k:=mul_le_mul_right k (by
        calc
          S_sub.card<=FC (Finset (Fin d)):=card_le_univ _
          _ =2^d:=by rw[card_finset,card_fin])
 have hrank:=z111 hp hd0 hdp hdeg (r:=r_tot)
  ⟨λ u=>(e_tot u).1.val,λ u ys=>tdot (aI (e_tot u).1 (e_tot u).2) (z4 (λ i:↥(e_tot u).1.val=>ys i.val)),λ u ys=>tdot ((bI (e_tot u).1 (e_tot u).2).val) (z4 (λ i:↥(e_tot u).1.valᶜ=>ys i.val)),λ u=>by
     have hprop:=(mf.mp (e_tot u).1.property).2
     exact⟨hprop.1,λ hu=>hprop.2 (by dsimp only at hu;rw[hu];exact mu d₀)⟩,
   λ u=>⟨z120 (e_tot u).1.val (aI (e_tot u).1 (e_tot u).2),z80 _ _,λ x=>(z164 _ _ x).symm⟩,
   λ u=>⟨z120 (e_tot u).1.valᶜ ((bI (e_tot u).1 (e_tot u).2).val),(z80 _ _).trans (by rw[card_compl,card_fin]),λ x=>(z164 _ _ x).symm⟩,
   λ x=>by
     have hpol:z9 P (λ _:Fin d=>x)=tdot r_P (z4 (λ _:Fin d=>x)) :=
       z52 hdeg (λ _=>x)
     rw[hpol,hr_sum,z186,<- sum_attach S_sub];simp_rw[hf_I_eq,z186];change ∑ I:↥S_sub,∑ j:Fin (mI I),tdot (z7 I.val (aI I j) (bI I j).val) (z4 λ _=>x)=_
     have hrhs:∑ u:Fin r_tot,
           tdot (aI (e_tot u).1 (e_tot u).2) (z4 (λ _:↥(e_tot u).1.val=>x)) *
           tdot (bI (e_tot u).1 (e_tot u).2).val (z4 (λ _:↥(e_tot u).1.valᶜ=>x)) =
         ∑ I:↥S_sub,∑ j:Fin (mI I),tdot (aI I j) (z4 (λ _:↥I.val=>x)) *tdot (bI I j).val (z4 (λ _:↥I.valᶜ=>x)):=by
       rw[sum_comp e_tot (λ s:(I:↥S_sub) × Fin (mI I) =>tdot (aI s.1 s.2) (z4 (λ _:↥s.1.val=>x)) *tdot (bI s.1 s.2).val (z4 (λ _:↥s.1.valᶜ=>x))),sum_sigma]
     rw[hrhs];refine scg rfl λ I _=>scg rfl λ j _=>?_
     have hpure_split:z4 (λ _:Fin d=>x) =
         z7 I.val (z4 (λ _:↥I.val=>x)) (z4 (λ _:↥I.valᶜ=>x)):=by
       rw[z29];congr 1;funext i;unfold z20;split_ifs <;> rfl
     rw[hpure_split,z123,z182,z172]⟩
 obtain⟨s,hs,Q,B,hQdeg,hB⟩:=hrank
 exact⟨s,hs.trans (by omega),Q,B,hQdeg,hB⟩
theorem z99 {p d:NN} (hp:p.Prime) (hd2:2<=d) (hdp:d < p) :
  letI:NeZero p:=⟨hp.ne_zero⟩
  ∃ R:RR->NN,(∀ δ:RR,0 < δ->∀ n:NN,0 < n ->∀ P:MP (Fin n) (ZM p),P.totalDegree=d ->¬HasRankAtMost P d (R δ)->IsEquidistributed P δ) /\(∃ (C:RR) (e:NN),0 < C /\∀ δ:RR,0 < δ ->(R δ:RR)<=C*(1+Real.log (max 1 δ⁻¹))^e):=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;let _:Fact p.Prime:=⟨hp⟩;have hp_pos:(0:RR) < (p:RR):=ncp.mpr hp.pos;obtain⟨K,η,C,e,_,hηpos,_,hCge,hmain⟩:=z201 hp (d-1) (by omega);let δ₁:RR->RR:=λ δ=>min (1/2) ((δ/(p:RR))^(2^d))
 let R:RR->NN:=λ δ =>
  2*(2^d*Nat.floor (C*(lB 2 (2/δ₁ δ))^e))+1
 refine⟨R,?_,?_⟩
 .
  intro δ hδ n hn P hPdeg hhigh
  by_contra hnot_eq
  have hex_t:∃ t:ZM p,t≠0/\δ/(p:RR) < bias (λ x=>t*eval x P):=by
   by_contra hall
   push Not at hall;apply hnot_eq;refine z42 hp hn P δ λ t ht=>?_;have h1:=hall t ht
   have hpm1:(0:RR) < (p:RR)-1:=by
    have:(2:RR)<=(p:RR):=by exact_mod_cast hp.two_le
    linarith
   have h2:δ/(p:RR)<=δ/((p:RR)-1) :=
    div_le_div_of_nonneg_left hδ.le hpm1 (by linarith)
   exact h1.trans h2
  obtain⟨t,ht0,hbias_gt⟩:=hex_t;set P':MP (Fin n) (ZM p):=mC t*P
  have hP'_deg:P'.totalDegree=d:=by rw[z75 hp ht0 P,hPdeg]
  have hbias_P':δ/(p:RR) < bias (λ x=>eval x P'):=by
   have heq:(λ x=>eval x P')=(λ x=>t*eval x P):=by
    funext x;simp[P']
   rwa[heq]
  have hcs:=z110 d (by omega) P'
  have hpow_gt:(δ/(p:RR))^(2^d) <=
    ((∑ ys:Fin d->Fin n->ZM p,eC p (z9 P' ys))/((p:CC)^(d*n))).re:=by
   have h1:(δ/(p:RR))^(2^d)<=(bias (λ x=>eval x P'))^(2^d) :=
    pow_le_pow_left₀ (by positivity) hbias_P'.le _
   have hiter_eq :
     (∑ ys:Fin d->Fin n->ZM p,∑ x:Fin n->ZM p,eC p (eval x (z8 ys P')))/((p:CC)^((d+1)*n)) =
     (∑ ys:Fin d->Fin n->ZM p,eC p (z9 P' ys))/((p:CC)^(d*n)):=by
    have hinner:∀ ys:Fin d->Fin n->ZM p,
      ∑ x:Fin n->ZM p,eC p (eval x (z8 ys P')) =((p:CC)^n)*eC p (z9 P' ys):=by
     intro ys;simp_rw[z113 hP'_deg.le _ ys];rw[scs,card_univ];simp[card_pi,ZMod.card,nsmul_eq_mul]
    simp_rw[hinner,<- mul_sum];have hp0:(p:CC)≠0:=ncn.mpr hp.ne_zero
    have hpow:(p:CC)^((d+1)*n)=(p:CC)^n*(p:CC)^(d*n):=by
     rw[<- pow_add];congr 1;ring
    rw[hpow,mul_div_mul_left _ _ (pow_ne_zero n hp0)]
   rw[hiter_eq] at hcs;exact h1.trans hcs
  obtain⟨m,rfl⟩:∃ m,d=m+1:=⟨d-1,by omega⟩;have hzd:=z83 (p:=p) (n:=n) (m:=m) (z9 P')
   (λ ys u v=>z77 hP'_deg.le ys (Fin.last m) u v)
  rw[hzd] at hpow_gt;set d₀:Fin (m+1):=Fin.last m;set I0:Finset (Fin (m+1)):={d₀}ᶜ;set mn:Fin (m+1)->NN:=λ _=>n;set r_P:Tn p mn:=λ idx=>z9 P' (λ i=>psg (idx i) (1:ZM p))
  let eI0:Fin m ≃ ↥I0 :=
   {
    toFun:=λ i=>⟨i.castSucc,mc.mpr (by simp[Fin.castSucc_ne_last,d₀])⟩
    invFun:=λ i=>i.val.castPred (by
     have h:=mc.mp i.property;simpa[d₀] using h)
    left_inv:=λ i=>Fin.castPred_castSucc
    right_inv:=λ i=>Subtype.ext (Fin.castSucc_castPred _ _) }
  let eVec:(Fin m->Fin n->ZM p) ≃ VT p (z2 mn I0) :=
   {
    toFun:=λ ys' i=>ys' (eI0.symm i)
    invFun:=λ u i=>u (eI0 i)
    left_inv:=λ ys'=>by funext i;exact congrArg ys' (eI0.symm_apply_apply i)
    right_inv:=λ u=>by funext i j;dsimp only;rw[eI0.apply_symm_apply] }
  have hI0c_uniq:∀ x:↥I0ᶜ,x.val=d₀:=λ x =>
   mem_singleton.mp (by simpa[I0] using x.property)
  have hcard_eq :
    (FU.filter (λ ys':Fin m->Fin n->ZM p =>∀ v:Fin n->ZM p,z9 P' (Fin.snoc ys' v)=0)).card =
    (FU.filter (λ u:VT p (z2 mn I0) =>z5 I0 r_P (z4 u)=0)).card:=by
   refine card_bij (λ ys' _=>eVec ys') ?_ ?_ ?_
   .
    intro ys' hys';have hall:=(mf.mp hys').2;refine mf.mpr ⟨mu _,?_⟩;funext idx2;have hv0:=hall (psg (idx2 ⟨d₀,by simp[I0]⟩) (1:ZM p));have hpol:=z52 hP'_deg.le
     (Fin.snoc ys' (psg (idx2 ⟨d₀,by simp[I0]⟩) (1:ZM p)))
    rw[hpol] at hv0
    have hcon_eq:z5 I0 r_P (z4 (eVec ys')) idx2 =
      ∑ idx:Fin (m+1)->Fin n,r_P idx*∏ r:Fin (m+1),(Fin.snoc (α:=λ _=>Fin n->ZM p) ys' (psg (idx2 ⟨d₀,by simp[I0]⟩) 1) r) (idx r):=by
     unfold z5 z4
     conv_rhs =>
      change ∑ idx:TI mn,r_P idx*∏ r:Fin (m+1),(Fin.snoc (α:=λ _=>Fin n->ZM p) ys' (psg (idx2 ⟨d₀,by simp[I0]⟩) 1) r) (idx r);rw[<- sum_comp (z98 (n:=mn) I0).symm,sum_prod_type]
     have hinner:∀ idx1:TI (z2 mn I0),
       ∑ idx2':TI (z2 mn I0ᶜ),r_P (z10 I0 idx1 idx2') *∏ r:Fin (m+1),(Fin.snoc (α:=λ _=>Fin n->ZM p) ys' (psg (idx2 ⟨d₀,by simp[I0]⟩) 1) r) (z10 I0 idx1 idx2' r) =
       r_P (z10 I0 idx1 idx2)*∏ i:↥I0,(eVec ys') i (idx1 i):=by
      intro idx1;rw[sum_eq_single idx2]
      .
       congr 1;rw[Fin.prod_univ_castSucc]
       have hlast:(Fin.snoc (α:=λ _=>Fin n->ZM p) ys'
         (psg (idx2 ⟨d₀,by simp[I0]⟩) 1) (Fin.last m)) (z10 I0 idx1 idx2 (Fin.last m))=1:=by
        rw[Fin.snoc_last]
        have hnot:Fin.last m∉I0:=by simp[I0,d₀]
        unfold z10;rw[dif_neg hnot];simp[d₀]
       rw[hlast,mul_one,<- prod_comp eI0];refine prod_congr rfl λ i _=>?_;have hiI0:i.castSucc∈I0:=(eI0 i).property
       have hmerge:z10 I0 idx1 idx2 i.castSucc=idx1 (eI0 i):=by
        unfold z10;rw[dif_pos hiI0];rfl
       rw[Fin.snoc_castSucc,hmerge];simp[eVec]
      .
       intro idx2' _ hne
       have hne_val:idx2' ⟨d₀,by simp[I0]⟩≠idx2 ⟨d₀,by simp[I0]⟩:=by
        intro heq;apply hne;funext x;have hx:x=⟨d₀,by simp[I0]⟩:=Subtype.ext (hI0c_uniq x);subst hx;exact heq
       have hlast:(Fin.snoc (α:=λ _=>Fin n->ZM p) ys'
         (psg (idx2 ⟨d₀,by simp[I0]⟩) 1) (Fin.last m)) (z10 I0 idx1 idx2' (Fin.last m))=0:=by
        rw[Fin.snoc_last]
        have hnot:Fin.last m∉I0:=by simp[I0,d₀]
        unfold z10;rw[dif_neg hnot];exact Pi.single_eq_of_ne hne_val _
       rw[Fin.prod_univ_castSucc,hlast,mul_zero,mul_zero]
      . intro h;exact (h (mu _)).elim
     simp_rw[show ∀ a b,(z98 I0).symm (a,b)=z10 I0 a b from λ _ _=>rfl,hinner]
    rw[hcon_eq];exact hv0
   . intro _ _ _ _ h;exact eVec.injective h
   .
    intro u hu;have hu0:=(mf.mp hu).2;refine⟨eVec.symm u,mf.mpr ⟨mu _,λ v=>?_⟩,eVec.apply_symm_apply u⟩;rw[z52 hP'_deg.le (Fin.snoc (eVec.symm u) v)]
    have hsplit_sum:∑ idx:Fin (m+1)->Fin n,
       r_P idx*∏ r:Fin (m+1),(Fin.snoc (α:=λ _=>Fin n->ZM p) (eVec.symm u) v r) (idx r) =
      ∑ idx2:TI (z2 mn I0ᶜ),z5 I0 r_P (z4 u) idx2*v (idx2 ⟨d₀,by simp[I0]⟩):=by
     change ∑ idx:TI mn,r_P idx*∏ r:Fin (m+1),(Fin.snoc (α:=λ _=>Fin n->ZM p) (eVec.symm u) v r) (idx r)=_;rw[<- sum_comp (z98 (n:=mn) I0).symm,sum_prod_type_right];refine scg rfl λ idx2 _=>?_;unfold z5 z4;rw[sum_mul];refine scg rfl λ idx1 _=>?_;change r_P (z10 I0 idx1 idx2) *∏ r:Fin (m+1),(Fin.snoc (α:=λ _=>Fin n->ZM p) (eVec.symm u) v r) (z10 I0 idx1 idx2 r)=_;rw[Fin.prod_univ_castSucc];have hlast:(Fin.snoc (α:=λ _=>Fin n->ZM p) (eVec.symm u) v (Fin.last m))
       (z10 I0 idx1 idx2 (Fin.last m))=v (idx2 ⟨d₀,by simp[I0]⟩):=by
      rw[Fin.snoc_last]
      have hnot:Fin.last m∉I0:=by simp[I0,d₀]
      unfold z10;rw[dif_neg hnot]
     have hinit:∏ i:Fin m,(Fin.snoc (α:=λ _=>Fin n->ZM p) (eVec.symm u) v i.castSucc)
       (z10 I0 idx1 idx2 i.castSucc)=∏ i:↥I0,u i (idx1 i):=by
      rw[<- prod_comp eI0];refine prod_congr rfl λ i _=>?_;have hiI0:i.castSucc∈I0:=(eI0 i).property
      have hmerge:z10 I0 idx1 idx2 i.castSucc=idx1 (eI0 i):=by
       unfold z10;rw[dif_pos hiI0];rfl
      rw[Fin.snoc_castSucc,hmerge];simp[eVec]
     rw[hlast,hinit];ring
    rw[hsplit_sum];refine sum_eq_zero λ idx2 _=>?_;rw[congrFun hu0 idx2,Pi.zero_apply,zero_mul]
  have hcard_I0:FC (VT p (z2 mn I0))=p^(m*n):=by
   rw[<- card_congr eVec];simp[card_pi,ZMod.card,pow_mul,mul_comm]
  have hzero_lb:δ₁ δ*(FC (VT p (z2 mn I0)):RR) <=
    ((FU.filter (λ u:VT p (z2 mn I0) =>z5 I0 r_P (z4 u)=0)).card:RR):=by
   rw[<- hcard_eq,hcard_I0]
   have hpm_pos:(0:RR) < (p:RR)^(m*n):=by positivity
   have h1:(δ/(p:RR))^(2^(m+1))*((p:RR)^(m*n)) <=
     ((FU.filter (λ ys':Fin m->Fin n->ZM p =>∀ v:Fin n->ZM p,z9 P' (Fin.snoc ys' v)=0)).card:RR) :=
    (le_div_iff₀ hpm_pos).mp hpow_gt
   have hmin:δ₁ δ<=(δ/(p:RR))^(2^(m+1)):=min_le_right _ _;push_cast;nlinarith [h1,hmin,hpm_pos]
  have hδ₁_pos:0 < δ₁ δ:=lt_min (by norm_num) (by positivity);have hδ₁_le:δ₁ δ<=1/2:=min_le_left _ _;have hdeg_r:=z138 hp hd2 hηpos hmain (card_fin (m+1)) d₀ mn r_P
   hδ₁_pos hδ₁_le hzero_lb
  have hrank_P':=z112 hp (by omega) hdp hP'_deg.le d₀ hdeg_r;exact hhigh (z102 hp ht0 hrank_P')
 .
  have hlog2_pos:0 < Real.log 2:=log_pos (by norm_num);set B_log:RR:=(Real.log 4+(2:RR)^d*Real.log (p:RR)+(2:RR)^d)/Real.log 2
  have hBlog_pos:0 < B_log:=by
   have h1:0 < Real.log 4:=log_pos (by norm_num);have h2:0<=Real.log (p:RR):=log_nonneg (by exact_mod_cast hp.one_lt.le)
   have h3:(0:RR) < (2:RR)^d:=by positivity
   dsimp[B_log];positivity
  set C_out:RR:=2*(2:RR)^d*C*B_log^e+1;refine⟨C_out,e,by positivity,λ δ hδ=>?_⟩;set L_inv:RR:=1+Real.log (max 1 δ⁻¹)
  have hLinv_ge1:1<=L_inv:=by
   have:0<=Real.log (max 1 δ⁻¹):=log_nonneg (le_max_left 1 δ⁻¹)
   dsimp[L_inv];linarith
  have hδ₁_pos:0 < δ₁ δ:=lt_min (by norm_num) (by positivity)
  have hlogb_nn:0<=lB 2 (2/δ₁ δ):=by
   apply logb_nonneg (by norm_num);have hle:δ₁ δ<=1/2:=min_le_left _ _;rw[one_le_div hδ₁_pos];linarith
  have hlogb_le:lB 2 (2/δ₁ δ)<=B_log*L_inv:=by
   rw[lB]
   have h2div_le:2/δ₁ δ<=4*((p:RR)*max 1 δ⁻¹)^(2^d):=by
    have h1:4<=4*((p:RR)*max 1 δ⁻¹)^(2^d):=by
     have hp1:(1:RR)<=(p:RR)*max 1 δ⁻¹:=by
      have:(1:RR)<=(p:RR):=by exact_mod_cast hp.one_lt.le
      nlinarith [le_max_left (1:RR) δ⁻¹]
     have:(1:RR)<=((p:RR)*max 1 δ⁻¹)^(2^d):=one_le_pow₀ hp1
     linarith
    have h2:2/((δ/(p:RR))^(2^d))<=4*((p:RR)*max 1 δ⁻¹)^(2^d):=by
     have heq:2/((δ/(p:RR))^(2^d))=2*((p:RR)*δ⁻¹)^(2^d):=by
      rw[div_pow,div_div_eq_mul_div,mul_pow,inv_pow,div_eq_mul_inv];ring
     rw[heq]
     have hle_m:(p:RR)*δ⁻¹<=(p:RR)*max 1 δ⁻¹ :=
      mul_le_mul_of_nonneg_left (le_max_right 1 δ⁻¹) (by positivity)
     have hpow:((p:RR)*δ⁻¹)^(2^d)<=((p:RR)*max 1 δ⁻¹)^(2^d) :=
      pow_le_pow_left₀ (by positivity) hle_m _
     nlinarith [pow_nonneg (by positivity:(0:RR)<=(p:RR)*max 1 δ⁻¹) (2^d)]
    rw[div_le_iff₀ hδ₁_pos];dsimp only[δ₁]
    rcases min_cases (1/2:RR) ((δ/(p:RR))^(2^d)) with ⟨hm,_⟩ | ⟨hm,_⟩
    . rw[hm];linarith
    . rw[hm];exact (div_le_iff₀ (by positivity)).mp h2
   have hlog_le:Real.log (2/δ₁ δ)<=Real.log 4+(2:RR)^d*Real.log (p:RR) +
     (2:RR)^d*Real.log (max 1 δ⁻¹):=by
    have hbase_pos:(0:RR) < (p:RR)*max 1 δ⁻¹ :=
     mul_pos hp_pos (lt_of_lt_of_le (by norm_num) (le_max_left 1 δ⁻¹))
    calc
     Real.log (2/δ₁ δ)
      <= Real.log (4*((p:RR)*max 1 δ⁻¹)^(2^d)):=log_le_log (by positivity) h2div_le
     _ =Real.log 4+Real.log (((p:RR)*max 1 δ⁻¹)^(2^d)) :=log_mul (by norm_num) (pow_pos hbase_pos _).ne'
     _ =Real.log 4+((2^d:NN):RR)*Real.log ((p:RR)*max 1 δ⁻¹):=by rw[log_pow]
     _ =Real.log 4+(2:RR)^d*(Real.log (p:RR)+Real.log (max 1 δ⁻¹)):=by
       push_cast;rw[log_mul hp_pos.ne' (lt_of_lt_of_le (by norm_num) (le_max_left 1 δ⁻¹)).ne']
     _ =Real.log 4+(2:RR)^d*Real.log (p:RR)+(2:RR)^d*Real.log (max 1 δ⁻¹):=by ring
   have hlog_le2:Real.log (2/δ₁ δ) <=
     (Real.log 4+(2:RR)^d*Real.log (p:RR)+(2:RR)^d)*L_inv:=by
    have h1:0<=Real.log 4+(2:RR)^d*Real.log (p:RR):=by
     have:0<=Real.log 4:=log_nonneg (by norm_num)
     have:0<=Real.log (p:RR):=log_nonneg (by exact_mod_cast hp.one_lt.le)
     positivity
    have h2:0<=Real.log (max 1 δ⁻¹):=log_nonneg (le_max_left 1 δ⁻¹)
    have h2d_nn:(0:RR)<=(2:RR)^d:=by positivity
    dsimp[L_inv];nlinarith [hlog_le,h1,h2,h2d_nn]
   dsimp[B_log];rw[div_mul_eq_mul_div];exact div_le_div_of_nonneg_right hlog_le2 hlog2_pos.le
  have hfl_le:(Nat.floor (C*(lB 2 (2/δ₁ δ))^e):RR)<=C*B_log^e*L_inv^e:=by
   calc
    (Nat.floor (C*(lB 2 (2/δ₁ δ))^e):RR)
     <= C*(lB 2 (2/δ₁ δ))^e:=Nat.floor_le (by positivity)
    _ <=C*(B_log*L_inv)^e:=by gcongr
    _ =C*B_log^e*L_inv^e:=by rw[mul_pow];ring
  have h1_le:(1:RR)<=L_inv^e:=one_le_pow₀ hLinv_ge1;dsimp[R,C_out];push_cast;nlinarith [hfl_le,h1_le,pow_nonneg (by positivity:(0:RR)<=2) d]
def HasDerivRankAtMost {p n:NN} (P:MP (Fin n) (ZM p)) (r:NN):Prop :=∃ (s:NN) (_:s<=r) (a:Fin s->Fin n->ZM p)
 (B:(Fin s->ZM p)->ZM p),
 ∀ x:Fin n->ZM p,eval x P=B (λ i=>eval x (z6 (a i) P))
lemma HasDerivRankAtMost.mono {p n:NN} {P:MP (Fin n) (ZM p)} {r₁ r₂:NN}
  (hr:r₁<=r₂) (h:HasDerivRankAtMost P r₁):HasDerivRankAtMost P r₂:=by
 obtain⟨s,hs,a,B,hB⟩:=h
 exact⟨s,hs.trans hr,a,B,hB⟩
lemma HasDerivRankAtMost.toHasRankAtMost {p n d r:NN} {P:MP (Fin n) (ZM p)}
  (hd:0 < d) (hdeg:P.totalDegree<=d) (h:HasDerivRankAtMost P r) :
  HasRankAtMost P d r:=by
 obtain⟨s,hs,a,B,hB⟩:=h;refine⟨s,hs,λ i=>z6 (a i) P,B,λ i=>?_,hB⟩
 by_cases h0:P.totalDegree=0
 .
  dsimp only;rw[z13 _ h0,totalDegree_zero];exact hd
 . exact (z26 (a i) (Nat.pos_of_ne_zero h0)).trans_le hdeg
lemma z27 {p n:NN} :
  ∀ {k:NN} (y:Fin k->Fin n->ZM p) (P:MP (Fin n) (ZM p))
   (x:Fin n->ZM p),
   eval x (z8 y P) =∑ I:Finset (Fin k),((-1:ZM p)^(k-I.card))*eval (x+∑ i∈I,y i) P
 | 0,y,P,x=>by
  have hdef:(default:Finset (Fin 0))=∅:=Subsingleton.elim _ _;simp[z8,hdef]
 | k+1,y,P,x=>by
  rw[z8,z46];rw[z27 (λ i=>y i.succ) P (x+y 0),z27 (λ i=>y i.succ) P x]
  let f:Finset (Fin (k+1))->ZM p:=λ I =>
   ((-1:ZM p)^(k+1-I.card))*eval (x+∑ i∈I,y i) P
  have hsplit:∑ I:Finset (Fin (k+1)),f I =
    (∑ I∈FU.filter (λ I:Finset (Fin (k+1))=>(0:Fin (k+1))∈I),f I) +
    (∑ I∈FU.filter (λ I:Finset (Fin (k+1))=>(0:Fin (k+1))∉I),f I):=by
   rw[sum_filter_add_sum_filter_not]
  have h1:∑ I∈FU.filter (λ I:Finset (Fin (k+1))=>(0:Fin (k+1))∈I),f I =
    ∑ J:Finset (Fin k),((-1:ZM p)^(k-J.card))*eval ((x+y 0)+∑ i∈J,y i.succ) P:=by
   refine (Finset.sum_bij (λ (J:Finset (Fin k)) _=>insert 0 (J.image Fin.succ)) ?_ ?_ ?_ ?_).symm
   . intro J _;exact mf.mpr ⟨mu _,mem_insert_self _ _⟩
   .
    intro J₁ _ J₂ _ h;ext i
    have hi:i.succ∈insert 0 (J₁.image Fin.succ)<->i.succ∈insert 0 (J₂.image Fin.succ):=by
     rw[h]
    simp only[mem_insert,Fin.succ_ne_zero,false_or,mi] at hi;constructor
    .
     intro h1;obtain⟨j,hj,heq⟩:=hi.mp ⟨i,h1,rfl⟩;rwa[Fin.succ_injective _ heq] at hj
    .
     intro h2;obtain⟨j,hj,heq⟩:=hi.mpr ⟨i,h2,rfl⟩;rwa[Fin.succ_injective _ heq] at hj
   .
    intro I hI;have h0I:(0:Fin (k+1))∈I:=(mf.mp hI).2;refine⟨(I.erase 0).preimage Fin.succ (Fin.succ_injective k).injOn,mu _,?_⟩;ext a
    refine Fin.cases (by simp[h0I]) (λ i=>?_) a
    simp[Fin.succ_ne_zero]
   .
    intro J _
    have hnot0:(0:Fin (k+1))∉J.image Fin.succ:=by
     simp[Fin.succ_ne_zero]
    have hcard:(insert 0 (J.image Fin.succ)).card=J.card+1:=by
     rw[card_insert_of_notMem hnot0,card_image_of_injective _ (Fin.succ_injective k)]
    have hsum:∑ i∈insert 0 (J.image Fin.succ),y i=y 0+∑ i∈J,y i.succ:=by
     rw[sum_insert hnot0,sum_image (λ _ _ _ _ h=>Fin.succ_injective k h)]
    dsimp[f];rw[hcard,Nat.add_sub_add_right,hsum,add_assoc]
  have h2:∑ I∈FU.filter (λ I:Finset (Fin (k+1))=>(0:Fin (k+1))∉I),f I =
    - ∑ J:Finset (Fin k),((-1:ZM p)^(k-J.card))*eval (x+∑ i∈J,y i.succ) P:=by
   rw[<- sum_neg_distrib];refine (Finset.sum_bij (λ (J:Finset (Fin k)) _=>J.image Fin.succ) ?_ ?_ ?_ ?_).symm
   . intro J _;exact mf.mpr ⟨mu _,by simp[Fin.succ_ne_zero]⟩
   .
    intro J₁ _ J₂ _ h;ext i
    have hi:i.succ∈J₁.image Fin.succ<->i.succ∈J₂.image Fin.succ:=by rw[h]
    simp only[mi] at hi;constructor
    .
     intro h1;obtain⟨j,hj,heq⟩:=hi.mp ⟨i,h1,rfl⟩;rwa[Fin.succ_injective _ heq] at hj
    .
     intro h2;obtain⟨j,hj,heq⟩:=hi.mpr ⟨i,h2,rfl⟩;rwa[Fin.succ_injective _ heq] at hj
   .
    intro I hI;have h0I:(0:Fin (k+1))∉I:=(mf.mp hI).2;refine⟨I.preimage Fin.succ (Fin.succ_injective k).injOn,mu _,?_⟩;ext a
    refine Fin.cases (by simp[h0I]) (λ i=>by simp) a
   .
    intro J _
    have hcard:(J.image Fin.succ).card=J.card :=
     card_image_of_injective _ (Fin.succ_injective k)
    have hle:J.card<=k:=(card_le_univ J).trans (by simp)
    have hsum:∑ i∈J.image Fin.succ,y i=∑ i∈J,y i.succ :=
     sum_image (λ _ _ _ _ h=>Fin.succ_injective k h)
    dsimp[f];rw[hcard,show k+1-J.card=(k-J.card)+1 by omega,pow_succ,hsum];ring
  rw[hsplit,h1,h2];ring
lemma z39 {p n d k:NN} (hdk:d < k)
  (P:MP (Fin n) (ZM p)) (hdeg:P.totalDegree<=d)
  (x:Fin n->ZM p) (y:Fin k->Fin n->ZM p) :
  ∑ I:Finset (Fin k),((-1:ZM p)^I.card)*eval (x+∑ i∈I,y i) P=0:=by
 have h0:eval x (z8 y P)=0:=by
  rw[z23 y (hdeg.trans_lt hdk),map_zero]
 rw[z27] at h0
 have hmul:((-1:ZM p)^k)*∑ I:Finset (Fin k),
   ((-1:ZM p)^(k-I.card))*eval (x+∑ i∈I,y i) P=0:=by
  rw[h0,mul_zero]
 rw[mul_sum] at hmul;rw[<- hmul];refine scg rfl λ I _=>?_;have hle:I.card<=k:=(card_le_univ I).trans (by simp);rw[<- mul_assoc,<- pow_add]
 have heq:k+(k-I.card)=2*(k-I.card)+I.card:=by omega
 rw[heq,pow_add,pow_mul];norm_num
lemma z70 {p n k:NN}
  (P:MP (Fin n) (ZM p)) (hdeg:P.totalDegree < k)
  (x:Fin n->ZM p) (y:Fin k->Fin n->ZM p) :
  eval (x+∑ i:Fin k,y i) P =∑ I∈FU.erase (FU:Finset (Fin k)),((-1:ZM p)^(k-I.card+1))*eval (x+∑ i∈I,y i) P:=by
 have h0:eval x (z8 y P)=0:=by
  rw[z23 y hdeg,map_zero]
 rw[z27,<- add_sum_erase _ _ (mu (FU:Finset (Fin k)))] at h0;simp only[card_univ,card_fin,Nat.sub_self,pow_zero,one_mul] at h0
 have hneg:eval (x+∑ i:Fin k,y i) P =
   - ∑ I∈FU.erase (FU:Finset (Fin k)),((-1:ZM p)^(k-I.card))*eval (x+∑ i∈I,y i) P :=
  eq_neg_of_add_eq_zero_left h0
 rw[hneg,<- sum_neg_distrib];refine scg rfl λ I _=>?_;rw[pow_succ];ring
lemma z129 {p n d:NN}
  (P:MP (Fin n) (ZM p)) (hdeg:P.totalDegree<=d)
  (x:Fin n->ZM p) (y:Fin (d+1)->Fin n->ZM p) (b:ZM p)
  (hconst:∀ I:Finset (Fin (d+1)),I.Nonempty->eval (x+∑ i∈I,y i) P=b) :
  eval x P=b:=by
 have h0:=z39 (lt_succ_self d) P hdeg x y;rw[<- add_sum_erase _ _ (mu (∅:Finset (Fin (d+1))))] at h0;simp only[card_empty,pow_zero,one_mul,sum_empty,add_zero] at h0
 have hsum_b:∑ I∈FU.erase (∅:Finset (Fin (d+1))),
   ((-1:ZM p)^I.card)*eval (x+∑ i∈I,y i) P=-b:=by
  have h1:∑ I∈FU.erase (∅:Finset (Fin (d+1))),
    ((-1:ZM p)^I.card)*eval (x+∑ i∈I,y i) P =
    (∑ I∈FU.erase (∅:Finset (Fin (d+1))),(-1:ZM p)^I.card)*b:=by
   rw[sum_mul];refine scg rfl λ I hI=>?_;have hIne:I.Nonempty:=nonempty_iff_ne_empty.mpr (me.mp hI).1;rw[hconst I hIne]
  have hpow0:∑ I:Finset (Fin (d+1)),(-1:ZM p)^I.card=0:=by
   have hbin:=z39 (p:=p) (n:=n) (d:=d) (lt_succ_self d)
    (mC (1:ZM p)) (by simp) x y
   simpa using hbin
  rw[<- add_sum_erase _ _ (mu (∅:Finset (Fin (d+1))))] at hpow0;simp only[card_empty,pow_zero] at hpow0
  have hsum_m1:∑ I∈FU.erase (∅:Finset (Fin (d+1))),(-1:ZM p)^I.card=-1 :=
   eq_neg_of_add_eq_zero_right hpow0
  rw[h1,hsum_m1];ring
 rw[hsum_b] at h0;exact eq_of_sub_eq_zero (by simpa[sub_eq_add_neg] using h0)
lemma z184 {p n:NN} (hp:p.Prime)
  (P:MP (Fin n) (ZM p)) {δ ε:RR} (hδ:0 < δ) (hε:0 < ε)
  (hbias:letI:NeZero p:=⟨hp.ne_zero⟩;δ<=bias (λ x=>eval x P)) :
  letI:NeZero p:=⟨hp.ne_zero⟩
  let s:NN:=Nat.ceil (((p:RR)^2)/(ε*δ^2))+1
  ∃ (a:Fin s->Fin n->ZM p) (F:(Fin s->ZM p)->ZM p),((FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (z6 (a i) P))≠eval x P)).card:RR) <
    ε*((p:RR)^n):=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;set s:NN:=Nat.ceil (((p:RR)^2)/(ε*δ^2))+1;have hs_pos:0 < s:=Nat.succ_pos _
 have hs_gt:((p:RR)^2)/(ε*δ^2) < (s:RR):=by
  have hle:((p:RR)^2)/(ε*δ^2)<=(Nat.ceil (((p:RR)^2)/(ε*δ^2)):RR) :=
   Nat.le_ceil _
  dsimp[s];push_cast;linarith
 set μ:CC:=(∑ x:Fin n->ZM p,eC p (eval x P))/((p:CC)^n);have hμ_ge:δ<=‖μ‖:=hbias
 have hμ_ne:μ≠0:=by
  intro h0;rw[h0,norm_zero] at hμ_ge;linarith
 have hconj_ne:starRingEnd CC μ≠0:=(map_ne_zero (starRingEnd CC)).mpr hμ_ne
 let Z:(Fin n->ZM p)->(Fin n->ZM p)->CC:=λ x a =>
  eC p (-eval x (z6 a P))/starRingEnd CC μ - eC p (eval x P)
 have hZ_mean:∀ x:Fin n->ZM p,∑ a:Fin n->ZM p,Z x a=0:=by
  intro x;simp only[Z,sum_sub_distrib,<- Finset.sum_div,scs,card_univ,card_pi,ZMod.card,prod_const,card_fin,nsmul_eq_mul]
  have hsum_a:∑ a:Fin n->ZM p,eC p (-eval x (z6 a P)) =
    eC p (eval x P)*(((p:CC)^n)*starRingEnd CC μ):=by
   have hconj_μ:((p:CC)^n)*starRingEnd CC μ =
     ∑ y:Fin n->ZM p,eC p (-eval y P):=by
    dsimp[μ];rw[map_div₀,map_pow,conj_natCast,map_sum];have hp0:((p:CC)^n)≠0:=pow_ne_zero n (ncn.mpr hp.ne_zero);rw[mul_div_cancel₀ _ hp0];refine scg rfl λ y _=>?_;exact (z108 p (eval y P)).symm
   rw[hconj_μ,mul_sum]
   calc
    ∑ a:Fin n->ZM p,eC p (-eval x (z6 a P))
     = ∑ a:Fin n->ZM p,eC p (eval x P)*eC p (-eval (x+a) P):=by
       refine scg rfl λ a _=>?_;rw[z46,<- z37];congr 1;ring
    _ =∑ y:Fin n->ZM p,eC p (eval x P)*eC p (-eval y P) :=sum_comp (Equiv.addLeft x)
        (λ y=>eC p (eval x P)*eC p (-eval y P))
  rw[hsum_a,<- mul_assoc,mul_div_cancel_right₀ _ hconj_ne];push_cast;ring
 have hre_pow:∀ r:RR,((r:CC)^2).re=r^2:=λ r=>by
  rw[<- ofReal_pow,ofReal_re]
 have hZ_var:∀ x:Fin n->ZM p,
   ∑ a:Fin n->ZM p,‖Z x a‖ ^ 2<=((p:RR)^n)/δ^2:=by
  intro x
  have hnorm_sq:∀ a:Fin n->ZM p,
    ‖Z x a‖ ^ 2=(1 / ‖μ‖ ^ 2)-1 - 2*(eC p (-eval x P)*Z x a).re:=by
   intro a;set u:CC:=eC p (-eval x (z6 a P))/starRingEnd CC μ;set v:CC:=eC p (eval x P)
   have hu:‖u‖=1 / ‖μ‖:=by
    dsimp[u];rw[norm_div,z44,Complex.norm_conj]
   have hv:‖v‖=1:=z44 p _
   have hv_conj:starRingEnd CC v=eC p (-eval x P) :=
    (z108 p _).symm
   have hsq:‖u-v‖ ^ 2=‖u‖ ^ 2+‖v‖ ^ 2-2*(starRingEnd CC v*u).re:=by
    have h1:(‖u-v‖ ^ 2:CC)=(u-v)*starRingEnd CC (u-v):=by
     rw[Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
    have h2:(u-v)*starRingEnd CC (u-v) =
      (‖u‖ ^ 2:CC)+(‖v‖ ^ 2:CC)-(starRingEnd CC v*u+starRingEnd CC (starRingEnd CC v*u)):=by
     rw[map_sub,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply]
     have hu2:u*starRingEnd CC u=(‖u‖ ^ 2:CC):=by
      rw[Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
     have hv2:v*starRingEnd CC v=(‖v‖ ^ 2:CC):=by
      rw[Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
     rw[<- hu2,<- hv2];ring
    have h3:(starRingEnd CC v*u+starRingEnd CC (starRingEnd CC v*u)).re =
      2*(starRingEnd CC v*u).re:=by
     rw[Complex.add_re,conj_re];ring
    have hre:=congrArg Complex.re (h1.trans h2);simp only[Complex.sub_re,Complex.add_re,hre_pow] at hre
    have hre3:((starRingEnd CC v*u).re+(starRingEnd CC (starRingEnd CC v*u)).re) =
      2*(starRingEnd CC v*u).re:=by
     rw[conj_re];ring
    linarith
   have h4:(starRingEnd CC v*u).re=(starRingEnd CC v*(u-v)).re+1:=by
    have hvv:starRingEnd CC v*v=1:=by
     rw[mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv];norm_num
    have heq:starRingEnd CC v*u=starRingEnd CC v*(u-v)+1:=by
     rw[mul_sub,hvv];ring
    rw[heq,Complex.add_re,Complex.one_re]
   rw[show Z x a=u-v from rfl,hsq,h4,hu,hv,hv_conj];ring
  simp_rw[hnorm_sq,sum_sub_distrib,<- mul_sum,<- re_sum,<- mul_sum,hZ_mean x,mul_zero,Complex.zero_re,mul_zero,sub_zero,scs,card_univ,card_pi,ZMod.card,prod_const,card_univ,card_fin,nsmul_eq_mul];push_cast
  have hμ_le:1 / ‖μ‖ ^ 2<=1/δ^2:=by
   apply one_div_le_one_div_of_le (sq_pos_of_pos hδ);exact pow_le_pow_left₀ hδ.le hμ_ge 2
  have hpn_nn:(0:RR)<=(p:RR)^n:=by positivity
  have h1:(1 / ‖μ‖ ^ 2-1)<=1/δ^2:=by linarith
  calc
   (p:RR)^n*(1 / ‖μ‖ ^ 2)-(p:RR)^n*1
    = (p:RR)^n*(1 / ‖μ‖ ^ 2-1):=by ring
   _ <=(p:RR)^n*(1/δ^2) :=mul_le_mul_of_nonneg_left h1 hpn_nn
   _ =(p:RR)^n/δ^2:=by ring
 have hindep:∀ x:Fin n->ZM p,
   ∑ a:Fin s->Fin n->ZM p,‖∑ i:Fin s,Z x (a i)‖ ^ 2 =(s:RR)*((p:RR)^n)^(s-1)*∑ b:Fin n->ZM p,‖Z x b‖ ^ 2:=by
  intro x
  have hnorm_expand:∀ a:Fin s->Fin n->ZM p,
    (‖∑ i:Fin s,Z x (a i)‖ ^ 2:CC) =∑ i:Fin s,∑ j:Fin s,Z x (a i)*starRingEnd CC (Z x (a j)):=by
   intro a;rw[<- ofReal_pow,<- Complex.normSq_eq_norm_sq,<- Complex.mul_conj,map_sum,sum_mul];refine scg rfl λ i _=>mul_sum _ _ _
  have hsum_c:∑ a:Fin s->Fin n->ZM p,(‖∑ i:Fin s,Z x (a i)‖ ^ 2:CC) =
    ((s:CC)*((p:CC)^n)^(s-1))*∑ b:Fin n->ZM p,(‖Z x b‖ ^ 2:CC):=by
   simp_rw[hnorm_expand];rw[sum_comm]
   have hterm:∀ i:Fin s,
     ∑ a:Fin s->Fin n->ZM p,∑ j:Fin s,Z x (a i)*starRingEnd CC (Z x (a j)) =(((p:CC)^n)^(s-1))*∑ b:Fin n->ZM p,(‖Z x b‖ ^ 2:CC):=by
    intro i;rw[sum_comm];rw[sum_eq_single i]
    .
     let e:=Equiv.piSplitAt i (λ _:Fin s=>Fin n->ZM p);rw[<- sum_comp e.symm,sum_prod_type]
     have hdiag:∀ b:Fin n->ZM p,∀ rest:{j:Fin s // j≠i}->Fin n->ZM p,
       Z x (e.symm (b,rest) i)*starRingEnd CC (Z x (e.symm (b,rest) i))=(‖Z x b‖ ^ 2:CC):=by
      intro b rest
      have hbi:e.symm (b,rest) i=b:=by simp[e]
      rw[hbi,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
     simp_rw[hdiag,scs,card_univ,card_pi,ZMod.card,prod_const,card_univ,card_subtype_compl,Fintype.card_unique,card_fin,nsmul_eq_mul,<- mul_sum];push_cast;ring
    .
     intro j _ hji;let e:=Equiv.piSplitAt i (λ _:Fin s=>Fin n->ZM p);rw[<- sum_comp e.symm,sum_prod_type_right];refine sum_eq_zero λ rest _=>?_
     have h1:∀ b:Fin n->ZM p,
       Z x (e.symm (b,rest) i)*starRingEnd CC (Z x (e.symm (b,rest) j)) =Z x b*starRingEnd CC (Z x (rest ⟨j,hji⟩)):=by
      intro b
      have hbi:e.symm (b,rest) i=b:=by simp[e]
      have hbj:e.symm (b,rest) j=rest ⟨j,hji⟩:=by
       simp[e,Equiv.piSplitAt,hji]
      rw[hbi,hbj]
     simp_rw[h1,<- sum_mul,hZ_mean x,zero_mul]
    . intro h;exact (h (mu _)).elim
   simp_rw[hterm,scs,card_univ,card_fin,nsmul_eq_mul,mul_assoc]
  have hre:=congrArg Complex.re hsum_c;simp only[re_sum,hre_pow] at hre
  have hrhs:(((s:CC)*((p:CC)^n)^(s-1))*∑ b:Fin n->ZM p,(‖Z x b‖ ^ 2:CC)).re =
    (s:RR)*((p:RR)^n)^(s-1)*∑ b:Fin n->ZM p,‖Z x b‖ ^ 2:=by
   have hcast:((s:CC)*((p:CC)^n)^(s-1))*∑ b:Fin n->ZM p,(‖Z x b‖ ^ 2:CC) =
     Complex.ofReal ((s:RR)*((p:RR)^n)^(s-1)*∑ b:Fin n->ZM p,‖Z x b‖ ^ 2):=by
    push_cast;rfl
   rw[hcast,ofReal_re]
  rw[hre,hrhs]
 let est:(Fin s->ZM p)->CC:=λ v =>
  ((∑ i:Fin s,eC p (-(v i)))/(s:CC))/starRingEnd CC μ
 let F:(Fin s->ZM p)->ZM p:=λ v =>
  if h:∃ c:ZM p,‖est v-eC p c‖ < 1/(p:RR) then Classical.choose h else 0
 have hF_exact:∀ (x:Fin n->ZM p) (a:Fin s->Fin n->ZM p),
   ‖(∑ i:Fin s,Z x (a i))/(s:CC)‖ < 1/(p:RR) ->
   F (λ i=>eval x (z6 (a i) P))=eval x P:=by
  intro x a hlt
  have hest:est (λ i=>eval x (z6 (a i) P))-eC p (eval x P) =
    (∑ i:Fin s,Z x (a i))/(s:CC):=by
   have hs0:(s:CC)≠0:=ncn.mpr hs_pos.ne';simp only[est,Z,sum_sub_distrib,<- Finset.sum_div,scs,card_univ,card_fin,nsmul_eq_mul]
   field_simp[hs0,hconj_ne]
  have hex:∃ c:ZM p,‖est (λ i=>eval x (z6 (a i) P))-eC p c‖ <
    1/(p:RR):=⟨eval x P,by rwa[hest]⟩
  dsimp only[F];rw[dif_pos hex];set c:=Classical.choose hex
  have hc:‖est (λ i=>eval x (z6 (a i) P))-eC p c‖ < 1/(p:RR) :=
   Classical.choose_spec hex
  by_contra hne
  have hsep:=z179 hne
  have htri:‖eC p c-eC p (eval x P)‖ <=
    ‖eC p c-est (λ i=>eval x (z6 (a i) P))‖ +
    ‖est (λ i=>eval x (z6 (a i) P))-eC p (eval x P)‖ :=
   norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw[norm_sub_rev (eC p c) (est _),hest] at htri;linarith [show (2:RR)/(p:RR)=1/(p:RR)+1/(p:RR) by ring]
 have hp_pos_r:(0:RR) < (p:RR):=ncp.mpr hp.pos
 have hbad_sum:∑ a:Fin s->Fin n->ZM p,
   ((FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (z6 (a i) P))≠eval x P)).card:RR) <
   ((p:RR)^n)^s*(ε*((p:RR)^n)):=by
  have hbound_a:∑ a:Fin s->Fin n->ZM p,
    ((FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (z6 (a i) P))≠eval x P)).card:RR) <=
    ((p:RR)^2/(s:RR)^2) *∑ x:Fin n->ZM p,∑ a:Fin s->Fin n->ZM p,‖∑ i:Fin s,Z x (a i)‖ ^ 2:=by
   have hcard_le:∀ a:Fin s->Fin n->ZM p,
     ((FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (z6 (a i) P))≠eval x P)).card:RR) <=
     ∑ x:Fin n->ZM p,((p:RR)^2/(s:RR)^2)*‖∑ i:Fin s,Z x (a i)‖ ^ 2:=by
    intro a;rw[card_filter,Nat.cast_sum];refine sum_le_sum λ x _=>?_
    split_ifs with hne
    .
     push_cast
     have hge:1/(p:RR)<=‖(∑ i:Fin s,Z x (a i))/(s:CC)‖:=by
      by_contra hlt;push Not at hlt;exact hne (hF_exact x a hlt)
     rw[norm_div,norm_natCast] at hge;have hsq:=pow_le_pow_left₀ (by positivity) hge 2;rw[div_pow,div_pow,one_pow] at hsq
     have hp2:(0:RR) < (p:RR)^2:=by positivity
     have hs2:(0:RR) < (s:RR)^2:=by positivity
     have:=(div_le_div_iff₀ hp2 hs2).mp hsq
     rw[div_mul_eq_mul_div,le_div_iff₀ hs2];linarith
    . push_cast;positivity
   calc
    _ <=∑ a:Fin s->Fin n->ZM p,∑ x:Fin n->ZM p,((p:RR)^2/(s:RR)^2)*‖∑ i:Fin s,Z x (a i)‖ ^ 2 :=sum_le_sum λ a _=>hcard_le a
    _ =∑ x:Fin n->ZM p,∑ a:Fin s->Fin n->ZM p,((p:RR)^2/(s:RR)^2)*‖∑ i:Fin s,Z x (a i)‖ ^ 2:=sum_comm
    _ =_:=by simp_rw[<- mul_sum]
  have hvar_tot:∑ x:Fin n->ZM p,∑ a:Fin s->Fin n->ZM p,‖∑ i:Fin s,Z x (a i)‖ ^ 2 <=
    (s:RR)*(((p:RR)^n)^s)*((p:RR)^n)/δ^2:=by
   simp_rw[hindep]
   calc
    ∑ x:Fin n->ZM p,(s:RR)*((p:RR)^n)^(s-1)*∑ b:Fin n->ZM p,‖Z x b‖ ^ 2
     <= ∑ _x:Fin n->ZM p,(s:RR)*((p:RR)^n)^(s-1)*(((p:RR)^n)/δ^2) :=sum_le_sum λ x _=>mul_le_mul_of_nonneg_left (hZ_var x) (by positivity)
    _ =((p:RR)^n)*((s:RR)*((p:RR)^n)^(s-1)*(((p:RR)^n)/δ^2)):=by
      rw[scs,card_univ,card_pi,ZMod.card,prod_const,card_univ,card_fin,nsmul_eq_mul];push_cast;rfl
    _ =(s:RR)*(((p:RR)^n)^(s-1+1))*((p:RR)^n)/δ^2:=by
      rw[pow_succ];ring
    _ =(s:RR)*(((p:RR)^n)^s)*((p:RR)^n)/δ^2:=by
      rw[Nat.sub_add_cancel hs_pos]
  have hs_pos_r:(0:RR) < (s:RR):=ncp.mpr hs_pos
  have hfinal:((p:RR)^2/(s:RR)^2) *
    ((s:RR)*(((p:RR)^n)^s)*((p:RR)^n)/δ^2) <
    ((p:RR)^n)^s*(ε*((p:RR)^n)):=by
   have hratio:((p:RR)^2)/((s:RR)*δ^2) < ε:=by
    have h1:((p:RR)^2)/(ε*δ^2) < (s:RR):=hs_gt;have h2:(p:RR)^2 < (s:RR)*(ε*δ^2):=(div_lt_iff₀ (by positivity)).mp h1;exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
   have heq:((p:RR)^2/(s:RR)^2) *
     ((s:RR)*(((p:RR)^n)^s)*((p:RR)^n)/δ^2) =
     (((p:RR)^2)/((s:RR)*δ^2))*((((p:RR)^n)^s)*((p:RR)^n)):=by
    field_simp[hs_pos_r.ne',hδ.ne']
   rw[heq]
   have hpos:(0:RR) < (((p:RR)^n)^s)*((p:RR)^n):=by positivity
   nlinarith [hratio,hpos]
  exact lt_of_le_of_lt (hbound_a.trans (mul_le_mul_of_nonneg_left hvar_tot (by positivity))) hfinal
 by_contra hall
 dsimp only at hall;push Not at hall
 have hge:((p:RR)^n)^s*(ε*((p:RR)^n)) <=
   ∑ a:Fin s->Fin n->ZM p,((FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (z6 (a i) P))≠eval x P)).card:RR):=by
  calc
   ((p:RR)^n)^s*(ε*((p:RR)^n))
    = ∑ _a:Fin s->Fin n->ZM p,(ε*((p:RR)^n)):=by
      rw[scs,card_univ,card_pi,prod_const,card_univ,card_fin,card_pi,ZMod.card,prod_const,card_univ,card_fin,nsmul_eq_mul];push_cast;rfl
   _ <=_:=sum_le_sum λ a _=>hall a F
 linarith
inductive IID {p n:NN} (S:Set (MP (Fin n) (ZM p))) :
  NN->MP (Fin n) (ZM p)->Prop
 | base {q}:q∈S->IID S 0 q
 | step_keep {C q}:IID S C q->IID S (C+1) q
 | step_deriv {C q} (a:Fin n->ZM p):IID S C q->IID S (C+1) (z6 a q)
lemma IID.mono {p n:NN} {S:Set (MP (Fin n) (ZM p))} {C₁ C₂:NN}
  (hC:C₁<=C₂) {q:MP (Fin n) (ZM p)} (hq:IID S C₁ q) :
  IID S C₂ q:=by
 induction hC with
 | refl=>exact hq
 | step _ ih=>exact .step_keep ih
lemma z35 {p n:NN} (P:MP (Fin n) (ZM p)) :
  ∀ (C:NN) {q:MP (Fin n) (ZM p)},IID {f | ∃ a,f=z6 a P} C q ->∃ (m:NN) (c:Fin m->ZM p) (a:Fin m->Fin n->ZM p),m<=3^C/\∀ x:Fin n->ZM p,eval x q=∑ i:Fin m,c i*eval x (z6 (a i) P)
 | 0,_,.base ⟨a₀,rfl⟩ =>
  ⟨1,λ _=>1,λ _=>a₀,le_rfl,λ x=>by simp⟩
 | C+1,q,.step_keep hq=>by
  obtain⟨m,c,a,hm,heq⟩:=z35 P C hq
  exact⟨m,c,a,hm.trans (pow_le_pow_right (by norm_num) (Nat.le_succ C)),heq⟩
 | C+1,_,.step_deriv b hq=>by
  obtain⟨m,c,a,hm,heq⟩:=z35 P C hq
  let c':Fin (3*m)->ZM p:=λ idx =>
   let q3:=idx.val/m
   let r3:Fin m:=⟨idx.val % m,Nat.mod_lt _ (by
    by_contra hm0;push Not at hm0;have:=idx.isLt;omega)⟩
   if q3=0 then c r3 else -c r3
  let a':Fin (3*m)->Fin n->ZM p:=λ idx =>
   let q3:=idx.val/m
   let r3:Fin m:=⟨idx.val % m,Nat.mod_lt _ (by
    by_contra hm0;push Not at hm0;have:=idx.isLt;omega)⟩
   if q3=0 then a r3+b else if q3=1 then a r3 else b
  refine⟨3*m,c',a',by rw[pow_succ'];exact mul_le_mul_left 3 hm,λ x=>?_⟩;rw[z46,heq (x+b),heq x]
  have hsplit_3:∀ f:Fin (3*m)->ZM p,
    ∑ idx:Fin (3*m),f idx =∑ i:Fin m,(f ⟨i.val,by omega⟩+f ⟨m+i.val,by omega⟩+f ⟨2*m+i.val,by omega⟩):=by
   intro f;let e:Fin 3 × Fin m ≃ Fin (3*m):=finProdFinEquiv;rw[<- sum_comp e,sum_prod_type_right];refine scg rfl λ i _=>?_;rw[Fin.sum_univ_three];simp only[e,finProdFinEquiv,Equiv.coe_fn_mk,Fin.val_zero,Fin.val_one,Fin.val_two];exact congrArg₂ (·+·)
    (congrArg₂ (·+·) (congrArg f (Fin.ext (by dsimp only;omega))) (congrArg f (Fin.ext (by dsimp only;omega))))
    (congrArg f (Fin.ext (by dsimp only;omega)))
  rw[hsplit_3,<- sum_sub_distrib];refine scg rfl λ i _=>?_;have hm_pos:0 < m:=Nat.pos_of_ne_zero (by intro h0;subst h0;exact Fin.elim0 i);have hd0:i.val/m=0:=Nat.div_eq_of_lt i.isLt;have hr0:i.val % m=i.val:=Nat.mod_eq_of_lt i.isLt
  have hd1:(m+i.val)/m=1:=by
   rw[Nat.add_div_left _ hm_pos,hd0]
  have hr1:(m+i.val) % m=i.val:=by
   rw[Nat.add_mod_left,hr0]
  have hd2:(2*m+i.val)/m=2:=by
   rw[show 2*m+i.val=i.val+m*2 by ring,Nat.add_mul_div_left _ _ hm_pos,hd0]
  have hr2:(2*m+i.val) % m=i.val:=by
   rw[show 2*m+i.val=i.val+m*2 by ring,Nat.add_mul_mod_self_left,hr0]
  dsimp only[c',a'];simp only[hd0,hr0,hd1,hr1,hd2,hr2,↓reduceIte,show (1:NN)≠0 by decide,show (2:NN)≠0 by decide,show (2:NN)≠1 by decide,Fin.eta];simp only[z46]
  have hadd:x+(a i+b)=x+b+a i:=by abel
  rw[hadd];ring
def z227 (c₁ d₁ i₁ c₂ d₂ i₂:NN):Prop :=c₁ < c₂\/(c₁=c₂/\(d₁ < d₂\/(d₁=d₂/\i₁ < i₂)))
def z24 {p n m:NN}
  (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN):Prop :=
 (∀ i:Fin m,Δ i<=(g i).totalDegree) /\
 ∀ (r:NN) (i:Fin m) (I:Finset (Fin r)),¬ (1<=Δ i/\I.card<=Δ i) ->∀ (x₁ x₂:Fin n->ZM p) (y₁ y₂:Fin r->Fin n->ZM p),(∀ (j:Fin m) (J:Finset (Fin r)),J⊆I ->z227 J.card (g j).totalDegree j.val I.card (g i).totalDegree i.val ->eval (x₁+∑ u∈J,y₁ u) (g j) =eval (x₂+∑ u∈J,y₂ u) (g j)) ->eval (x₁+∑ u∈I,y₁ u) (g i) =eval (x₂+∑ u∈I,y₂ u) (g i)
lemma z67 {p n m:NN}
  {g:Fin m->MP (Fin n) (ZM p)} {Δ:Fin m->NN}
  (hpre:z24 g Δ)
  {r:NN} (x₁ x₂:Fin n->ZM p) (y₁ y₂:Fin r->Fin n->ZM p)
  (I₀:Finset (Fin r))
  (hbasic:∀ (j:Fin m) (J:Finset (Fin r)),J⊆I₀->1<=Δ j->J.card<=Δ j ->eval (x₁+∑ u∈J,y₁ u) (g j) =eval (x₂+∑ u∈J,y₂ u) (g j)) :
  ∀ (i:Fin m) (I:Finset (Fin r)),I⊆I₀ ->eval (x₁+∑ u∈I,y₁ u) (g i) =eval (x₂+∑ u∈I,y₂ u) (g i):=by
 suffices h:∀ (c:NN) (d:NN) (idx:NN) (i:Fin m) (I:Finset (Fin r)),I.card=c->(g i).totalDegree=d->i.val=idx->I⊆I₀ ->eval (x₁+∑ u∈I,y₁ u) (g i) =eval (x₂+∑ u∈I,y₂ u) (g i) by
  intro i I hI;exact h I.card (g i).totalDegree i.val i I rfl rfl rfl hI
 intro c
 induction c using Nat.strong_induction_on with
 | h c ihc =>
  intro d
  induction d using Nat.strong_induction_on with
  | h d ihd =>
   intro idx
   induction idx using Nat.strong_induction_on with
   | h idx ihidx =>
    intro i I hc hd hidx hI₀
    by_cases hbas:1<=Δ i/\I.card<=Δ i
    . exact hbasic i I hI₀ hbas.1 hbas.2
    .
     refine hpre.2 r i I hbas x₁ x₂ y₁ y₂ λ j J hJI hlt=>?_
     rcases hlt with hlt_c | ⟨heq_c,hlt_d | ⟨heq_d,hlt_idx⟩⟩
     . exact ihc J.card (hc ▸ hlt_c) (g j).totalDegree j.val j J rfl rfl rfl (hJI.trans hI₀)
     . exact ihd (g j).totalDegree (hd ▸ hlt_d) j.val j J (heq_c.trans hc) rfl rfl (hJI.trans hI₀)
     . exact ihidx j.val (hidx ▸ hlt_idx) j J (heq_c.trans hc) (heq_d.trans hd) rfl (hJI.trans hI₀)
def z100 {p n m:NN}
  (Γ:NN->NN) (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN):Prop :=
 ∃ (r:NN) (α:Fin m->Finset (Fin r)->ZM p)
  (l:NN) (_:l<=Γ m)
  (h:Fin l->MP (Fin n) (ZM p))
  (Jh:Fin l->Finset (Fin r))
  (H:(Fin l->ZM p)->ZM p),
  (∀ i I,α i I≠0->1<=Δ i/\I.card<=Δ i) /\
  (∃ i I,α i I≠0) /\
  (∀ t:Fin l,∃ (i:Fin m) (_:∃ I,α i I≠0) (a:Fin n->ZM p),h t=z6 a (g i)) /\
  ∀ (x:Fin n->ZM p) (y:Fin r->Fin n->ZM p),∑ i:Fin m,∑ I:Finset (Fin r),α i I*eval (x+∑ u∈I,y u) (g i) =H (λ t=>eval (x+∑ u∈Jh t,y u) (h t))
def z15 {p n m:NN}
  (Γ:NN->NN) (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN):Prop :=
 z24 g Δ/\¬ z100 Γ g Δ
lemma z157 {p n:NN} (q:MP (Fin n) (ZM p))
  {r:NN} (I:Finset (Fin r))
  (hcond:¬ (1<=q.totalDegree/\I.card<=q.totalDegree))
  (x₁ x₂:Fin n->ZM p) (y₁ y₂:Fin r->Fin n->ZM p)
  (hprev:∀ J:Finset (Fin r),J⊆I->J.card < I.card ->eval (x₁+∑ u∈J,y₁ u) q=eval (x₂+∑ u∈J,y₂ u) q) :
  eval (x₁+∑ u∈I,y₁ u) q=eval (x₂+∑ u∈I,y₂ u) q:=by
 by_cases h0:q.totalDegree=0
 . rw[totalDegree_eq_zero_iff_eq_C.mp h0];simp
 .
  have hlt:q.totalDegree < I.card:=by omega
  let e:Fin I.card ≃ ↥I:=(equivFinOfCardEq (card_coe I)).symm
  have hsum_eq:∀ y:Fin r->Fin n->ZM p,∑ u∈I,y u=∑ k:Fin I.card,y (e k).val:=λ y=>by
   rw[<- sum_attach I y];exact (sum_comp e (λ x:↥I=>y x.val)).symm
  rw[hsum_eq y₁,hsum_eq y₂,z70 q hlt x₁ _,z70 q hlt x₂ _];refine scg rfl λ K hK=>?_;congr 1;let J:Finset (Fin r):=K.image (λ k=>(e k).val)
  have hJI:J⊆I:=λ u hu=>by
   obtain⟨k,_,rfl⟩:=mi.mp hu;exact (e k).property
  have hJcard:J.card=K.card:=card_image_of_injective K (Subtype.val_injective.comp e.injective)
  have hKlt:K.card < I.card:=by
   have hne:K≠FU:=(me.mp hK).1;have hle:K.card<=I.card:=(card_le_univ K).trans (by simp)
   by_contra hge
   have heq:K.card=FC (Fin I.card):=by rw[card_fin];omega
   exact hne (Finset.eq_univ_of_card K heq)
  have hsumJ:∀ y:Fin r->Fin n->ZM p,∑ k∈K,y (e k).val=∑ u∈J,y u:=λ y =>
   (sum_image (λ a _ b _ h=>e.injective (Subtype.ext h))).symm
  rw[hsumJ y₁,hsumJ y₂];exact hprev J hJI (hJcard ▸ hKlt)
lemma z127 {p n s:NN} (F:Fin s->MP (Fin n) (ZM p)) :
  z24 F (λ i=>(F i).totalDegree) :=
 ⟨λ _=>le_rfl,λ _ i I hcond x₁ x₂ y₁ y₂ hprev =>z157 (F i) I hcond x₁ x₂ y₁ y₂ λ J hJI hlt =>hprev i J hJI (Or.inl hlt)⟩
lemma z205 {p n m d_max C:NN} (hp:p.Prime)
  {Γ:NN->NN} {S:Set (MP (Fin n) (ZM p))}
  {g:Fin m->MP (Fin n) (ZM p)} {Δ:Fin m->NN}
  (hpre:z24 g Δ)
  (hdeg:∀ i,(g i).totalDegree<=d_max)
  (hder:∀ i,IID S C (g i))
  (hviol:z100 Γ g Δ) :
  ∃ (l:NN) (_:l<=Γ m)
   (g':Fin (m+l)->MP (Fin n) (ZM p))
   (Δ':Fin (m+l)->NN)
   (k_max:NN) (_:k_max<=d_max),
   (∀ i:Fin m,g' ⟨i.val,by omega⟩=g i) /\
   z24 g' Δ' /\
   (∀ i,(g' i).totalDegree<=d_max) /\
   (∀ i,IID S (C+1) (g' i)) /\
   (∑ i∈FU.filter (λ i:Fin (m+l)=>(g' i).totalDegree=k_max),Δ' i < ∑ i∈FU.filter (λ i:Fin m=>(g i).totalDegree=k_max),Δ i) /\
   (∀ k:NN,k_max < k ->∑ i∈FU.filter (λ i:Fin (m+l)=>(g' i).totalDegree=k),Δ' i =∑ i∈FU.filter (λ i:Fin m=>(g i).totalDegree=k),Δ i):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨r,α,l,hl_le,h,Jh,H,hα_bas,hα_ne,hh_der,hid⟩:=hviol;let G':Finset (Fin m):=FU.filter (λ i=>∃ I,α i I≠0)
 have hG'_ne:G'.Nonempty:=by
  obtain⟨i,I,hne⟩:=hα_ne;exact⟨i,mf.mpr ⟨mu _,I,hne⟩⟩
 let k_max:NN:=G'.sup (λ i=>(g i).totalDegree);let G_top:Finset (Fin m):=G'.filter (λ i=>(g i).totalDegree=k_max)
 have hG_top_ne:G_top.Nonempty:=by
  obtain⟨i,hiG',hi_eq⟩:=Finset.exists_mem_eq_sup G' hG'_ne (λ i=>(g i).totalDegree)
  exact⟨i,mf.mpr ⟨hiG',hi_eq.symm⟩⟩
 obtain⟨i₀,hi₀_top,hi₀_max⟩:=exists_max_image G_top (λ i=>i.val) hG_top_ne;have hi₀_G':i₀∈G':=(mf.mp hi₀_top).1;have hi₀_deg:(g i₀).totalDegree=k_max:=(mf.mp hi₀_top).2;have hk_max_le:k_max<=d_max:=hi₀_deg ▸ hdeg i₀
 have hG'_lt:∀ j∈G',j≠i₀ ->
   (g j).totalDegree < k_max\/((g j).totalDegree=k_max/\j.val < i₀.val):=by
  intro j hj hne;have hle:(g j).totalDegree<=k_max:=le_sup (f:=λ i=>(g i).totalDegree) hj
  rcases lt_or_eq_of_le hle with hlt | heq
  . exact Or.inl hlt
  .
   refine Or.inr ⟨heq,?_⟩;have hj_top:j∈G_top:=mf.mpr ⟨hj,heq⟩;have hval_le:=hi₀_max j hj_top;exact lt_of_le_of_ne hval_le (λ h=>hne (Fin.ext h))
 let S_I0:Finset (Finset (Fin r)):=FU.filter (λ I=>α i₀ I≠0)
 have hS_I0_ne:S_I0.Nonempty:=by
  obtain⟨I,hI⟩:=(mf.mp hi₀_G').2
  exact⟨I,mf.mpr ⟨mu _,hI⟩⟩
 obtain⟨I₀,hI₀_mem,hI₀_max⟩:=exists_max_image S_I0 Finset.card hS_I0_ne;have hα_i₀I₀:α i₀ I₀≠0:=(mf.mp hI₀_mem).2;have hI₀_bas:=hα_bas i₀ I₀ hα_i₀I₀;have hΔ_i₀_pos:1<=Δ i₀:=hI₀_bas.1
 have hk_max_pos:1<=k_max:=by
  have:=hpre.1 i₀;omega
 have hh_deg_lt:∀ t:Fin l,(h t).totalDegree < k_max:=by
  intro t;obtain⟨j,hj_ex,a,hht⟩:=hh_der t;have hjG':j∈G':=mf.mpr ⟨mu _,hj_ex⟩;have hj_le:(g j).totalDegree<=k_max:=le_sup (f:=λ i=>(g i).totalDegree) hjG';rw[hht]
  by_cases h0:(g j).totalDegree=0
  . rw[z13 _ h0,totalDegree_zero];omega
  . exact (z26 a (Nat.pos_of_ne_zero h0)).trans_le hj_le
 let g':Fin (m+l)->MP (Fin n) (ZM p):=λ i =>
  if hlt:i.val < m then g ⟨i.val,hlt⟩ else h ⟨i.val-m,by omega⟩
 let Δ_new_i₀:NN:=if I₀.card<=1 then 0 else I₀.card-1
 have hΔ_lt:Δ_new_i₀ < Δ i₀:=by dsimp[Δ_new_i₀];split_ifs <;> omega
 let Δ':Fin (m+l)->NN:=λ i =>
  if hlt:i.val < m then
   if ⟨i.val,hlt⟩=i₀ then Δ_new_i₀ else Δ ⟨i.val,hlt⟩
  else (h ⟨i.val-m,by omega⟩).totalDegree
 refine⟨l,hl_le,g',Δ',k_max,hk_max_le,?_,?_,?_,?_,?_,?_⟩
 . intro i;simp[g',i.isLt]
 .
  refine⟨?_,?_⟩
  .
   intro i;dsimp[g',Δ']
   split_ifs with hlt heq
   . rw[heq];exact hΔ_lt.le.trans (hpre.1 i₀)
   . exact hpre.1 ⟨i.val,hlt⟩
   . exact le_rfl
  .
   intro r' i I hnot_bas x₁ x₂ y₁ y₂ hprev
   by_cases hi_lt:i.val < m
   .
    set i_old:Fin m:=⟨i.val,hi_lt⟩
    have hgi_eq:g' i=g i_old:=by simp[g',hi_lt,i_old]
    by_cases hi_eq:i_old=i₀
    .
     subst hi_eq
     by_cases hI_big:Δ i_old < I.card
     .
      rw[hgi_eq];refine hpre.2 r' i_old I (λ h=>by omega) x₁ x₂ y₁ y₂ λ j J hJI hlt=>?_
      have:=hprev ⟨j.val,by omega⟩ J hJI (by simpa[g',j.isLt,hgi_eq] using hlt)
      simpa[g',j.isLt] using this
     .
      have hI_ge_or:I₀.card<=1\/I₀.card<=I.card:=by
       have hΔ'i:Δ' i=Δ_new_i₀:=by simp[Δ',hi_lt,i_old]
       rw[hΔ'i] at hnot_bas;dsimp[Δ_new_i₀] at hnot_bas
       split_ifs at hnot_bas with h1
       . exact Or.inl h1
       . exact Or.inr (by omega)
      have hsolve:∀ (X₁ X₂:Fin n->ZM p) (Y₁ Y₂:Fin r->Fin n->ZM p),
        (∀ (j:Fin m) (J:Finset (Fin r)),α j J≠0->¬ (j=i_old/\J=I₀) ->eval (X₁+∑ u∈J,Y₁ u) (g j) =eval (X₂+∑ u∈J,Y₂ u) (g j)) ->
        (∀ t:Fin l,eval (X₁+∑ u∈Jh t,Y₁ u) (h t) =eval (X₂+∑ u∈Jh t,Y₂ u) (h t)) ->
        eval (X₁+∑ u∈I₀,Y₁ u) (g i_old) =
        eval (X₂+∑ u∈I₀,Y₂ u) (g i_old):=by
       intro X₁ X₂ Y₁ Y₂ hg_eq hh_eq;have h1:=hid X₁ Y₁;have h2:=hid X₂ Y₂
       have hH_eq:H (λ t=>eval (X₁+∑ u∈Jh t,Y₁ u) (h t)) =
         H (λ t=>eval (X₂+∑ u∈Jh t,Y₂ u) (h t)) :=
        congrArg H (funext hh_eq)
       have hsum_eq:∑ j:Fin m,∑ J:Finset (Fin r),α j J*eval (X₁+∑ u∈J,Y₁ u) (g j) =
         ∑ j:Fin m,∑ J:Finset (Fin r),α j J*eval (X₂+∑ u∈J,Y₂ u) (g j) :=
        h1.trans (hH_eq.trans h2.symm)
       rw[<- add_sum_erase _ _ (mu i_old),<- add_sum_erase _ _ (mu i_old)] at hsum_eq
       have hother_j:∑ j∈FU.erase i_old,∑ J:Finset (Fin r),
          α j J*eval (X₁+∑ u∈J,Y₁ u) (g j) =
         ∑ j∈FU.erase i_old,∑ J:Finset (Fin r),α j J*eval (X₂+∑ u∈J,Y₂ u) (g j):=by
        refine scg rfl λ j hj=>scg rfl λ J _=>?_
        by_cases h0:α j J=0
        . simp[h0]
        . rw[hg_eq j J h0 (λ h=>(me.mp hj).1 h.1)]
       rw[hother_j] at hsum_eq;have hi_sum:=add_right_cancel hsum_eq;rw[<- add_sum_erase _ _ (mu I₀),<- add_sum_erase _ _ (mu I₀)] at hi_sum
       have hother_J:∑ J∈FU.erase I₀,α i_old J*eval (X₁+∑ u∈J,Y₁ u) (g i_old) =
         ∑ J∈FU.erase I₀,α i_old J*eval (X₂+∑ u∈J,Y₂ u) (g i_old):=by
        refine scg rfl λ J hJ=>?_
        by_cases h0:α i_old J=0
        . simp[h0]
        . rw[hg_eq i_old J h0 (λ h=>(me.mp hJ).1 h.2)]
       rw[hother_J] at hi_sum;exact mul_left_cancel₀ hα_i₀I₀ (add_right_cancel hi_sum)
      rw[hgi_eq]
      rcases hI_ge_or with hle1 | hI0_le_I
      .
       by_cases hI0_empty:I₀=∅
       .
        have hres:=hsolve (x₁+∑ u∈I,y₁ u) (x₂+∑ u∈I,y₂ u) (λ _=>0) (λ _=>0)
         (λ j J hα hnot=>by
          simp only[sum_const_zero,add_zero];have hjG':j∈G':=mf.mpr ⟨mu _,J,hα⟩
          have hj_ne:j≠i_old:=by
           intro heq;subst heq;have hJcard:J.card<=I₀.card:=hI₀_max J (mf.mpr ⟨mu _,hα⟩);rw[hI0_empty,card_empty,Nat.le_zero,Finset.card_eq_zero] at hJcard;exact hnot ⟨rfl,hJcard.trans hI0_empty.symm⟩
          have hlt_j:z227 I.card (g' ⟨j.val,by omega⟩).totalDegree j.val
            I.card (g' i).totalDegree i.val:=by
           rw[hgi_eq];simp only[g',j.isLt,↓reduceDIte,hi₀_deg];exact Or.inr ⟨rfl,hG'_lt j hjG' hj_ne⟩
          simpa[g',j.isLt] using hprev ⟨j.val,by omega⟩ I (Finset.Subset.refl I) hlt_j)
         (λ t=>by
          simp only[sum_const_zero,add_zero];have hlt_t:z227 I.card (g' ⟨m+t.val,by omega⟩).totalDegree (m+t.val)
            I.card (g' i).totalDegree i.val:=by
           rw[hgi_eq,hi₀_deg]
           have hnotm:¬ (m+t.val < m):=by omega
           have hsub:m+t.val-m=t.val:=Nat.add_sub_cancel_left _ _;simp only[g',hnotm,↓reduceDIte,hsub];exact Or.inr ⟨rfl,Or.inl (hh_deg_lt t)⟩
          have heq_t:=hprev ⟨m+t.val,by omega⟩ I (Finset.Subset.refl I) hlt_t
          have hnotm:¬ (m+t.val < m):=by omega
          have hsub:m+t.val-m=t.val:=Nat.add_sub_cancel_left _ _
          simpa[g',hnotm,hsub] using heq_t)
        simpa[hI0_empty] using hres
       .
        have hI0_card1:I₀.card=1:=by
         have hpos:0 < I₀.card:=cp.mpr (nonempty_iff_ne_empty.mpr hI0_empty);omega
        obtain⟨u₀,hu₀⟩:=Finset.card_eq_one.mp hI0_card1;let Y₁:Fin r->Fin n->ZM p:=λ u=>if u=u₀ then x₁+∑ v∈I,y₁ v else 0;let Y₂:Fin r->Fin n->ZM p:=λ u=>if u=u₀ then x₂+∑ v∈I,y₂ v else 0
        have hsumY:∀ (x:Fin n->ZM p) (y:Fin r'->Fin n->ZM p) (J:Finset (Fin r)),
          (0:Fin n->ZM p)+∑ u∈J,(if u=u₀ then x+∑ v∈I,y v else 0) =if u₀∈J then x+∑ v∈I,y v else 0:=λ x y J=>by
         rw[zero_add,Finset.sum_ite_eq']
        have hres:=hsolve 0 0 Y₁ Y₂
         (λ j J hα hnot=>by
          rw[hsumY x₁ y₁ J,hsumY x₂ y₂ J]
          split_ifs with hu0J
          .
           have hjG':j∈G':=mf.mpr ⟨mu _,J,hα⟩
           have hj_ne:j≠i_old:=by
            intro heq;subst heq;have hJcard:J.card<=1:=hI0_card1 ▸ hI₀_max J (mf.mpr ⟨mu _,hα⟩)
            have hJeq:J=I₀:=by
             rw[hu₀]
             exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hu0J,λ w hw=>by
              by_contra hne
              have h2:2<=J.card:=Finset.one_lt_card.mpr ⟨w,hw,u₀,hu0J,hne⟩
              omega⟩
            exact hnot ⟨rfl,hJeq⟩
           have hlt_j:z227 I.card (g' ⟨j.val,by omega⟩).totalDegree j.val
             I.card (g' i).totalDegree i.val:=by
            rw[hgi_eq];simp only[g',j.isLt,↓reduceDIte,hi₀_deg];exact Or.inr ⟨rfl,hG'_lt j hjG' hj_ne⟩
           simpa[g',j.isLt] using hprev ⟨j.val,by omega⟩ I (Finset.Subset.refl I) hlt_j
          . rfl)
         (λ t=>by
          rw[hsumY x₁ y₁ (Jh t),hsumY x₂ y₂ (Jh t)]
          split_ifs with hu0J
          .
           have hnotm:¬ (m+t.val < m):=by omega
           have hsub:m+t.val-m=t.val:=Nat.add_sub_cancel_left _ _;have hlt_t:z227 I.card (g' ⟨m+t.val,by omega⟩).totalDegree (m+t.val)
             I.card (g' i).totalDegree i.val:=by
            rw[hgi_eq,hi₀_deg];simp only[g',hnotm,↓reduceDIte,hsub];exact Or.inr ⟨rfl,Or.inl (hh_deg_lt t)⟩
           simpa[g',hnotm,hsub] using hprev ⟨m+t.val,by omega⟩ I (Finset.Subset.refl I) hlt_t
          . rfl)
        have hu0_mem:u₀∈I₀:=by rw[hu₀];exact mem_singleton_self u₀
        rw[hsumY x₁ y₁ I₀,hsumY x₂ y₂ I₀,if_pos hu0_mem,if_pos hu0_mem] at hres;exact hres
      .
       let eI0:↥I₀ ≃ Fin I₀.card:=equivFinOfCardEq (card_coe I₀);let eI:Fin I.card ≃ ↥I:=(equivFinOfCardEq (card_coe I)).symm;let φ:↥I₀->↥I:=λ u=>eI ⟨(eI0 u).val,lt_of_lt_of_le (eI0 u).isLt hI0_le_I⟩
       have hφ_inj:Function.Injective φ:=λ a b h=>by
        have h1:=eI.injective h;exact eI0.injective (Fin.ext (Fin.mk.inj h1))
       let I_sub:Finset (Fin r'):=FU.image (λ u:↥I₀=>(φ u).val)
       have hIsub_le:I_sub⊆I:=λ v hv=>by
        obtain⟨u,_,rfl⟩:=mi.mp hv;exact (φ u).property
       let I_rem:Finset (Fin r'):=I \ I_sub;let Y₁:Fin r->Fin n->ZM p:=λ u=>if hu:u∈I₀ then y₁ (φ ⟨u,hu⟩).val else 0;let Y₂:Fin r->Fin n->ZM p:=λ u=>if hu:u∈I₀ then y₂ (φ ⟨u,hu⟩).val else 0
       let mapJ:Finset (Fin r)->Finset (Fin r'):=λ J =>
        I_rem ∪ (J ∩ I₀).attach.image (λ u=>(φ ⟨u.val,(Finset.mem_inter.mp u.property).2⟩).val)
       have hmapJ_sub:∀ J,mapJ J⊆I:=λ J=>by
        refine Finset.union_subset Finset.sdiff_subset λ v hv=>?_;obtain⟨u,_,rfl⟩:=mi.mp hv;exact (φ _).property
       have hmapJ_sum:∀ (x:Fin n->ZM p) (y:Fin r'->Fin n->ZM p) (J:Finset (Fin r)),
         (x+∑ v∈I_rem,y v)+∑ u∈J,(if hu:u∈I₀ then y (φ ⟨u,hu⟩).val else 0) =x+∑ v∈mapJ J,y v:=by
        intro x y J;have hdisj:Disjoint I_rem
          ((J ∩ I₀).attach.image (λ u=>(φ ⟨u.val,(Finset.mem_inter.mp u.property).2⟩).val)):=by
         rw[disjoint_left];intro v hv1 hv2;obtain⟨u,_,rfl⟩:=mi.mp hv2;exact (ms.mp hv1).2 (mi.mpr ⟨_,mu _,rfl⟩)
        have hsum_img:∑ u∈J,(if hu:u∈I₀ then y (φ ⟨u,hu⟩).val else 0) =
          ∑ v∈(J ∩ I₀).attach.image (λ u=>(φ ⟨u.val,(Finset.mem_inter.mp u.property).2⟩).val),y v:=by
         rw[sum_image (g:=λ u:↥(J ∩ I₀)=>(φ ⟨u.val,(Finset.mem_inter.mp u.property).2⟩).val) (λ a _ b _ h=>by
           have h1:(⟨a.val,(Finset.mem_inter.mp a.property).2⟩:↥I₀) =
             ⟨b.val,(Finset.mem_inter.mp b.property).2⟩:=hφ_inj (Subtype.ext h)
           exact Subtype.ext (Subtype.mk.inj h1))]
         rw[<- sum_subset Finset.inter_subset_left (λ u hu hni =>dif_neg (λ hu0=>hni (Finset.mem_inter.mpr ⟨hu,hu0⟩))),<- sum_attach (J ∩ I₀)];refine scg rfl λ u _=>dif_pos (Finset.mem_inter.mp u.property).2
        rw[add_assoc,hsum_img,<- sum_union hdisj]
       have hmapJ_I0:mapJ I₀=I:=by
        have heq:(I₀ ∩ I₀).attach.image (λ u=>(φ ⟨u.val,(Finset.mem_inter.mp u.property).2⟩).val)=I_sub:=by
         ext v;simp only[mi,Finset.mem_attach,true_and,I_sub,mu,Subtype.exists];constructor
         . rintro⟨a,ha,rfl⟩;exact⟨a,(Finset.mem_inter.mp ha).2,rfl⟩
         . rintro⟨a,ha,rfl⟩;exact⟨a,Finset.mem_inter.mpr ⟨ha,ha⟩,rfl⟩
        dsimp[mapJ,I_rem];rw[heq,Finset.sdiff_union_of_subset hIsub_le]
       have hmapJ_lt:∀ J,¬ (I₀⊆J)->(mapJ J).card < I.card:=by
        intro J hnot_sub;rw[not_subset] at hnot_sub;obtain⟨u,huI0,huJ⟩:=hnot_sub
        have hnot_in:(φ ⟨u,huI0⟩).val∉mapJ J:=by
         intro hm
         rcases mem_union.mp hm with h1 | h2
         . exact (ms.mp h1).2 (mi.mpr ⟨⟨u,huI0⟩,mu _,rfl⟩)
         .
          obtain⟨w,_,hw⟩:=mi.mp h2;have heq:w.val=u:=congrArg Subtype.val (hφ_inj (Subtype.ext hw));exact huJ (heq ▸ (Finset.mem_inter.mp w.property).1)
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmapJ_sub J,λ heq=>hnot_in (heq.symm ▸ (φ ⟨u,huI0⟩).property)⟩)
       have hres:=hsolve (x₁+∑ v∈I_rem,y₁ v) (x₂+∑ v∈I_rem,y₂ v) Y₁ Y₂
        (λ j J hα hnot=>by
         rw[hmapJ_sum x₁ y₁ J,hmapJ_sum x₂ y₂ J];have hsub:=hmapJ_sub J;have hcard_le:(mapJ J).card<=I.card:=clc hsub;have hlt_j:z227 (mapJ J).card (g' ⟨j.val,by omega⟩).totalDegree j.val
           I.card (g' i).totalDegree i.val:=by
          rcases lt_or_eq_of_le hcard_le with hlt_c | heq_c
          . exact Or.inl hlt_c
          .
           have hI0_sub_J:I₀⊆J:=by
            by_contra hn;have:=hmapJ_lt J hn;omega
           have hjG':j∈G':=mf.mpr ⟨mu _,J,hα⟩
           have hj_ne:j≠i_old:=by
            intro heq;subst heq;have hJle:J.card<=I₀.card:=hI₀_max J (mf.mpr ⟨mu _,hα⟩);exact hnot ⟨rfl,(eq_of_subset_of_card_le hI0_sub_J hJle).symm⟩
           rw[hgi_eq];simp only[g',j.isLt,↓reduceDIte,hi₀_deg];exact Or.inr ⟨heq_c,hG'_lt j hjG' hj_ne⟩
         simpa[g',j.isLt] using hprev ⟨j.val,by omega⟩ (mapJ J) hsub hlt_j)
        (λ t=>by
         rw[hmapJ_sum x₁ y₁ (Jh t),hmapJ_sum x₂ y₂ (Jh t)];have hsub:=hmapJ_sub (Jh t);have hcard_le:(mapJ (Jh t)).card<=I.card:=clc hsub
         have hnotm:¬ (m+t.val < m):=by omega
         have hsub_idx:m+t.val-m=t.val:=Nat.add_sub_cancel_left _ _;have hlt_t:z227 (mapJ (Jh t)).card (g' ⟨m+t.val,by omega⟩).totalDegree (m+t.val)
           I.card (g' i).totalDegree i.val:=by
          rcases lt_or_eq_of_le hcard_le with hlt_c | heq_c
          . exact Or.inl hlt_c
          .
           rw[hgi_eq,hi₀_deg];simp only[g',hnotm,↓reduceDIte,hsub_idx];exact Or.inr ⟨heq_c,Or.inl (hh_deg_lt t)⟩
         simpa[g',hnotm,hsub_idx] using hprev ⟨m+t.val,by omega⟩ (mapJ (Jh t)) hsub hlt_t)
       rw[hmapJ_sum x₁ y₁ I₀,hmapJ_sum x₂ y₂ I₀,hmapJ_I0] at hres;exact hres
    .
     have hnot_old:¬ (1<=Δ i_old/\I.card<=Δ i_old):=by
      dsimp[Δ'] at hnot_bas;simpa[hi_lt,hi_eq,i_old] using hnot_bas
     rw[hgi_eq];refine hpre.2 r' i_old I hnot_old x₁ x₂ y₁ y₂ λ j J hJI hlt=>?_
     have:=hprev ⟨j.val,by omega⟩ J hJI (by simpa[g',j.isLt,hgi_eq] using hlt)
     simpa[g',j.isLt] using this
   .
    set t:Fin l:=⟨i.val-m,by omega⟩
    have hgi_eq:g' i=h t:=by simp[g',hi_lt,t]
    have hΔi_eq:Δ' i=(h t).totalDegree:=by simp[Δ',hi_lt,t]
    rw[hΔi_eq] at hnot_bas;rw[hgi_eq];refine z157 (h t) I hnot_bas x₁ x₂ y₁ y₂ λ J hJI hlt=>?_
    have:=hprev i J hJI (Or.inl hlt)
    simpa[hgi_eq] using this
 .
  intro i;dsimp[g']
  split_ifs with hlt
  . exact hdeg ⟨i.val,hlt⟩
  . exact (hh_deg_lt ⟨i.val-m,by omega⟩).le.trans hk_max_le
 .
  intro i;dsimp[g']
  split_ifs with hlt
  . exact .step_keep (hder ⟨i.val,hlt⟩)
  .
   obtain⟨j,_,a,hht⟩:=hh_der ⟨i.val-m,by omega⟩;rw[hht];exact .step_deriv a (hder j)
 .
  have hsum_split:∀ k:NN,k_max<=k ->
    ∑ i∈FU.filter (λ i:Fin (m+l)=>(g' i).totalDegree=k),Δ' i =
    ∑ i∈FU.filter (λ i:Fin m=>(g i).totalDegree=k),(if i=i₀ then Δ_new_i₀ else Δ i):=by
   intro k hk;refine (Finset.sum_bij (λ (i:Fin m) _=>(⟨i.val,by omega⟩:Fin (m+l))) ?_ ?_ ?_ ?_).symm
   .
    intro i hi;refine mf.mpr ⟨mu _,?_⟩;simpa[g',i.isLt] using (mf.mp hi).2
   . intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
   .
    intro i hi;have hdi:=(mf.mp hi).2
    have hilt:i.val < m:=by
     by_contra hge
     have hlt_k:=hh_deg_lt ⟨i.val-m,by omega⟩;simp only[g',hge,↓reduceDIte] at hdi;omega
    refine⟨⟨i.val,hilt⟩,mf.mpr ⟨mu _,?_⟩,Fin.ext rfl⟩;simpa[g',hilt] using hdi
   . intro i _;simp[Δ',i.isLt]
  rw[hsum_split k_max le_rfl];refine Finset.sum_lt_sum (λ i _=>?_) ⟨i₀,mf.mpr ⟨mu _,hi₀_deg⟩,?_⟩
  .
   split_ifs with heq
   . subst heq;exact hΔ_lt.le
   . exact le_rfl
  . simp[hΔ_lt]
 .
  intro k hk
  have hsum_split:∑ i∈FU.filter (λ i:Fin (m+l)=>(g' i).totalDegree=k),Δ' i =
    ∑ i∈FU.filter (λ i:Fin m=>(g i).totalDegree=k),(if i=i₀ then Δ_new_i₀ else Δ i):=by
   refine (Finset.sum_bij (λ (i:Fin m) _=>(⟨i.val,by omega⟩:Fin (m+l))) ?_ ?_ ?_ ?_).symm
   .
    intro i hi;refine mf.mpr ⟨mu _,?_⟩;simpa[g',i.isLt] using (mf.mp hi).2
   . intro a _ b _ h;exact Fin.ext (Fin.mk.inj h)
   .
    intro i hi;have hdi:=(mf.mp hi).2
    have hilt:i.val < m:=by
     by_contra hge
     have hlt_k:=hh_deg_lt ⟨i.val-m,by omega⟩;simp only[g',hge,↓reduceDIte] at hdi;omega
    refine⟨⟨i.val,hilt⟩,mf.mpr ⟨mu _,?_⟩,Fin.ext rfl⟩;simpa[g',hilt] using hdi
   . intro i _;simp[Δ',i.isLt]
  rw[hsum_split];refine scg rfl λ i hi=>?_
  have hne:i≠i₀:=by
   intro heq;subst heq
   have:=(mf.mp hi).2;omega
  simp[hne]
lemma z143 {p:NN} (hp:p.Prime)
  (Γ:NN->NN) (d_max:NN) :
  ∀ (s:NN),∃ (M_reg C_reg:NN),∀ (n:NN) (F:Fin s->MP (Fin n) (ZM p)),(∀ i,(F i).totalDegree<=d_max) ->∃ (m:NN) (_:m<=M_reg)
     (g:Fin m->MP (Fin n) (ZM p))
     (Δ:Fin m->NN),
     z15 Γ g Δ /\
     (∀ i,(g i).totalDegree<=d_max) /\
     (∀ i,IID (Set.range F) C_reg (g i)) /\
     (∀ k:Fin s,∃ i:Fin m,g i=F k):=by
 classical
 let weight:∀ {n m:NN} (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN) (k:NN),NN :=
  λ g Δ k=>∑ i∈FU.filter (λ i=>(g i).totalDegree=k),Δ i
 have hprog:∀ (k_top:NN) (M0:NN),
   ∃ (M_out C_out:NN),M0<=M_out /\∀ (n m C:NN) (_:m<=M0)
     (S:Set (MP (Fin n) (ZM p)))
     (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN),
     z24 g Δ ->
     (∀ i,(g i).totalDegree<=d_max) ->
     (∀ i,IID S C (g i)) ->
     ∃ (m':NN) (_:m'<=M_out)
      (g':Fin m'->MP (Fin n) (ZM p)) (Δ':Fin m'->NN),
      z24 g' Δ' /\
      (∀ i,(g' i).totalDegree<=d_max) /\
      (∀ i,IID S (C+C_out) (g' i)) /\
      (∀ j:Fin m,∃ i:Fin m',g' i=g j) /\
      (z15 Γ g' Δ' \/∃ k:NN,k_top<=k/\k<=d_max /\weight g' Δ' k < weight g Δ k /\∀ k',k < k'->weight g' Δ' k'=weight g Δ k'):=by
  intro k_top
  induction k_top with
  | zero =>
   intro M0;set G_max:NN:=(Finset.range (M0+1)).sup Γ;refine⟨M0+G_max,1,le_add_right _ _,λ n m C hm S g Δ hpre hdeg hder=>?_⟩
   by_cases hviol:z100 Γ g Δ
   .
    obtain⟨l,hl,g',Δ',k_max,hk_le,hkeep,hpre',hdeg',hder',hdrop,hhi⟩ :=z205 hp hpre hdeg hder hviol;have hl_le:l<=G_max:=hl.trans (le_sup (mem_range.mpr (by omega)));refine⟨m+l,by omega,g',Δ',hpre',hdeg',hder',λ j=>⟨⟨j.val,by omega⟩,hkeep j⟩,Or.inr ⟨k_max,zero_le _,hk_le,hdrop,hhi⟩⟩
   .
    refine⟨m,by omega,g,Δ,hpre,hdeg,λ i=>.step_keep (hder i),λ j=>⟨j,rfl⟩,Or.inl ⟨hpre,hviol⟩⟩
  | succ k_top ih_k =>
   have hinner:∀ (w M0:NN),
     ∃ (M_out C_out:NN),M0<=M_out /\∀ (n m C:NN) (_:m<=M0)
       (S:Set (MP (Fin n) (ZM p)))
       (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN),
       z24 g Δ ->
       (∀ i,(g i).totalDegree<=d_max) ->
       (∀ i,IID S C (g i)) ->
       weight g Δ k_top<=w ->
       ∃ (m':NN) (_:m'<=M_out)
        (g':Fin m'->MP (Fin n) (ZM p)) (Δ':Fin m'->NN),
        z24 g' Δ' /\
        (∀ i,(g' i).totalDegree<=d_max) /\
        (∀ i,IID S (C+C_out) (g' i)) /\
        (∀ j:Fin m,∃ i:Fin m',g' i=g j) /\
        (z15 Γ g' Δ' \/∃ k:NN,k_top+1<=k/\k<=d_max /\weight g' Δ' k < weight g Δ k /\∀ k',k < k'->weight g' Δ' k'=weight g Δ k'):=by
    intro w
    induction w with
    | zero =>
     intro M0;obtain⟨M1,C1,hM1,hrun1⟩:=ih_k M0;refine⟨M1,C1,hM1,λ n m C hm S g Δ hpre hdeg hder hw0=>?_⟩;obtain⟨m',hm',g',Δ',hpre',hdeg',hder',href',hdisj⟩ :=hrun1 n m C hm S g Δ hpre hdeg hder;refine⟨m',hm',g',Δ',hpre',hdeg',hder',href',?_⟩
     rcases hdisj with hreg | ⟨k,hk_ge,hk_le,hdrop,hhi⟩
     . exact Or.inl hreg
     .
      refine Or.inr ⟨k,?_,hk_le,hdrop,hhi⟩
      rcases eq_or_lt_of_le hk_ge with rfl | hgt
      . omega
      . exact hgt
    | succ w ih_w =>
     intro M0;obtain⟨M1,C1,hM1,hrun1⟩:=ih_k M0;obtain⟨M2,C2,hM2,hrun2⟩:=ih_w M1;refine⟨M2,C1+C2,hM1.trans hM2,λ n m C hm S g Δ hpre hdeg hder hw=>?_⟩;obtain⟨m1,hm1,g1,Δ1,hpre1,hdeg1,hder1,href1,hdisj1⟩ :=hrun1 n m C hm S g Δ hpre hdeg hder
     rcases hdisj1 with hreg1 | ⟨k1,hk1_ge,hk1_le,hdrop1,hhi1⟩
     .
      exact⟨m1,hm1.trans hM2,g1,Δ1,hpre1,hdeg1,λ i=>(hder1 i).mono (by omega),href1,Or.inl hreg1⟩
     .
      rcases eq_or_lt_of_le hk1_ge with rfl | hgt1
      .
       obtain⟨m2,hm2,g2,Δ2,hpre2,hdeg2,hder2,href2,hdisj2⟩ :=hrun2 n m1 (C+C1) hm1 S g1 Δ1 hpre1 hdeg1 hder1 (by omega);refine⟨m2,hm2,g2,Δ2,hpre2,hdeg2,λ i=>(hder2 i).mono (by omega),λ j=>by obtain⟨i1,hi1⟩:=href1 j;obtain⟨i2,hi2⟩:=href2 i1;exact⟨i2,hi2.trans hi1⟩,?_⟩
       rcases hdisj2 with hreg2 | ⟨k2,hk2_ge,hk2_le,hdrop2,hhi2⟩
       . exact Or.inl hreg2
       .
        refine Or.inr ⟨k2,hk2_ge,hk2_le,?_,λ k' hk'=>?_⟩
        . rw[<- hhi1 k2 (by omega)];exact hdrop2
        . rw[hhi2 k' hk',hhi1 k' (by omega)]
      .
       exact⟨m1,hm1.trans hM2,g1,Δ1,hpre1,hdeg1,λ i=>(hder1 i).mono (by omega),href1,Or.inr ⟨k1,hgt1,hk1_le,hdrop1,hhi1⟩⟩
   intro M0;obtain⟨M_out,C_out,hM_le,hrun⟩:=hinner (M0*d_max) M0;refine⟨M_out,C_out,hM_le,λ n m C hm S g Δ hpre hdeg hder=>?_⟩;refine hrun n m C hm S g Δ hpre hdeg hder ?_;dsimp[weight]
   calc
    ∑ i∈FU.filter (λ i:Fin m=>(g i).totalDegree=k_top),Δ i
     <= ∑ _i∈FU.filter (λ i:Fin m=>(g i).totalDegree=k_top),d_max :=sum_le_sum λ i _=>(hpre.1 i).trans (hdeg i)
    _ <=m*d_max:=by
      rw[scs,smul_eq_mul];exact mul_le_mul_right d_max ((card_le_univ _).trans (by simp))
    _ <=M0*d_max:=mul_le_mul_right d_max hm
 intro s;obtain⟨M_out,C_out,_,hrun⟩:=hprog (d_max+1) s;refine⟨M_out,C_out,λ n F hFdeg=>?_⟩;obtain⟨m,hm,g,Δ,_,hgdeg,hgder,hgref,hdisj⟩:=hrun n s 0 le_rfl (Set.range F) F
  (λ i=>(F i).totalDegree) (z127 F) hFdeg
  (λ i=>.base ⟨i,rfl⟩)
 rcases hdisj with hreg | ⟨k,hk1,hk2,_,_⟩
 . exact⟨m,hm,g,Δ,hreg,hgdeg,by simpa using hgder,hgref⟩
 . omega
noncomputable def z48 {p:NN} [NeZero p] {Ω:Type*} [Fintype Ω] (f:Ω->ZM p):RR :=‖(∑ ω:Ω,eC p (f ω))/(FC Ω:CC)‖
lemma z215 {p:NN} [NeZero p] {Ω:Type*} [Fintype Ω] (f:Ω->ZM p) :
 0<=z48 f:=norm_nonneg _
lemma z101 {p N:NN} (hp:p.Prime)
  {Ω:Type*} [Fintype Ω] [Nonempty Ω]
  (Φ:Ω->Fin N->ZM p) {ρ:RR} (hρ:0<=ρ)
  (hchar:letI:NeZero p:=⟨hp.ne_zero⟩
   ∀ c:Fin N->ZM p,c≠0->z48 (λ ω=>∑ j:Fin N,c j*Φ ω j)<=ρ)
  (v:Fin N->ZM p) :
  |(((FU.filter (λ ω:Ω=>Φ ω=v)).card:RR)/(FC Ω:RR)) -
   ((p:RR)⁻¹)^N|<=ρ:=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩;have hp_pos:(0:RR) < (p:RR):=ncp.mpr hp.pos;have hp0:(p:CC)≠0:=ncn.mpr hp.ne_zero;have hΩ_pos:(0:RR) < (FC Ω:RR):=ncp.mpr card_pos;have hΩ0:(FC Ω:CC)≠0:=ncn.mpr card_ne_zero
 have hind:∀ ω:Ω,
   ∑ c:Fin N->ZM p,eC p (∑ j:Fin N,c j*(Φ ω j-v j)) =if Φ ω=v then (p:CC)^N else 0:=by
  intro ω
  have hprod:∑ c:Fin N->ZM p,eC p (∑ j:Fin N,c j*(Φ ω j-v j)) =
    ∏ j:Fin N,∑ a:ZM p,eC p (a*(Φ ω j-v j)):=by
   have hexp:∀ c:Fin N->ZM p,
     eC p (∑ j:Fin N,c j*(Φ ω j-v j)) =∏ j:Fin N,eC p (c j*(Φ ω j-v j)):=by
    intro c
    induction (FU:Finset (Fin N)) using cons_induction with
    | empty=>simp[z31]
    | cons j s hj ih =>
     rw[sum_cons,prod_cons,z37,ih]
   simp_rw[hexp];exact (prod_sum (λ j a=>eC p (a*(Φ ω j-v j)))).symm
  rw[hprod]
  split_ifs with heq
  .
   have h1:∀ j:Fin N,∑ a:ZM p,eC p (a*(Φ ω j-v j))=(p:CC):=by
    intro j;rw[congrFun heq j,sub_self];simp[z31]
   simp[h1]
  .
   have hex:∃ j:Fin N,Φ ω j≠v j:=by
    by_contra hall;push Not at hall;exact heq (funext hall)
   obtain⟨j₀,hj₀⟩:=hex;refine prod_eq_zero (mu j₀) ?_;have hne:Φ ω j₀-v j₀≠0:=sub_ne_zero.mpr hj₀;have hsum0:=z156 (p:=p) (Φ ω j₀-v j₀);simpa only [hne,↓reduceIte,mul_comm] using hsum0
 have hcard_c:(((FU.filter (λ ω:Ω=>Φ ω=v)).card:CC)/(FC Ω:CC)) -
   ((p:CC)⁻¹)^N =
   ((p:CC)⁻¹)^N*∑ c∈FU.erase (0:Fin N->ZM p),eC p (-(∑ j:Fin N,c j*v j)) *((∑ ω:Ω,eC p (∑ j:Fin N,c j*Φ ω j))/(FC Ω:CC)):=by
  have htot:∑ ω:Ω,∑ c:Fin N->ZM p,eC p (∑ j:Fin N,c j*(Φ ω j-v j)) =
    ((FU.filter (λ ω:Ω=>Φ ω=v)).card:CC)*(p:CC)^N:=by
   simp_rw[hind,sum_ite,sum_const_zero,add_zero,scs,nsmul_eq_mul]
  rw[sum_comm,<- add_sum_erase _ _ (mu (0:Fin N->ZM p))] at htot;simp only[Pi.zero_apply,zero_mul,sum_const_zero,z31,scs,card_univ,nsmul_eq_mul,mul_one] at htot
  have hsplit:∀ c:Fin N->ZM p,
    ∑ ω:Ω,eC p (∑ j:Fin N,c j*(Φ ω j-v j)) =eC p (-(∑ j:Fin N,c j*v j))*∑ ω:Ω,eC p (∑ j:Fin N,c j*Φ ω j):=by
   intro c;rw[mul_sum];refine scg rfl λ ω _=>?_;rw[<- z37];congr 1;simp only[mul_sub,sum_sub_distrib];ring
  simp_rw[hsplit] at htot;have hpN0:(p:CC)^N≠0:=pow_ne_zero N hp0
  have hdiv:((FU.filter (λ ω:Ω=>Φ ω=v)).card:CC)/(FC Ω:CC) =
    ((p:CC)⁻¹)^N*(1+∑ c∈FU.erase (0:Fin N->ZM p),eC p (-(∑ j:Fin N,c j*v j)) *((∑ ω:Ω,eC p (∑ j:Fin N,c j*Φ ω j))/(FC Ω:CC))):=by
   rw[inv_pow,mul_add,mul_one,mul_sum];simp_rw[mul_div_assoc',<- Finset.sum_div]
   have h1:((p:CC)^N)⁻¹+(∑ c∈FU.erase (0:Fin N->ZM p),
     ((p:CC)^N)⁻¹*(eC p (-∑ j,c j*v j) *∑ ω,eC p (∑ j,c j*Φ ω j)))/(FC Ω:CC) =
     (((FC Ω:CC)+∑ c∈FU.erase (0:Fin N->ZM p),eC p (-∑ j,c j*v j)*∑ ω,eC p (∑ j,c j*Φ ω j)) / ((p:CC)^N))/(FC Ω:CC):=by
    rw[<- mul_sum];field_simp[hpN0,hΩ0]
   rw[h1,htot,mul_div_cancel_right₀ _ hpN0]
  rw[hdiv];ring
 have hnorm_eq:|(((FU.filter (λ ω:Ω=>Φ ω=v)).card:RR)/(FC Ω:RR)) -
   ((p:RR)⁻¹)^N| =
   ‖((p:CC)⁻¹)^N*∑ c∈FU.erase (0:Fin N->ZM p),eC p (-(∑ j:Fin N,c j*v j)) *((∑ ω:Ω,eC p (∑ j:Fin N,c j*Φ ω j))/(FC Ω:CC))‖:=by
  rw[<- hcard_c]
  have hcast:(((((FU.filter (λ ω:Ω=>Φ ω=v)).card:RR)/(FC Ω:RR)) -
    ((p:RR)⁻¹)^N:RR):CC) =
    (((FU.filter (λ ω:Ω=>Φ ω=v)).card:CC)/(FC Ω:CC)) -
    ((p:CC)⁻¹)^N:=by push_cast;rfl
  rw[<- hcast,norm_real,norm_eq_abs]
 rw[hnorm_eq,norm_mul,norm_pow,norm_inv,norm_natCast]
 calc
  ((p:RR)⁻¹)^N*‖∑ c∈FU.erase (0:Fin N->ZM p),eC p (-(∑ j:Fin N,c j*v j)) *((∑ ω:Ω,eC p (∑ j:Fin N,c j*Φ ω j))/(FC Ω:CC))‖
   <= ((p:RR)⁻¹)^N*∑ c∈FU.erase (0:Fin N->ZM p),‖eC p (-(∑ j:Fin N,c j*v j)) *((∑ ω:Ω,eC p (∑ j:Fin N,c j*Φ ω j))/(FC Ω:CC))‖ :=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  _ <=((p:RR)⁻¹)^N*∑ _c∈FU.erase (0:Fin N->ZM p),ρ:=by
    refine mul_le_mul_of_nonneg_left (sum_le_sum λ c hc=>?_) (by positivity);rw[norm_mul,z44,one_mul];exact hchar c (me.mp hc).1
  _ =((p:RR)⁻¹)^N*(((FU.erase (0:Fin N->ZM p)).card:RR)*ρ):=by
    rw[scs,nsmul_eq_mul]
  _ <=((p:RR)⁻¹)^N*(((p:RR)^N)*ρ):=by
    have hle:(FU.erase (0:Fin N->ZM p)).card<=p^N:=by
     calc
      (FU.erase (0:Fin N->ZM p)).card<=FC (Fin N->ZM p):=card_le_univ _
      _ =p^N:=by simp[card_pi,ZMod.card]
    have hle_r:((FU.erase (0:Fin N->ZM p)).card:RR)<=(p:RR)^N:=by exact_mod_cast hle
    gcongr
  _ =ρ:=by
    rw[inv_pow,<- mul_assoc,inv_mul_cancel₀ (pow_ne_zero N hp_pos.ne'),one_mul]
def z58 {p n r:NN} {W:Type*} (h:(Fin r->Fin n->ZM p)->W->ZM p) :
  (Fin r->Fin n->ZM p)->(Fin r->Fin n->ZM p)->W->ZM p :=
 λ y z w =>
  ∑ S:Finset (Fin r),((-1:ZM p)^S.card) *h (λ i=>if i∈S then y i+z i else y i) w
lemma z84 {p n:NN} [NeZero p] :
  ∀ {r:NN} {W:Type*} [Fintype W] [Nonempty W]
   (h:(Fin r->Fin n->ZM p)->W->ZM p),
   (z48 (λ p:(Fin r->Fin n->ZM p) × W=>h p.1 p.2))^(2^r) <=z48 (λ q:((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)) × W =>z58 h q.1.1 q.1.2 q.2)
 | 0,W,_,_,h=>by
  have hbd:∀ y z w,z58 h y z w=h y w:=λ y z w=>by
   unfold z58;rw[sum_unique];have hdef:(default:Finset (Fin 0))=∅:=Subsingleton.elim _ _;simp only[hdef,card_empty,pow_zero,one_mul,notMem_empty,↓reduceIte]
  simp_rw[hbd,pow_zero,pow_one];unfold z48;let e:(((Fin 0->Fin n->ZM p) × (Fin 0->Fin n->ZM p)) × W) ≃
    ((Fin 0->Fin n->ZM p) × W) :=
   {
    toFun:=λ q=>(q.1.1,q.2)
    invFun:=λ q=>((q.1,q.1),q.2)
    left_inv:=λ q=>by
     apply Prod.ext
     . apply Prod.ext <;> [rfl;(funext i;exact Fin.elim0 i)]
     . rfl
    right_inv:=λ _=>rfl }
  rw[card_congr e,<- sum_comp e.symm];exact le_rfl
 | r+1,W,_,_,h=>by
  let h1:(Fin r->Fin n->ZM p)->((Fin n->ZM p) × (Fin n->ZM p) × W)->ZM p :=
   λ y' w1 =>
    h (Fin.cons w1.1 y') w1.2.2-h (Fin.cons (w1.1+w1.2.1) y') w1.2.2
  have hstep1:(z48 (λ q:(Fin (r+1)->Fin n->ZM p) × W=>h q.1 q.2))^2 <=
    z48 (λ q:(Fin r->Fin n->ZM p) × ((Fin n->ZM p) × (Fin n->ZM p) × W) =>h1 q.1 q.2):=by
   let e0:(Fin n->ZM p) × (Fin r->Fin n->ZM p) ≃ (Fin (r+1)->Fin n->ZM p) :=
    Fin.consEquiv (λ _:Fin (r+1)=>Fin n->ZM p)
   let eA:(Fin n->ZM p) × ((Fin r->Fin n->ZM p) × W) ≃
     (Fin (r+1)->Fin n->ZM p) × W :=
    {
     toFun:=λ t=>(e0 (t.1,t.2.1),t.2.2)
     invFun:=λ q=>((e0.symm q.1).1,((e0.symm q.1).2,q.2))
     left_inv:=λ t=>by simp[e0]
     right_inv:=λ q=>Prod.ext (e0.apply_symm_apply q.1) rfl }
   have hcardA:FC ((Fin (r+1)->Fin n->ZM p) × W) =
     (p^n)*FC ((Fin r->Fin n->ZM p) × W):=by
    rw[<- card_congr eA,card_prod];simp[card_pi,ZMod.card]
   set N_rest:NN:=FC ((Fin r->Fin n->ZM p) × W);have hN_pos:(0:RR) < (N_rest:RR):=ncp.mpr card_pos;have hpn_pos:(0:RR) < (p:RR)^n:=pow_pos (ncp.mpr (NeZero.pos p)) n
   have htri:z48 (λ q:(Fin (r+1)->Fin n->ZM p) × W=>h q.1 q.2) <=
     (∑ u:(Fin r->Fin n->ZM p) × W,bias (λ y0=>h (Fin.cons y0 u.1) u.2))/(N_rest:RR):=by
    unfold z48;rw[<- sum_comp eA,sum_prod_type_right,hcardA]
    have hcast:((p^n*N_rest:NN):CC)=((p:CC)^n)*(N_rest:CC):=by push_cast;rfl
    rw[hcast,<- div_div,Finset.sum_div,norm_div,norm_natCast];refine div_le_div_of_nonneg_right ?_ hN_pos.le;exact (norm_sum_le _ _).trans (sum_le_sum λ u _=>le_rfl)
   have hcs:=z90
    (λ u:(Fin r->Fin n->ZM p) × W=>bias (λ y0=>h (Fin.cons y0 u.1) u.2))
   have hsq_eq:(∑ u:(Fin r->Fin n->ZM p) × W,
      (bias (λ y0=>h (Fin.cons y0 u.1) u.2))^2)/(N_rest:RR) =
     ((∑ q:(Fin r->Fin n->ZM p) × ((Fin n->ZM p) × (Fin n->ZM p) × W),eC p (h1 q.1 q.2)) / (FC ((Fin r->Fin n->ZM p) × ((Fin n->ZM p) × (Fin n->ZM p) × W)):CC)).re:=by
    have hterm:∀ u:(Fin r->Fin n->ZM p) × W,
      (bias (λ y0=>h (Fin.cons y0 u.1) u.2))^2 =
      ((∑ z0:Fin n->ZM p,∑ y0:Fin n->ZM p,eC p (h (Fin.cons y0 u.1) u.2-h (Fin.cons (y0+z0) u.1) u.2)) / ((p:CC)^(2*n))).re:=by
     intro u;have hb:=congrArg Complex.re (z78 (λ y0=>h (Fin.cons y0 u.1) u.2));simp only[<- ofReal_pow,ofReal_re] at hb;rw[hb]
     have hconj:((∑ z0:Fin n->ZM p,∑ y0:Fin n->ZM p,
        eC p (h (Fin.cons (y0+z0) u.1) u.2-h (Fin.cons y0 u.1) u.2)) /
       ((p:CC)^(2*n))) =
       starRingEnd CC ((∑ z0:Fin n->ZM p,∑ y0:Fin n->ZM p,eC p (h (Fin.cons y0 u.1) u.2-h (Fin.cons (y0+z0) u.1) u.2)) /
       ((p:CC)^(2*n))):=by
      rw[map_div₀,map_pow,conj_natCast,map_sum];congr 1;refine scg rfl λ z0 _=>?_;rw[map_sum];refine scg rfl λ y0 _=>?_;rw[<- RCLike.star_def,<- z108];congr 1;ring
     rw[hconj,conj_re]
    simp_rw[hterm];rw[<- re_sum,<- div_ofReal_re,<- Finset.sum_div,div_div];congr 1;let eB:((Fin r->Fin n->ZM p) × W) × ((Fin n->ZM p) × (Fin n->ZM p)) ≃
      (Fin r->Fin n->ZM p) × ((Fin n->ZM p) × (Fin n->ZM p) × W) :=
     {
      toFun:=λ t=>(t.1.1,(t.2.2,t.2.1,t.1.2))
      invFun:=λ q=>((q.1,q.2.2.2),(q.2.2.1,q.2.1))
      left_inv:=λ _=>rfl
      right_inv:=λ _=>rfl }
    have hcardB:((p:CC)^(2*n))*(N_rest:CC) =
      (FC ((Fin r->Fin n->ZM p) × ((Fin n->ZM p) × (Fin n->ZM p) × W)):CC):=by
     rw[<- card_congr eB,card_prod,card_prod];simp[N_rest,card_pi,ZMod.card,two_mul,pow_add];ring
    rw[ofReal_natCast,hcardB];congr 1
    conv_rhs=>rw[<- sum_comp eB,sum_prod_type]
    refine scg rfl λ u _=>?_;rw[sum_prod_type];rfl
   have hcs':((∑ u:(Fin r->Fin n->ZM p) × W,
      bias (λ y0=>h (Fin.cons y0 u.1) u.2))/(N_rest:RR))^2 <=
     (∑ u:(Fin r->Fin n->ZM p) × W,(bias (λ y0=>h (Fin.cons y0 u.1) u.2))^2)/(N_rest:RR):=hcs
   have hsq1:=pow_le_pow_left₀ (z215 _) htri 2;exact (hsq1.trans hcs').trans (by rw[hsq_eq];exact re_le_norm _)
  have hih:=z84 (r:=r) h1
  have hpow_comb:(z48 (λ q:(Fin (r+1)->Fin n->ZM p) × W=>h q.1 q.2))^(2^(r+1)) <=
    z48 (λ q:((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)) × ((Fin n->ZM p) × (Fin n->ZM p) × W) =>z58 h1 q.1.1 q.1.2 q.2):=by
   have hexp:(z48 (λ q:(Fin (r+1)->Fin n->ZM p) × W=>h q.1 q.2))^(2^(r+1)) =
     ((z48 (λ q:(Fin (r+1)->Fin n->ZM p) × W=>h q.1 q.2))^2)^(2^r):=by
    rw[<- pow_mul,pow_succ']
   rw[hexp];exact (pow_le_pow_left₀ (sq_nonneg _) hstep1 (2^r)).trans hih
  let eFin:(((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)) ×
     ((Fin n->ZM p) × (Fin n->ZM p) × W)) ≃
    (((Fin (r+1)->Fin n->ZM p) × (Fin (r+1)->Fin n->ZM p)) × W) :=
   {
    toFun:=λ q=>((Fin.cons q.2.1 q.1.1,Fin.cons q.2.2.1 q.1.2),q.2.2.2)
    invFun:=λ q=>(((λ i=>q.1.1 i.succ),(λ i=>q.1.2 i.succ)),(q.1.1 0,q.1.2 0,q.2))
    left_inv:=λ q=>by
     apply Prod.ext
     . apply Prod.ext <;> (funext i;simp)
     . simp
    right_inv:=λ q=>by
     apply Prod.ext
     . apply Prod.ext <;> (funext i;refine Fin.cases (by simp) (λ j=>by simp) i)
     . rfl }
  have hbd_eq:∀ q,z58 h1 q.1.1 q.1.2 q.2=z58 h (eFin q).1.1 (eFin q).1.2 (eFin q).2:=by
   intro ⟨⟨y',z'⟩,⟨y0,z0,w⟩⟩;dsimp only[z58,h1,eFin,Equiv.coe_fn_mk];simp_rw[mul_sub,sum_sub_distrib]
   let fS:Finset (Fin (r+1))->ZM p:=λ S =>
    ((-1:ZM p)^S.card) *h (λ i=>if i∈S then Fin.cons (α:=λ _=>Fin n->ZM p) y0 y' i+Fin.cons (α:=λ _=>Fin n->ZM p) z0 z' i else Fin.cons (α:=λ _=>Fin n->ZM p) y0 y' i) w
   have hsplit:∑ S:Finset (Fin (r+1)),fS S =
     (∑ S∈FU.filter (λ S:Finset (Fin (r+1))=>(0:Fin (r+1))∉S),fS S) +
     (∑ S∈FU.filter (λ S:Finset (Fin (r+1))=>(0:Fin (r+1))∈S),fS S):=by
    rw[<- sum_filter_add_sum_filter_not FU (λ S:Finset (Fin (r+1))=>(0:Fin (r+1))∉S)];simp only[not_not]
   have hno0:∑ S∈FU.filter (λ S:Finset (Fin (r+1))=>(0:Fin (r+1))∉S),fS S =
     ∑ S:Finset (Fin r),((-1:ZM p)^S.card) *h (Fin.cons y0 (λ i=>if i∈S then y' i+z' i else y' i)) w:=by
    refine (Finset.sum_bij (λ (S:Finset (Fin r)) _=>S.image Fin.succ) ?_ ?_ ?_ ?_).symm
    . intro S _;exact mf.mpr ⟨mu _,by simp[Fin.succ_ne_zero]⟩
    .
     intro S₁ _ S₂ _ h;ext i
     have:=Finset.ext_iff.mp h i.succ
     simp only[mi] at this
     exact⟨λ h1=>by obtain⟨j,hj,he⟩:=this.mp ⟨i,h1,rfl⟩;rwa[Fin.succ_injective _ he] at hj,λ h2=>by obtain⟨j,hj,he⟩:=this.mpr ⟨i,h2,rfl⟩;rwa[Fin.succ_injective _ he] at hj⟩
    .
     intro S hS;refine⟨S.preimage Fin.succ (Fin.succ_injective r).injOn,mu _,?_⟩
     ext a;refine Fin.cases (by simp[(mf.mp hS).2]) (λ i=>by simp) a
    .
     intro S _;dsimp[fS];rw[card_image_of_injective _ (Fin.succ_injective r)];congr 2;funext a
     refine Fin.cases (by simp[Fin.succ_ne_zero]) (λ i=>?_) a
     have hmem:i.succ∈S.image Fin.succ<->i∈S:=by
      simp only[mi]
      exact⟨λ ⟨j,hj,he⟩=>by rwa[Fin.succ_injective _ he] at hj,λ hi=>⟨i,hi,rfl⟩⟩
     simp[hmem]
   have hhas0:∑ S∈FU.filter (λ S:Finset (Fin (r+1))=>(0:Fin (r+1))∈S),fS S =
     - ∑ S:Finset (Fin r),((-1:ZM p)^S.card) *h (Fin.cons (y0+z0) (λ i=>if i∈S then y' i+z' i else y' i)) w:=by
    rw[<- sum_neg_distrib];refine (Finset.sum_bij (λ (S:Finset (Fin r)) _=>insert 0 (S.image Fin.succ)) ?_ ?_ ?_ ?_).symm
    . intro S _;exact mf.mpr ⟨mu _,mem_insert_self _ _⟩
    .
     intro S₁ _ S₂ _ h;ext i
     have:=Finset.ext_iff.mp h i.succ
     simp only[mem_insert,Fin.succ_ne_zero,false_or,mi] at this
     exact⟨λ h1=>by obtain⟨j,hj,he⟩:=this.mp ⟨i,h1,rfl⟩;rwa[Fin.succ_injective _ he] at hj,λ h2=>by obtain⟨j,hj,he⟩:=this.mpr ⟨i,h2,rfl⟩;rwa[Fin.succ_injective _ he] at hj⟩
    .
     intro S hS;refine⟨(S.erase 0).preimage Fin.succ (Fin.succ_injective r).injOn,mu _,?_⟩
     ext a;refine Fin.cases (by simp[(mf.mp hS).2]) (λ i=>by simp[Fin.succ_ne_zero]) a
    .
     intro S _
     have hnot0:(0:Fin (r+1))∉S.image Fin.succ:=by simp[Fin.succ_ne_zero]
     dsimp[fS];rw[card_insert_of_notMem hnot0,card_image_of_injective _ (Fin.succ_injective r),pow_succ]
     have hvec:(λ a:Fin (r+1) =>
       if a∈insert 0 (S.image Fin.succ) then
        Fin.cons (α:=λ _=>Fin n->ZM p) y0 y' a+Fin.cons (α:=λ _=>Fin n->ZM p) z0 z' a
       else Fin.cons (α:=λ _=>Fin n->ZM p) y0 y' a) =
       Fin.cons (y0+z0) (λ i=>if i∈S then y' i+z' i else y' i):=by
      funext a
      refine Fin.cases (by simp) (λ i=>?_) a
      have hmem:i.succ∈insert 0 (S.image Fin.succ)<->i∈S:=by
       simp only[mem_insert,Fin.succ_ne_zero,false_or,mi]
       exact⟨λ ⟨j,hj,he⟩=>by rwa[Fin.succ_injective _ he] at hj,λ hi=>⟨i,hi,rfl⟩⟩
      simp[hmem]
     rw[hvec];ring
   rw[hsplit,hno0,hhas0,sub_eq_add_neg]
  refine hpow_comb.trans (le_of_eq ?_);unfold z48;rw[<- card_congr eFin];congr 2;rw[<- sum_comp eFin]
  refine scg rfl λ q _=>by dsimp only;rw[hbd_eq q]
noncomputable def z45 {p n r:NN} (S:Finset (Fin r))
  (P:MP (Fin n) (ZM p)):MP (Fin ((r+1)*n)) (ZM p) :=
 aeval (λ j:Fin n =>mX (finProdFinEquiv (0,j)) +∑ u∈S,mX (finProdFinEquiv (u.succ,j))) P
lemma z73 {p n r:NN} (S:Finset (Fin r))
  (P:MP (Fin n) (ZM p))
  (W:Fin n->ZM p) (z:Fin r->Fin n->ZM p) :
  eval (λ idx:Fin ((r+1)*n) =>
   let pq:=finProdFinEquiv.symm idx
   Fin.cases W z pq.1 pq.2) (z45 S P) =
  eval (W+∑ u∈S,z u) P:=by
 unfold z45
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add p1 p2 ih1 ih2=>rw[map_add,map_add,map_add,ih1,ih2]
 | mul_X p1 j ih =>
  simp only[map_mul,aeval_X,eval_X,map_add,map_sum,symm_apply_apply,Fin.cases_zero,Fin.cases_succ,Pi.add_apply,Finset.sum_apply,ih]
lemma z121 {p n r:NN} (S:Finset (Fin r))
  (P:MP (Fin n) (ZM p)) :
  (z45 S P).totalDegree<=P.totalDegree:=by
 unfold z45;rw[aeval_def,eval₂_eq'];refine (totalDegree_finsetSum _ _).trans ?_;rw[Finset.sup_le_iff];intro m hm;refine (totalDegree_mul _ _).trans ?_;simp only[algebraMap_eq,totalDegree_C,zero_add];refine (totalDegree_finsetProd _ _).trans ?_
 have hX:∀ k:Fin ((r+1)*n),(mX (R:=ZM p) k).totalDegree<=1:=λ k=>by
  unfold tD;refine sup_le λ s hs=>?_;rw[mem_support_iff] at hs
  by_cases h:s=Finsupp.single k 1
  . subst h;simp
  . exfalso;exact hs (by simp[coeff_X,Ne.symm h])
 have hdeg_lin:∀ j:Fin n,
   (mX (R:=ZM p) (finProdFinEquiv (0,j)) +∑ u∈S,mX (R:=ZM p) (finProdFinEquiv (u.succ,j))).totalDegree<=1:=by
  intro j;refine (totalDegree_add _ _).trans (max_le (hX _) ?_);refine (totalDegree_finsetSum _ _).trans ?_;rw[Finset.sup_le_iff];intro u _;exact hX _
 refine (sum_le_sum λ j _ =>(totalDegree_pow _ _).trans (mul_le_mul_left _ (hdeg_lin j))).trans ?_;simp only[mul_one];rw[<- Finsupp.sum_fintype m (λ _ e=>e) (λ _=>rfl)];exact le_totalDegree hm
private lemma z183 {p n m r t:NN} {Γ:NN->NN}
  {g:Fin m->MP (Fin n) (ZM p)} {Δ:Fin m->NN}
  (α_s:Fin m->ZM p)
  (hsupp:∀ i,α_s i≠0->1<=Δ i/\r<=Δ i)
  (hne:∃ i,α_s i≠0)
  (ht_le:t*m*2^r<=Γ m)
  (a_H:Fin t->Fin ((r+1)*n)->ZM p)
  (B_H:(Fin t->ZM p)->ZM p)
  (hB_H:∀ v:Fin ((r+1)*n)->ZM p,eval v (∑ i:Fin m,mC (α_s i) *∑ S:Finset (Fin r),mC ((-1:ZM p)^S.card)*z45 S (g i)) =B_H (λ s=>eval v (z6 (a_H s) (∑ i:Fin m,mC (α_s i) *∑ S:Finset (Fin r),mC ((-1:ZM p)^S.card)*z45 S (g i))))) :
  z100 Γ g Δ:=by
 classical
 let H_poly:MP (Fin ((r+1)*n)) (ZM p) :=
  ∑ i:Fin m,mC (α_s i) *∑ S:Finset (Fin r),mC ((-1:ZM p)^S.card)*z45 S (g i)
 let α_viol:Fin m->Finset (Fin r)->ZM p:=λ i S=>((-1:ZM p)^S.card)*α_s i;let G'_idx:Finset (Fin m):=FU.filter (λ i=>α_s i≠0);let Tup:=Fin t × ↥G'_idx × Finset (Fin r);set l:NN:=FC Tup;let eL:Fin l ≃ Tup:=(equivFin _).symm
 have hl_le:l<=Γ m:=by
  dsimp[l,Tup];rw[card_prod,card_prod,card_fin,card_coe,card_finset,card_fin];have hG_le:G'_idx.card<=m:=(card_le_univ G'_idx).trans (by simp)
  calc
   t*(G'_idx.card*2^r)=t*G'_idx.card*2^r:=by ring
   _ <=t*m*2^r:=mul_le_mul_right _ (mul_le_mul_left _ hG_le)
   _ <=Γ m:=ht_le
 let dirOf:Fin t->Finset (Fin r)->Fin n->ZM p:=λ s S j =>
  a_H s (finProdFinEquiv (0,j))+∑ u∈S,a_H s (finProdFinEquiv (u.succ,j))
 let h_list:Fin l->MP (Fin n) (ZM p):=λ idx =>
  let q:=eL idx
  z6 (dirOf q.1 q.2.2) (g q.2.1.val)
 let Jh_list:Fin l->Finset (Fin r):=λ idx=>(eL idx).2.2
 let H_comb:(Fin l->ZM p)->ZM p:=λ vals =>
  B_H (λ s=>∑ i:↥G'_idx,α_s i.val *∑ S:Finset (Fin r),((-1:ZM p)^S.card)*vals (eL.symm (s,i,S)))
 refine⟨r,α_viol,l,hl_le,h_list,Jh_list,H_comb,?_,?_,?_,?_⟩
 .
  intro i S hne';have hα0:α_s i≠0:=λ h0=>hne' (by simp[α_viol,h0]);have hpr:=hsupp i hα0;have hS_le:S.card<=r:=(card_le_univ S).trans (by simp)
  exact⟨hpr.1,hS_le.trans hpr.2⟩
 .
  obtain⟨i_w,hi_w⟩:=hne
  exact⟨i_w,∅,by simp[α_viol,hi_w]⟩
 .
  intro idx;refine⟨(eL idx).2.1.val,⟨∅,?_⟩,dirOf (eL idx).1 (eL idx).2.2,rfl⟩;have hα0:α_s (eL idx).2.1.val≠0:=(mf.mp (eL idx).2.1.property).2;simp[α_viol,hα0]
 .
  intro W z
  set v_in:Fin ((r+1)*n)->ZM p :=λ idx=>Fin.cases W z (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hLHS:∑ i:Fin m,∑ S:Finset (Fin r),α_viol i S*eval (W+∑ u∈S,z u) (g i) =
    eval v_in H_poly:=by
   dsimp[H_poly,α_viol,v_in];simp only[map_sum,map_mul,eval_C,z73,mul_sum]
   refine scg rfl λ i _=>scg rfl λ S _=>by ring
  rw[hLHS,hB_H v_in];congr 1;funext s;rw[z46]
  have hshift:∀ (S:Finset (Fin r)) (i:Fin m),
    eval (v_in+a_H s) (z45 S (g i)) -
    eval v_in (z45 S (g i)) =
    eval (W+∑ u∈S,z u) (z6 (dirOf s S) (g i)):=by
   intro S i
   have hv_add:v_in+a_H s =
     (λ idx:Fin ((r+1)*n) =>Fin.cases (W+λ j=>a_H s (finProdFinEquiv (0,j))) (λ u j=>z u j+a_H s (finProdFinEquiv (u.succ,j))) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2):=by
    funext idx
    rcases hbj:finProdFinEquiv.symm idx with ⟨b,j⟩
    have hidx:finProdFinEquiv (b,j)=idx:=by rw[<- hbj,finProdFinEquiv.apply_symm_apply]
    rw[<- hidx,Pi.add_apply];dsimp[v_in];rw[symm_apply_apply]
    refine Fin.cases (by simp) (λ u=>by simp) b
   rw[hv_add,z73,z73,z46]
   have harg:(W+λ j=>a_H s (finProdFinEquiv (0,j))) +
     ∑ u∈S,(λ j=>z u j+a_H s (finProdFinEquiv (u.succ,j))) =
     W+∑ u∈S,z u+dirOf s S:=by
    funext j;simp only[Pi.add_apply,Finset.sum_apply,dirOf];rw[sum_add_distrib];ring
   rw[harg]
  dsimp only[H_poly,H_comb];simp only[map_sum,map_mul,eval_C,<- sum_sub_distrib,<- mul_sub,hshift];rw[<- sum_filter_add_sum_filter_not FU (λ i:Fin m=>α_s i≠0)]
  have hzero:∑ i∈FU.filter (λ i:Fin m=>¬ α_s i≠0),
    α_s i*∑ S:Finset (Fin r),((-1:ZM p)^S.card) *eval (W+∑ u∈S,z u) (z6 (dirOf s S) (g i))=0:=by
   refine sum_eq_zero λ i hi=>?_
   have h0:α_s i=0:=by simpa using (mf.mp hi).2
   simp[h0]
  rw[hzero,add_zero];change ∑ i∈G'_idx,_=∑ i:↥G'_idx,_;rw[<- sum_attach G'_idx];change ∑ i:↥G'_idx,_=∑ i:↥G'_idx,_;refine scg rfl λ i _=>?_;apply congrArg (α_s i.val*·);refine scg rfl λ S _=>?_;simp only[h_list,Jh_list,apply_symm_apply]
private lemma z166 {p n:NN} [NeZero p] :
  ∀ {r:NN},1<=r ->
  ∀ (x0:Fin n->ZM p) (H_poly:MP (Fin ((r+1)*n)) (ZM p)),(∑ q:(Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p),eC p (eval (λ idx:Fin ((r+1)*n) =>Fin.cases (x0+∑ j:Fin r,q.1 j) q.2 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) H_poly)) / (FC ((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)):CC) =(∑ v:Fin ((r+1)*n)->ZM p,eC p (eval v H_poly)) / ((p:CC)^((r+1)*n)):=by
 intro r hr x0 H_poly;obtain⟨r',rfl⟩:∃ r',r=r'+1:=⟨r-1,by omega⟩;let eW:((Fin (r'+1)->Fin n->ZM p) × (Fin (r'+1)->Fin n->ZM p)) ≃
   (Fin r'->Fin n->ZM p) × (Fin ((r'+1+1)*n)->ZM p) :=
  {
   toFun:=λ q =>
    (λ j=>q.1 j.succ,λ idx=>Fin.cases (x0+∑ j:Fin (r'+1),q.1 j) q.2 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
   invFun:=λ t =>
    (Fin.cons ((λ a=>t.2 (finProdFinEquiv (0,a)))-x0 - ∑ j:Fin r',t.1 j) t.1,λ j a=>t.2 (finProdFinEquiv (j.succ,a)))
   left_inv:=λ q=>by
    apply Prod.ext
    .
     funext j
     refine Fin.cases ?_ (λ j'=>by simp) j
     simp only[Fin.cons_zero,symm_apply_apply,Fin.cases_zero,Fin.sum_univ_succ];funext a;simp only[Pi.sub_apply,Pi.add_apply];ring
    . funext j a;simp
   right_inv:=λ t=>by
    apply Prod.ext
    . funext j;simp
    .
     funext idx
     rcases hba:finProdFinEquiv.symm idx with ⟨b,a⟩
     have hidx:finProdFinEquiv (b,a)=idx:=by rw[<- hba,finProdFinEquiv.apply_symm_apply]
     rw[<- hidx];dsimp only;rw[symm_apply_apply]
     refine Fin.cases ?_ (λ j=>by simp) b
     simp only[Fin.cases_zero,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
     simp only[Pi.add_apply,Pi.sub_apply];ring }
 rw[<- sum_comp eW.symm,sum_prod_type]
 have hterm_eq:∀ (rest:Fin r'->Fin n->ZM p) (v:Fin ((r'+1+1)*n)->ZM p),
   (λ idx:Fin ((r'+1+1)*n) =>Fin.cases (x0+∑ j:Fin (r'+1),(eW.symm (rest,v)).1 j) (eW.symm (rest,v)).2 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)=v:=λ rest v =>
  congrArg Prod.snd (eW.apply_symm_apply (rest,v))
 simp_rw[hterm_eq,scs,card_univ,nsmul_eq_mul]
 have hcard_eW:(FC ((Fin (r'+1)->Fin n->ZM p) × (Fin (r'+1)->Fin n->ZM p)):CC) =
   (FC (Fin r'->Fin n->ZM p):CC)*((p:CC)^((r'+1+1)*n)):=by
  rw[card_congr eW,card_prod];simp[card_pi,ZMod.card,<- pow_mul,mul_comm]
 rw[hcard_eW,mul_div_mul_left _ _ (ncn.mpr card_ne_zero)]
lemma z71 {p d k:NN} (hp:p.Prime) [NeZero p]
  (hIH:∀ d' < d,∀ ρ:RR,0 < ρ->∃ T:NN,∀ (N:NN) (Q:MP (Fin N) (ZM p)),Q.totalDegree<=d' ->ρ<=bias (λ x=>eval x Q) ->HasDerivRankAtMost Q T)
  (γ:NN->RR) (hγ:∀ m,0 < γ m) :
  ∃ Γ:NN->NN,∀ {n m:NN} (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN),z15 Γ g Δ ->(∀ i,(g i).totalDegree < d) ->∀ (x:Finset (Fin k)->Fin n->ZM p)
     (a:Finset (Fin k)->Fin k->ZM p),
     (∀ I u,a I u≠0<->u∈I) ->
     let Pairs:Finset (Fin m × Finset (Fin k)) :=
      FU.filter (λ p=>1<=Δ p.1/\1<=p.2.card/\p.2.card<=Δ p.1)
     ∀ (v:↥Pairs->ZM p),
      |(((FU.filter (λ y:Fin k->Fin n->ZM p =>
        ∀ pr:↥Pairs,eval (x pr.val.2+∑ u∈pr.val.2,a pr.val.2 u•y u) (g pr.val.1) =v pr)).card:RR)/((p:RR)^(k*n))) -
       ((p:RR)⁻¹)^Pairs.card|<=γ m*((p:RR)⁻¹)^Pairs.card:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩
 have hT_ex:∀ m:NN,∃ T:NN,∀ d' < d,
   ∀ (N:NN) (Q:MP (Fin N) (ZM p)),Q.totalDegree<=d' ->(γ m*((p:RR)⁻¹)^(m*2^k))^(2^k)<=bias (λ x=>eval x Q) ->HasDerivRankAtMost Q T:=by
  intro m;set ρ':RR:=(γ m*((p:RR)⁻¹)^(m*2^k))^(2^k)
  have hρ'_pos:0 < ρ':=by
   have hp_pos:(0:RR) < (p:RR):=ncp.mpr hp.pos
   have:=hγ m;positivity
  have h1:∀ j:Fin d,∃ T:NN,∀ (N:NN) (Q:MP (Fin N) (ZM p)),Q.totalDegree<=j.val ->
    ρ'<=bias (λ x=>eval x Q)->HasDerivRankAtMost Q T :=
   λ j=>hIH j.val j.isLt ρ' hρ'_pos
  choose Ts hTs using h1
  refine⟨FU.sup Ts,λ d' hd' N Q hQdeg hQb=>?_⟩;exact (hTs ⟨d',hd'⟩ N Q hQdeg hQb).mono (le_sup (mu ⟨d',hd'⟩))
 choose T_bound hT_bound using hT_ex
 let Γ:NN->NN:=λ m=>T_bound m*m*2^k;refine⟨Γ,?_⟩;intro n m g Δ hreg hg_deg x a ha Pairs v
 have hPairs_le:Pairs.card<=m*2^k:=by
  calc
   Pairs.card<=FC (Fin m × Finset (Fin k)):=card_le_univ _
   _ =m*2^k:=by rw[card_prod,card_fin,card_finset,card_fin]
 let eP:Fin Pairs.card ≃ ↥Pairs:=(equivFinOfCardEq (card_coe Pairs)).symm
 let Φ:(Fin k->Fin n->ZM p)->Fin Pairs.card->ZM p:=λ y j =>
  let pr:=(eP j).val
  eval (x pr.2+∑ u∈pr.2,a pr.2 u•y u) (g pr.1)
 have hcard_Ω:(FC (Fin k->Fin n->ZM p):RR)=(p:RR)^(k*n):=by
  simp[card_pi,ZMod.card,<- pow_mul,mul_comm]
 have hfilt_eq :
   (FU.filter (λ y:Fin k->Fin n->ZM p =>∀ pr:↥Pairs,eval (x pr.val.2+∑ u∈pr.val.2,a pr.val.2 u•y u) (g pr.val.1)=v pr)).card =
   (FU.filter (λ y:Fin k->Fin n->ZM p=>Φ y=λ j=>v (eP j))).card:=by
  congr 1;ext y;simp only[mf,mu,true_and,Φ];constructor
  . intro h;funext j;exact h (eP j)
  . intro h pr;have:=congrFun h (eP.symm pr);simpa using this
 rw[hfilt_eq,<- hcard_Ω];refine z101 hp Φ (by have:=hγ m;positivity) (λ c hc_ne=>?_) (λ j=>v (eP j))
 by_contra hgt
 push Not at hgt;set ρ:RR:=γ m*((p:RR)⁻¹)^Pairs.card
 have hρ_ge:γ m*((p:RR)⁻¹)^(m*2^k)<=ρ:=by
  dsimp[ρ];have hp1:(p:RR)⁻¹<=1:=inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hpow:((p:RR)⁻¹)^(m*2^k)<=((p:RR)⁻¹)^Pairs.card :=
   pow_le_pow_of_le_one (by positivity) hp1 hPairs_le
  have:=hγ m
  nlinarith
 let α_raw:Fin m->Finset (Fin k)->ZM p:=λ i I =>
  if hmem:(i,I)∈Pairs then c (eP.symm ⟨(i,I),hmem⟩) else 0
 have hsum_c:∀ y:Fin k->Fin n->ZM p,
   ∑ j:Fin Pairs.card,c j*Φ y j =∑ i:Fin m,∑ I:Finset (Fin k),α_raw i I*eval (x I+∑ u∈I,a I u•y u) (g i):=by
  intro y;rw[<- sum_comp eP.symm];rw[<- Fintype.sum_prod_type',<- sum_filter_add_sum_filter_not FU (λ pr=>pr∈Pairs)]
  have hzero:∑ pr∈FU.filter (λ pr=>pr∉Pairs),
    α_raw pr.1 pr.2*eval (x pr.2+∑ u∈pr.2,a pr.2 u•y u) (g pr.1)=0:=by
   refine sum_eq_zero λ pr hpr=>?_;have hn:pr∉Pairs:=(mf.mp hpr).2;simp[α_raw,hn]
  rw[hzero,add_zero]
  have hflt:FU.filter (λ pr=>pr∈Pairs)=Pairs:=by ext pr;simp
  rw[hflt,<- sum_attach Pairs];refine scg rfl λ pr _=>?_;simp[α_raw,Φ,pr.property]
 let S_I:Finset (Finset (Fin k)):=FU.filter (λ I=>∃ i:Fin m,α_raw i I≠0)
 have hS_I_ne:S_I.Nonempty:=by
  have hex:∃ j:Fin Pairs.card,c j≠0:=by
   by_contra hall;push Not at hall;exact hc_ne (funext hall)
  obtain⟨j,hj⟩:=hex;refine⟨(eP j).val.2,mf.mpr ⟨mu _,(eP j).val.1,?_⟩⟩;simp[α_raw,(eP j).property,hj]
 obtain⟨I₀,hI₀_mem,hI₀_max⟩:=exists_max_image S_I Finset.card hS_I_ne;obtain⟨i_w,hi_w⟩:=(mf.mp hI₀_mem).2
 have hI₀_in:(i_w,I₀)∈Pairs:=by
  by_contra hn;simp[α_raw,hn] at hi_w
 have hI₀_pos:1<=I₀.card:=(mf.mp hI₀_in).2.2.1;set r:NN:=I₀.card;have hr_le:r<=k:=(card_le_univ I₀).trans (by simp);let eI0:Fin r ≃ ↥I₀:=(equivFinOfCardEq (card_coe I₀)).symm
 let splitY:(Fin r->Fin n->ZM p) × (↥I₀ᶜ->Fin n->ZM p) ≃ (Fin k->Fin n->ZM p) :=
  {
   toFun:=λ q u =>
    if hu:u∈I₀ then (a I₀ u)⁻¹•q.1 (eI0.symm ⟨u,hu⟩) else q.2 ⟨u,mc.mpr hu⟩
   invFun:=λ y =>
    (λ j=>a I₀ (eI0 j).val•y (eI0 j).val,λ u=>y u.val)
   left_inv:=λ q=>by
    apply Prod.ext
    .
     funext j;have ha0:a I₀ (eI0 j).val≠0:=(ha I₀ _).mpr (eI0 j).property;simp[ (eI0 j).property,smul_smul,mul_inv_cancel₀ ha0 ]
    .
     funext u;have hu:u.val∉I₀:=mc.mp u.property;simp[hu]
   right_inv:=λ y=>by
    funext u
    by_cases hu:u∈I₀
    .
     have ha0:a I₀ u≠0:=(ha I₀ u).mpr hu;simp[hu,smul_smul,inv_mul_cancel₀ ha0]
    . simp[hu] }
 let h_fun:(Fin r->Fin n->ZM p)->(↥I₀ᶜ->Fin n->ZM p)->ZM p :=
  λ y1 y2=>∑ j:Fin Pairs.card,c j*Φ (splitY (y1,y2)) j
 have hbias_h:ρ < z48 (λ q:(Fin r->Fin n->ZM p) × (↥I₀ᶜ->Fin n->ZM p)=>h_fun q.1 q.2):=by
  have heq:z48 (λ q:(Fin r->Fin n->ZM p) × (↥I₀ᶜ->Fin n->ZM p)=>h_fun q.1 q.2) =
    z48 (λ y:Fin k->Fin n->ZM p=>∑ j:Fin Pairs.card,c j*Φ y j):=by
   unfold z48;rw[card_congr splitY,<- sum_comp splitY]
  rw[heq];exact hgt
 have hbd_bias:=z84 h_fun
 have hρ'_le:(γ m*((p:RR)⁻¹)^(m*2^k))^(2^k) <=
   z48 (λ q:((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)) × (↥I₀ᶜ->Fin n->ZM p) =>z58 h_fun q.1.1 q.1.2 q.2):=by
  have h1:(γ m*((p:RR)⁻¹)^(m*2^k))^(2^k)<=ρ^(2^r):=by
   have hρ_le1:ρ<=1:=by
    dsimp[ρ]
    by_contra hgt1;push Not at hgt1
    have hle1:z48 (λ y:Fin k->Fin n->ZM p=>∑ j:Fin Pairs.card,c j*Φ y j)<=1:=by
     unfold z48;rw[norm_div,norm_natCast];have hpos:(0:RR) < (FC (Fin k->Fin n->ZM p):RR):=ncp.mpr card_pos;rw[div_le_one hpos]
     calc
      ‖∑ y,eC p _‖<=∑ _y,(1:RR):=(norm_sum_le _ _).trans (sum_le_sum λ _ _=>by rw[z44])
      _ =_:=by simp
    linarith
   have h2r:2^r<=2^k:=pow_le_pow_right (by norm_num) hr_le
   calc
    (γ m*((p:RR)⁻¹)^(m*2^k))^(2^k)
     <= ρ^(2^k):=pow_le_pow_left₀ (by have:=hγ m;positivity) hρ_ge _
    _ <=ρ^(2^r):=pow_le_pow_of_le_one (by have:=hγ m;positivity) hρ_le1 h2r
  have h2:ρ^(2^r) <=
    (z48 (λ q:(Fin r->Fin n->ZM p) × (↥I₀ᶜ->Fin n->ZM p)=>h_fun q.1 q.2))^(2^r) :=
   pow_le_pow_left₀ (by have:=hγ m;positivity) hbias_h.le _
  exact (h1.trans h2).trans hbd_bias
 let H_poly:MP (Fin ((r+1)*n)) (ZM p) :=
  ∑ i:Fin m,mC (α_raw i I₀) *∑ S:Finset (Fin r),mC ((-1:ZM p)^S.card)*z45 S (g i)
 have hbd_eval:∀ y1 z1 y2,
   z58 h_fun y1 z1 y2 =eval (λ idx:Fin ((r+1)*n) =>Fin.cases (x I₀+∑ j:Fin r,y1 j) z1 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) H_poly:=by
  intro y1 z1 y2;unfold z58;simp_rw[h_fun,hsum_c,mul_sum];rw[sum_comm]
  have hinner_i:∀ i:Fin m,
    ∑ S:Finset (Fin r),∑ I:Finset (Fin k),((-1:ZM p)^S.card)*(α_raw i I *eval (x I+∑ u∈I,a I u•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u) (g i)) =
    α_raw i I₀*∑ S:Finset (Fin r),((-1:ZM p)^S.card) *eval ((x I₀+∑ j:Fin r,y1 j)+∑ j∈S,z1 j) (g i):=by
   intro i;rw[sum_comm,sum_eq_single I₀]
   .
    rw[mul_sum];refine scg rfl λ S _=>?_
    have harg:x I₀+∑ u∈I₀,a I₀ u•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u =
      (x I₀+∑ j:Fin r,y1 j)+∑ j∈S,z1 j:=by
     have hsum_I0:∑ u∈I₀,a I₀ u•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u =
       ∑ j:Fin r,(if j∈S then y1 j+z1 j else y1 j):=by
      rw[<- sum_attach I₀];change ∑ u:↥I₀,a I₀ u.val•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u.val=_;rw[<- sum_comp eI0];refine scg rfl λ j _=>?_;have ha0:a I₀ (eI0 j).val≠0:=(ha I₀ _).mpr (eI0 j).property;simp[splitY,(eI0 j).property,smul_smul,mul_inv_cancel₀ ha0]
     rw[hsum_I0,add_assoc];congr 1
     have hite:∑ j:Fin r,(if j∈S then y1 j+z1 j else y1 j) =
       (∑ j:Fin r,y1 j)+∑ j∈S,z1 j:=by
      have h1:∀ j:Fin r,(if j∈S then y1 j+z1 j else y1 j)=y1 j+(if j∈S then z1 j else 0) :=
       λ j=>by split_ifs <;> simp
      simp_rw[h1,sum_add_distrib,sum_ite_mem,univ_inter]
     exact hite
    rw[harg];ring
   .
    intro I _ hI_ne
    by_cases hα0:α_raw i I=0
    . simp[hα0]
    .
     have hI_le:I.card<=I₀.card:=hI₀_max I (mf.mpr ⟨mu _,i,hα0⟩);have hnot_sub:¬ (I₀⊆I):=λ hsub=>hI_ne (eq_of_subset_of_card_le hsub hI_le).symm;rw[not_subset] at hnot_sub;obtain⟨u₀,hu₀I0,hu₀I⟩:=hnot_sub;set j₀:Fin r:=eI0.symm ⟨u₀,hu₀I0⟩
     have hj₀_not:(eI0 j₀).val∉I:=by simpa[j₀] using hu₀I
     let invS:Finset (Fin r)->Finset (Fin r):=λ S =>
      if j₀∈S then S.erase j₀ else insert j₀ S
     have hval_eq:∀ S:Finset (Fin r),
       (∑ u∈I,a I u•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u) =
       (∑ u∈I,a I u•splitY ((λ j=>if j∈invS S then y1 j+z1 j else y1 j),y2) u):=by
      intro S;refine scg rfl λ u huI=>?_;congr 1
      by_cases huI0:u∈I₀
      .
       simp only[splitY,Equiv.coe_fn_mk,huI0,↓reduceDIte]
       have hj_ne:eI0.symm ⟨u,huI0⟩≠j₀:=λ heq=>by
        have heq':u=u₀:=by simpa[j₀] using congrArg (λ t=>(eI0 t).val) heq
        exact hu₀I (heq' ▸ huI)
       have hiff:eI0.symm ⟨u,huI0⟩∈S<->eI0.symm ⟨u,huI0⟩∈invS S:=by
        dsimp[invS];split_ifs <;> simp[hj_ne]
       simp only[hiff]
      . simp only[splitY,Equiv.coe_fn_mk,huI0,↓reduceDIte]
     rw[<- sum_filter_add_sum_filter_not FU (λ S:Finset (Fin r)=>j₀∈S)]
     have hpair:∑ S∈FU.filter (λ S:Finset (Fin r)=>j₀∈S),
        ((-1:ZM p)^S.card)*(α_raw i I *eval (x I+∑ u∈I,a I u•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u) (g i)) =
       - ∑ S∈FU.filter (λ S:Finset (Fin r)=>j₀∉S),((-1:ZM p)^S.card)*(α_raw i I *eval (x I+∑ u∈I,a I u•splitY ((λ j=>if j∈S then y1 j+z1 j else y1 j),y2) u) (g i)):=by
      rw[<- sum_neg_distrib];refine (Finset.sum_bij (λ S _=>insert j₀ S) ?_ ?_ ?_ ?_).symm
      . intro S _;exact mf.mpr ⟨mu _,mem_insert_self _ _⟩
      .
       intro S₁ h1 S₂ h2 heq;have hn1:=(mf.mp h1).2;have hn2:=(mf.mp h2).2
       have:=congrArg (λ T=>T.erase j₀) heq
       simpa[erase_insert hn1,erase_insert hn2] using this
      .
       intro S hS;have hm:=(mf.mp hS).2
       exact⟨S.erase j₀,mf.mpr ⟨mu _,notMem_erase _ _⟩,insert_erase hm⟩
      .
       intro S hS;have hn:=(mf.mp hS).2;rw[card_insert_of_notMem hn,pow_succ]
       have hinv:invS S=insert j₀ S:=by simp[invS,hn]
       rw[<- hinv,<- hval_eq S];ring
     rw[hpair,neg_add_cancel]
   . intro h;exact (h (mu _)).elim
  simp_rw[hinner_i];dsimp[H_poly];simp only[map_sum,map_mul,eval_C,z73]
 have hbias_H:(γ m*((p:RR)⁻¹)^(m*2^k))^(2^k) <=
   bias (λ v:Fin ((r+1)*n)->ZM p=>eval v H_poly):=by
  refine hρ'_le.trans (le_of_eq ?_);unfold z48 bias
  have hsum_eq :
    (∑ q:((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)) × (↥I₀ᶜ->Fin n->ZM p),eC p (z58 h_fun q.1.1 q.1.2 q.2)) /
    (FC (((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)) × (↥I₀ᶜ->Fin n->ZM p)):CC) =
    (∑ v:Fin ((r+1)*n)->ZM p,eC p (eval v H_poly)) /
    ((p:CC)^((r+1)*n)):=by
   simp_rw[hbd_eval];rw[sum_prod_type_right];simp only[scs,card_univ,nsmul_eq_mul];rw[card_prod]
   have hc2_ne:(FC (↥I₀ᶜ->Fin n->ZM p):CC)≠0 :=
    ncn.mpr card_ne_zero
   push_cast;rw[mul_comm (FC ((Fin r->Fin n->ZM p) × (Fin r->Fin n->ZM p)):CC),mul_div_mul_left _ _ hc2_ne];exact z166 hI₀_pos (x I₀) H_poly
  rw[hsum_eq]
 have hd_pos:0 < d:=lt_of_le_of_lt (zero_le _) (hg_deg i_w)
 have hH_deg:H_poly.totalDegree<=d-1:=by
  dsimp[H_poly];refine (totalDegree_finsetSum _ _).trans ?_;rw[Finset.sup_le_iff];intro i _;refine (totalDegree_mul _ _).trans ?_;simp only[totalDegree_C,zero_add];refine (totalDegree_finsetSum _ _).trans ?_;rw[Finset.sup_le_iff];intro S _;refine (totalDegree_mul _ _).trans ?_;simp only[totalDegree_C,zero_add];exact (z121 S (g i)).trans (by have:=hg_deg i;omega)
 obtain⟨t,ht_le,a_H,B_H,hB_H⟩:=hT_bound m (d-1) (by omega) ((r+1)*n) H_poly hH_deg hbias_H
 exact hreg.2 (z183 (λ i=>α_raw i I₀) (λ i hα0=>by
   have hin:(i,I₀)∈Pairs:=by by_contra hn;simp[α_raw,hn] at hα0
   have hpr:=(mf.mp hin).2
   exact⟨hpr.1,hpr.2.2⟩)
  ⟨i_w,hi_w⟩
  (mul_le_mul (mul_le_mul_right m ht_le) (pow_le_pow_right (by norm_num) hr_le))
  a_H B_H hB_H)
private lemma z213 {p d n m:NN} (hp:p.Prime) [NeZero p]
  {Γ:NN->NN}
  (hbd1:∀ {n' m':NN} (g:Fin m'->MP (Fin n') (ZM p)) (Δ:Fin m'->NN),z15 Γ g Δ->(∀ i,(g i).totalDegree < d) ->∀ (x:Finset (Fin 1)->Fin n'->ZM p) (a:Finset (Fin 1)->Fin 1->ZM p),(∀ I u,a I u≠0<->u∈I) ->
    let Pairs:Finset (Fin m' × Finset (Fin 1)) :=
     FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
    ∀ v:↥Pairs->ZM p,
     |(((FU.filter (λ y:Fin 1->Fin n'->ZM p =>
       ∀ pr:↥Pairs,eval (x pr.val.2+∑ u∈pr.val.2,a pr.val.2 u•y u) (g pr.val.1) =v pr)).card:RR)/((p:RR)^(1*n'))) -
      ((p:RR)⁻¹)^Pairs.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs.card)
  (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN)
  (hreg:z15 Γ g Δ) (hg_deg:∀ i,(g i).totalDegree < d)
  (c:Fin m->ZM p)
  (hne:∃ x₀:Fin n->ZM p,∀ i,eval x₀ (g i)=c i) :
  let Active:Finset (Fin m):=FU.filter (λ i=>1<=Δ i)
  let R:Finset (Fin n->ZM p) :=
   FU.filter (λ x=>∀ i,eval x (g i)=c i)
  (3/4:RR)*((p:RR)^n*((p:RR)⁻¹)^Active.card)<=(R.card:RR) /\
  (R.card:RR)<=(5/4:RR)*((p:RR)^n*((p:RR)⁻¹)^Active.card):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨x₀,hx₀⟩:=hne;set Active:Finset (Fin m):=FU.filter (λ i=>1<=Δ i);set R:Finset (Fin n->ZM p) :=FU.filter (λ x=>∀ i,eval x (g i)=c i);set Pairs:Finset (Fin m × Finset (Fin 1)) :=FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
 have hfin1_eq:∀ S:Finset (Fin 1),1<=S.card->S={0}:=λ S h1=>by
  obtain⟨u,hu⟩:=cp.mp (by omega:0 < S.card);have hu0:u=0:=Subsingleton.elim _ _;subst hu0;ext v;rw[Subsingleton.elim v 0];simp[hu]
 have hPairs_card:Pairs.card=Active.card:=by
  refine card_bij (λ pr _=>pr.1) ?_ ?_ ?_
  . intro pr hpr;exact mf.mpr ⟨mu _,(mf.mp hpr).2.1⟩
  .
   intro p₁ hp₁ p₂ hp₂ heq;have hS1:=hfin1_eq p₁.2 (mf.mp hp₁).2.2.1;have hS2:=hfin1_eq p₂.2 (mf.mp hp₂).2.2.1;exact Prod.ext heq (hS1.trans hS2.symm)
  .
   intro i hi;have hΔ:1<=Δ i:=(mf.mp hi).2
   exact⟨(i,{0}),mf.mpr ⟨mu _,hΔ,by simp,by simpa using hΔ⟩,rfl⟩
 let a1:Finset (Fin 1)->Fin 1->ZM p:=λ I u=>if u∈I then 1 else 0
 have ha1:∀ I u,a1 I u≠0<->u∈I:=λ I u=>by
  dsimp[a1];split_ifs with h <;> simp[h]
 have hbound:=hbd1 g Δ hreg hg_deg (λ _=>0) a1 ha1 (λ pr=>c pr.val.1);change |(((FU.filter (λ y:Fin 1->Fin n->ZM p =>∀ pr:↥Pairs,eval ((0:Fin n->ZM p)+∑ u∈pr.val.2,a1 pr.val.2 u•y u) (g pr.val.1) =c pr.val.1)).card:RR)/((p:RR)^(1*n))) - ((p:RR)⁻¹)^Pairs.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs.card at hbound
 have hcard_eq:(FU.filter (λ y:Fin 1->Fin n->ZM p =>
   ∀ pr:↥Pairs,eval ((0:Fin n->ZM p)+∑ u∈pr.val.2,a1 pr.val.2 u•y u) (g pr.val.1) =c pr.val.1)).card=R.card:=by
  refine card_bij (λ y _=>y 0) ?_ ?_ ?_
  .
   intro y hy;have hy':=(mf.mp hy).2;refine mf.mpr ⟨mu _,λ i=>?_⟩
   have hdet:=z67 hreg.1 0 0 y (λ _=>x₀) FU (λ j J _ hΔ1 hJΔ=>by
    by_cases hJ0:J=∅
    . simp[hJ0]
    .
     have hJ1:1<=J.card:=cp.mpr (nonempty_iff_ne_empty.mpr hJ0);have hJeq:J={0}:=hfin1_eq J hJ1;have hmem:(j,J)∈Pairs:=mf.mpr ⟨mu _,hΔ1,hJ1,hJΔ⟩;have hval:=hy' ⟨(j,J),hmem⟩;simp only[hJeq,sum_singleton,a1,mem_singleton_self,↓reduceIte,one_smul,zero_add] at hval ⊢
     rw[hval,hx₀ j]) i {0} (subset_univ _)
   simpa[hx₀ i] using hdet
  . intro y₁ _ y₂ _ h;funext u;rw[Subsingleton.elim u 0];exact h
  .
   intro x hx;have hx':=(mf.mp hx).2;refine⟨λ _=>x,mf.mpr ⟨mu _,λ pr=>?_⟩,rfl⟩;have hS:=hfin1_eq pr.val.2 (mf.mp pr.property).2.2.1;simp[hS,a1,hx']
 rw[hcard_eq,hPairs_card,one_mul] at hbound
 have hpn_pos:(0:RR) < (p:RR)^n:=by
  have:(0:RR) < (p:RR):=ncp.mpr hp.pos;positivity
 rw[abs_le] at hbound;constructor
 .
  have h1:(3/4:RR)*((p:RR)⁻¹)^Active.card<=(R.card:RR)/((p:RR)^n):=by linarith
  have:=(le_div_iff₀ hpn_pos).mp h1;linarith
 .
  have h2:(R.card:RR)/((p:RR)^n)<=(5/4:RR)*((p:RR)⁻¹)^Active.card:=by linarith
  have:=(div_le_iff₀ hpn_pos).mp h2;linarith
private lemma z224 {p d n m:NN} (hp:p.Prime) [NeZero p]
  {Γ:NN->NN}
  (hbd_d1:∀ {n' m':NN} (g:Fin m'->MP (Fin n') (ZM p)) (Δ:Fin m'->NN),z15 Γ g Δ->(∀ i,(g i).totalDegree < d) ->∀ (x:Finset (Fin (d+1))->Fin n'->ZM p) (a:Finset (Fin (d+1))->Fin (d+1)->ZM p),(∀ I u,a I u≠0<->u∈I) ->
    let Pairs:Finset (Fin m' × Finset (Fin (d+1))) :=
     FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
    ∀ v:↥Pairs->ZM p,
     |(((FU.filter (λ y:Fin (d+1)->Fin n'->ZM p =>
       ∀ pr:↥Pairs,eval (x pr.val.2+∑ u∈pr.val.2,a pr.val.2 u•y u) (g pr.val.1) =v pr)).card:RR)/((p:RR)^((d+1)*n'))) -
      ((p:RR)⁻¹)^Pairs.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs.card)
  (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN)
  (hreg:z15 Γ g Δ) (hg_deg:∀ i,(g i).totalDegree < d)
  (c:Fin m->ZM p) (x:Fin n->ZM p) (hx:∀ i,eval x (g i)=c i) :
  let Pairs₁:Finset (Fin m × Finset (Fin (d+1))) :=
   FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
  (3/4:RR)*((p:RR)^((d+1)*n)*((p:RR)⁻¹)^Pairs₁.card) <=((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,y u) (g i)=c i)).card:RR):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;set Pairs₁:Finset (Fin m × Finset (Fin (d+1))) :=FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1);let a1:Finset (Fin (d+1))->Fin (d+1)->ZM p:=λ I u=>if u∈I then 1 else 0
 have ha1:∀ I u,a1 I u≠0<->u∈I:=λ I u=>by
  dsimp[a1];split_ifs with h <;> simp[h]
 have hbound:=hbd_d1 g Δ hreg hg_deg (λ _=>x) a1 ha1 (λ pr=>c pr.val.1);change |(((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>∀ pr:↥Pairs₁,eval (x+∑ u∈pr.val.2,a1 pr.val.2 u•y u) (g pr.val.1)=c pr.val.1)).card:RR) / ((p:RR)^((d+1)*n))) - ((p:RR)⁻¹)^Pairs₁.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs₁.card at hbound
 have hfilt_eq:FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>
   ∀ pr:↥Pairs₁,eval (x+∑ u∈pr.val.2,a1 pr.val.2 u•y u) (g pr.val.1)=c pr.val.1) =
   FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,y u) (g i)=c i):=by
  ext y;simp only[mf,mu,true_and];constructor
  .
   intro hy I i
   have hdet:=z67 hreg.1 x x y (λ _=>0) FU (λ j J _ hΔ1 hJΔ=>by
    by_cases hJ0:J=∅
    . simp[hJ0]
    .
     have hJ1:1<=J.card:=cp.mpr (nonempty_iff_ne_empty.mpr hJ0);have hmem:(j,J)∈Pairs₁:=mf.mpr ⟨mu _,hΔ1,hJ1,hJΔ⟩;have hval:=hy ⟨(j,J),hmem⟩
     have hsum:∑ u∈J,a1 J u•y u=∑ u∈J,y u :=
      scg rfl λ u hu=>by simp[a1,hu]
     rw[hsum] at hval
     simpa[hx j] using hval) i I (subset_univ _)
   simpa[hx i] using hdet
  .
   intro hy pr
   have hsum:∑ u∈pr.val.2,a1 pr.val.2 u•y u=∑ u∈pr.val.2,y u :=
    scg rfl λ u hu=>by simp[a1,hu]
   rw[hsum];exact hy pr.val.2 pr.val.1
 rw[hfilt_eq,abs_le] at hbound
 have hpos:(0:RR) < (p:RR)^((d+1)*n):=by
  have:(0:RR) < (p:RR):=ncp.mpr hp.pos;positivity
 have h1:(3/4:RR)*((p:RR)⁻¹)^Pairs₁.card <=
   ((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,y u) (g i)=c i)).card:RR)/((p:RR)^((d+1)*n)):=by
  linarith [hbound.1]
 have:=(le_div_iff₀ hpos).mp h1;linarith
private lemma z223 {p d n m:NN} (hp:p.Prime) [NeZero p]
  {Γ:NN->NN}
  (hbd_2d1:∀ {n' m':NN} (g:Fin m'->MP (Fin n') (ZM p)) (Δ:Fin m'->NN),z15 Γ g Δ->(∀ i,(g i).totalDegree < d) ->∀ (x:Finset (Fin (2*d+1))->Fin n'->ZM p) (a:Finset (Fin (2*d+1))->Fin (2*d+1)->ZM p),(∀ I u,a I u≠0<->u∈I) ->
    let Pairs:Finset (Fin m' × Finset (Fin (2*d+1))) :=
     FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
    ∀ v:↥Pairs->ZM p,
     |(((FU.filter (λ w:Fin (2*d+1)->Fin n'->ZM p =>
       ∀ pr:↥Pairs,eval (x pr.val.2+∑ u∈pr.val.2,a pr.val.2 u•w u) (g pr.val.1) =v pr)).card:RR)/((p:RR)^((2*d+1)*n'))) -
      ((p:RR)⁻¹)^Pairs.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs.card)
  (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN)
  (hreg:z15 Γ g Δ) (hg_deg:∀ i,(g i).totalDegree < d)
  (c:Fin m->ZM p) (x:Fin n->ZM p)
  (I₀:Finset (Fin (d+1))) (hI₀:I₀.Nonempty) :
  let Active:Finset (Fin m):=FU.filter (λ i=>1<=Δ i)
  let Pairs₁:Finset (Fin m × Finset (Fin (d+1))) :=
   FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
  ((FU.filter (λ q:(Fin (d+1)->Fin n->ZM p) × (Fin (d+1)->Fin n->ZM p) =>(∑ u∈I₀,q.1 u=∑ u∈I₀,q.2 u) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.1 u) (g i)=c i) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.2 u) (g i)=c i))).card:RR) <=(5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2):=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;obtain⟨s,hs⟩:=hI₀;set Active:Finset (Fin m):=FU.filter (λ i=>1<=Δ i);set Pairs₁:Finset (Fin m × Finset (Fin (d+1))) :=FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1);set Pairs₂:Finset (Fin m × Finset (Fin (2*d+1))) :=FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
 have hcard_er:FC ↥(FU.erase s)=d:=by
  rw[card_coe,card_erase_of_mem (mu s),card_univ,card_fin];omega
 let eRest:Fin d ≃ ↥(FU.erase s):=(equivFinOfCardEq hcard_er).symm;let embL:Fin d->Fin (2*d+1):=λ j=>⟨j.val+1,by omega⟩;let embR:Fin d->Fin (2*d+1):=λ j=>⟨d+1+j.val,by omega⟩;let LeftSet:Finset (Fin (2*d+1)):=FU.image embL;let RightSet:Finset (Fin (2*d+1)):=FU.image embR;let LeftSide:Finset (Fin (2*d+1)):=insert 0 LeftSet;let RightSide:Finset (Fin (2*d+1)):=insert 0 RightSet
 have h0_notL:(0:Fin (2*d+1))∉LeftSet:=by
  simp[LeftSet,embL,Fin.ext_iff]
 have h0_notR:(0:Fin (2*d+1))∉RightSet:=by
  simp[RightSet,embR,Fin.ext_iff]
 have hLR_disj:Disjoint LeftSet RightSet:=by
  rw[disjoint_left];intro v h1 h2;obtain⟨j₁,_,rfl⟩:=mi.mp h1;obtain⟨j₂,_,h2'⟩:=mi.mp h2
  have:=Fin.mk.inj h2';omega
 let toL:Fin (d+1)->Fin (2*d+1):=λ u =>
  if hu:u=s then 0 else embL (eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩)
 let toR:Fin (d+1)->Fin (2*d+1):=λ u =>
  if hu:u=s then 0 else embR (eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩)
 have htoL_inj:Function.Injective toL:=λ u₁ u₂ h=>by
  dsimp[toL] at h
  split_ifs at h with h1 h2 h2
  . exact h1.trans h2.symm
  . exfalso;exact h0_notL (h ▸ mem_image_of_mem _ (mu _))
  . exfalso;exact h0_notL (h.symm ▸ mem_image_of_mem _ (mu _))
  .
   have hj:eRest.symm ⟨u₁,_⟩=eRest.symm ⟨u₂,_⟩:=Fin.ext (by have:=Fin.mk.inj h;omega);exact congrArg Subtype.val (eRest.symm.injective hj)
 have htoR_inj:Function.Injective toR:=λ u₁ u₂ h=>by
  dsimp[toR] at h
  split_ifs at h with h1 h2 h2
  . exact h1.trans h2.symm
  . exfalso;exact h0_notR (h ▸ mem_image_of_mem _ (mu _))
  . exfalso;exact h0_notR (h.symm ▸ mem_image_of_mem _ (mu _))
  .
   have hj:eRest.symm ⟨u₁,_⟩=eRest.symm ⟨u₂,_⟩:=Fin.ext (by have:=Fin.mk.inj h;omega);exact congrArg Subtype.val (eRest.symm.injective hj)
 have htoL_mem:∀ u,toL u∈LeftSide:=λ u=>by
  dsimp[toL,LeftSide];split_ifs
  . exact mem_insert_self _ _
  . exact mem_insert_of_mem (mem_image_of_mem _ (mu _))
 have htoR_mem:∀ u,toR u∈RightSide:=λ u=>by
  dsimp[toR,RightSide];split_ifs
  . exact mem_insert_self _ _
  . exact mem_insert_of_mem (mem_image_of_mem _ (mu _))
 let I0_L:Finset (Fin (2*d+1)):=(I₀.erase s).image toL;let I0_R:Finset (Fin (2*d+1)):=(I₀.erase s).image toR
 let a2:Finset (Fin (2*d+1))->Fin (2*d+1)->ZM p:=λ T v =>
  if v∉T then 0
  else if (0:Fin (2*d+1))∈T/\T⊆LeftSide/\v∈I0_L then -1
  else if (0:Fin (2*d+1))∈T/\T⊆RightSide/\v∈I0_R then -1
  else 1
 have ha2:∀ T v,a2 T v≠0<->v∈T:=λ T v=>by
  dsimp[a2]
  by_cases hv:v∈T
  .
   simp only[hv,not_true_eq_false,↓reduceIte,iff_true]
   split_ifs <;> simp
  . simp[hv]
 set SubPairs:Finset (Fin m × Finset (Fin (2*d+1))) :=Pairs₂.filter (λ pr=>pr.2⊆LeftSide\/pr.2⊆RightSide)
 have hSubPairs_card:SubPairs.card+Active.card=2*Pairs₁.card:=by
  set SL:Finset (Fin m × Finset (Fin (2*d+1))):=Pairs₂.filter (λ pr=>pr.2⊆LeftSide);set SR:Finset (Fin m × Finset (Fin (2*d+1))):=Pairs₂.filter (λ pr=>pr.2⊆RightSide)
  have hunion:SubPairs=SL ∪ SR:=by ext pr;simp[SubPairs,SL,SR,and_or_left]
  have hSL_card:SL.card=Pairs₁.card:=by
   refine (card_bij (λ pr _=>(pr.1,pr.2.image toL)) ?_ ?_ ?_).symm
   .
    intro pr hpr;have hp':=(mf.mp hpr).2;have hc:(pr.2.image toL).card=pr.2.card:=card_image_of_injective _ htoL_inj;refine mf.mpr ⟨mf.mpr ⟨mu _,hp'.1,hc ▸ hp'.2.1,hc ▸ hp'.2.2⟩,λ v hv=>by obtain⟨u,_,rfl⟩:=mi.mp hv;exact htoL_mem u⟩
   .
    intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1,h2⟩
    exact Prod.ext h1 (image_injective htoL_inj h2)
   .
    intro pr hpr;have h1:=(mf.mp (mf.mp hpr).1).2;have hsub:pr.2⊆LeftSide:=(mf.mp hpr).2;let A:Finset (Fin (d+1)):=FU.filter (λ u=>toL u∈pr.2)
    have hA_img:A.image toL=pr.2:=by
     ext v;simp only[mi,A,mf,mu,true_and];constructor
     . rintro⟨u,hu,rfl⟩;exact hu
     .
      intro hv
      rcases mem_insert.mp (hsub hv) with rfl | hL
      . exact⟨s,by simp[toL,hv],by simp[toL]⟩
      .
       obtain⟨j,_,rfl⟩:=mi.mp hL;have hne:(eRest j).val≠s:=(me.mp (eRest j).property).1;refine⟨(eRest j).val,?_,?_⟩
       . simp[toL,hne];exact hv
       . simp[toL,hne]
    have hAc:A.card=pr.2.card:=by rw[<- hA_img,card_image_of_injective _ htoL_inj]
    exact⟨(pr.1,A),mf.mpr ⟨mu _,h1.1,hAc ▸ h1.2.1,hAc ▸ h1.2.2⟩,Prod.ext rfl hA_img⟩
  have hSR_card:SR.card=Pairs₁.card:=by
   refine (card_bij (λ pr _=>(pr.1,pr.2.image toR)) ?_ ?_ ?_).symm
   .
    intro pr hpr;have hp':=(mf.mp hpr).2;have hc:(pr.2.image toR).card=pr.2.card:=card_image_of_injective _ htoR_inj;refine mf.mpr ⟨mf.mpr ⟨mu _,hp'.1,hc ▸ hp'.2.1,hc ▸ hp'.2.2⟩,λ v hv=>by obtain⟨u,_,rfl⟩:=mi.mp hv;exact htoR_mem u⟩
   .
    intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1,h2⟩
    exact Prod.ext h1 (image_injective htoR_inj h2)
   .
    intro pr hpr;have h1:=(mf.mp (mf.mp hpr).1).2;have hsub:pr.2⊆RightSide:=(mf.mp hpr).2;let A:Finset (Fin (d+1)):=FU.filter (λ u=>toR u∈pr.2)
    have hA_img:A.image toR=pr.2:=by
     ext v;simp only[mi,A,mf,mu,true_and];constructor
     . rintro⟨u,hu,rfl⟩;exact hu
     .
      intro hv
      rcases mem_insert.mp (hsub hv) with rfl | hR
      . exact⟨s,by simp[toR,hv],by simp[toR]⟩
      .
       obtain⟨j,_,rfl⟩:=mi.mp hR;have hne:(eRest j).val≠s:=(me.mp (eRest j).property).1;refine⟨(eRest j).val,?_,?_⟩
       . simp[toR,hne];exact hv
       . simp[toR,hne]
    have hAc:A.card=pr.2.card:=by rw[<- hA_img,card_image_of_injective _ htoR_inj]
    exact⟨(pr.1,A),mf.mpr ⟨mu _,h1.1,hAc ▸ h1.2.1,hAc ▸ h1.2.2⟩,Prod.ext rfl hA_img⟩
  have hinter_card:(SL ∩ SR).card=Active.card:=by
   refine card_bij (λ pr _=>pr.1) ?_ ?_ ?_
   .
    intro pr hpr;have h1:=(mf.mp (mf.mp (Finset.mem_inter.mp hpr).1).1).2.1;exact mf.mpr ⟨mu _,h1⟩
   .
    intro p₁ hp₁ p₂ hp₂ heq
    have hS_eq:∀ pr∈SL ∩ SR,pr.2={0}:=λ pr hpr=>by
     have h1:=mf.mp (Finset.mem_inter.mp hpr).1;have h2:=mf.mp (Finset.mem_inter.mp hpr).2;have hne:pr.2.Nonempty:=cp.mp (by have:=(mf.mp h1.1).2.2.1;omega);ext v;simp only[mem_singleton];constructor
     .
      intro hv
      rcases mem_insert.mp (h1.2 hv) with rfl | hL
      . rfl
      .
       rcases mem_insert.mp (h2.2 hv) with rfl | hR
       . rfl
       . exact (disjoint_left.mp hLR_disj hL hR).elim
     .
      rintro rfl;obtain⟨v,hv⟩:=hne
      rcases mem_insert.mp (h1.2 hv) with rfl | hL
      . exact hv
      .
       rcases mem_insert.mp (h2.2 hv) with rfl | hR
       . exact hv
       . exact (disjoint_left.mp hLR_disj hL hR).elim
    exact Prod.ext heq ((hS_eq p₁ hp₁).trans (hS_eq p₂ hp₂).symm)
   .
    intro i hi;have hΔ:1<=Δ i:=(mf.mp hi).2;refine⟨(i,{0}),Finset.mem_inter.mpr ⟨?_,?_⟩,rfl⟩
    .
     exact mf.mpr ⟨mf.mpr ⟨mu _,hΔ,by simp,by simpa using hΔ⟩,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    .
     exact mf.mpr ⟨mf.mpr ⟨mu _,hΔ,by simp,by simpa using hΔ⟩,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
  rw[hunion,<- hinter_card,card_union_add_card_inter,hSL_card,hSR_card];ring
 let toW:(Fin (d+1)->Fin n->ZM p) × (Fin (d+1)->Fin n->ZM p) ->
   (Fin (2*d+1)->Fin n->ZM p):=λ q v =>
  if hv0:v.val=0 then ∑ u∈I₀,q.1 u
  else if hvL:v.val<=d then q.1 (eRest ⟨v.val-1,by omega⟩).val
  else q.2 (eRest ⟨v.val-d-1,by omega⟩).val
 have htoW_eval:∀ q:(Fin (d+1)->Fin n->ZM p) × (Fin (d+1)->Fin n->ZM p),
   ∑ u∈I₀,q.1 u=∑ u∈I₀,q.2 u ->
   (∀ T⊆LeftSide,∃ I:Finset (Fin (d+1)),∑ v∈T,a2 T v•toW q v=∑ u∈I,q.1 u) /\
   (∀ T⊆RightSide,∃ I:Finset (Fin (d+1)),∑ v∈T,a2 T v•toW q v=∑ u∈I,q.2 u):=by
  intro q hsum_eq
  have htoW_toL:∀ u:Fin (d+1),u≠s->toW q (toL u)=q.1 u:=by
   intro u hu
   have hval:(toL u).val=(eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩).val+1:=by
    simp[toL,hu,embL]
   have hne0:(toL u).val≠0:=by omega
   have hle:(toL u).val<=d:=by have:=(eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩).isLt;omega
   dsimp only[toW];rw[dif_neg hne0,dif_pos hle]
   have hfin:(⟨(toL u).val-1,by omega⟩:Fin d)=eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩ :=
    Fin.ext (by dsimp;omega)
   rw[hfin,apply_symm_apply]
  have htoW_toR:∀ u:Fin (d+1),u≠s->toW q (toR u)=q.2 u:=by
   intro u hu
   have hval:(toR u).val=d+1+(eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩).val:=by
    simp[toR,hu,embR]
   have hne0:(toR u).val≠0:=by omega
   have hnle:¬ (toR u).val<=d:=by omega
   dsimp only[toW];rw[dif_neg hne0,dif_neg hnle]
   have hfin:(⟨(toR u).val-d-1,by omega⟩:Fin d)=eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩ :=
    Fin.ext (by dsimp;omega)
   rw[hfin,apply_symm_apply]
  have h0_val:toW q 0=∑ u∈I₀,q.1 u:=by simp[toW]
  constructor
  .
   intro T hTL;let A:Finset (Fin (d+1)):=(FU.erase s).filter (λ u=>toL u∈T)
   have hA_img:A.image toL=T.erase 0:=by
    ext v;simp only[mi,A,mf,me,mu,and_true];constructor
    .
     rintro⟨u,⟨hus,huT⟩,rfl⟩;refine⟨?_,huT⟩;dsimp only[toL];rw[dif_neg hus];intro h;have h1:=congrArg Fin.val h;simp[embL] at h1
    .
     rintro⟨hv0,hvT⟩
     rcases mem_insert.mp (hTL hvT) with rfl | hL
     . exact (hv0 rfl).elim
     .
      obtain⟨j,_,rfl⟩:=mi.mp hL;have hus:(eRest j).val≠s:=(me.mp (eRest j).property).1;refine⟨(eRest j).val,⟨hus,?_⟩,?_⟩
      . simp[toL,hus];exact hvT
      . simp[toL,hus]
   by_cases h0T:(0:Fin (2*d+1))∈T
   .
    refine⟨insert s (symmDiff A (I₀.erase s)),?_⟩
    have hs_not:s∉symmDiff A (I₀.erase s):=by
     simp[mem_symmDiff,A]
    rw[sum_insert hs_not,<- add_sum_erase T _ h0T,<- hA_img,sum_image (λ a _ b _ h=>htoL_inj h)]
    have ha0:a2 T 0=1:=by
     have h0_not_I0L:(0:Fin (2*d+1))∉I0_L:=by
      intro hm;obtain⟨u,hu,h0u⟩:=mi.mp hm;have hus:u≠s:=(me.mp hu).1;exact h0_notL (h0u ▸ (by simp[toL,hus,LeftSet]:toL u∈LeftSet))
     have h0_not_I0R:(0:Fin (2*d+1))∉I0_R:=by
      intro hm;obtain⟨u,hu,h0u⟩:=mi.mp hm;have hus:u≠s:=(me.mp hu).1;exact h0_notR (h0u ▸ (by simp[toR,hus,RightSet]:toR u∈RightSet))
     simp[a2,h0T,h0_not_I0L,h0_not_I0R]
    rw[ha0,one_smul,h0_val,<- add_sum_erase I₀ q.1 hs]
    have hsumA:∑ u∈A,a2 T (toL u)•toW q (toL u) =
      (∑ u∈A \ (I₀.erase s),q.1 u)-(∑ u∈A ∩ (I₀.erase s),q.1 u):=by
     have hpart:∀ u∈A,a2 T (toL u)•toW q (toL u) =
       if u∈I₀.erase s then -q.1 u else q.1 u:=by
      intro u hu;have hus:u≠s:=(me.mp (mf.mp hu).1).1;have huT:toL u∈T:=(mf.mp hu).2;rw[htoW_toL u hus]
      have hmemL:toL u∈I0_L<->u∈I₀.erase s :=
       ⟨λ h=>by obtain⟨v,hv,hveq⟩:=mi.mp h;rwa[<- htoL_inj hveq],λ h=>mem_image_of_mem _ h⟩
      have hnotR:toL u∉I0_R:=by
       intro h;obtain⟨v,hv,hveq⟩:=mi.mp h;have hvs:v≠s:=(me.mp hv).1
       have h1:toL u∈LeftSet:=by simp[toL,hus,LeftSet]
       have h2:toR v∈RightSet:=by simp[toR,hvs,RightSet]
       exact disjoint_left.mp hLR_disj h1 (hveq ▸ h2)
      dsimp[a2];simp only[huT,not_true_eq_false,↓reduceIte,h0T,hTL,true_and,hmemL,hnotR,and_false]
      split_ifs <;> simp
     rw[scg rfl hpart]
     conv_lhs=>rw[<- sdiff_union_inter A (I₀.erase s)]
     rw[sum_union (disjoint_sdiff_inter _ _)]
     have h1:∑ u∈A \ I₀.erase s,(if u∈I₀.erase s then -q.1 u else q.1 u) =
       ∑ u∈A \ I₀.erase s,q.1 u :=
      scg rfl λ u hu=>if_neg (ms.mp hu).2
     have h2:∑ u∈A ∩ I₀.erase s,(if u∈I₀.erase s then -q.1 u else q.1 u) =
       - ∑ u∈A ∩ I₀.erase s,q.1 u:=by
      rw[<- sum_neg_distrib];exact scg rfl λ u hu=>if_pos (Finset.mem_inter.mp hu).2
     rw[h1,h2,sub_eq_add_neg]
    rw[hsumA]
    have hI0_sp:∑ u∈I₀.erase s,q.1 u =
      (∑ u∈(I₀.erase s) \ A,q.1 u)+(∑ u∈A ∩ (I₀.erase s),q.1 u):=by
     conv_lhs=>rw[<- sdiff_union_inter (I₀.erase s) A]
     rw[sum_union (disjoint_sdiff_inter _ _),inter_comm]
    have hsymm_sp:∑ u∈symmDiff A (I₀.erase s),q.1 u =
      (∑ u∈A \ (I₀.erase s),q.1 u)+(∑ u∈(I₀.erase s) \ A,q.1 u):=by
     rw[Finset.symmDiff_def,sum_union (disjoint_left.mpr λ u h1 h2=>(ms.mp h1).2 (ms.mp h2).1)]
    rw[hI0_sp,hsymm_sp];abel
   .
    refine⟨A,?_⟩
    have h1:∑ v∈T,a2 T v•toW q v=∑ v∈T,toW q v :=
     scg rfl λ v hv=>by simp[a2,hv,h0T]
    rw[h1,<- erase_eq_of_notMem h0T,<- hA_img,sum_image (λ a _ b _ h=>htoL_inj h)];exact scg rfl λ u hu=>htoW_toL u (me.mp (mf.mp hu).1).1
  .
   intro T hTR;let B:Finset (Fin (d+1)):=(FU.erase s).filter (λ u=>toR u∈T)
   have hB_img:B.image toR=T.erase 0:=by
    ext v;simp only[mi,B,mf,me,mu,and_true];constructor
    .
     rintro⟨u,⟨hus,huT⟩,rfl⟩;refine⟨?_,huT⟩;dsimp only[toR];rw[dif_neg hus];intro h;have h1:=congrArg Fin.val h;simp[embR] at h1
    .
     rintro⟨hv0,hvT⟩
     rcases mem_insert.mp (hTR hvT) with rfl | hR
     . exact (hv0 rfl).elim
     .
      obtain⟨j,_,rfl⟩:=mi.mp hR;have hus:(eRest j).val≠s:=(me.mp (eRest j).property).1;refine⟨(eRest j).val,⟨hus,?_⟩,?_⟩
      . simp[toR,hus];exact hvT
      . simp[toR,hus]
   by_cases h0T:(0:Fin (2*d+1))∈T
   .
    refine⟨insert s (symmDiff B (I₀.erase s)),?_⟩
    have hs_not:s∉symmDiff B (I₀.erase s):=by simp[mem_symmDiff,B]
    rw[sum_insert hs_not,<- add_sum_erase T _ h0T,<- hB_img,sum_image (λ a _ b _ h=>htoR_inj h)]
    have ha0:a2 T 0=1:=by
     have h0_not_I0L:(0:Fin (2*d+1))∉I0_L:=by
      intro hm;obtain⟨u,hu,h0u⟩:=mi.mp hm;have hus:u≠s:=(me.mp hu).1;exact h0_notL (h0u ▸ (by simp[toL,hus,LeftSet]:toL u∈LeftSet))
     have h0_not_I0R:(0:Fin (2*d+1))∉I0_R:=by
      intro hm;obtain⟨u,hu,h0u⟩:=mi.mp hm;have hus:u≠s:=(me.mp hu).1;exact h0_notR (h0u ▸ (by simp[toR,hus,RightSet]:toR u∈RightSet))
     simp[a2,h0T,h0_not_I0L,h0_not_I0R]
    rw[ha0,one_smul,h0_val,hsum_eq,<- add_sum_erase I₀ q.2 hs]
    have hsumB:∑ u∈B,a2 T (toR u)•toW q (toR u) =
      (∑ u∈B \ (I₀.erase s),q.2 u)-(∑ u∈B ∩ (I₀.erase s),q.2 u):=by
     have hpart:∀ u∈B,a2 T (toR u)•toW q (toR u) =
       if u∈I₀.erase s then -q.2 u else q.2 u:=by
      intro u hu;have hus:u≠s:=(me.mp (mf.mp hu).1).1;have huT:toR u∈T:=(mf.mp hu).2;rw[htoW_toR u hus]
      have hmemR:toR u∈I0_R<->u∈I₀.erase s :=
       ⟨λ h=>by obtain⟨v,hv,hveq⟩:=mi.mp h;rwa[<- htoR_inj hveq],λ h=>mem_image_of_mem _ h⟩
      have hnotL:toR u∉I0_L:=by
       intro h;obtain⟨v,hv,hveq⟩:=mi.mp h;have hvs:v≠s:=(me.mp hv).1
       have h1:toL v∈LeftSet:=by simp[toL,hvs,LeftSet]
       have h2:toR u∈RightSet:=by simp[toR,hus,RightSet]
       exact disjoint_left.mp hLR_disj h1 (hveq.symm ▸ h2)
      dsimp[a2];simp only[huT,not_true_eq_false,↓reduceIte,h0T,hTR,true_and,hmemR,hnotL,and_false]
      split_ifs <;> simp
     rw[scg rfl hpart]
     conv_lhs=>rw[<- sdiff_union_inter B (I₀.erase s)]
     rw[sum_union (disjoint_sdiff_inter _ _)]
     have h1:∑ u∈B \ I₀.erase s,(if u∈I₀.erase s then -q.2 u else q.2 u) =
       ∑ u∈B \ I₀.erase s,q.2 u :=
      scg rfl λ u hu=>if_neg (ms.mp hu).2
     have h2:∑ u∈B ∩ I₀.erase s,(if u∈I₀.erase s then -q.2 u else q.2 u) =
       - ∑ u∈B ∩ I₀.erase s,q.2 u:=by
      rw[<- sum_neg_distrib];exact scg rfl λ u hu=>if_pos (Finset.mem_inter.mp hu).2
     rw[h1,h2,sub_eq_add_neg]
    rw[hsumB]
    have hI0_sp:∑ u∈I₀.erase s,q.2 u =
      (∑ u∈(I₀.erase s) \ B,q.2 u)+(∑ u∈B ∩ (I₀.erase s),q.2 u):=by
     conv_lhs=>rw[<- sdiff_union_inter (I₀.erase s) B]
     rw[sum_union (disjoint_sdiff_inter _ _),inter_comm]
    have hsymm_sp:∑ u∈symmDiff B (I₀.erase s),q.2 u =
      (∑ u∈B \ (I₀.erase s),q.2 u)+(∑ u∈(I₀.erase s) \ B,q.2 u):=by
     rw[Finset.symmDiff_def,sum_union (disjoint_left.mpr λ u h1 h2=>(ms.mp h1).2 (ms.mp h2).1)]
    rw[hI0_sp,hsymm_sp];abel
   .
    refine⟨B,?_⟩
    have h1:∑ v∈T,a2 T v•toW q v=∑ v∈T,toW q v :=
     scg rfl λ v hv=>by simp[a2,hv,h0T]
    rw[h1,<- erase_eq_of_notMem h0T,<- hB_img,sum_image (λ a _ b _ h=>htoR_inj h)];exact scg rfl λ u hu=>htoW_toR u (me.mp (mf.mp hu).1).1
 have hcard_le :
   (FU.filter (λ q:(Fin (d+1)->Fin n->ZM p) × (Fin (d+1)->Fin n->ZM p) =>(∑ u∈I₀,q.1 u=∑ u∈I₀,q.2 u) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.1 u) (g i)=c i) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.2 u) (g i)=c i))).card <=
   (FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>∀ pr∈SubPairs,eval (x+∑ v∈pr.2,a2 pr.2 v•w v) (g pr.1)=c pr.1)).card:=by
  refine card_le_card_of_injOn toW ?_ ?_
  .
   intro q hq;obtain⟨hsum_eq,hq1,hq2⟩:=(mf.mp hq).2;refine mf.mpr ⟨mu _,λ pr hpr=>?_⟩
   rcases (mf.mp hpr).2 with hTL | hTR
   .
    obtain⟨I,hI⟩:=(htoW_eval q hsum_eq).1 pr.2 hTL;rw[hI];exact hq1 I pr.1
   .
    obtain⟨I,hI⟩:=(htoW_eval q hsum_eq).2 pr.2 hTR;rw[hI];exact hq2 I pr.1
  .
   intro q₁ hq₁ q₂ hq₂ heq;have hs1:=(mf.mp hq₁).2.1;have hs2:=(mf.mp hq₂).2.1
   have h0:∑ u∈I₀,q₁.1 u=∑ u∈I₀,q₂.1 u:=by
    have:=congrFun heq 0;simpa[toW] using this
   have hq1_ne:∀ u:Fin (d+1),u≠s->q₁.1 u=q₂.1 u:=λ u hu=>by
    let j:=eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩;have h:=congrFun heq (embL j)
    have hne0:(embL j).val≠0:=by simp[embL]
    have hle:(embL j).val<=d:=by dsimp[embL];omega
    simp only[toW,hne0,hle,↓reduceDIte] at h;have hfin:(⟨(embL j).val-1,by omega⟩:Fin d)=j:=Fin.ext (by simp[embL]);rw[hfin,apply_symm_apply] at h;exact h
   have hq2_ne:∀ u:Fin (d+1),u≠s->q₁.2 u=q₂.2 u:=λ u hu=>by
    let j:=eRest.symm ⟨u,me.mpr ⟨hu,mu _⟩⟩;have h:=congrFun heq (embR j)
    have hne0:(embR j).val≠0:=by simp[embR]
    have hnle:¬ (embR j).val<=d:=by dsimp[embR];omega
    simp only[toW,hne0,hnle,↓reduceDIte] at h;have hfin:(⟨(embR j).val-d-1,by omega⟩:Fin d)=j:=Fin.ext (by simp[embR];omega);rw[hfin,apply_symm_apply] at h;exact h
   apply Prod.ext <;> funext u
   .
    by_cases hu:u=s
    .
     subst hu;rw[<- add_sum_erase I₀ q₁.1 hs,<- add_sum_erase I₀ q₂.1 hs] at h0
     have hrest:∑ v∈I₀.erase u,q₁.1 v=∑ v∈I₀.erase u,q₂.1 v :=
      scg rfl λ v hv=>hq1_ne v (me.mp hv).1
     rw[hrest] at h0;exact add_right_cancel h0
    . exact hq1_ne u hu
   .
    by_cases hu:u=s
    .
     subst hu;have h0':∑ v∈I₀,q₁.2 v=∑ v∈I₀,q₂.2 v:=hs1.symm.trans (h0.trans hs2);rw[<- add_sum_erase I₀ q₁.2 hs,<- add_sum_erase I₀ q₂.2 hs] at h0'
     have hrest:∑ v∈I₀.erase u,q₁.2 v=∑ v∈I₀.erase u,q₂.2 v :=
      scg rfl λ v hv=>hq2_ne v (me.mp hv).1
     rw[hrest] at h0';exact add_right_cancel h0'
    . exact hq2_ne u hu
 let Rest:Finset (Fin m × Finset (Fin (2*d+1))):=Pairs₂ \ SubPairs;have hSub_le:SubPairs⊆Pairs₂:=filter_subset _ _
 have hcard_sum:(FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>
   ∀ pr∈SubPairs,eval (x+∑ v∈pr.2,a2 pr.2 v•w v) (g pr.1)=c pr.1)).card =
   ∑ f:↥Rest->ZM p,(FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>∀ pr:↥Pairs₂,eval (x+∑ v∈pr.val.2,a2 pr.val.2 v•w v) (g pr.val.1) =if hsub:pr.val∈SubPairs then c pr.val.1 else f ⟨pr.val,ms.mpr ⟨pr.property,hsub⟩⟩)).card:=by
  rw[<- card_sigma];refine card_bij (λ w _ =>⟨λ pr=>eval (x+∑ v∈pr.val.2,a2 pr.val.2 v•w v) (g pr.val.1),w⟩) ?_ ?_ ?_
  .
   intro w hw;have hw':=(mf.mp hw).2;refine mem_sigma.mpr ⟨mu _,mf.mpr ⟨mu _,λ pr=>?_⟩⟩
   split_ifs with hsub
   . exact hw' pr.val hsub
   . rfl
  . intro w₁ _ w₂ _ h;exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  .
   intro s hs;have hs':=(mf.mp (mem_sigma.mp hs).2).2;refine⟨s.2,mf.mpr ⟨mu _,λ pr hpr=>?_⟩,?_⟩
   . simpa[hpr] using hs' ⟨pr,hSub_le hpr⟩
   .
    refine Sigma.ext (funext λ pr=>?_) HEq.rfl;have hnot:pr.val∉SubPairs:=(ms.mp pr.property).2;have h1:=hs' ⟨pr.val,(ms.mp pr.property).1⟩;simpa[hnot] using h1
 have hpos2:(0:RR) < (p:RR)^((2*d+1)*n):=by
  have:(0:RR) < (p:RR):=ncp.mpr hp.pos;positivity
 have heach:∀ f:↥Rest->ZM p,
   ((FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>∀ pr:↥Pairs₂,eval (x+∑ v∈pr.val.2,a2 pr.val.2 v•w v) (g pr.val.1) =if hsub:pr.val∈SubPairs then c pr.val.1 else f ⟨pr.val,ms.mpr ⟨pr.property,hsub⟩⟩)).card:RR) <=
   (5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)⁻¹)^Pairs₂.card):=by
  intro f;have hb:=hbd_2d1 g Δ hreg hg_deg (λ _=>x) a2 ha2
   (λ pr=>if hsub:pr.val∈SubPairs then c pr.val.1 else f ⟨pr.val,ms.mpr ⟨pr.property,hsub⟩⟩)
  change |(((FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>∀ pr:↥Pairs₂,eval (x+∑ v∈pr.val.2,a2 pr.val.2 v•w v) (g pr.val.1) =if hsub:pr.val∈SubPairs then c pr.val.1 else f ⟨pr.val,ms.mpr ⟨pr.property,hsub⟩⟩)).card:RR) / ((p:RR)^((2*d+1)*n)))-((p:RR)⁻¹)^Pairs₂.card| <=(1/4:RR)*((p:RR)⁻¹)^Pairs₂.card at hb;rw[abs_le] at hb
  have h2:((FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>
   ∀ pr:↥Pairs₂,eval (x+∑ v∈pr.val.2,a2 pr.val.2 v•w v) (g pr.val.1) =if hsub:pr.val∈SubPairs then c pr.val.1
    else f ⟨pr.val,ms.mpr ⟨pr.property,hsub⟩⟩)).card:RR) /
    ((p:RR)^((2*d+1)*n))<=(5/4:RR)*((p:RR)⁻¹)^Pairs₂.card:=by
   linarith [hb.2]
  have:=(div_le_iff₀ hpos2).mp h2;linarith
 have hRest_card:Rest.card+SubPairs.card=Pairs₂.card:=by
  rw[card_sdiff_add_card_eq_card hSub_le]
 have hp_ne:(p:RR)≠0:=ncn.mpr hp.ne_zero
 calc
  (_:RR)
   <= ((FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>∀ pr∈SubPairs,eval (x+∑ v∈pr.2,a2 pr.2 v•w v) (g pr.1)=c pr.1)).card:RR):=by
      exact_mod_cast hcard_le
  _ =∑ f:↥Rest->ZM p,((FU.filter (λ w:Fin (2*d+1)->Fin n->ZM p =>∀ pr:↥Pairs₂,eval (x+∑ v∈pr.val.2,a2 pr.val.2 v•w v) (g pr.val.1) =if hsub:pr.val∈SubPairs then c pr.val.1 else f ⟨pr.val,ms.mpr ⟨pr.property,hsub⟩⟩)).card:RR):=by
     exact_mod_cast hcard_sum
  _ <=∑ _f:↥Rest->ZM p,(5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)⁻¹)^Pairs₂.card) :=sum_le_sum λ f _=>heach f
  _ =((p:RR)^Rest.card)*((5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)⁻¹)^Pairs₂.card)):=by
     rw[scs,card_univ,card_pi,prod_const,ZMod.card,card_univ,card_coe,nsmul_eq_mul];push_cast;rfl
  _ =(5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)⁻¹)^SubPairs.card):=by
     rw[<- hRest_card,pow_add,<- mul_assoc]
     have hcancel:(p:RR)^Rest.card*((p:RR)⁻¹)^Rest.card=1:=by
      rw[<- mul_pow,mul_inv_cancel₀ hp_ne,one_pow]
     calc
      (p:RR)^Rest.card*(5/4:RR)*((p:RR)^((2*d+1)*n) *(((p:RR)⁻¹)^Rest.card*((p:RR)⁻¹)^SubPairs.card))
       = (5/4:RR)*((p:RR)^((2*d+1)*n) *(((p:RR)^Rest.card*((p:RR)⁻¹)^Rest.card)*((p:RR)⁻¹)^SubPairs.card)):=by ring
      _ =_:=by rw[hcancel,one_mul]
  _ =(5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2):=by
     have hpow:((p:RR)^Active.card)*(((p:RR)⁻¹)^Pairs₁.card)^2 =
       ((p:RR)⁻¹)^SubPairs.card:=by
      rw[<- pow_mul,mul_comm Pairs₁.card 2,<- hSubPairs_card,pow_add]
      have hcancel:(p:RR)^Active.card*((p:RR)⁻¹)^Active.card=1:=by
       rw[<- mul_pow,mul_inv_cancel₀ hp_ne,one_pow]
      calc
       (p:RR)^Active.card*(((p:RR)⁻¹)^SubPairs.card*((p:RR)⁻¹)^Active.card)
        = ((p:RR)^Active.card*((p:RR)⁻¹)^Active.card)*((p:RR)⁻¹)^SubPairs.card:=by ring
       _ =((p:RR)⁻¹)^SubPairs.card:=by rw[hcancel,one_mul]
     rw[mul_assoc ((p:RR)^((2*d+1)*n)),hpow]
private lemma z146 {p d n m:NN} (hp:p.Prime) [NeZero p]
  (P:MP (Fin n) (ZM p)) (hPdeg:P.totalDegree<=d)
  (g:Fin m->MP (Fin n) (ZM p)) (_Δ:Fin m->NN)
  (c:Fin m->ZM p) (v₀:ZM p)
  (Active:Finset (Fin m)) (Pairs₁:Finset (Fin m × Finset (Fin (d+1))))
  (hR_ub:((FU.filter (λ x:Fin n->ZM p=>∀ i,eval x (g i)=c i)).card:RR) <=(5/4:RR)*((p:RR)^n*((p:RR)⁻¹)^Active.card))
  (hc1:∀ x:Fin n->ZM p,(∀ i,eval x (g i)=c i) ->(3/4:RR)*((p:RR)^((d+1)*n)*((p:RR)⁻¹)^Pairs₁.card) <=((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,y u) (g i)=c i)).card:RR))
  (hc2:∀ (x:Fin n->ZM p) (I₀:Finset (Fin (d+1))),I₀.Nonempty ->((FU.filter (λ q:(Fin (d+1)->Fin n->ZM p) × (Fin (d+1)->Fin n->ZM p) =>(∑ u∈I₀,q.1 u=∑ u∈I₀,q.2 u) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.1 u) (g i)=c i) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.2 u) (g i)=c i))).card:RR) <=(5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2))
  (halmost:((FU.filter (λ x:Fin n->ZM p =>(∀ i,eval x (g i)=c i)/\eval x P≠v₀)).card:RR) < (1/(16*((2:RR)^(d+1))^2)) *((FU.filter (λ x:Fin n->ZM p=>∀ i,eval x (g i)=c i)).card:RR)) :
  ∀ x:Fin n->ZM p,(∀ i,eval x (g i)=c i)->eval x P=v₀:=by
 classical
 intro x hx;set R:Finset (Fin n->ZM p) :=FU.filter (λ z=>∀ i,eval z (g i)=c i);set B:Finset (Fin n->ZM p) :=FU.filter (λ z=>(∀ i,eval z (g i)=c i)/\eval z P≠v₀);set C_all:Finset (Fin (d+1)->Fin n->ZM p) :=FU.filter (λ y=>∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,y u) (g i)=c i)
 have hC_lb:(3/4:RR)*((p:RR)^((d+1)*n)*((p:RR)⁻¹)^Pairs₁.card)<=(C_all.card:RR) :=
  hc1 x hx
 have hp_pos:(0:RR) < (p:RR):=ncp.mpr hp.pos;have hC_pos:(0:RR) < (C_all.card:RR):=lt_of_lt_of_le (by positivity) hC_lb
 have hbad_I:∀ I₀:Finset (Fin (d+1)),I₀.Nonempty ->
   ((C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card:RR) <
    (1/((2:RR)^(d+1)))*(C_all.card:RR):=by
  intro I₀ hI₀
  let N:(Fin n->ZM p)->NN:=λ z =>
   (C_all.filter (λ y=>x+∑ u∈I₀,y u=z)).card
  have hsum_N:((C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card:RR) =
    ∑ z∈B,(N z:RR):=by
   have hnat:(C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card=∑ z∈B,N z:=by
    rw[<- card_biUnion (λ z₁ _ z₂ _ hne=>disjoint_left.mpr λ y h1 h2 =>hne ((mf.mp h1).2.symm.trans (mf.mp h2).2))];congr 1;ext y;simp only[mf,mem_biUnion]
    exact⟨λ ⟨hy,hB⟩=>⟨_,hB,hy,rfl⟩,λ ⟨_,hB,hy,he⟩=>⟨hy,he ▸ hB⟩⟩
   exact_mod_cast hnat
  have hsum_N2:∑ z∈B,((N z:RR)^2) <=
    (5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2):=by
   have hle_univ:∑ z∈B,(N z)^2<=∑ z:Fin n->ZM p,(N z)^2 :=
    sum_le_univ_sum_of_nonneg (λ _=>zero_le _)
   have hnat2:∑ z:Fin n->ZM p,(N z)^2 =
     (FU.filter (λ q:(Fin (d+1)->Fin n->ZM p) × (Fin (d+1)->Fin n->ZM p) =>(∑ u∈I₀,q.1 u=∑ u∈I₀,q.2 u) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.1 u) (g i)=c i) /\(∀ (I:Finset (Fin (d+1))) (i:Fin m),eval (x+∑ u∈I,q.2 u) (g i)=c i))).card:=by
    have hsq:∀ z,(N z)^2 =
      ((C_all.filter (λ y=>x+∑ u∈I₀,y u=z)) ×ˢ (C_all.filter (λ y=>x+∑ u∈I₀,y u=z))).card:=λ z=>by
     rw[card_product,sq]
    simp_rw[hsq]
    rw[<- card_biUnion (λ z₁ _ z₂ _ hne=>disjoint_left.mpr λ q h1 h2=>by
     have ha:=(mf.mp (mem_product.mp h1).1).2;have hb:=(mf.mp (mem_product.mp h2).1).2
     exact hne (ha.symm.trans hb))]
    congr 1;ext q;simp only[mem_biUnion,mu,true_and,mem_product,mf,C_all];constructor
    .
     rintro⟨z,⟨⟨hq1,hz1⟩,⟨hq2,hz2⟩⟩⟩
     exact⟨add_left_cancel (hz1.trans hz2.symm),hq1,hq2⟩
    .
     rintro⟨hsum,hq1,hq2⟩
     exact⟨x+∑ u∈I₀,q.1 u,⟨hq1,rfl⟩,⟨hq2,by rw[hsum]⟩⟩
   calc
    ∑ z∈B,((N z:RR)^2)
     <= ((∑ z:Fin n->ZM p,(N z)^2:NN):RR):=by exact_mod_cast hle_univ
    _ <=_:=by rw[hnat2];exact hc2 x I₀ hI₀
  have hcs:((C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card:RR)^2 <=
    (B.card:RR)*∑ z∈B,((N z:RR)^2):=by
   rw[hsum_N]
   have:=sq_sum_le_card_mul_sum_sq (s:=B) (f:=λ z=>(N z:RR))
   simpa using this
  have hB_lt:(B.card:RR) <
    (1/(16*((2:RR)^(d+1))^2))*((5/4:RR)*((p:RR)^n*((p:RR)⁻¹)^Active.card)) :=
   lt_of_lt_of_le halmost (mul_le_mul_of_nonneg_left hR_ub (by positivity))
  have hsq_lt:((C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card:RR)^2 <
    ((1/((2:RR)^(d+1)))*(C_all.card:RR))^2:=by
   have hp_ne:(p:RR)≠0:=hp_pos.ne'
   have hpow_n:(p:RR)^n*(p:RR)^((2*d+1)*n)=((p:RR)^((d+1)*n))^2:=by
    rw[<- pow_add,<- pow_mul];congr 1;ring
   have hcancel_A:((p:RR)⁻¹)^Active.card*(p:RR)^Active.card=1:=by
    rw[<- mul_pow,inv_mul_cancel₀ hp_ne,one_pow]
   have hrhs_lb:(9/16:RR)*(((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2) <=
     (C_all.card:RR)^2:=by
    have h1:=pow_le_pow_left₀ (by positivity) hC_lb 2
    calc
     (9/16:RR)*(((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2)
      = ((3/4:RR)*((p:RR)^((d+1)*n)*((p:RR)⁻¹)^Pairs₁.card))^2:=by ring
     _ <=(C_all.card:RR)^2:=h1
   have hpos_term:(0:RR) < ((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *
     (((p:RR)⁻¹)^Pairs₁.card)^2):=by positivity
   have h1:(B.card:RR)*∑ z∈B,((N z:RR)^2) <
     ((1/(16*((2:RR)^(d+1))^2))*((5/4:RR)*((p:RR)^n*((p:RR)⁻¹)^Active.card))) *((5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2)):=by
    calc
     (B.card:RR)*∑ z∈B,((N z:RR)^2)
      <= (B.card:RR)*((5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2)):=mul_le_mul_of_nonneg_left hsum_N2 (ncg _)
     _ < _:=mul_lt_mul_of_pos_right hB_lt (by positivity)
   have h2:((1/(16*((2:RR)^(d+1))^2))*((5/4:RR)*((p:RR)^n*((p:RR)⁻¹)^Active.card))) *
      ((5/4:RR)*((p:RR)^((2*d+1)*n)*((p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2)) =
     (25/256:RR)*(1/((2:RR)^(d+1))^2) *(((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2):=by
    calc
     _ =(25/256:RR)*(1/((2:RR)^(d+1))^2) *(((p:RR)^n*(p:RR)^((2*d+1)*n)) *(((p:RR)⁻¹)^Active.card*(p:RR)^Active.card) *(((p:RR)⁻¹)^Pairs₁.card)^2):=by ring
     _ =_:=by rw[hpow_n,hcancel_A,mul_one]
   have h3:(25/256:RR)*(1/((2:RR)^(d+1))^2) *
      (((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2) <=
     (1/((2:RR)^(d+1))^2)*(C_all.card:RR)^2:=by
    have h25:(25/256:RR)<=9/16:=by norm_num
    have hnn:0<=(1/((2:RR)^(d+1))^2):=by positivity
    have hnn2:0<=(((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2):=by positivity
    calc
     _ <=(9/16:RR)*(1/((2:RR)^(d+1))^2) *(((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2):=by gcongr
     _ =(1/((2:RR)^(d+1))^2) *((9/16:RR)*(((p:RR)^((d+1)*n))^2*(((p:RR)⁻¹)^Pairs₁.card)^2)):=by ring
     _ <=(1/((2:RR)^(d+1))^2)*(C_all.card:RR)^2:=mul_le_mul_of_nonneg_left hrhs_lb hnn
   have h4:(1/((2:RR)^(d+1))^2)*(C_all.card:RR)^2 =
     ((1/((2:RR)^(d+1)))*(C_all.card:RR))^2:=by ring
   linarith [hcs,h1,h2,h3,h4]
  by_contra hge
  push Not at hge
  have:=pow_le_pow_left₀ (by positivity) hge 2
  linarith
 let NonEmptySub:Finset (Finset (Fin (d+1))):=FU.erase ∅
 have hbad_union:((C_all.filter (λ y=>∃ I₀∈NonEmptySub,x+∑ u∈I₀,y u∈B)).card:RR) <
   (C_all.card:RR):=by
  have hsub:C_all.filter (λ y=>∃ I₀∈NonEmptySub,x+∑ u∈I₀,y u∈B) ⊆
    NonEmptySub.biUnion (λ I₀=>C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)):=by
   intro y hy;obtain⟨hyC,I₀,hI₀,hB⟩:=mf.mp hy;exact mem_biUnion.mpr ⟨I₀,hI₀,mf.mpr ⟨hyC,hB⟩⟩
  have hcard_u:((C_all.filter (λ y=>∃ I₀∈NonEmptySub,x+∑ u∈I₀,y u∈B)).card:RR) <=
    ∑ I₀∈NonEmptySub,((C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card:RR):=by
   exact_mod_cast (clc hsub).trans card_biUnion_le
  have hne_ne:NonEmptySub.Nonempty:=⟨FU,me.mpr ⟨univ_nonempty.ne_empty,mu _⟩⟩
  have hsum_lt:∑ I₀∈NonEmptySub,((C_all.filter (λ y=>x+∑ u∈I₀,y u∈B)).card:RR) <
    ∑ _I₀∈NonEmptySub,(1/((2:RR)^(d+1)))*(C_all.card:RR) :=
   sum_lt_sum_of_nonempty hne_ne λ I₀ hI₀ =>
    hbad_I I₀ (nonempty_iff_ne_empty.mpr (me.mp hI₀).1)
  have hcard_NE:(NonEmptySub.card:RR)<=(2:RR)^(d+1):=by
   have:NonEmptySub.card<=2^(d+1):=by
    calc
     NonEmptySub.card<=FC (Finset (Fin (d+1))):=card_le_univ _
     _ =2^(d+1):=by rw[card_finset,card_fin]
   exact_mod_cast this
  have hrhs_le:∑ _I₀∈NonEmptySub,(1/((2:RR)^(d+1)))*(C_all.card:RR)<=(C_all.card:RR):=by
   rw[scs,nsmul_eq_mul]
   have h1:(NonEmptySub.card:RR)*(1/((2:RR)^(d+1)))<=1:=by
    rw[mul_one_div,div_le_one (by positivity)];exact hcard_NE
   nlinarith
  linarith
 have hex_y:∃ y∈C_all,∀ I₀∈NonEmptySub,x+∑ u∈I₀,y u∉B:=by
  by_contra hall
  push Not at hall
  have heq:C_all.filter (λ y=>∃ I₀∈NonEmptySub,x+∑ u∈I₀,y u∈B)=C_all:=by
   ext y;simp only[mf,and_iff_left_iff_imp];exact hall y
  rw[heq] at hbad_union;linarith
 obtain⟨y,hyC,hy_good⟩:=hex_y
 have hy_val:∀ I:Finset (Fin (d+1)),I.Nonempty->eval (x+∑ u∈I,y u) P=v₀:=by
  intro I hIne;have hmem:I∈NonEmptySub:=me.mpr ⟨hIne.ne_empty,mu _⟩;have hnotB:=hy_good I hmem;have hinR:∀ i,eval (x+∑ u∈I,y u) (g i)=c i:=(mf.mp hyC).2 I
  by_contra hne
  exact hnotB (mf.mpr ⟨mu _,hinR,hne⟩)
 exact z129 P hPdeg x y v₀ hy_val
private lemma z193 {p d n m:NN} (hp:p.Prime) [NeZero p]
  (P:MP (Fin n) (ZM p)) (hPdeg:P.totalDegree<=d)
  {Γ:NN->NN}
  (hbd_d1:∀ {n' m':NN} (g:Fin m'->MP (Fin n') (ZM p)) (Δ:Fin m'->NN),z15 Γ g Δ->(∀ i,(g i).totalDegree < d) ->∀ (x:Finset (Fin (d+1))->Fin n'->ZM p) (a:Finset (Fin (d+1))->Fin (d+1)->ZM p),(∀ I u,a I u≠0<->u∈I) ->
    let Pairs:Finset (Fin m' × Finset (Fin (d+1))) :=
     FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1)
    ∀ v:↥Pairs->ZM p,
     |(((FU.filter (λ y:Fin (d+1)->Fin n'->ZM p =>
       ∀ pr:↥Pairs,eval (x pr.val.2+∑ u∈pr.val.2,a pr.val.2 u•y u) (g pr.val.1) =v pr)).card:RR)/((p:RR)^((d+1)*n'))) -
      ((p:RR)⁻¹)^Pairs.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs.card)
  (g:Fin m->MP (Fin n) (ZM p)) (Δ:Fin m->NN)
  (hreg:z15 Γ g Δ) (hg_deg:∀ i,(g i).totalDegree < d)
  (hbad_small:((FU.filter (λ x:Fin n->ZM p =>¬ ∀ x':Fin n->ZM p,(∀ i,eval x' (g i)=eval x (g i)) ->eval x' P=eval x P)).card:RR) < (1/((2:RR)^(d+1)))*((p:RR)^n)) :
  ∀ x₁ x₂:Fin n->ZM p,(∀ i,eval x₁ (g i)=eval x₂ (g i)) ->eval x₁ P=eval x₂ P:=by
 classical
 let _:Fact p.Prime:=⟨hp⟩;intro x₁ x₂ hsame;set BadX:Finset (Fin n->ZM p) :=FU.filter (λ x =>¬ ∀ x':Fin n->ZM p,(∀ i,eval x' (g i)=eval x (g i)) ->eval x' P=eval x P);let NonEmptySub:Finset (Finset (Fin (d+1))):=FU.erase ∅
 have hbad_I:∀ I₀:Finset (Fin (d+1)),I₀.Nonempty ->
   ((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>x₁+∑ u∈I₀,y u∈BadX)).card:RR) <
    (1/((2:RR)^(d+1)))*((p:RR)^((d+1)*n)):=by
  intro I₀ hI₀;obtain⟨u₀,hu₀⟩:=hI₀;let eShift:(Fin (d+1)->Fin n->ZM p) ≃
    (Fin n->ZM p) × ({u:Fin (d+1) // u≠u₀}->Fin n->ZM p) :=
   {
    toFun:=λ y=>(x₁+∑ u∈I₀,y u,λ u=>y u.val)
    invFun:=λ q u =>
     if hu:u=u₀ then q.1-x₁ - ∑ v∈(I₀.erase u₀).attach,q.2 ⟨v.val,(me.mp v.property).1⟩
     else q.2 ⟨u,hu⟩
    left_inv:=λ y=>by
     funext u;by_cases hu:u=u₀
     .
      subst hu;simp only[↓reduceDIte,<- add_sum_erase I₀ y hu₀];rw[sum_attach (I₀.erase u) y];abel
     . simp[hu]
    right_inv:=λ q=>by
     apply Prod.ext
     .
      dsimp only;rw[<- add_sum_erase I₀ _ hu₀,dif_pos rfl]
      have hrest:∑ v∈I₀.erase u₀,
        (if hv:v=u₀ then q.1-x₁ - ∑ w∈(I₀.erase u₀).attach,q.2 ⟨w.val,(me.mp w.property).1⟩ else q.2 ⟨v,hv⟩) =
        ∑ w∈(I₀.erase u₀).attach,q.2 ⟨w.val,(me.mp w.property).1⟩:=by
       rw[<- sum_attach (I₀.erase u₀)];refine scg rfl λ w _=>dif_neg (me.mp w.property).1
      rw[hrest];abel
     . funext u;simp[u.property] }
  have hcard_eq:(FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>
    x₁+∑ u∈I₀,y u∈BadX)).card =
    BadX.card*FC ({u:Fin (d+1) // u≠u₀}->Fin n->ZM p):=by
   rw[<- card_univ,<- card_product];refine card_bij (λ y _=>eShift y) ?_ ?_ ?_
   . intro y hy;exact mem_product.mpr ⟨(mf.mp hy).2,mu _⟩
   . intro y₁ _ y₂ _ h;exact eShift.injective h
   .
    intro q hq;refine⟨eShift.symm q,mf.mpr ⟨mu _,?_⟩,eShift.apply_symm_apply q⟩;have h1:(eShift (eShift.symm q)).1=q.1:=congrArg Prod.fst (eShift.apply_symm_apply q);change (eShift (eShift.symm q)).1∈BadX;rw[h1];exact (mem_product.mp hq).1
  have hcard_rest:(FC ({u:Fin (d+1) // u≠u₀}->Fin n->ZM p):RR)=(p:RR)^(d*n):=by
   simp[card_pi,ZMod.card,card_subtype_compl,card_fin,<- pow_mul,mul_comm]
  rw[hcard_eq,Nat.cast_mul,hcard_rest]
  have hpow:(p:RR)^n*(p:RR)^(d*n)=(p:RR)^((d+1)*n):=by
   rw[<- pow_add];congr 1;ring
  have hpos_r:(0:RR) < (p:RR)^(d*n):=by
   have:(0:RR) < (p:RR):=ncp.mpr hp.pos;positivity
  calc
   (BadX.card:RR)*(p:RR)^(d*n)
    < ((1/((2:RR)^(d+1)))*(p:RR)^n)*(p:RR)^(d*n) :=mul_lt_mul_of_pos_right hbad_small hpos_r
   _ =(1/((2:RR)^(d+1)))*((p:RR)^n*(p:RR)^(d*n)):=by ring
   _ =_:=by rw[hpow]
 have hex_y:∃ y:Fin (d+1)->Fin n->ZM p,
   ∀ I₀∈NonEmptySub,x₁+∑ u∈I₀,y u∉BadX:=by
  by_contra hall
  push Not at hall;have hcov:(FU:Finset (Fin (d+1)->Fin n->ZM p)) ⊆
    NonEmptySub.biUnion (λ I₀=>FU.filter (λ y=>x₁+∑ u∈I₀,y u∈BadX)):=by
   intro y _;obtain⟨I₀,hI₀,hB⟩:=hall y;exact mem_biUnion.mpr ⟨I₀,hI₀,mf.mpr ⟨mu _,hB⟩⟩
  have hle:((p:RR)^((d+1)*n)) <=
    ∑ I₀∈NonEmptySub,((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>x₁+∑ u∈I₀,y u∈BadX)).card:RR):=by
   have hc:(FU:Finset (Fin (d+1)->Fin n->ZM p)).card=p^((d+1)*n):=by
    simp[card_pi,ZMod.card,<- pow_mul,mul_comm]
   have hnat:p^((d+1)*n) <=
     ∑ I₀∈NonEmptySub,(FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>x₁+∑ u∈I₀,y u∈BadX)).card :=
    hc ▸ (clc hcov).trans card_biUnion_le
   exact_mod_cast hnat
  have hne_ne:NonEmptySub.Nonempty:=⟨FU,me.mpr ⟨univ_nonempty.ne_empty,mu _⟩⟩
  have hlt:∑ I₀∈NonEmptySub,((FU.filter (λ y:Fin (d+1)->Fin n->ZM p =>
     x₁+∑ u∈I₀,y u∈BadX)).card:RR) <
    ∑ _I₀∈NonEmptySub,(1/((2:RR)^(d+1)))*((p:RR)^((d+1)*n)) :=
   sum_lt_sum_of_nonempty hne_ne λ I₀ hI₀ =>
    hbad_I I₀ (nonempty_iff_ne_empty.mpr (me.mp hI₀).1)
  have hNE_le:(NonEmptySub.card:RR)<=(2:RR)^(d+1):=by
   have:NonEmptySub.card<=2^(d+1) :=
    (card_le_univ NonEmptySub).trans (by rw[card_finset,card_fin])
   exact_mod_cast this
  have hrhs_le:∑ _I₀∈NonEmptySub,(1/((2:RR)^(d+1)))*((p:RR)^((d+1)*n)) <=
    ((p:RR)^((d+1)*n)):=by
   rw[scs,nsmul_eq_mul]
   have h1:(NonEmptySub.card:RR)*(1/((2:RR)^(d+1)))<=1:=by
    rw[mul_one_div,div_le_one (by positivity)];exact hNE_le
   have hnn:(0:RR)<=(p:RR)^((d+1)*n):=by positivity
   nlinarith
  linarith
 obtain⟨y,hy_good⟩:=hex_y;set Pairs₁:Finset (Fin m × Finset (Fin (d+1))) :=FU.filter (λ pr=>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1);let a1:Finset (Fin (d+1))->Fin (d+1)->ZM p:=λ I u=>if u∈I then 1 else 0
 have ha1:∀ I u,a1 I u≠0<->u∈I:=λ I u=>by
  dsimp[a1];split_ifs with h <;> simp[h]
 have hb_z:=hbd_d1 g Δ hreg hg_deg (λ _=>x₂) a1 ha1
  (λ pr=>eval (x₁+∑ u∈pr.val.2,y u) (g pr.val.1))
 change |(((FU.filter (λ z:Fin (d+1)->Fin n->ZM p =>∀ pr:↥Pairs₁,eval (x₂+∑ u∈pr.val.2,a1 pr.val.2 u•z u) (g pr.val.1) =eval (x₁+∑ u∈pr.val.2,y u) (g pr.val.1))).card:RR) / ((p:RR)^((d+1)*n))) - ((p:RR)⁻¹)^Pairs₁.card|<=(1/4:RR)*((p:RR)⁻¹)^Pairs₁.card at hb_z;rw[abs_le] at hb_z;have hp_pos:(0:RR) < (p:RR):=ncp.mpr hp.pos
 have hz_pos:(0:RR) < ((FU.filter (λ z:Fin (d+1)->Fin n->ZM p =>
   ∀ pr:↥Pairs₁,eval (x₂+∑ u∈pr.val.2,a1 pr.val.2 u•z u) (g pr.val.1) =eval (x₁+∑ u∈pr.val.2,y u) (g pr.val.1))).card:RR):=by
  have h1:(0:RR) < (3/4:RR)*((p:RR)⁻¹)^Pairs₁.card:=by positivity
  have h2:(0:RR) < ((FU.filter (λ z:Fin (d+1)->Fin n->ZM p =>
    ∀ pr:↥Pairs₁,eval (x₂+∑ u∈pr.val.2,a1 pr.val.2 u•z u) (g pr.val.1) =eval (x₁+∑ u∈pr.val.2,y u) (g pr.val.1))).card:RR)/((p:RR)^((d+1)*n)) :=
   lt_of_lt_of_le h1 (by linarith [hb_z.1])
  exact (div_pos_iff_of_pos_right (by positivity)).mp h2
 obtain⟨z,hz⟩:=cp.mp (by exact_mod_cast hz_pos);have hz':=(mf.mp hz).2
 have hall_same:∀ (i:Fin m) (I:Finset (Fin (d+1))),
   eval (x₁+∑ u∈I,y u) (g i)=eval (x₂+∑ u∈I,z u) (g i) :=
  λ i I=>z67 hreg.1 x₁ x₂ y z FU (λ j J _ hΔ1 hJΔ=>by
   by_cases hJ0:J=∅
   . simp[hJ0,hsame j]
   .
    have hJ1:1<=J.card:=cp.mpr (nonempty_iff_ne_empty.mpr hJ0);have hmem:(j,J)∈Pairs₁:=mf.mpr ⟨mu _,hΔ1,hJ1,hJΔ⟩;have hval:=hz' ⟨(j,J),hmem⟩
    have hsum:∑ u∈J,a1 J u•z u=∑ u∈J,z u :=
     scg rfl λ u hu=>by simp[a1,hu]
    rw[hsum] at hval;exact hval.symm) i I (subset_univ _)
 have hP_ne:∀ I∈NonEmptySub,
   eval (x₁+∑ u∈I,y u) P=eval (x₂+∑ u∈I,z u) P:=by
  intro I hI;have hgood:=hy_good I hI;simp only[BadX,mf,mu,true_and,not_not] at hgood;exact (hgood (x₂+∑ u∈I,z u) (λ i=>(hall_same i I).symm)).symm
 have h1:=z39 (lt_succ_self d) P hPdeg x₁ y;have h2:=z39 (lt_succ_self d) P hPdeg x₂ z;rw[<- add_sum_erase _ _ (mu (∅:Finset (Fin (d+1))))] at h1 h2
 have hsum_eq:∑ I∈NonEmptySub,((-1:ZM p)^I.card)*eval (x₁+∑ u∈I,y u) P =
   ∑ I∈NonEmptySub,((-1:ZM p)^I.card)*eval (x₂+∑ u∈I,z u) P :=
  scg rfl λ I hI=>by rw[hP_ne I hI]
 have h12:((-1:ZM p)^(∅:Finset (Fin (d+1))).card)*eval (x₁+∑ u∈(∅:Finset (Fin (d+1))),y u) P =
   ((-1:ZM p)^(∅:Finset (Fin (d+1))).card)*eval (x₂+∑ u∈(∅:Finset (Fin (d+1))),z u) P:=by
  have heq:_+∑ I∈NonEmptySub,((-1:ZM p)^I.card)*eval (x₁+∑ u∈I,y u) P =
    _+∑ I∈NonEmptySub,((-1:ZM p)^I.card)*eval (x₂+∑ u∈I,z u) P :=
   h1.trans h2.symm
  rw[hsum_eq] at heq;exact add_right_cancel heq
 simpa using h12
theorem z72 {p:NN} (hp:p.Prime) :
  ∀ d:NN,∀ δ:RR,0 < δ->∃ T:NN,∀ (n:NN) (P:MP (Fin n) (ZM p)),P.totalDegree<=d ->(letI:NeZero p:=⟨hp.ne_zero⟩;δ<=bias (λ x=>eval x P)) ->
    HasDerivRankAtMost P T:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  intro δ hδ
  by_cases hd0:d=0
  .
   subst hd0;refine⟨0,λ n P hdeg _=>?_⟩;have h0:P.totalDegree=0:=Nat.eq_zero_of_le_zero hdeg;refine⟨0,le_rfl,Fin.elim0,λ _=>coeff 0 P,λ x=>?_⟩
   conv_lhs=>rw[totalDegree_eq_zero_iff_eq_C.mp h0]
   rw[eval_C]
  .
   by_cases hd1:d=1
   .
    subst hd1;refine⟨0,λ n P hdeg hbias=>?_⟩
    by_cases h0:P.totalDegree=0
    .
     refine⟨0,le_rfl,Fin.elim0,λ _=>coeff 0 P,λ x=>?_⟩
     conv_lhs=>rw[totalDegree_eq_zero_iff_eq_C.mp h0]
     rw[eval_C]
    .
     exfalso
     have h1:P.totalDegree=1:=by omega
     let _:NeZero p:=⟨hp.ne_zero⟩;have hb0:=z49 hp h1;linarith
   .
    have hd2:2<=d:=by omega
    let _:NeZero p:=⟨hp.ne_zero⟩;obtain⟨Γ₁,hΓ₁⟩:=z71 (k:=1) hp ih (λ _=>1/4) (λ _=>by norm_num);obtain⟨Γ₂,hΓ₂⟩:=z71 (k:=d+1) hp ih (λ _=>1/4) (λ _=>by norm_num);obtain⟨Γ₃,hΓ₃⟩:=z71 (k:=2*d+1) hp ih (λ _=>1/4) (λ _=>by norm_num);let Γ:NN->NN:=λ m=>max (Γ₁ m) (max (Γ₂ m) (Γ₃ m));have hreg_mono:∀ {n m:NN} {g:Fin m->MP (Fin n) (ZM p)} {Δ:Fin m->NN}
      {Γ₀:NN->NN},(∀ k,Γ₀ k<=Γ k)->z15 Γ g Δ->z15 Γ₀ g Δ:=by
     intro n m g Δ Γ₀ hle hreg;refine⟨hreg.1,λ hv=>hreg.2 ?_⟩;obtain⟨r,α,l,hl,h,Jh,H,h1,h2,h3,h4⟩:=hv
     exact⟨r,α,l,hl.trans (hle m),h,Jh,H,h1,h2,h3,h4⟩
    set η:RR:=1/(16*((2:RR)^(d+1))^2);set ε:RR:=η/((2:RR)^(d+1))
    have hη_pos:0 < η:=by positivity
    have hε_pos:0 < ε:=by positivity
    set s:NN:=Nat.ceil (((p:RR)^2)/(ε*δ^2))+1;obtain⟨M_reg,C_reg,hreg_lem⟩:=z143 hp Γ (d-1) s;refine⟨M_reg*3^C_reg,λ n P hPdeg hbias=>?_⟩;obtain⟨a,F₀,hF₀⟩:=z184 hp P hδ hε_pos hbias;let S_der:Set (MP (Fin n) (ZM p)):={f | ∃ b,f=z6 b P};let g₀:Fin s->MP (Fin n) (ZM p):=λ i=>z6 (a i) P
    have hg₀_deg:∀ i,(g₀ i).totalDegree<=d-1:=λ i=>by
     change (z6 (a i) P).totalDegree<=d-1
     by_cases h0:P.totalDegree=0
     .
      rw[z13 _ h0,totalDegree_zero];exact zero_le _
     .
      have hlt:=z26 (a i) (Nat.pos_of_ne_zero h0);omega
    obtain⟨m,hm_le,g,Δ,hreg,hg_deg_le,hg_der_range,hg_ext⟩:=hreg_lem n g₀ hg₀_deg
    have hg_der:∀ i,IID S_der C_reg (g i):=by
     have hlift:∀ {C:NN} {q:MP (Fin n) (ZM p)},
       IID (Set.range g₀) C q->IID S_der C q:=by
      intro C q hq
      induction hq with
      | base hmem =>
       obtain⟨k,rfl⟩:=hmem;exact .base ⟨a k,rfl⟩
      | step_keep _ ih'=>exact .step_keep ih'
      | step_deriv b _ ih'=>exact .step_deriv b ih'
     exact λ i=>hlift (hg_der_range i)
    have hg_deg:∀ i,(g i).totalDegree < d:=λ i=>by have:=hg_deg_le i;omega
    have hreg₁:z15 Γ₁ g Δ:=hreg_mono (λ k=>le_max_left _ _) hreg;have hreg₂:z15 Γ₂ g Δ:=hreg_mono (λ k=>le_trans (le_max_left _ _) (le_max_right _ _)) hreg;have hreg₃:z15 Γ₃ g Δ:=hreg_mono (λ k=>le_trans (le_max_right _ _) (le_max_right _ _)) hreg;let F:(Fin m->ZM p)->ZM p:=λ v=>F₀ (λ k=>v (hg_ext k).choose)
    have hF_err:((FU.filter (λ x:Fin n->ZM p =>
      F (λ i=>eval x (g i))≠eval x P)).card:RR) <
      ε*((p:RR)^n):=by
     have heq:FU.filter (λ x:Fin n->ZM p =>
       F (λ i=>eval x (g i))≠eval x P) =
       FU.filter (λ x:Fin n->ZM p =>F₀ (λ i=>eval x (z6 (a i) P))≠eval x P):=by
      ext x;simp only[mf,mu,true_and,F]
      have harg:(λ k=>eval x (g (hg_ext k).choose)) =
        (λ k=>eval x (z6 (a k) P)) :=
       funext λ k=>by rw[(hg_ext k).choose_spec]
      rw[harg]
     rw[heq];exact hF₀
    set BadX:Finset (Fin n->ZM p) :=FU.filter (λ x =>¬ ∀ x':Fin n->ZM p,(∀ i,eval x' (g i)=eval x (g i)) ->eval x' P=eval x P)
    have hBadX_small:(BadX.card:RR) < (1/((2:RR)^(d+1)))*((p:RR)^n):=by
     let BadC:Finset (Fin m->ZM p) :=
      FU.filter (λ c=>∃ x∈BadX,(λ i=>eval x (g i))=c)
     have hpart_Bad:BadX.card=∑ c∈BadC,
       (FU.filter (λ x:Fin n->ZM p=>∀ i,eval x (g i)=c i)).card:=by
      rw[<- card_biUnion (λ c₁ _ c₂ _ hne=>disjoint_left.mpr λ x h1 h2 =>hne (funext λ i=>((mf.mp h1).2 i).symm.trans ((mf.mp h2).2 i)))];congr 1;ext x;simp only[mem_biUnion,BadC,mf,mu,true_and];constructor
      .
       intro hx
       exact⟨λ i=>eval x (g i),⟨x,hx,rfl⟩,λ _=>rfl⟩
      .
       rintro⟨c,⟨x₀,hx₀,rfl⟩,hxc⟩;have hx₀':=(mf.mp hx₀).2;refine mf.mpr ⟨mu _,λ hall=>?_⟩;apply hx₀';intro x' hx';have h1:=hall x' (λ i=>(hx' i).trans (hxc i).symm);have h2:=hall x₀ (λ i=>(hxc i).symm);exact h1.trans h2.symm
     have hpart_err:∑ c∈BadC,
       (FU.filter (λ x:Fin n->ZM p =>(∀ i,eval x (g i)=c i)/\eval x P≠F c)).card <=
       (FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (g i))≠eval x P)).card:=by
      rw[<- card_biUnion (λ c₁ _ c₂ _ hne=>disjoint_left.mpr λ x h1 h2 =>hne (funext λ i=>((mf.mp h1).2.1 i).symm.trans ((mf.mp h2).2.1 i)))];refine clc λ x hx=>?_;obtain⟨c,_,hx'⟩:=mem_biUnion.mp hx;obtain⟨hxc,hne⟩:=(mf.mp hx').2;refine mf.mpr ⟨mu _,?_⟩;have hfc:(λ i=>eval x (g i))=c:=funext hxc;rw[hfc];exact hne.symm
     have heach_bad:∀ c∈BadC,
       η*((FU.filter (λ x:Fin n->ZM p=>∀ i,eval x (g i)=c i)).card:RR) <=
       ((FU.filter (λ x:Fin n->ZM p =>(∀ i,eval x (g i)=c i)/\eval x P≠F c)).card:RR):=by
      intro c hc;obtain⟨x₀,hx₀,hgx₀⟩:=(mf.mp hc).2;have hx₀c:∀ i,eval x₀ (g i)=c i:=λ i=>congrFun hgx₀ i
      by_contra hlt;push Not at hlt
      have hconst:=z146 hp P hPdeg g Δ c (F c)
       (FU.filter (λ i=>1<=Δ i))
       (FU.filter (λ pr:Fin m × Finset (Fin (d+1)) =>1<=Δ pr.1/\1<=pr.2.card/\pr.2.card<=Δ pr.1))
       (z213 hp (λ g' Δ' hr' hd'=>hΓ₁ g' Δ' hr' hd') g Δ hreg₁ hg_deg c ⟨x₀,hx₀c⟩).2
       (λ x hx=>z224 hp (λ g' Δ' hr' hd'=>hΓ₂ g' Δ' hr' hd') g Δ hreg₂ hg_deg c x hx)
       (λ x I₀ hI₀=>z223 hp (λ g' Δ' hr' hd'=>hΓ₃ g' Δ' hr' hd') g Δ hreg₃ hg_deg c x I₀ hI₀)
       hlt
      apply (mf.mp hx₀).2;intro x' hx';rw[hconst x' (λ i=>(hx' i).trans (hx₀c i)),hconst x₀ hx₀c]
     have hsum_le:η*(BadX.card:RR) < ε*((p:RR)^n):=by
      calc
       η*(BadX.card:RR)
        = ∑ c∈BadC,η*((FU.filter (λ x:Fin n->ZM p =>∀ i,eval x (g i)=c i)).card:RR):=by
         rw[hpart_Bad,Nat.cast_sum,mul_sum]
       _ <=∑ c∈BadC,((FU.filter (λ x:Fin n->ZM p =>(∀ i,eval x (g i)=c i)/\eval x P≠F c)).card:RR) :=sum_le_sum heach_bad
       _ <=((FU.filter (λ x:Fin n->ZM p =>F (λ i=>eval x (g i))≠eval x P)).card:RR):=by
         exact_mod_cast hpart_err
       _ < ε*((p:RR)^n):=hF_err
     have heq_ε:ε=η*(1/((2:RR)^(d+1))):=by dsimp[ε];ring
     rw[heq_ε,mul_assoc] at hsum_le;exact lt_of_mul_lt_mul_left hsum_le hη_pos.le
    have hP_det:∀ x₁ x₂:Fin n->ZM p,
      (∀ i,eval x₁ (g i)=eval x₂ (g i)) ->
      eval x₁ P=eval x₂ P :=
     z193 hp P hPdeg (λ g' Δ' hr' hd'=>hΓ₂ g' Δ' hr' hd') g Δ hreg₂ hg_deg hBadX_small
    have hg_exp:∀ i:Fin m,
      ∃ (k:NN) (c_i:Fin k->ZM p) (b_i:Fin k->Fin n->ZM p),k<=3^C_reg/\∀ x,eval x (g i) =∑ j:Fin k,c_i j*eval x (z6 (b_i j) P) :=
     λ i=>z35 P C_reg (hg_der i)
    choose ki ci bi hki hgi_eq using hg_exp
    let b_all:Fin (m*3^C_reg)->Fin n->ZM p:=λ idx =>
     let pr:=finProdFinEquiv.symm idx
     if hlt:pr.2.val < ki pr.1 then bi pr.1 ⟨pr.2.val,hlt⟩ else 0
    let B_all:(Fin (m*3^C_reg)->ZM p)->ZM p:=λ vals =>
     let gv:Fin m->ZM p:=λ i =>
      ∑ j:Fin (3^C_reg),if hlt:j.val < ki i then ci i ⟨j.val,hlt⟩*vals (finProdFinEquiv (i,j)) else 0
     if h:∃ x:Fin n->ZM p,(λ i=>eval x (g i))=gv then
      eval (Classical.choose h) P
     else 0
    refine⟨m*3^C_reg,mul_le_mul_right _ hm_le,b_all,B_all,λ x=>?_⟩
    have hgv_eq:(λ i:Fin m =>
      ∑ j:Fin (3^C_reg),if hlt:j.val < ki i then
        ci i ⟨j.val,hlt⟩*eval x (z6 (b_all (finProdFinEquiv (i,j))) P)
       else 0)=λ i=>eval x (g i):=by
     funext i;rw[hgi_eq i x];rw[<- sum_filter_add_sum_filter_not FU (λ j:Fin (3^C_reg)=>j.val < ki i)]
     have hzero:∑ j∈FU.filter (λ j:Fin (3^C_reg)=>¬ j.val < ki i),
       (if hlt:j.val < ki i then ci i ⟨j.val,hlt⟩*eval x (z6 (b_all (finProdFinEquiv (i,j))) P)
       else 0)=0 :=
      sum_eq_zero λ j hj=>dif_neg (mf.mp hj).2
     rw[hzero,add_zero];refine (Finset.sum_bij (λ (j:Fin (ki i)) _=>(⟨j.val,lt_of_lt_of_le j.isLt (hki i)⟩:Fin (3^C_reg))) ?_ ?_ ?_ ?_).symm
     . intro j _;exact mf.mpr ⟨mu _,j.isLt⟩
     . intro j₁ _ j₂ _ h;exact Fin.ext (Fin.mk.inj h)
     .
      intro j hj;have hlt:j.val < ki i:=(mf.mp hj).2
      exact⟨⟨j.val,hlt⟩,mu _,Fin.ext rfl⟩
     .
      intro j _
      have hb_eq:b_all (finProdFinEquiv (i,(⟨j.val,lt_of_lt_of_le j.isLt (hki i)⟩:Fin (3^C_reg))))=bi i j:=by
       dsimp only[b_all];rw[symm_apply_apply];simp[j.isLt]
      simp only[j.isLt,↓reduceDIte,hb_eq,Fin.eta]
    dsimp only[B_all];rw[hgv_eq]
    have hex:∃ x':Fin n->ZM p,(λ i=>eval x' (g i))=λ i=>eval x (g i) :=
     ⟨x,rfl⟩
    rw[dif_pos hex];exact (hP_det (Classical.choose hex) x (λ i=>congrFun (Classical.choose_spec hex) i)).symm
theorem z107 {p d:NN} (hp:p.Prime) (hd:1<=d) :
  letI:NeZero p:=⟨hp.ne_zero⟩
  ∃ R:RR->NN,∀ (δ:RR),0 < δ->∀ (n:NN),0 < n ->∀ (P:MP (Fin n) (ZM p)),P.totalDegree=d ->¬ HasRankAtMost P d (R δ) ->IsEquidistributed P δ:=by
 classical
 let _:NeZero p:=⟨hp.ne_zero⟩
 have hR_ex:∀ δ:RR,∃ r:NN,
   ∀ (n:NN),0 < n->∀ (P:MP (Fin n) (ZM p)),0 < δ->P.totalDegree=d->¬ HasRankAtMost P d r->IsEquidistributed P δ:=by
  intro δ
  by_cases hδ:0 < δ
  .
   have hp_ge2:(2:RR)<=(p:RR):=by exact_mod_cast hp.two_le
   have hδp:0 < δ/((p:RR)-1):=div_pos hδ (by linarith);obtain⟨T,hT⟩:=z72 hp d (δ/((p:RR)-1)) hδp;refine⟨T,λ n hn P _ hdeg hnot=>?_⟩;refine z42 hp hn P δ λ a ha=>?_
   by_contra hgt;push Not at hgt
   have hdeg_a:(mC a*P).totalDegree<=d:=by
    rw[z75 hp ha,hdeg]
   have hbias_a:δ/((p:RR)-1)<=bias (λ x=>eval x (mC a*P)):=by
    simpa[eval_mul,eval_C] using hgt.le
   have hrank_a:HasDerivRankAtMost (mC a*P) T:=hT n (mC a*P) hdeg_a hbias_a
   have hrank_r:HasRankAtMost (mC a*P) d T :=
    hrank_a.toHasRankAtMost (by omega) hdeg_a
   exact hnot (z102 hp ha hrank_r)
  . exact⟨0,λ _ _ _ hpos=>(hδ hpos).elim⟩
 choose R hR using hR_ex
 exact⟨R,λ δ hδ n hn P hdeg hnot=>hR δ n hn P hδ hdeg hnot⟩
end MO373935
open MO373935
theorem OMA.solution : type_of% @OMA.S_mo_373935.main := by
 intro p d hp hd
 let _ : NeZero p := ⟨hp.ne_zero⟩
 by_cases hd1 : d = 1
 ·
  subst hd1
  refine ⟨fun _ => 0, fun δ hδ n hn P hdeg _ =>
   z69 hp hn hdeg hδ, fun _ => ⟨1, 0, by norm_num, fun δ _ => by simp⟩⟩
 ·
  by_cases hdp : d < p
  ·
   obtain ⟨R, hEq, hQuant⟩ := z99 hp (by omega : 2 ≤ d) hdp
   exact ⟨R, hEq, fun _ => hQuant⟩
  ·
   obtain ⟨R, hEq⟩ := z107 (p := p) (d := d) hp hd
   exact ⟨R, hEq, fun hlt => (hdp hlt).elim⟩
