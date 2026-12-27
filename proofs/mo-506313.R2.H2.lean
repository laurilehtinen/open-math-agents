import OMAReductions.R_mo_506313_R2
import Mathlib

/-!
# Proof of `mo-506313.R2.H2` (Laguerre-weighted Chebyshev integral limit under RH)

The Hadamard partial-fraction representation of `ξ'/ξ`, zero-density bound `Qbr`, and von Koch
explicit-formula framework in `OMA.RobinHadamard` and `OMA.VonKoch` are adapted under Apache
License 2.0 from `lefttosolve2/open-math-agents` (`proofs/RiemannHypothesis.robin_criterion.lean`,
Credit: `@GusEllerm`, PR #371220).
The Laguerre polynomial generating-function Parseval bound (`L_n^{(1)}(t)/(n+1) → 0` for `t > 0`)
and Rodrigues `L^2` norm (`∫_0^∞ t^2 e^{-t} (L_n^{(2)}(t))^2 dt = (n+1)(n+2)`), Cramér's
mean-square bound under RH (`∫_A^∞ (ψ(e^t)-e^t)^2/(t^2 e^t) dt ≤ C/A`) via Gaussian Parseval on
the critical strip, and the head/tail Cauchy-Schwarz proof of `I_n / (n + 1) → -1` are original.
-/

open _root_ renaming AnalyticOnNhd->An,Bool.and_eq_true->Bo,Continuous->Cn,ContinuousOn->Co,
 Differentiable->De,DifferentiableAt->Df,DifferentiableOn->Di,Filter.Eventually.of_forall->Fi,
 HasDerivAt->Ha,HurwitzZeta.evenKernel->Hu,IntervalIntegrable->It,LSeries.term->LS,
 MeasureTheory.MeasureSpace.volume->Me,Or.inl->Oi,RiemannHypothesis->Ri,Summable->Su,
 ZetaAsymptotics.term->Ze,abs_le->al,abs_mul->au,abs_nonneg->ao,abs_of_nonneg->af,abs_of_pos->ab,
 analyticOn_riemannZeta->ay,analyticOrderAt->an,completedRiemannZeta₀->cm,congrArg->cn,
 continuousOn_const->cO,continuousOn_id->c0,continuous_const->ct,continuous_id->c1,deriv->de,
 differentiableAt_const->dr,differentiableAt_id->di,differentiableAt_riemannZeta->dA,
 differentiableOn_id->dO,differentiable_const->dt,differentiable_id->db,
 differentiable_riemannZeta₁->da,dist_zero_right->ds,div_eq_mul_inv->dq,div_le_div_iff₀->dv,
 div_le_div_of_nonneg_left->d1,div_le_div_of_nonneg_right->dd,div_le_iff₀->df,
 div_mul_eq_mul_div->dm,div_nonneg->dn,div_pos->d0,harmonic->ag,hasDerivAt_id->aa,
 hasDerivAt_iff_tendsto_slope->ak,hasDerivAt_pow->aj,hasSum_iff_tendsto_nat_of_nonneg->aq,
 if_neg->ie,integrableOn_Ioi_rpow_of_lt->ir,interior_subset->iu,intervalIntegrable_const->iI,
 intervalIntegrable_iff_integrableOn_Ioc_of_le->i8,inv_lt_one_of_one_lt₀->iv,
 isOpen_compl_singleton->ip,isOpen_lt->iO,le_div_iff₀->lv,le_trans->lr,logDeriv_apply->lD,
 lt_of_lt_of_le->lf,measurableSet_Ioc->ma,measurableSet_Ioi->me,mem_ball_iff_norm->mb,
 monotoneOn_of_deriv_nonneg->mO,mul_assoc->m1,mul_comm->mc,mul_div_cancel_left₀->m7,mul_le_mul->m2,
 mul_le_mul_of_nonneg_left->mf,mul_le_mul_of_nonneg_right->ml,mul_lt_mul_of_pos_right->mh,
 mul_ne_zero->mn,mul_nonneg->mg,mul_one->m0,ne_of_gt->ng,neg_add_cancel->n2,nhdsWithin_le_nhds->nh,
 norm_add_le->nd,norm_div->nm,norm_mul->n0,norm_nonneg->nn,norm_sub_le->nb,
 norm_tsum_le_tsum_norm->nt,of_decide_eq_true->oi,one_div->oe,one_div_le_one_div_of_le->od,
 one_lt_pow₀->ow,one_mul->om,pow_ne_zero->pw,pow_nonneg->pe,riemannZeta->ri,
 riemannZeta_eq_inv_sub_mul->rq,riemannZeta_ne_zero_of_one_le_re->rZ,riemannZeta₁->rm,
 self_mem_nhdsWithin->sh,smul_eq_mul->sm,squeeze_zero_norm'->s6,starRingEnd->sa,sub_eq_zero->s3,
 sub_ne_zero->sb,summable_nat_add_iff->si,tendsto_const_nhds->te,tendsto_natCast_atTop_atTop->tn,
 tendsto_nhds_unique->td,tendsto_rpow_neg_atTop->tp,tendsto_zero_iff_norm_tendsto_zero->tz,
 zero_add->ze,zero_le_one->zr,ContinuousOn.div->d2,ENNReal.ofReal->o0,MeromorphicOn.divisor->d4,
 Set.Finite.mem_toFinset->mF
open ArithmeticFunction renaming LSeries_vonMangoldt_eq_deriv_riemannZeta_div->Lr,
 vonMangoldt_apply_prime->vn,vonMangoldt_nonneg->vo
open Complex renaming Gamma->ga,Gammaℝ->Ga,Gammaℝ_def->Gd,Gammaℝ_ne_zero_of_re_pos->Gn,I->I0,
 abs_im_le_norm->ai,abs_re_le_norm->a1,continuous_ofReal->cf,continuous_re->cr,
 cpow_def_of_ne_zero->c2,cpow_ne_zero_iff->cw,
 differentiableOn_compl_singleton_and_continuousAt_iff->dc,digamma->dg,dist_eq->d3,exp->e3,log->l3,
 natCast_re->n3,neg_re->n1,normSq_apply->nq,normSq_eq_norm_sq->nS,norm_cpow_eq_rpow_re_of_pos->nc,
 norm_le_abs_re_add_abs_im->n4,norm_natCast->nC,norm_real->na,ofReal_cpow->oc,ofReal_im->o2,
 ofReal_log->oo,ofReal_mul->ou,ofReal_natCast->ot,ofReal_ne_zero->oR,ofReal_neg->og,
 ofReal_ofNat->oN,ofReal_re->oa,ofReal_sub->os,one_re->o1,re->r7,sub_re->s4
open Filter renaming Tendsto->Te,atTop->aT,eventually_ge_atTop->ee
open Finset renaming Icc->Ic,Icc_subset_Icc_right->Ib,filter_subset->fi,mem_Icc->mI,mem_coe->m3,
 mem_filter->mm,mem_insert->mi,mem_insert_of_mem->m4,mem_insert_self->m8,mem_range->mr,
 not_nonempty_iff_eq_empty->np,range->ra,sum_add_distrib->sj,sum_congr->su,
 sum_filter_add_sum_filter_not->sg,sum_insert->s7,sum_le_sum->ss,
 sum_le_sum_of_subset_of_nonneg->sf,sum_range_succ->sn,sum_sub_distrib->s8,sum_subset->s5
open MeasureTheory renaming AEStronglyMeasurable->AE,Integrable->Ie,IntegrableOn->In,
 ae_restrict_mem->ar,integral_const_mul->ig,integral_indicator->i3,integral_sub->ib,
 intervalIntegral_tendsto_integral_Ioi->i7,norm_integral_le_integral_norm->ni,
 setIntegral_congr_fun->se,setIntegral_mono_on->sI
open Metric renaming ball->ba,ball_subset_closedBall->bl,closedBall->cd,mem_ball->m6,
 mem_closedBall->md,mem_closedBall_self->mB,tendsto_atTop->ta
open Nat renaming Prime->Pr,cast_nonneg->ca,cast_pos->cp,cast_sub->cb,cast_zero->cz,
 dvd_iff_mod_eq_zero->dz,floor_le->fl,floor_mono->fo,floor_natCast->fa,log->l1,
 lt_floor_add_one->la,pos_of_ne_zero->po,prime_of_mem_primeFactors->pr,succ_ne_zero->s9
open Real renaming GammaIntegral_convergent->Gm,continuousOn_log->cu,continuous_exp->cx,
 eulerMascheroniConstant->eu,exp->ep,exp_one_gt_d9->en,exp_one_lt_d9->el,exp_pos->eo,
 hasDerivAt_log->ah,log->lg,log_div->ld,log_exp->lx,log_le_iff_le_exp->l8,log_le_log->ll,
 log_le_sub_one_of_pos->lu,log_mul->l5,log_nonneg->ln,log_pos->l0,log_pow->l4,log_rpow->l6,
 log_two_lt_d9->l7,mul_self_sqrt->mq,norm_eq_abs->nr,norm_of_nonneg->nf,pi->p0,pi_pos->ps,
 rpow_add->ro,rpow_le_one_of_one_le_of_nonpos->r9,rpow_le_rpow->rr,rpow_le_rpow_of_exponent_le->rl,
 rpow_le_rpow_of_nonpos->rd,rpow_mul->ru,rpow_natCast->rt,rpow_neg->rn,rpow_nonneg->rp,
 rpow_one->r8,rpow_pos_of_pos->rf,rpow_sub->rb,rpow_zero->rz,sqrt->s0,sqrt_eq_rpow->sw,
 summable_nat_rpow_inv->sv
open Set renaming Icc->I1,Ioc->ic,Ioc_subset_Icc_self->Il,Ioc_subset_Ioi_self->Iu,Ioi->Io,
 Ioi_subset_Ioi->Ii,Ioo->I2,indicator->ia,mem_Ioi->mo,mem_compl_singleton_iff->m5,mem_univ->mv,
 uIcc->uc,uIcc_of_le->uI,uIoc_of_le->uo
open Summable renaming of_norm_bounded->ob,tsum_le_tsum->ts
open intervalIntegral renaming integral_add_adjacent_intervals->ij,integral_congr->i0,
 integral_congr_ae->i9,integral_const->i4,integral_const_mul->i1,integral_eq_sub_of_hasDerivAt->il,
 integral_mono_on->i5,integral_of_le->i2,integral_sub->i6,norm_integral_le_of_norm_le_const->n5
namespace OMA
open Finset ArithmeticFunction
noncomputable def Qb (x:ℝ):ℝ:=
 ∑ n∈Ic 1 ⌊x⌋₊,Λ n
noncomputable def Qm (x:ℝ):ℝ:=
 ∑ n∈Ic 1 ⌊x⌋₊,Λ n/((n:ℝ)*lg n)
noncomputable def Qp (x:ℝ):ℝ:=
 ∫ u in (0:ℝ)..x,Qb u
noncomputable def Qau (x:ℝ):ℝ:=
 ∫ u in Io x,(Qb u-u)/u^2
end OMA
namespace OMA.RobinHadamard
open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators
private lemma QdA:(1144/1000:ℝ)<lg p0:=by
 rw [Real.lt_log_iff_exp_lt ps]
 have h1:ep (1144/1000:ℝ)=ep 1*ep (144/1000:ℝ):=by
  rw [←Real.exp_add]; ring_nf
 have h2:ep (144/1000:ℝ)≤1+(144/1000:ℝ)+(144/1000:ℝ)^2/2+
  (144/1000:ℝ)^3/6+(144/1000:ℝ)^4:=by
  have hb:=Real.exp_bound (x:=(144/1000:ℝ)) (n:=4)
   (by norm_num) (by norm_num)
  rw [sn,sn,sn,
   sn,Finset.sum_range_zero] at hb
  simp only [Nat.factorial] at hb
  have hfu:=(abs_sub_le_iff.mp hb).1
  norm_num at hfu ⊢
  linarith
 have he:ep 1<2718281829/1000000000:=by
  have:=el; linarith
 have hpi:(31415/10000:ℝ)<p0:=by
  have:=Real.pi_gt_d4; linarith
 rw [h1]
 have hJ:0<ep 1:=eo 1
 nlinarith
private lemma Qc3:(ag 16:ℝ)=2436559/720720:=by
 have h:ag 16=(2436559/720720:ℚ):=by
  simp only [ag,sn,Finset.sum_range_zero]
  norm_num
 rw [h]
 norm_num
private lemma Qc0 (k:ℕ) (hk:1≤k):
 (1:ℝ)/(2*((k:ℝ)+1)*((k:ℝ)+2))≤Ze k 1:=by
 have hJ:(0:ℝ)<k:=cp.mpr hk
 have h1:(1:ℝ)/(2*((k:ℝ)+1)^2)≤Ze k 1:=by
  rw [Ze,i2 (by linarith : (k : ℝ)≤k+1)]
  have hco:(1:ℝ)/(2*((k:ℝ)+1)^2)=
   ∫ x:ℝ in ic (k:ℝ) (k+1),(x-k)/((k:ℝ)+1)^2:=by
   rw [←i2 (by linarith : (k : ℝ)≤k+1),
    intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x:ℝ=>x) (k:ℝ)]
   simp only [sub_self,add_sub_cancel_left]
   rw [integral_id]
   norm_num
   ring
  rw [hco]
  refine sI ?_ ?_ ma fun x hx=>?_
  ·exact ((c1.sub ct).div_const _).continuousOn.integrableOn_Icc.mono_set
    Il
  ·exact (ZetaAsymptotics.term_welldef hk zero_lt_one).1
  ·have hxk:0≤x-k:=sub_nonneg.mpr hx.1.le
   have hgT:0<x:=hJ.trans hx.1
   have hsq:x^((1:ℝ)+1)=x^2:=by
    rw [show (1:ℝ)+1=(2:ℕ) by norm_num,rt]
   rw [hsq]
   exact d1 hxk (sq_pos_of_pos hgT)
    (sq_le_sq' (by linarith) hx.2)
 refine lr ?_ h1
 have hk1:(0:ℝ)<(k:ℝ)+1:=by positivity
 have hk2:(0:ℝ)<(k:ℝ)+2:=by positivity
 rw [one_div_le_one_div (by positivity) (by positivity)]
 nlinarith
private lemma QbU:
 eu≤(ag 16:ℝ)-lg 16-1/34:=by
 have hvO:∑' n:ℕ,Ze (n+1) 1=1-eu:=
  ZetaAsymptotics.term_tsum_one.tsum_eq
 have hfF:=ZetaAsymptotics.term_tsum_one.summable
 have had:∑ n∈ra 15,Ze (n+1) 1+
  ∑' n:ℕ,Ze (n+15+1) 1=
  ∑' n:ℕ,Ze (n+1) 1:=
  hfF.sum_add_tsum_nat_add 15
 have hrR:∑ n∈ra 15,Ze (n+1) 1=
  lg 16-(ag 16:ℝ)+1:=by
  have:=ZetaAsymptotics.termSum_one 15
  unfold ZetaAsymptotics.termSum at this
  simpa [show (15:ℝ)+1=16 by norm_num] using this
 have hsN:(1/34:ℝ)≤∑' n:ℕ,Ze (n+15+1) 1:=by
  have hau:HasSum (fun n:ℕ=>
   (1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))) (1/34):=by
   rw [aq]
   ·have haV:∀ N:ℕ,
     ∑ n∈ra N,(1/2:ℝ)*(1/((n:ℝ)+17)-1/((n:ℝ)+18))=
      1/34-(1/2)*(1/((N:ℝ)+17)):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>
      rw [sn,ih]
      push_cast
      ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>(1/2:ℝ)*(1/((N:ℝ)+17))) aT (𝓝 (0:ℝ)):=by
     have h1:Te (fun N:ℕ=>(N:ℝ)+17) aT aT:=
      tn.atTop_add te
     have h2:Te (fun N:ℕ=>(1:ℝ)/((N:ℝ)+17)) aT (𝓝 0):=
      te.div_atTop h1
     simpa using te.mul h2
    simpa using te.sub hay
   ·intro n
    have h1:(0:ℝ)<(n:ℝ)+17:=by positivity
    have h2:(n:ℝ)+17≤(n:ℝ)+18:=by linarith
    have:=od h1 h2
    linarith
  rw [←hau.tsum_eq]
  refine ts (fun n=>?_) hau.summable
   ((si 15).mpr hfF)
  have hge:=Qc0 (n+15+1) (by omega)
  refine lr (le_of_eq ?_) hge
  push_cast
  have h1:((n:ℝ)+17)≠0:=by positivity
  have h2:((n:ℝ)+18)≠0:=by positivity
  field_simp
  ring
 linarith
private lemma Qbm:
 2+eu-lg (4*p0)<49/1000:=by
 have hpK:lg 16=4*lg 2:=by
  rw [show (16:ℝ)=(2:ℝ)^(4:ℕ) by norm_num,l4]
  norm_num
 have hmD:lg (4*p0)=2*lg 2+lg p0:=by
  rw [l5 (by norm_num) ps.ne',
   show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,l4]
  norm_num
 have haA:(693147/1000000:ℝ)<lg 2:=by
  have:=Real.log_two_gt_d9; linarith
 have hpi:=QdA
 have hew:=QbU
 rw [Qc3,hpK] at hew
 rw [hmD]
 linarith
noncomputable def xi (s:ℂ):ℂ:=
 s*(s-1)*cm s+1
lemma QaM:De ℂ xi:=by
 unfold xi
 exact ((db.mul (db.sub_const 1)).mul
  differentiable_completedZeta₀).add_const 1
private lemma QaA (S:Set ℂ):An ℂ xi S:=
 QaM.differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ S)
private lemma QaN:xi 0=1:=by
 simp [xi]
private lemma Qc4:xi 1=1:=by
 simp [xi]
private lemma Qa7 (s:ℂ):xi (1-s)=xi s:=by
 simp only [xi,completedRiemannZeta₀_one_sub]
 ring
lemma QaK {s:ℂ} (hs0:s≠0) (hs1:s≠1):
 xi s=s*(s-1)*completedRiemannZeta s:=by
 rw [xi,completedRiemannZeta_eq]
 have h1s:(1:ℂ)-s≠0:=sb.mpr hs1.symm
 field_simp [hs0,h1s]
 ring
lemma Qu {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:Ga s≠0):
 xi s=s*(s-1)*Ga s*ri s:=by
 rw [QaK hs0 hs1,riemannZeta_def_of_ne_zero hs0]
 field_simp [hG]
private lemma Qct:
 de xi 0=-((eu-l3 (4*p0))/2+1):=by
 have hd:Ha xi (-cm 0) 0:=by
  unfold xi
  have h1:Ha (fun s:ℂ=>s*(s-1)) (-1) 0:=by
   have:=(aa (0:ℂ)).fun_mul ((aa (0:ℂ)).sub_const 1)
   simpa using this
  have h2:Ha cm (de cm 0) 0:=
   (differentiable_completedZeta₀ 0).hasDerivAt
  have h3:=(h1.fun_mul h2).add_const (1:ℂ)
  simpa using h3
 rw [hd.deriv,completedRiemannZeta₀_zero]
private lemma Qdq:
 de xi 1=(eu-l3 (4*p0))/2+1:=by
 have hcomp:Ha (fun s:ℂ=>xi (1-s)) (-de xi 1) 0:=by
  have h1:Ha (fun s:ℂ=>(1:ℂ)-s) (-1) 0:=by
   simpa using (hasDerivAt_const (0:ℂ) (1:ℂ)).fun_sub (aa (0:ℂ))
  have h2:Ha xi (de xi 1) (1-(0:ℂ)):=by
   simpa using (QaM 1).hasDerivAt
  simpa [Function.comp_def] using h2.comp (0:ℂ) h1
 have heq:(fun s:ℂ=>xi (1-s))=xi:=funext Qa7
 rw [heq] at hcomp
 have h:=hcomp.deriv
 rw [Qct] at h
 exact neg_inj.mp h.symm
private lemma Qdv (s:ℂ):
 Ga (sa ℂ s)=sa ℂ (Ga s):=by
 simp only [Gd,map_mul,←Complex.Gamma_conj]
 congr 1
 ·have hkR:((p0:ℂ)).arg≠p0:=by
   rw [Complex.arg_ofReal_of_nonneg ps.le]
   exact ps.ne
  have hcp:=Complex.conj_cpow (p0:ℂ) (-(sa ℂ s)/2) hkR
  rw [Complex.conj_ofReal,map_div₀,map_neg,RingHomCompTriple.comp_apply,
   RingHom.id_apply,map_ofNat] at hcp
  exact hcp
 ·simp [map_div₀,map_ofNat]
private lemma QdP (s:ℂ):xi (sa ℂ s)=sa ℂ (xi s):=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·simp [QaN]
 rcases eq_or_ne s 1 with rfl | hs1
 ·simp [Qc4]
 have hwe:sa ℂ s≠0:=by simpa using hs0
 have heh:sa ℂ s≠1:=by
  intro h; apply hs1; simpa using cn (sa ℂ) h
 have hne:∀ z:ℂ,z≠0→z≠1→0<z.re→
  xi (sa ℂ z)=sa ℂ (xi z):=by
  intro z hz0 hz1 hbD
  have hlA:sa ℂ z≠1:=by
   intro h; apply hz1; simpa using cn (sa ℂ) h
  have hG:Ga z≠0:=Gn hbD
  have hG':Ga (sa ℂ z)≠0:=
   Gn (by simpa using hbD)
  rw [Qu (by simpa using hz0) hlA hG',
   Qu hz0 hz1 hG,Qdv,riemannZeta_conj]
  simp
 by_cases hre:0<s.re
 ·exact hne s hs0 hs1 hre
 ·have htj:0<(1-s).re:=by simp; linarith
  have h1:=hne (1-s) (sb.mpr hs1.symm)
   (by intro h; apply hs0; linear_combination -h) htj
  have hE:sa ℂ (1-s)=1-sa ℂ s:=by simp
  rw [hE,Qa7,Qa7] at h1
  exact h1
private lemma QaO {s:ℂ} (hs:1≤ s.re):
 completedRiemannZeta s≠0:=by
 have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
 have hz:ri s≠0:=rZ hs
 intro h
 rw [riemannZeta_def_of_ne_zero hs0,h,zero_div] at hz
 exact hz rfl
lemma QR {s:ℂ} (hs:s.re≤0):xi s≠0:=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·rw [QaN]; exact one_ne_zero
 have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
 rw [QaK hs0 hs1,←completedRiemannZeta_one_sub]
 refine mn (mn hs0 (sb.mpr hs1)) ?_
 exact QaO (by simp; linarith)
lemma Qbd {s:ℂ} (hs:1≤ s.re):xi s≠0:=by
 rw [←Qa7]
 exact QR (by simp; linarith)
lemma Qaq {s:ℂ} (h0:0<s.re) (h1:s.re<1):
 xi s=0↔ri s=0:=by
 have hs0:s≠0:=by intro h; rw [h] at h0; norm_num at h0
 have hs1:s≠1:=by intro h; rw [h] at h1; norm_num at h1
 have hG:Ga s≠0:=Gn h0
 rw [Qu hs0 hs1 hG]
 simp [hs0,sb.mpr hs1,hG]
lemma Qo (hRH:Ri) {ρ:ℂ} (hρ:xi ρ=0):
 ρ.re=1/2:=by
 have h0:0<ρ.re:=by
  by_contra h; push Not at h; exact QR h hρ
 have h1:ρ.re<1:=by
  by_contra h; push Not at h; exact Qbd h hρ
 have hz:ri ρ=0:=(Qaq h0 h1).mp hρ
 refine hRH ρ hz ?_ (by intro h; rw [h] at h1; norm_num at h1)
 rintro ⟨n,rfl⟩
 have hre:((-2:ℂ)*((n:ℂ)+1)).re=-2*((n:ℝ)+1):=by simp
 rw [hre] at h0
 linarith [ca (α:=ℝ) n]
private lemma QbA {t:ℝ} (ht:1≤t):
 0≤Hu 0 t-1∧
  Hu 0 t-1≤4*ep (-t):=by
 have ht0:0<t:=by linarith
 have hkC:HasSum (fun n:ℕ=>2*ep (-p0*((n:ℝ)+1)^2*t))
  (Hu 0 t-1):=by
  have h:=HurwitzZeta.hasSum_nat_cosKernel₀ 0 ht0
  simp only [QuotientAddGroup.mk_zero,←HurwitzZeta.evenKernel_eq_cosKernel_of_zero,
   mul_zero,zero_mul,Real.cos_zero,m0] at h
  exact h
 constructor
 ·rw [←hkC.tsum_eq]
  exact tsum_nonneg fun n=>by positivity
 ·have hpQ:0<ep (-t):=eo (-t)
  have hvf:ep (-t)≤1/2:=by
   have h1:ep (-t)≤ep (-1):=Real.exp_le_exp.mpr (by linarith)
   have h2:(2:ℝ)≤ep 1:=by
    have:=en; linarith
   calc ep (-t)≤ep (-1):=h1
    _=(ep 1)⁻¹:=Real.exp_neg 1
    _≤1/2:=by rw [oe]; exact inv_anti₀ (by norm_num) h2
  have haY:HasSum (fun n:ℕ=>2*(ep (-t))^(n+1))
   (2*ep (-t)/(1-ep (-t))):=by
   have hg:=(hasSum_geometric_of_lt_one hpQ.le (by linarith : ep (-t)<1)).mul_left
    (2*ep (-t))
   refine hg.congr_fun fun n=>?_
   rw [pow_succ']; ring
  have hle:Hu 0 t-1≤2*ep (-t)/(1-ep (-t)):=by
   rw [←hkC.tsum_eq,←haY.tsum_eq]
   refine ts (fun n=>?_) hkC.summable haY.summable
   rw [←Real.exp_nat_mul]
   refine mf (Real.exp_le_exp.mpr ?_) (by norm_num)
   have hpi:(1:ℝ)≤p0:=by linarith [Real.two_le_pi]
   have hn1:(1:ℝ)≤(n:ℝ)+1:=by linarith [ca (α:=ℝ) n]
   have hsq:((n:ℝ)+1)≤((n:ℝ)+1)^2:=by nlinarith
   push_cast
   have hse:((n:ℝ)+1)*t≤p0*((n:ℝ)+1)^2*t:=by
    have haT:((n:ℝ)+1)≤p0*((n:ℝ)+1)^2:=by nlinarith
    nlinarith
   linarith
  refine hle.trans ?_
  rw [df (by linarith : 0<1-ep (-t))]
  nlinarith
private lemma QbI (σ:ℝ):
 ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤
  ep ((|σ| +2)*lg (|σ| +2)):=by
 by_cases hσ:σ≤1
 ·have hcH:∀ x∈Io (1:ℝ),ep (-x)*x^(σ-1)≤ep (-x):=by
   intro x hx
   have hx1:(1:ℝ)≤x:=hx.out.le
   exact mul_le_of_le_one_right (eo _).le
    (r9 hx1 (by linarith))
  have hcu:In (fun x:ℝ=>ep (-x)) (Io 1):=by
   simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
  have hbu:In (fun x:ℝ=>ep (-x)*x^(σ-1)) (Io 1):=by
   refine hcu.mono' ?_ ?_
   ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
     ((c0.rpow_const (fun x hx=>Oi (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      me))
   ·filter_upwards [ar me] with x hx
    rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
    exact hcH x hx
  calc ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤∫ x in Io (1:ℝ),ep (-x):=
        sI hbu hcu me hcH
   _=ep (-1):=by
        have:=integral_exp_mul_Ioi (a:=-1) (by norm_num) (1 : ℝ)
        simpa using this
   _≤1:=by
        rw [Real.exp_le_one_iff]; norm_num
   _≤ep ((|σ| +2)*lg (|σ| +2)):=by
        rw [Real.one_le_exp_iff]
        exact mg (by positivity) (ln (by linarith [ao σ]))
 ·push Not at hσ
  set m:ℕ:=⌈σ⌉₊
  have hvz:(σ:ℝ)≤(m:ℝ):=Nat.le_ceil σ
  have haQ:0< m:=Nat.ceil_pos.mpr (by linarith)
  have hhm:(m:ℝ)≤ |σ| +2:=by
   have h1:(m:ℝ)<σ+1:=Nat.ceil_lt_add_one (by linarith)
   linarith [le_abs_self σ]
  have hl5:∀ x∈Io (1:ℝ),
   ep (-x)*x^(σ-1)≤ep (-x)*x^((m:ℝ)-1):=by
   intro x hx
   gcongr
   exact hx.out.le
  have hjl:In (fun x:ℝ=>ep (-x)*x^((m:ℝ)-1)) (Io 0):=
   Gm (cp.mpr haQ)
  have hgk:In (fun x:ℝ=>ep (-x)*x^((m:ℝ)-1)) (Io 1):=
   hjl.mono_set (Ii zr)
  have hbu:In (fun x:ℝ=>ep (-x)*x^(σ-1)) (Io 1):=by
   refine hgk.mono' ?_ ?_
   ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
     ((c0.rpow_const (fun x hx=>Oi (by
      have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
      me))
   ·filter_upwards [ar me] with x hx
    rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
    exact hl5 x hx
  have hjv:∫ x in Io (0:ℝ),ep (-x)*x^((m:ℝ)-1)=
   ((m-1).factorial:ℝ):=by
   have hm1:(m:ℝ)=((m-1:ℕ):ℝ)+1:=by
    rw [cb haQ]; simp
   have h:=Real.Gamma_eq_integral (cp.mpr haQ)
   rw [←h,hm1,Real.Gamma_nat_eq_factorial]
  have hnu:((m-1).factorial:ℝ)≤(|σ| +2)^m:=by
   have h1:(m-1).factorial≤ m^m:=by
    calc (m-1).factorial≤ m.factorial:=Nat.factorial_le (Nat.sub_le m 1)
     _≤ m^m:=Nat.factorial_le_pow m
   calc ((m-1).factorial:ℝ)≤((m^m:ℕ):ℝ):=by exact_mod_cast h1
    _=(m:ℝ)^m:=by push_cast; rfl
    _≤(|σ| +2)^m:=pow_le_pow_left₀ (ca m) hhm m
  calc ∫ x in Io (1:ℝ),ep (-x)*x^(σ-1)≤∫ x in Io (1:ℝ),ep (-x)*x^((m:ℝ)-1):=
        sI hbu hgk me hl5
   _≤∫ x in Io (0:ℝ),ep (-x)*x^((m:ℝ)-1):=by
        refine setIntegral_mono_set hjl ?_ (Ii zr).eventuallyLE
        filter_upwards [ar me] with x hx
        exact mg (eo _).le (rp hx.out.le _)
   _=((m-1).factorial:ℝ):=hjv
   _≤(|σ| +2)^m:=hnu
   _=ep ((m:ℝ)*lg (|σ| +2)):=by
        rw [←rt,Real.rpow_def_of_pos (by linarith [ao σ])]
        ring_nf
   _≤ep ((|σ| +2)*lg (|σ| +2)):=by
        gcongr
        exact ln (by linarith [ao σ])
private lemma QbC (s:ℂ):
 ‖cm s‖≤4*ep ((‖s‖+3)*lg (‖s‖+3)):=by
 let P:=HurwitzZeta.hurwitzEvenFEPair 0
 have hqz:cm s=mellin P.f_modif (s/2)/2:=rfl
 rw [hqz,nm,Complex.norm_ofNat]
 have hct:MellinConvergent P.f_modif (s/2):=
  (P.isStrongFEPair_toStrongFEPair.hasMellin (s/2)).1
 have had:mellin P.f_modif (s/2)=
  (∫ x in I2 (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x)+
  (∫ x in Io (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x):=by
  have haG:Io (0:ℝ)=I2 0 1∪{1}∪Io 1:=by
   ext x; simp only [mo,Set.mem_union,Set.mem_Ioo,Set.mem_singleton_iff]
   constructor
   ·intro hx; rcases lt_trichotomy x 1 with h | rfl | h<;>tauto
   ·rintro ((⟨h,_⟩ | rfl) | h)<;>linarith
  have hint:In (fun x:ℝ=>(x:ℂ)^(s/2-1)*P.f_modif x) (Io 0):=by
   simpa only [MellinConvergent,sm] using hct
  have hoT:Disjoint (I2 (0:ℝ) 1) {1}:=by
   rw [Set.disjoint_singleton_right]; simp
  have hnY:Disjoint (I2 (0:ℝ) 1∪{1}) (Io 1):=by
   rw [Set.disjoint_union_left]
   exact ⟨Set.disjoint_left.mpr fun x hx1 hx2=>not_lt_of_ge hx1.2.le hx2,
    Set.disjoint_singleton_left.mpr (by simp)⟩
  have hbZ:I2 (0:ℝ) 1⊆Io 0:=fun x hx=>hx.1
  have hcC:({1}:Set ℝ)⊆Io 0:=Set.singleton_subset_iff.mpr (mo.mpr zero_lt_one)
  have hrz:Io (1:ℝ)⊆Io 0:=Ii zr
  rw [mellin]
  simp_rw [sm]
  rw [haG,setIntegral_union hnY me
   (hint.mono_set (Set.union_subset hbZ hcC)) (hint.mono_set hrz),
   setIntegral_union hoT (measurableSet_singleton 1)
    (hint.mono_set hbZ) (hint.mono_set hcC),
   setIntegral_measure_zero _ (measure_singleton (1:ℝ)),add_zero]
 have heB:∫ x in I2 (0:ℝ) 1,(x:ℂ)^(s/2-1)*P.f_modif x=
  ∫ y in Io (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by
  have har:MeasurableSet (Io (1:ℝ)):=me
  have hQ:∀ y∈Io (1:ℝ),HasDerivWithinAt (fun y:ℝ=>y⁻¹) (-(y^2)⁻¹) (Io 1) y:=
   fun y hy=>(hasDerivAt_inv (by linarith [hy.out]:y≠0)).hasDerivWithinAt
  have hinj:Set.InjOn (fun y:ℝ=>y⁻¹) (Io (1:ℝ)):=fun x _ y _ h=>inv_injective h
  have htC:(fun y:ℝ=>y⁻¹) '' Io (1:ℝ)=I2 (0:ℝ) 1:=by
   ext x; simp only [Set.mem_image,mo,Set.mem_Ioo]
   constructor
   ·rintro ⟨y,hy,rfl⟩; exact ⟨inv_pos.mpr (by linarith),iv hy⟩
   ·rintro ⟨hx0,hx1⟩; exact ⟨x⁻¹,one_lt_inv₀ hx0 |>.mpr hx1,inv_inv x⟩
  rw [←htC,integral_image_eq_integral_abs_deriv_smul har hQ hinj]
  refine se me fun y hy=>?_
  have hy0:0<y:=by linarith [hy.out]
  have hnH:P.g_modif y=P.f_modif y:=by
   simp only [WeakFEPair.g_modif,WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,
    HurwitzZeta.evenKernel_eq_cosKernel_of_zero,inv_one,if_true]
  have hfe:P.f_modif (y⁻¹)=((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y:=by
   have h:=P.hf_modif_FE y hy0
   rw [oe,hnH] at h
   simpa [P,HurwitzZeta.hurwitzEvenFEPair] using h
  rw [hfe,abs_neg,ab (inv_pos.mpr (sq_pos_of_pos hy0)),Complex.real_smul]
  have hi4:((y:ℂ)⁻¹)^(s/2-1)=(y:ℂ)^(-(s/2-1)):=by
   have hyc:(y:ℂ)≠0:=oR.mpr hy0.ne'
   rw [c2 (inv_ne_zero hyc),c2 hyc]
   congr 1
   rw [←Complex.ofReal_inv,←oo (inv_pos.mpr hy0).le,
    ←oo hy0.le,Real.log_inv,og]
   ring
  have hpow:(((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ)=
   (y:ℂ)^((1-s)/2-1):=by
   rw [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_inv,
    oc hy0.le,
    show ((y:ℂ)^2)⁻¹=(y:ℂ)^(-2:ℂ) by
     rw [Complex.cpow_neg,Complex.cpow_two],
    hi4,
    ←Complex.cpow_add _ _ (oR.mpr hy0.ne'),
    ←Complex.cpow_add _ _ (oR.mpr hy0.ne')]
   congr 1
   push_cast
   ring
  calc (((y^2)⁻¹:ℝ):ℂ)*(((y⁻¹:ℝ):ℂ)^(s/2-1)*(((y^(1/2:ℝ):ℝ):ℂ)*P.f_modif y))=((((y^2)⁻¹:ℝ):ℂ)*((y⁻¹:ℝ):ℂ)^(s/2-1)*((y^(1/2:ℝ):ℝ):ℂ))*P.f_modif y:=by ring
   _=(y:ℂ)^((1-s)/2-1)*P.f_modif y:=by rw [hpow]
 have hdE:∀ w:ℂ,
  ‖∫ x in Io (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤
   4*ep ((|w.re| +2)*lg (|w.re| +2)):=by
  intro w
  have hkP:∀ x∈Io (1:ℝ),
   ‖(x:ℂ)^(w-1)*P.f_modif x‖≤4*(ep (-x)*x^(w.re-1)):=by
   intro x hx
   have hx1:1<x:=hx.out
   have hx0:0<x:=by linarith
   have hf:P.f_modif x=((Hu 0 x-1:ℝ):ℂ):=by
    simp [WeakFEPair.f_modif,P,HurwitzZeta.hurwitzEvenFEPair,mo.mpr hx1,
     Set.notMem_Ioo_of_ge hx1.le]
   rw [hf,n0,nc hx0,na,
    nr,s4,o1]
   have hk:=QbA hx1.le
   rw [af hk.1]
   calc x^(w.re-1)*(Hu 0 x-1)≤x^(w.re-1)*(4*ep (-x)):=
         mf hk.2 (rp hx0.le _)
    _=4*(ep (-x)*x^(w.re-1)):=by ring
  have hdu:In (fun x:ℝ=>4*(ep (-x)*x^(w.re-1))) (Io 1):=by
   refine Integrable.const_mul ?_ 4
   by_cases hw:w.re≤1
   ·have hcu:In (fun x:ℝ=>ep (-x)) (Io 1):=by
     simpa using integrableOn_exp_mul_Ioi (a:=-1) (by norm_num) 1
    refine hcu.mono' ?_ ?_
    ·exact ((cx.comp continuous_neg).aestronglyMeasurable.mul
      ((c0.rpow_const (fun x hx=>Oi (by
       have h1x:(1:ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable
       me))
    ·filter_upwards [ar me] with x hx
     rw [nf (mg (eo _).le (rp (by linarith [hx.out]) _))]
     exact mul_le_of_le_one_right (eo _).le
      (r9 hx.out.le (by linarith))
   ·push Not at hw
    have hJ:0<w.re:=by linarith
    exact (Gm hJ).mono_set (Ii zr)
  calc ‖∫ x in Io (1:ℝ),(x:ℂ)^(w-1)*P.f_modif x‖≤∫ x in Io (1:ℝ),‖(x:ℂ)^(w-1)*P.f_modif x‖:=
        ni _
   _≤∫ x in Io (1:ℝ),4*(ep (-x)*x^(w.re-1)):=by
        refine sI ?_ hdu me hkP
        have hn3:MellinConvergent P.f_modif w:=
         (P.isStrongFEPair_toStrongFEPair.hasMellin w).1
        have hq1:In (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Io 1):=
         (by simpa only [MellinConvergent,sm] using hn3:
          IntegrableOn (fun x:ℝ=>(x:ℂ)^(w-1)*P.f_modif x) (Io (0:ℝ))).mono_set
          (Ii zr)
        exact hq1.norm
   _=4*∫ x in Io (1:ℝ),ep (-x)*x^(w.re-1):=
        ig _ _
   _≤4*ep ((|w.re| +2)*lg (|w.re| +2)):=
        mf (QbI w.re) (by norm_num)
 have h1:=hdE (s/2)
 have h2:=hdE ((1-s)/2)
 have hef: |(s/2).re| +2≤‖s‖+3:=by
  have: |(s/2).re| ≤‖s/2‖:=a1 (s/2)
  rw [nm,Complex.norm_ofNat] at this
  linarith [nn s]
 have hha: |((1-s)/2).re| +2≤‖s‖+3:=by
  have: |((1-s)/2).re| ≤‖(1-s)/2‖:=a1 _
  rw [nm,Complex.norm_ofNat] at this
  have ha4:‖(1:ℂ)-s‖≤1+‖s‖:=by simpa using nb (1:ℂ) s
  linarith [nn s]
 have hve:ep ((|(s/2).re| +2)*lg (|(s/2).re| +2))≤
  ep ((‖s‖+3)*lg (‖s‖+3)):=by
  gcongr
  exact ln (by linarith [ao (s/2).re])
 have hvi:ep ((|((1-s)/2).re| +2)*lg (|((1-s)/2).re| +2))≤
  ep ((‖s‖+3)*lg (‖s‖+3)):=by
  gcongr
  exact ln (by linarith [ao ((1-s)/2).re])
 rw [had,heB]
 have ha4:=nd
  (∫ y in Io (1:ℝ),(y:ℂ)^((1-s)/2-1)*P.f_modif y)
  (∫ x in Io (1:ℝ),(x:ℂ)^(s/2-1)*P.f_modif x)
 linarith
private lemma Qc8 (s:ℂ):
 ‖xi s‖≤ep (3*(‖s‖+4)*lg (‖s‖+4)):=by
 have h1:‖xi s‖≤‖s‖*(‖s‖+1)*‖cm s‖+1:=by
  calc ‖xi s‖=‖s*(s-1)*cm s+1‖:=rfl
   _≤‖s*(s-1)*cm s‖+‖(1:ℂ)‖:=nd _ _
   _=‖s‖*‖s-1‖*‖cm s‖+1:=by simp
   _≤‖s‖*(‖s‖+1)*‖cm s‖+1:=by
        gcongr
        simpa using nb s (1:ℂ)
 have h2:=QbC s
 set u:=‖s‖+4
 have hu:4≤u:=by linarith [nn s]
 have hbL:1≤lg u:=by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have:=el; linarith
 have hda:4*(‖s‖*(‖s‖+1))+1≤u^2*4:=by
  have:0≤‖s‖:=nn s
  nlinarith
 have hwd:4*u^2≤ep (2*u*lg u):=by
  have h4:(4:ℝ)≤u:=hu
  have hrw:4*u^2≤u^3:=by nlinarith
  have hg1:u^3=ep (3*lg u):=by
   rw [←rt,Real.rpow_def_of_pos (by linarith)]; norm_cast; ring_nf
  refine hrw.trans ?_
  rw [hg1]
  gcongr
  nlinarith
 have hrO:(‖s‖+3)*lg (‖s‖+3)≤u*lg u:=by
  have:‖s‖+3≤u:=by linarith
  gcongr
  exact ln (by linarith [nn s])
 have hui:1≤ep (u*lg u):=by
  rw [Real.one_le_exp_iff]; exact mg (by linarith) (by linarith)
 calc ‖xi s‖≤‖s‖*(‖s‖+1)*(4*ep ((‖s‖+3)*lg (‖s‖+3)))+1:=by
       have hJ:0≤‖s‖*(‖s‖+1):=by positivity
       nlinarith [mf h2 hJ]
  _≤‖s‖*(‖s‖+1)*(4*ep (u*lg u))+ep (u*lg u):=by
       have hJ:0≤‖s‖*(‖s‖+1):=by positivity
       have hgh:ep ((‖s‖+3)*lg (‖s‖+3))≤ep (u*lg u):=
        Real.exp_le_exp.mpr hrO
       nlinarith
  _=(4*(‖s‖*(‖s‖+1))+1)*ep (u*lg u):=by ring
  _≤(4*u^2)*ep (u*lg u):=by
       gcongr; linarith
  _≤ep (2*u*lg u)*ep (u*lg u):=by gcongr
  _=ep (3*u*lg u):=by rw [←Real.exp_add]; ring_nf
noncomputable def Qa (ρ:ℂ):ℕ:=
 (an xi ρ).toNat
private lemma Qag (z:ℂ):an xi z≠⊤:=by
 intro h
 have heq:Set.EqOn xi 0 Set.univ:=by
  refine (QaA Set.univ).eqOn_of_preconnected_of_eventuallyEq
   analyticOnNhd_const isPreconnected_univ (mv z) ?_
  exact analyticOrderAt_eq_top.mp h
 have h0:xi 0=0:=heq (mv 0)
 rw [QaN] at h0
 exact one_ne_zero h0
lemma Qk (ρ:ℂ):0<Qa ρ↔xi ρ=0:=by
 have han:AnalyticAt ℂ xi ρ:=QaA Set.univ ρ (mv ρ)
 have hne:an xi ρ≠⊤:=Qag ρ
 constructor
 ·intro hJ
  by_contra hnz
  have h0:an xi ρ=0:=han.analyticOrderAt_eq_zero.mpr hnz
  rw [Qa,h0] at hJ
  simp at hJ
 ·intro hz
  by_contra h0
  have h0':(an xi ρ).toNat=0:=Nat.eq_zero_of_not_pos h0
  have hb7:an xi ρ=0:=by
   rw [←ENat.natCast_toNat hne,h0']; rfl
  exact (han.analyticOrderAt_eq_zero.mp hb7) hz
private lemma Qdj {ρ:ℂ} (hρ:xi ρ≠0):Qa ρ=0:=by
 by_contra h
 exact hρ ((Qk ρ).mp (po h))
private lemma Qbj (U:Set ℂ) {z:ℂ} (hz:z∈U):
 d4 xi U z=(Qa z:ℤ):=by
 rw [MeromorphicOn.divisor_apply (QaA U).meromorphicOn hz,
  (QaA U z hz).meromorphicOrderAt_eq]
 have hne:an xi z≠⊤:=Qag z
 rw [Qa,←ENat.natCast_toNat hne]
 rfl
lemma Qc (c:ℂ) (R:ℝ):
 {ρ∈cd c R | 0<Qa ρ}.Finite:=by
 have hbM:=(d4 xi (cd c R)).finiteSupport (isCompact_closedBall c R)
 refine hbM.subset fun ρ hρ=>?_
 simp only [Function.mem_support,Qbj (cd c R) hρ.1,ne_eq,
  Nat.cast_eq_zero]
 exact hρ.2.ne'
lemma QbD {R:ℝ} (hR:1≤R):
 ∑ ρ∈(Qc 0 R).toFinset,(Qa ρ:ℝ)≤
  (3/lg 2)*(2*R+4)*lg (2*R+4):=by
 set M:ℝ:=ep (3*(2*R+4)*lg (2*R+4))
 have hqZ:1≤M:=by
  rw [Real.one_le_exp_iff]
  exact mg (by positivity) (ln (by linarith))
 have hj:=(QaA (cd 0 |2*R|)).sum_divisor_le
  (c:=0) (r:=R) (R:=2*R) (M:=M)
  (by rw [ab (by linarith)]; linarith)
  (by rw [ab (by linarith),ab (by linarith)]; linarith)
  hqZ
  (by rw [QaN]; exact one_ne_zero)
  (fun z hz=>by
   have hzn:‖z‖=2*R:=by
    simpa [Metric.mem_sphere,ds,ab (by linarith : 0<2*R)] using hz
   exact (Qc8 z).trans (by rw [hzn]))
 have hm3:((∑ᶠ u,d4 xi (cd 0 |R|) u:ℤ):ℝ)=
  ∑ ρ∈(Qc 0 R).toFinset,(Qa ρ:ℝ):=by
  rw [ab (by linarith : 0<R)]
  have hhj:Function.support (d4 xi (cd 0 R))⊆
   (Qc 0 R).toFinset:=by
   intro u hu
   rw [m3,mF]
   have haf:u∈cd 0 R:=
    (d4 xi (cd 0 R)).supportWithinDomain hu
   refine ⟨haf,?_⟩
   simp only [Function.mem_support,Qbj _ haf,ne_eq,Nat.cast_eq_zero] at hu
   exact po hu
  rw [finsum_eq_sum_of_support_subset _ hhj,Int.cast_sum]
  refine su rfl fun ρ hρ=>?_
  rw [mF] at hρ
  rw [Qbj _ hρ.1,Int.cast_natCast]
 rw [hm3,QaN,norm_one,div_one,lx,
  show 2*R/R=2 by field_simp] at hj
 refine hj.trans (le_of_eq ?_)
 ring
lemma Qy:
 Su (fun ρ:ℂ=>(Qa ρ:ℝ)/‖ρ‖^2):=by
 have hot:∀ k:ℕ,
  ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
   (fun ρ=>(2:ℝ)^k<‖ρ‖),
   (Qa ρ:ℝ)/‖ρ‖^2≤
   (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
    ((2:ℝ)^k)^2:=by
  intro k
  calc ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2
   ≤∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/((2:ℝ)^k)^2:=by
        refine ss fun ρ hρ=>?_
        have hgt:(2:ℝ)^k<‖ρ‖:=(mm.mp hρ).2
        exact d1 (ca _) (by positivity)
         (sq_le_sq' (by linarith [pow_pos (by norm_num : (0 : ℝ)<2) k]) hgt.le)
   _=(∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
        (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        rw [Finset.sum_div]
   _≤(∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset,
        (Qa ρ:ℝ))/((2:ℝ)^k)^2:=by
        refine dd ?_ (sq_nonneg _)
        exact sf
         (fi (fun ρ:ℂ=>(2:ℝ)^k<‖ρ‖) _)
         fun _ _ _=>ca (α:=ℝ) _
   _≤_:=by
        gcongr
        exact QbD (one_le_pow₀ (n:=k+1) (by norm_num : (1 : ℝ)≤2))
 have hf8:Su (fun k:ℕ=>
  (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
   ((2:ℝ)^k)^2):=by
  have haY:Su (fun k:ℕ=>((3/lg 2)*32)*((3/4:ℝ)^k)):=
   (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤lg (2*(2:ℝ)^(k+1)+4):=ln this
   have haA:0<lg 2:=l0 (by norm_num)
   positivity) (fun k=>?_) haY
  have h2k:(1:ℝ)≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have haI:2*(2:ℝ)^(k+1)+4≤8*(2:ℝ)^k:=by
   rw [pow_succ]; linarith
  have hav:lg (2*(2:ℝ)^(k+1)+4)≤4*((3/2:ℝ)^k):=by
   have h1:lg (2*(2:ℝ)^(k+1)+4)≤lg (8*(2:ℝ)^k):=
    ll (by positivity) haI
   have h2:lg (8*(2:ℝ)^k)=(k+3:ℝ)*lg 2:=by
    rw [l5 (by norm_num) (by positivity),l4,
     show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,l4]
    push_cast; ring
   have htz:lg 2≤1:=by
    rw [l8 (by norm_num)]
    have:=en; linarith
   have heY:∀ m:ℕ,(m+3:ℝ)≤4*(3/2:ℝ)^m:=by
    intro m
    induction m with
    | zero=>norm_num
    | succ m ih=>
     rw [pow_succ]
     push_cast
     have hpow:(1:ℝ)≤(3/2:ℝ)^m:=one_le_pow₀ (by norm_num)
     nlinarith
   calc lg (2*(2:ℝ)^(k+1)+4)≤(k+3:ℝ)*lg 2:=h2▸h1
    _≤(k+3:ℝ)*1:=by gcongr
    _=(k+3:ℝ):=m0 _
    _≤4*(3/2:ℝ)^k:=heY k
  have haA:0<lg 2:=l0 (by norm_num)
  have hcg:0≤lg (2*(2:ℝ)^(k+1)+4):=
   ln (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1)])
  calc (3/lg 2)*(2*(2:ℝ)^(k+1)+4)*lg (2*(2:ℝ)^(k+1)+4)/
        ((2:ℝ)^k)^2
   ≤(3/lg 2)*(8*(2:ℝ)^k)*(4*(3/2:ℝ)^k)/((2:ℝ)^k)^2:=by
        gcongr
   _=((3/lg 2)*32)*((3/4:ℝ)^k):=by
        have hdiv:((3/2:ℝ)^k)/((2:ℝ)^k)=(3/4:ℝ)^k:=by
         rw [←div_pow]; norm_num
        have hrZ:(2:ℝ)^k≠0:=by positivity
        rw [←hdiv]
        field_simp [hrZ]
        ring
 refine summable_of_sum_le (fun ρ=>dn (ca _) (sq_nonneg _)) (c:=
  (∑ ρ∈(Qc 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2)+
  ∑' k:ℕ,(3/lg 2)*(2*(2:ℝ)^(k+1)+4)*
   lg (2*(2:ℝ)^(k+1)+4)/((2:ℝ)^k)^2) fun F=>?_
 let F0:=F.filter (fun ρ=>‖ρ‖≤1)
 let F1:=F.filter (fun ρ=>1<‖ρ‖)
 have hjy:∑ ρ∈F,(Qa ρ:ℝ)/‖ρ‖^2=
  (∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2)+∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2:=by
  rw [←sg F (fun ρ=>‖ρ‖≤1)]
  congr 2; ext ρ; simp [F1]
 rw [hjy]
 refine add_le_add ?_ ?_
 ·calc ∑ ρ∈F0,(Qa ρ:ℝ)/‖ρ‖^2=∑ ρ∈F0.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
        symm
        refine s5 (fi _ _) fun ρ _ hnot=>?_
        have hm:Qa ρ=0:=by
         by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
        simp [hm]
   _≤∑ ρ∈(Qc 0 1).toFinset,(Qa ρ:ℝ)/‖ρ‖^2:=by
        refine sf (fun ρ hρ=>?_)
         (fun _ _ _=>dn (ca _) (sq_nonneg _))
        rw [mF]
        rcases mm.mp hρ with ⟨hF0,hJ⟩
        have haf:=(mm.mp hF0).2
        exact ⟨by simpa [md,ds] using haf,hJ⟩
 ·obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,‖ρ‖≤(2:ℝ)^N:=by
   by_cases hne:F1.Nonempty
   ·let M:=F1.sup' hne (fun ρ=>‖ρ‖)
    obtain ⟨N,hNM⟩:=exists_nat_gt M
    refine ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans ?_⟩
    exact hNM.le.trans (by
     have:=Nat.lt_two_pow_self (n:=N)
     exact_mod_cast this.le)
   ·rw [np] at hne
    exact ⟨0,by simp [hne]⟩
  have hga:∀ (s:Finset ℕ) (t:ℕ→Finset ℂ) (f:ℂ→ℝ),
   (∀ x,0≤f x)→∑ x∈s.biUnion t,f x≤∑ k∈s,∑ x∈t k,f x:=by
   intro s t f hf
   classical
   induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih=>
    rw [Finset.biUnion_insert,s7 ha]
    have haG:∑ x∈t a∪s.biUnion t,f x≤(∑ x∈t a,f x)+∑ x∈s.biUnion t,f x:=by
     rw [←Finset.sum_union_inter]
     linarith [Finset.sum_nonneg (s:=t a∩s.biUnion t) fun x _=>hf x]
    exact haG.trans (add_le_add_right ih _)
  have hfW:∀ (M:ℕ) (r:ℝ),1<r→ r≤(2:ℝ)^M→
   ∃ k<M,(2:ℝ)^k<r∧r≤(2:ℝ)^(k+1):=by
   intro M
   induction M with
   | zero=>intro r h1 h2; rw [pow_zero] at h2; linarith
   | succ m ih=>
    intro r h1 h2
    by_cases hm:(2:ℝ)^m<r
    ·exact ⟨m,Nat.lt_succ_self m,hm,h2⟩
    ·push Not at hm
     obtain ⟨k,hkm,hk1,hk2⟩:=ih r h1 hm
     exact ⟨k,hkm.trans (Nat.lt_succ_self m),hk1,hk2⟩
  have hql:∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2≤
   ∑ k∈ra N,
    ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
     (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=by
   calc ∑ ρ∈F1,(Qa ρ:ℝ)/‖ρ‖^2=∑ ρ∈F1.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)/‖ρ‖^2:=by
         symm
         refine s5 (fi _ _) fun ρ _ hnot=>?_
         have:Qa ρ=0:=by
          by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
         simp [this]
    _≤∑ ρ∈(ra N).biUnion (fun k=>
         (Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖)),(Qa ρ:ℝ)/‖ρ‖^2:=by
         refine sf (fun ρ hρ=>?_)
          fun _ _ _=>dn (ca _) (sq_nonneg _)
         rcases mm.mp hρ with ⟨hF1ρ,hJ⟩
         have hsv:1<‖ρ‖:=(mm.mp hF1ρ).2
         have hsZ:‖ρ‖≤(2:ℝ)^N:=hN ρ hF1ρ
         obtain ⟨k,hkN,hk1,hk2⟩:=hfW N ‖ρ‖ hsv hsZ
         rw [Finset.mem_biUnion]
         refine ⟨k,mr.mpr hkN,mm.mpr ⟨?_,hk1⟩⟩
         rw [mF]
         exact ⟨by simpa [md,ds] using hk2,hJ⟩
    _≤∑ k∈ra N,
         ∑ ρ∈(Qc 0 ((2:ℝ)^(k+1))).toFinset.filter
          (fun ρ=>(2:ℝ)^k<‖ρ‖),(Qa ρ:ℝ)/‖ρ‖^2:=
         hga _ _ _ fun _=>dn (ca _) (sq_nonneg _)
  refine hql.trans ((ss fun k _=>hot k).trans ?_)
  exact hf8.sum_le_tsum (ra N) fun k _=>by
   have:(1:ℝ)≤2*(2:ℝ)^(k+1)+4:=by
    have:=one_le_pow₀ (by norm_num : (1 : ℝ)≤2) (n:=k+1); linarith
   have hag:0≤lg (2*(2:ℝ)^(k+1)+4):=ln this
   have haA:0<lg 2:=l0 (by norm_num)
   positivity
private noncomputable def QaB (k:ℕ) (z:ℂ):ℂ:=
 ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)
private lemma Qc1 {k:ℕ} (hk:1≤k) {z:ℂ} (hz0:z≠0) (hz1:z≠1):
 QaB k z=
  (((k:ℂ)+1)^(1-z)-(k:ℂ)^(1-z))/(1-z)-
  (k:ℂ)*((((k:ℂ)+1)^(-z)-(k:ℂ)^(-z))/(-z)):=by
 have hc4:(0:ℝ)<(k:ℝ):=cp.mpr hk
 have hv:∀ x∈uc (k:ℝ) ((k:ℝ)+1),0<x:=by
  intro x hx
  rw [uI (by linarith : (k : ℝ)≤k+1)] at hx
  exact hc4.trans_le hx.1
 have heZ:(0:ℝ)∉uc (k:ℝ) ((k:ℝ)+1):=fun h=>(hv 0 h).ne rfl
 have hak:QaB k z=
  ∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),
   ((x:ℂ)^(-z)-(k:ℂ)*(x:ℂ)^(-(z+1))):=by
  refine i0 fun x hx=>?_
  have hx0:0<x:=hv x hx
  have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
  have hl3:(x:ℂ)^(z+1)=(x:ℂ)^z*(x:ℂ):=by
   rw [Complex.cpow_add _ _ hxc,Complex.cpow_one]
  rw [os,ot,sub_div,hl3,Complex.cpow_neg,
   Complex.cpow_neg,hl3]
  field_simp [hxc,cw.mpr (Oi hxc)]
 rw [hak,i6,i1]
 ·have h1:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-z)
   (Or.inr ⟨by intro h; apply hz1; linear_combination -h,heZ⟩)
  have h2:=integral_cpow (a:=(k:ℝ)) (b:=(k:ℝ)+1) (r:=-(z+1))
   (Or.inr ⟨by intro h; apply hz0; linear_combination -h,heZ⟩)
  rw [h1,h2]
  push_cast
  have he1:-z+1=1-z:=by ring
  have he2:-(z+1)+1=-z:=by ring
  rw [he1,he2]
 ·exact intervalIntegral.intervalIntegrable_cpow (Or.inr heZ)
 ·exact (intervalIntegral.intervalIntegrable_cpow (Or.inr heZ)).const_mul _
private lemma Qba {k:ℕ} (hk:1≤k) {z:ℂ} (hz:0<z.re):
 ‖QaB k z‖≤((k:ℝ))^(-(z.re+1)):=by
 have hc4:(0:ℝ)<(k:ℝ):=cp.mpr hk
 rw [QaB]
 have hle:∀ x∈ic (k:ℝ) ((k:ℝ)+1),
  ‖((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1)):=by
  intro x hx
  have hgT:0<x:=hc4.trans hx.1
  rw [nm,na,nr,af (sub_nonneg.mpr hx.1.le),
   nc hgT,Complex.add_re,o1,
   rn hc4.le,←oe]
  calc (x-k)/x^(z.re+1)≤1/x^(z.re+1):=by
        gcongr; linarith [hx.2]
   _≤1/(k:ℝ)^(z.re+1):=by
        exact od (rf hc4 _)
         (rr hc4.le hx.1.le (by linarith))
 calc ‖∫ x:ℝ in (k:ℝ)..((k:ℝ)+1),((x-k:ℝ):ℂ)/(x:ℂ)^(z+1)‖≤((k:ℝ))^(-(z.re+1))* |((k:ℝ)+1)-(k:ℝ)| :=
       n5 fun x hx=>by
        rw [uo (by linarith : (k : ℝ)≤k+1)] at hx
        exact hle x hx
  _=((k:ℝ))^(-(z.re+1)):=by
       rw [show ((k:ℝ)+1)-(k:ℝ)=1 by ring,abs_one,m0]
private lemma QbE {z:ℂ} (hbD:1/5<z.re) (hz1:z≠1):
 ri z=1/(z-1)+1-z*∑' n:ℕ,QaB (n+1) z:=by
 let U:Set ℂ:={w:ℂ | 1/5<w.re} \ {1}
 have hgg:IsOpen U:=
  (iO ct cr).sdiff isClosed_singleton
 have hoF:IsPreconnected U:=by
  have hqQ:IsPathConnected U:=by
   refine ⟨2,⟨by norm_num,by norm_num⟩,fun w hw=>?_⟩
   by_cases him:w.im=0
   ·have h1:JoinedIn U 2 (2+I0):=by
     refine JoinedIn.ofLine (f:=fun t:ℝ=>(2:ℂ)+(t:ℂ)*I0)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,_,rfl⟩
     refine ⟨by simp; norm_num,?_⟩
     intro heq
     have hre:=cn r7 heq
     simp at hre
    have h2:JoinedIn U (2+I0) w:=by
     refine JoinedIn.ofLine
      (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w)
      (by fun_prop) (by simp) (by simp) ?_
     rintro _ ⟨t,ht,rfl⟩
     have hre:(((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w).re=
      (1-t)*2+t*w.re:=by simp
     have hjH:(((1-t:ℝ):ℂ)*(2+I0)+(t:ℂ)*w).im=1-t:=by
      simp [him]
     have hhL:1/5<w.re:=hw.1
     have ht0:0≤t:=ht.1
     have ht1:t≤1:=ht.2
     have hhV:0≤t*(w.re-1/5):=mg ht0 (by linarith)
     have hr9:0≤(1-t)*(9/5):=mg (by linarith) (by norm_num)
     have haL:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
     have hmZ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      ·norm_num
      ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
     refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*(2+I0)+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
     have hi:=cn Complex.im heq
     rw [hjH,Complex.one_im] at hi
     have hsH:t=1:=by linarith
     subst hsH
     simp at heq
     exact hw.2 heq
    exact h1.trans h2
   ·refine JoinedIn.ofLine
     (f:=fun t:ℝ=>((1-t:ℝ):ℂ)*2+(t:ℂ)*w)
     (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hre:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).re=(1-t)*2+t*w.re:=by simp
    have hjH:(((1-t:ℝ):ℂ)*2+(t:ℂ)*w).im=t*w.im:=by simp
    have hhL:1/5<w.re:=hw.1
    have ht0:0≤t:=ht.1
    have ht1:t≤1:=ht.2
    have hhV:0≤t*(w.re-1/5):=mg ht0 (by linarith)
    have hr9:0≤(1-t)*(9/5):=mg (by linarith) (by norm_num)
    have haL:(1-t)*2+t*w.re-1/5=(1-t)*(9/5)+t*(w.re-1/5):=by ring
    have hmZ:0<(1-t)*(9/5)+t*(w.re-1/5):=by
     rcases eq_or_lt_of_le ht0 with rfl | htp
     ·norm_num
     ·linarith [mul_pos htp (by linarith : 0<w.re-1/5)]
    refine ⟨by change 1/5<(((1-t : ℝ) : ℂ)*2+(t:ℂ)*w).re; rw [hre]; linarith,fun heq=>?_⟩
    have hi:=cn Complex.im heq
    rw [hjH,Complex.one_im] at hi
    have ht0:t=0:=by
     rcases mul_eq_zero.mp hi with h | h
     ·exact h
     ·exact absurd h him
    subst ht0
    simp at heq
  exact hqQ.isConnected.isPreconnected
 have hiF:Di ℂ (fun w:ℂ=>∑' n:ℕ,QaB (n+1) w) U:=by
  refine Complex.differentiableOn_tsum_of_summable_norm
   (u:=fun n:ℕ=>((n+1:ℝ))^(-(6/5:ℝ))) ?_ ?_ hgg ?_
  ·have:=sv.mpr (by norm_num : (1 : ℝ)<6/5)
   rw [←si 1] at this
   refine this.congr fun n=>?_
   rw [rn (by positivity),Nat.cast_add_one]
  ·intro n w hw
   have hw0:w≠0:=by intro h; have:=hw.1; rw [h] at this; norm_num at this
   have hw1:w≠1:=hw.2
   have hev:(fun u:ℂ=>QaB (n+1) u)=ᶠ[𝓝 w]
    (fun u:ℂ=>
     ((((n+1:ℕ):ℂ)+1)^(1-u)-((n+1:ℕ):ℂ)^(1-u))/(1-u)-
     ((n+1:ℕ):ℂ)*
      (((((n+1:ℕ):ℂ)+1)^(-u)-((n+1:ℕ):ℂ)^(-u))/(-u))):=by
    filter_upwards [(isOpen_ne.inter ip).mem_nhds ⟨hw0,hw1⟩] with u hu
    exact Qc1 (by omega) hu.1 hu.2
   refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
   have hbC:0<(((n+1:ℕ):ℂ)).re:=by simp; positivity
   have hfg:0<(((n+1:ℕ):ℂ)+1).re:=by simp; positivity
   have h1w:(1:ℂ)-w≠0:=sb.mpr hw1.symm
   have hnw:-w≠0:=neg_ne_zero.mpr hw0
   refine DifferentiableAt.sub
    (DifferentiableAt.div
     (DifferentiableAt.sub
      ((dr _).cpow ((dr _).sub di) (Oi hfg))
      ((dr _).cpow ((dr _).sub di) (Oi hbC)))
     ((dr _).sub di) h1w)
    ((dr _).mul
     (DifferentiableAt.div
      (DifferentiableAt.sub
       ((dr _).cpow di.neg (Oi hfg))
       ((dr _).cpow di.neg (Oi hbC)))
      di.neg hnw))
  ·intro n w hw
   have hhL:1/5<w.re:=hw.1
   have hle:=Qba (k:=n+1) (z:=w) (by omega) (by linarith)
   refine hle.trans ?_
   have h1:(1:ℝ)≤(n:ℝ)+1:=by linarith [ca (α:=ℝ) n]
   push_cast
   exact rl h1 (by linarith)
 let g:ℂ→ℂ:=fun w=>1/(w-1)+1-w*∑' n:ℕ,QaB (n+1) w
 have hdc:An ℂ g U:=by
  refine (DifferentiableOn.analyticOnNhd ?_ hgg)
  refine (((differentiableOn_const 1).div (dO.sub_const 1)
   fun w hw=>sb.mpr hw.2).add_const 1).sub
   (dO.mul hiF)
 have hg2:An ℂ ri U:=
  ay.mono fun w hw=>hw.2
 have hjC:∀ s:ℝ,1<s→ ri (s:ℂ)=g (s:ℂ):=by
  intro s hs
  have haR:∀ n:ℕ,QaB (n+1) (s:ℂ)=(Ze (n+1) s:ℂ):=by
   intro n
   rw [QaB,Ze,←intervalIntegral.integral_ofReal]
   refine i0 fun x hx=>?_
   rw [uI (by linarith : ((n+1 : ℕ) : ℝ)≤(n+1:ℕ)+1)] at hx
   have hx0:0<x:=lf (by positivity) hx.1
   push_cast
   rw [oc hx0.le]
   push_cast
   rfl
  have hsu:=ZetaAsymptotics.zeta_limit_aux1 hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  simp only [g,haR,←Complex.ofReal_tsum]
  have haW:(∑' n:ℕ,(1:ℂ)/((n:ℂ)+1)^(s:ℂ))=
   ((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ):=by
   rw [Complex.ofReal_tsum]
   congr 1 with n
   rw [Complex.ofReal_div,Complex.ofReal_one,oc (by positivity)]
   push_cast; rfl
  rw [haW]
  have hlN:((∑' n:ℕ,(1:ℝ)/((n:ℝ)+1)^s:ℝ):ℂ)-1/((s:ℂ)-1)=
   1-(s:ℂ)*((ZetaAsymptotics.termTSum s:ℝ):ℂ):=by
   exact_mod_cast hsu
  unfold ZetaAsymptotics.termTSum at hlN
  linear_combination hlN
 have hcw:∃ᶠ w in 𝓝[≠] (2:ℂ),ri w=g w:=by
  rw [Filter.frequently_iff]
  intro S hS
  rw [mem_nhdsWithin] at hS
  obtain ⟨V,hbg,h2V,hVS⟩:=hS
  obtain ⟨ε,hε,hhn⟩:=Metric.isOpen_iff.mp hbg 2 h2V
  refine ⟨((2+ε/2:ℝ):ℂ),hVS ⟨hhn ?_,?_⟩,hjC (2+ε/2) (by linarith)⟩
  ·rw [m6,d3,show ((2+ε/2:ℝ):ℂ)-2=((ε/2:ℝ):ℂ) by
    push_cast; ring,na,nr,ab (by linarith)]
   linarith
  ·intro h
   have hre:=cn r7 h
   simp at hre
   linarith
 exact hg2.eqOn_of_preconnected_of_frequently_eq hdc hoF ⟨by norm_num,by norm_num⟩ hcw
  ⟨hbD,hz1⟩
private lemma QbN {z:ℂ} (hbD:3/10≤z.re) (hz1:1≤‖z-1‖):
 ‖ri z‖≤2+5*‖z‖:=by
 have hlA:z≠1:=by
  intro h; rw [h,sub_self,norm_zero] at hz1; norm_num at hz1
 rw [QbE (by linarith) hlA]
 have hqB:‖∑' n:ℕ,QaB (n+1) z‖≤5:=by
  have haM:Su (fun n:ℕ=>((n+1:ℝ))^(-(13/10:ℝ))):=by
   have:=sv.mpr (by norm_num : (1 : ℝ)<13/10)
   rw [←si 1] at this
   refine this.congr fun n=>?_
   rw [rn (by positivity),Nat.cast_add_one]
  have hcH:‖∑' n:ℕ,QaB (n+1) z‖≤∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ)):=by
   refine (nt ?_).trans (ts (fun n=>?_) ?_ haM)
   ·exact haM.of_nonneg_of_le (fun _=>nn _) fun n=>
     (Qba (by omega) (by linarith)).trans (by
      push_cast
      exact rl (by linarith [ca (α:=ℝ) n])
       (by linarith))
   ·exact (Qba (by omega) (by linarith)).trans (by
     push_cast
     exact rl (by linarith [ca (α:=ℝ) n])
      (by linarith))
   ·exact haM.of_nonneg_of_le (fun _=>nn _) fun n=>
     (Qba (by omega) (by linarith)).trans (by
      push_cast
      exact rl (by linarith [ca (α:=ℝ) n])
       (by linarith))
  refine hcH.trans ?_
  have had:∑' n:ℕ,((n+1:ℝ))^(-(13/10:ℝ))=
   1+∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ)):=by
   rw [haM.tsum_eq_zero_add]
   simp only [cz,ze,Real.one_rpow]
   congr 1; apply tsum_congr; intro n; push_cast; ring_nf
  rw [had]
  have hcA:∑' n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤10/3:=by
   have haB:∀ n:ℕ,((n+2:ℝ))^(-(13/10:ℝ))≤
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ)):=by
    intro n
    rw [i2 (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
    have hc:((n+2:ℝ))^(-(13/10:ℝ))=
     ∫ _ in ic ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(13/10:ℝ)):=by
     rw [setIntegral_const,sm,Real.volume_real_Ioc_of_le (by linarith)]
     ring
    rw [hc]
    refine sI (integrableOn_const (by simp)) ?_ ma fun x hx=>?_
    ·exact (intervalIntegral.intervalIntegrable_rpow
      (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
    ·exact rd (by linarith [hx.1]) hx.2 (by norm_num)
   have hjg:∀ n:ℕ,
    ∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(13/10:ℝ))=
     (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))):=by
    intro n
    rw [integral_rpow (Or.inr ⟨by norm_num,
     Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
    ring
   have hau:HasSum (fun n:ℕ=>
    (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ))))
    (10/3):=by
    rw [aq]
    ·have haV:∀ N:ℕ,
      ∑ n∈ra N,
       (10/3:ℝ)*(((n:ℝ)+1)^(-(3/10:ℝ))-((n:ℝ)+2)^(-(3/10:ℝ)))=
       (10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))):=by
      intro N
      induction N with
      | zero=>simp
      | succ N ih=>
       rw [sn,ih]
       push_cast; ring
     simp_rw [haV]
     have hay:Te (fun N:ℕ=>((N:ℝ)+1)^(-(3/10:ℝ))) aT (𝓝 0):=
      (tp (by norm_num : (0 : ℝ)<3/10)).comp
       (tn.atTop_add te)
     have hq4:Te (fun N:ℕ=>(10/3:ℝ)*(1-((N:ℝ)+1)^(-(3/10:ℝ))))
      aT (𝓝 ((10/3:ℝ)*(1-0))):=
      te.mul (te.sub hay)
     simpa using hq4
    ·intro n
     refine mg (by norm_num) (sub_nonneg.mpr ?_)
     exact rd (by positivity) (by linarith) (by norm_num)
   rw [←hau.tsum_eq]
   refine ts (fun n=>(haB n).trans (le_of_eq (hjg n))) ?_
    hau.summable
   have:=(si 1).mpr haM
   refine this.congr fun n=>?_
   push_cast; ring_nf
  linarith
 have hinv:‖(1:ℂ)/(z-1)‖≤1:=by
  rw [nm,norm_one]
  exact div_le_one_of_le₀ hz1 (nn _)
 calc ‖1/(z-1)+1-z*∑' n:ℕ,QaB (n+1) z‖≤‖1/(z-1)+1‖+‖z*∑' n:ℕ,QaB (n+1) z‖:=nb _ _
  _≤(‖(1:ℂ)/(z-1)‖+‖(1:ℂ)‖)+‖z‖*‖∑' n:ℕ,QaB (n+1) z‖:=by
       rw [n0]; gcongr; exact nd _ _
  _≤(1+1)+‖z‖*5:=by rw [norm_one]; gcongr
  _=2+5*‖z‖:=by ring
private lemma Qbx (t:ℝ):
 (1/4:ℝ)≤‖ri (2+(t:ℂ)*I0)‖:=by
 have hre:1<(2+(t:ℂ)*I0).re:=by simp
 rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
 have hsum:Su (fun n:ℕ=>(1:ℂ)/((n:ℂ)+1)^(2+(t:ℂ)*I0)):=by
  have:=Complex.summable_one_div_nat_cpow.mpr hre
  rw [←si 1] at this
  simpa [Nat.cast_add_one] using this
 rw [hsum.tsum_eq_zero_add]
 simp only [cz,ze,Complex.one_cpow,div_one]
 have hku:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖≤3/4:=by
  have haM:Su (fun n:ℕ=>(1:ℝ)/(((n:ℝ)+2)^2)):=by
   have:=Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)
   rw [←si 2] at this
   simpa [Nat.cast_add] using this
  have hcH:‖∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖≤
   ∑' n:ℕ,(1:ℝ)/((n:ℝ)+2)^2:=by
   have haB:∀ n:ℕ,
    ‖(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0)‖=
     (1:ℝ)/((n:ℝ)+2)^2:=by
    intro n
    have hJ:(0:ℝ)<(n:ℝ)+2:=by positivity
    rw [nm,norm_one,show (((n+1:ℕ):ℂ)+1)=(((n:ℝ)+2:ℝ):ℂ) by
     push_cast; ring,nc hJ]
    simp
   refine (nt (haM.congr fun n=>(haB n).symm)).trans (le_of_eq ?_)
   congr 1 with n; exact haB n
  refine hcH.trans ?_
  rw [haM.tsum_eq_zero_add]
  simp only [cz,ze]
  have hau:HasSum (fun n:ℕ=>(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)) (1/2):=by
   rw [aq]
   ·have haV:∀ N:ℕ,
     ∑ n∈ra N,((1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3))=
      1/2-1/((N:ℝ)+2):=by
     intro N
     induction N with
     | zero=>norm_num
     | succ N ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>(1:ℝ)/((N:ℝ)+2)) aT (𝓝 (0:ℝ)):=
     te.div_atTop
      (tn.atTop_add te)
    simpa using te.sub hay
   ·intro n
    exact sub_nonneg.mpr (od (by positivity) (by linarith))
  have hof:∑' n:ℕ,(1:ℝ)/(((n+1:ℕ):ℝ)+2)^2≤1/2:=by
   rw [←hau.tsum_eq]
   refine ts (fun n=>?_) ((si 1).mpr haM)
    hau.summable
   push_cast
   have h1:(0:ℝ)<(n:ℝ)+2:=by positivity
   have h2:(0:ℝ)<(n:ℝ)+3:=by positivity
   have haj:(1:ℝ)/((n:ℝ)+2)-1/((n:ℝ)+3)=
    1/(((n:ℝ)+2)*((n:ℝ)+3)):=by field_simp; ring
   rw [haj,one_div_le_one_div (by positivity) (by positivity)]
   nlinarith
  linarith
 have hka:=norm_sub_norm_le (1:ℂ)
  (-∑' n:ℕ,(1:ℂ)/(((n+1:ℕ):ℂ)+1)^(2+(t:ℂ)*I0))
 simp only [sub_neg_eq_add,norm_one,norm_neg] at hka
 linarith
private lemma Qak {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1):
 Qa ρ=(an ri ρ).toNat:=by
 have hU:{s:ℂ | 0<s.re∧s.re<1}∈𝓝 ρ:=
  ((iO ct cr).inter
   (iO cr ct)).mem_nhds ⟨h0,h1⟩
 have hev:xi=ᶠ[𝓝 ρ] (fun s=>(s*(s-1)*Ga s)*ri s):=by
  filter_upwards [hU] with s hs
  have hs0:s≠0:=by intro h; rw [h] at hs; norm_num at hs
  have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
  exact Qu hs0 hs1 (Gn hs.1)
 have hfv:AnalyticAt ℂ (fun s=>s*(s-1)*Ga s) ρ:=by
  refine ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ?_)
  have haj:Di ℂ Ga {s:ℂ | 0<s.re}:=by
   intro s hs
   have hG:=Complex.differentiableAt_Gamma (s/2) fun m=>by
    intro h; have hre:=cn r7 h
    simp only [Complex.div_ofNat_re,n1,n3] at hre
    have hhB:0<s.re:=hs
    linarith [ca (α:=ℝ) m]
   have hpi:Df ℂ (fun z:ℂ=>(p0:ℂ)^(-z/2)) s:=
    (dr _).cpow (di.neg.div_const 2)
     (Oi (by simp [ps]))
   exact (hpi.mul (hG.comp s (di.div_const 2))).differentiableWithinAt
  exact (haj.analyticOnNhd (iO ct cr)) ρ h0
 have hlv:ρ*(ρ-1)*Ga ρ≠0:=by
  have hρ0:ρ≠0:=by intro h; rw [h] at h0; norm_num at h0
  have hρ1:ρ≠1:=by intro h; rw [h] at h1; norm_num at h1
  exact mn (mn hρ0 (sb.mpr hρ1))
   (Gn h0)
 have hg2:AnalyticAt ℂ ri ρ:=
  ay ρ (by intro h; rw [h] at h1; norm_num at h1)
 have hmul:an (fun s=>(s*(s-1)*Ga s)*ri s) ρ=
  an (fun s=>s*(s-1)*Ga s) ρ+an ri ρ:=
  analyticOrderAt_mul hfv hg2
 rw [Qa,analyticOrderAt_congr hev,hmul,
  hfv.analyticOrderAt_eq_zero.mpr hlv,ze]
private lemma Qcx (hRH:Ri) {T:ℝ} (hT:5≤ |T|):
 ∑ ρ∈(Qc (2+(T:ℂ)*I0) (8/5)).toFinset,
  (Qa ρ:ℝ)≤20*lg (20*(|T| +5)):=by
 let c:ℂ:=2+(T:ℂ)*I0
 set M:ℝ:=2+5*(|T| +4)
 have hM:1≤M:=by linarith [ao T]
 have hi9:cd c |(17/10:ℝ)| ⊆({1}ᶜ:Set ℂ):=by
  intro z hz
  rw [ab (by norm_num : (0 : ℝ)<17/10),md,d3] at hz
  intro h1
  rw [Set.mem_singleton_iff] at h1
  subst h1
  have him: |(1-c).im| ≤‖1-c‖:=ai _
  have htJ:(1-c).im=-T:=by simp [c]
  rw [htJ,abs_neg] at him
  linarith
 have han:An ℂ ri (cd c |(17/10:ℝ)|):=
  ay.mono hi9
 have hlX:ri c≠0:=
  rZ (by simp [c])
 have hbound:∀ z∈Metric.sphere c |(17/10:ℝ)|,‖ri z‖≤M:=by
  intro z hz
  rw [ab (by norm_num : (0 : ℝ)<17/10),Metric.mem_sphere,d3] at hz
  have hbD:3/10≤z.re:=by
   have h1: |(z-c).re| ≤‖z-c‖:=a1 _
   have h2:(z-c).re=z.re-2:=by simp [c]
   rw [h2,hz] at h1
   linarith [(al.mp h1).1]
  have hz1:1≤‖z-1‖:=by
   have h1: |(z-c).im| ≤‖z-c‖:=ai _
   have h2:(z-c).im=z.im-T:=by simp [c]
   rw [h2,hz] at h1
   have h3: |(z-1).im| ≤‖z-1‖:=ai _
   have h4:(z-1).im=z.im:=by simp
   rw [h4] at h3
   have ha4: |T| - |z.im| ≤ |z.im-T| :=by
    have:=abs_sub_abs_le_abs_sub T z.im
    rwa [abs_sub_comm] at this
   linarith
  have hzn:‖z‖≤ |T| +4:=by
   have ha4:‖z‖≤‖z-c‖+‖c‖:=norm_le_norm_sub_add z c
   have hcn:‖c‖≤2+ |T| :=by
    calc ‖(2:ℂ)+(T:ℂ)*I0‖≤‖(2:ℂ)‖+‖(T:ℂ)*I0‖:=nd _ _
     _=2+ |T| :=by simp
   linarith
  exact (QbN hbD hz1).trans (by dsimp [M]; linarith)
 have hj:=han.sum_divisor_le (c:=c) (r:=8/5) (R:=17/10) (M:=M)
  (by norm_num) (by norm_num) hM hlX hbound
 have hgL:∑ ρ∈(Qc c (8/5)).toFinset,(Qa ρ:ℝ)≤
  ((∑ᶠ u,d4 ri (cd c |(8/5:ℝ)|) u:ℤ):ℝ):=by
  rw [ab (by norm_num : (0 : ℝ)<8/5)]
  have hbM:=(d4 ri (cd c (8/5))).finiteSupport
   (isCompact_closedBall c (8/5))
  rw [finsum_eq_sum_of_support_subset _ (fun u hu=>m3.mpr (hbM.mem_toFinset.mpr hu)),
   Int.cast_sum]
  have hE:(Qc c (8/5)).toFinset⊆hbM.toFinset:=by
   intro ρ hρ
   rw [mF] at hρ ⊢
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hρ.2)
   have hb7:Qa ρ=(an ri ρ).toNat:=
    Qak (by linarith) (by linarith)
   have hbB:An ℂ ri (cd c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   have hcj:an ri ρ≠⊤:=by
    intro hfn
    have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
     ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by intro h; rw [h] at hre; norm_num at hre)
      (analyticOrderAt_eq_top.mp hfn)
    have h2:ri 2=0:=heq (by norm_num)
    exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) h2
   simp only [Function.mem_support,MeromorphicOn.divisor_apply hbB.meromorphicOn hρ.1,
    (hbB ρ hρ.1).meromorphicOrderAt_eq,ne_eq]
   rw [←ENat.natCast_toNat hcj]
   change (((an ri ρ).toNat:ℤ)≠0)
   rw [←hb7]
   exact_mod_cast hρ.2.ne'
  have heC:∀ u∈hbM.toFinset,0≤(d4 ri (cd c (8/5)) u:ℝ):=by
   intro u _
   have hbB:An ℂ ri (cd c (8/5)):=
    han.mono (Metric.closedBall_subset_closedBall (by
     rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
   by_cases haf:u∈cd c (8/5)
   ·rw [MeromorphicOn.divisor_apply hbB.meromorphicOn haf,
     (hbB u haf).meromorphicOrderAt_eq]
    cases hb7:an ri u with
    | top=>simp
    | coe n=>simp
   ·simp [haf]
  refine lr (le_of_eq ?_) (sf hE fun u hu _=>heC u hu)
  refine su rfl fun ρ hρ=>?_
  rw [mF] at hρ
  have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hρ.2)
  have hb7:Qa ρ=(an ri ρ).toNat:=
   Qak (by linarith) (by linarith)
  have hbB:An ℂ ri (cd c (8/5)):=
   han.mono (Metric.closedBall_subset_closedBall (by
    rw [ab (by norm_num : (0 : ℝ)<17/10)]; norm_num))
  have hcj:an ri ρ≠⊤:=by
   intro hfn
   have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
    ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
     (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
     (by intro h; rw [h] at hre; norm_num at hre)
     (analyticOrderAt_eq_top.mp hfn)
   exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
  rw [MeromorphicOn.divisor_apply hbB.meromorphicOn hρ.1,
   (hbB ρ hρ.1).meromorphicOrderAt_eq,←ENat.natCast_toNat hcj,←hb7]
  rfl
 refine hgL.trans (hj.trans ?_)
 have hjK:(1/20:ℝ)≤lg ((17/10:ℝ)/(8/5)):=by
  rw [show (17/10:ℝ)/(8/5)=17/16 by norm_num]
  have h:=Real.one_sub_inv_le_log_of_pos (x:=(17/16:ℝ)) (by norm_num)
  linarith
 have hek:M/‖ri c‖≤20*(|T| +5):=by
  have hl7:(1/4:ℝ)≤‖ri c‖:=Qbx T
  have hqs:0<‖ri c‖:=by linarith
  rw [df hqs]
  dsimp [M]
  nlinarith [ao T]
 have hjx:lg (M/‖ri c‖)≤lg (20*(|T| +5)):=
  ll (d0 (by linarith) (norm_pos_iff.mpr hlX)) hek
 have hdo:0≤lg (20*(|T| +5)):=ln (by linarith [ao T])
 calc lg (M/‖ri c‖)/lg ((17/10:ℝ)/(8/5))≤lg (20*(|T| +5))/(1/20):=
       div_le_div₀ hdo hjx (by norm_num) hjK
  _=20*lg (20*(|T| +5)):=by ring
private lemma Qbk {ρ:ℂ} (hρ:ρ≠0):
 an (fun z:ℂ=>1-z/ρ) ρ=1:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) ρ:=
  ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ ρ (mv ρ)
 rw [show (1:ℕ∞)=((1:ℕ):ℕ∞) from rfl,han.analyticOrderAt_eq_natCast]
 refine ⟨fun _=>-ρ⁻¹,analyticAt_const,neg_ne_zero.mpr (inv_ne_zero hρ),
  Fi fun z=>?_⟩
 simp only [pow_one,sm]
 field_simp [hρ]
 ring
private lemma Qbs {ρ w:ℂ} (hρ:ρ≠0) (hw:w≠ρ):
 an (fun z:ℂ=>1-z/ρ) w=0:=by
 have han:AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=
  ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
   isOpen_univ w (mv w)
 refine han.analyticOrderAt_eq_zero.mpr fun h=>hw ?_
 have:w/ρ=1:=(s3.mp h).symm
 rw [←div_mul_cancel₀ w hρ,this,om]
private lemma Qch {f:ℂ→ℂ} (hf:De ℂ f) {ρ:ℂ} (hρ:ρ≠0)
 (m:ℕ) (hm:(m:ℕ∞)≤an f ρ):
 ∃ g:ℂ→ℂ,De ℂ g∧
  (∀ z:ℂ,f z=(1-z/ρ)^m*g z)∧
  an g ρ+(m:ℕ∞)=an f ρ∧
  (∀ w:ℂ,w≠ρ→an g w=an f w):=by
 induction m generalizing f with
 | zero=>
  exact ⟨f,hf,fun z=>by simp,by simp,fun _ _=>rfl⟩
 | succ m ih=>
  have hf0:f ρ=0:=by
   have han:AnalyticAt ℂ f ρ:=(hf.differentiableOn.analyticOnNhd isOpen_univ) ρ (mv ρ)
   by_contra hne
   have h0:an f ρ=0:=han.analyticOrderAt_eq_zero.mpr hne
   rw [h0] at hm
   exact absurd hm (by simp)
  let f₁:ℂ→ℂ:=fun z=>(-ρ)*dslope f ρ z
  have hf₁_diff:De ℂ f₁:=by
   have hd:Di ℂ (dslope f ρ) Set.univ:=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
   exact (dt (-ρ)).mul (differentiableOn_univ.mp hd)
  have hg6:∀ z:ℂ,f z=(1-z/ρ)*f₁ z:=by
   intro z
   have hE:=sub_smul_dslope f ρ z
   rw [sm,hf0,sub_zero] at hE
   have hbj:(1-z/ρ)*(-ρ)=z-ρ:=by field_simp [hρ]; ring
   dsimp only [f₁]
   rw [←m1,hbj,hE]
  have hgO:∀ w:ℂ,AnalyticAt ℂ (fun z:ℂ=>1-z/ρ) w:=fun w=>
   ((dt 1).sub (db.div_const ρ)).differentiableOn.analyticOnNhd
    isOpen_univ w (mv w)
  have han_f₁:∀ w:ℂ,AnalyticAt ℂ f₁ w:=
   fun w=>(hf₁_diff.differentiableOn.analyticOnNhd isOpen_univ) w (mv w)
  have hord_ρ:an f₁ ρ+1=an f ρ:=by
   have hbr:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hg6
   have hmul:an (fun z:ℂ=>(1-z/ρ)*f₁ z) ρ=
    an (fun z:ℂ=>1-z/ρ) ρ+an f₁ ρ:=
    analyticOrderAt_mul (hgO ρ) (han_f₁ ρ)
   rw [hbr,hmul,Qbk hρ,add_comm]
  have hmO:∀ w:ℂ,w≠ρ→an f₁ w=an f w:=by
   intro w hw
   have hbr:f=fun z:ℂ=>(1-z/ρ)*f₁ z:=funext hg6
   have hmul:an (fun z:ℂ=>(1-z/ρ)*f₁ z) w=
    an (fun z:ℂ=>1-z/ρ) w+an f₁ w:=
    analyticOrderAt_mul (hgO w) (han_f₁ w)
   rw [hbr,hmul,Qbs hρ hw,ze]
  have hm1:(m:ℕ∞)≤an f₁ ρ:=by
   rw [←hord_ρ,Nat.cast_succ] at hm
   exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞)≠⊤)).mp hm
  obtain ⟨g,haD,hbE,hg_ord_ρ,hbW⟩:=ih hf₁_diff hm1
  refine ⟨g,haD,fun z=>?_,?_,fun w hw=>?_⟩
  ·rw [hg6 z,hbE z,pow_succ']; ring
  ·rw [Nat.cast_succ,←add_assoc,hg_ord_ρ,hord_ρ]
  ·rw [hbW w hw,hmO w hw]
private lemma QbK (R:ℝ):
 ∃ g:ℂ→ℂ,De ℂ g∧
  (∀ z:ℂ,xi z=
   (∏ ρ∈(Qc 0 R).toFinset,
    (1-z/ρ)^Qa ρ)*g z)∧
  (∀ z∈cd 0 R,g z≠0)∧
  g 0=1:=by
 let S:=(Qc 0 R).toFinset
 have hdU:∀ T:Finset ℂ,T⊆S→
  ∃ g:ℂ→ℂ,De ℂ g∧
   (∀ z:ℂ,xi z=(∏ ρ∈T,(1-z/ρ)^Qa ρ)*g z)∧
   (∀ ρ∈T,an g ρ=0)∧
   (∀ w∉T,an g w=an xi w):=by
  intro T
  classical
  induction T using Finset.induction_on with
  | empty=>
   intro _
   exact ⟨xi,QaM,fun _=>by simp,by simp,fun _ _=>rfl⟩
  | insert a s ha ih=>
   intro hE
   obtain ⟨g₀,hg₀_diff,hg₀_eq,hg₀_in,hg₀_out⟩:=
    ih ((Finset.subset_insert a s).trans hE)
   have haS:a∈S:=hE (m8 a s)
   have hpO:0<Qa a:=(mF _ |>.mp haS).2
   have hoD:a≠0:=by
    intro h0
    have hz:xi 0=0:=h0▸(Qk a).mp hpO
    rw [QaN] at hz
    exact one_ne_zero hz
   have hiD:an g₀ a=(Qa a:ℕ∞):=by
    rw [hg₀_out a ha,Qa,ENat.natCast_toNat (Qag a)]
   obtain ⟨g,haD,hbE,he8,hbW⟩:=
    Qch hg₀_diff hoD (Qa a) (le_of_eq hiD.symm)
   refine ⟨g,haD,fun z=>?_,fun ρ hρ=>?_,fun w hw=>?_⟩
   ·rw [Finset.prod_insert ha,hg₀_eq z,hbE z]; ring
   ·rcases mi.mp hρ with rfl | hρs
    ·rw [hiD] at he8
     exact WithTop.add_right_cancel (by simp : (Qa ρ : ℕ∞)≠⊤) (he8.trans (ze _).symm)
    ·rw [hbW ρ (fun h=>ha (h▸hρs)),hg₀_in ρ hρs]
   ·have hwa:w≠a:=fun h=>hw (h▸m8 a s)
    have hws:w∉s:=fun h=>hw (m4 h)
    rw [hbW w hwa,hg₀_out w hws]
 obtain ⟨g,haD,hbE,hq9,hnP⟩:=hdU S Subset.rfl
 refine ⟨g,haD,hbE,fun z hz=>?_,?_⟩
 ·have han:AnalyticAt ℂ g z:=(haD.differentiableOn.analyticOnNhd isOpen_univ) z (mv z)
  by_cases hzS:z∈S
  ·exact han.analyticOrderAt_eq_zero.mp (hq9 z hzS)
  ·have hmz:Qa z=0:=by
    by_contra hm
    exact hzS ((mF _).mpr ⟨hz,po hm⟩)
   have hb7:an g z=0:=by
    rw [hnP z hzS,←ENat.natCast_toNat (Qag z)]
    change ((Qa z:ℕ∞)=0)
    simp [hmz]
   exact han.analyticOrderAt_eq_zero.mp hb7
 ·have h0:=hbE 0
  simp only [QaN,zero_div,sub_zero,one_pow,Finset.prod_const_one,om] at h0
  exact h0.symm
private lemma QbL {S:Finset ℂ} {z:ℂ}
 (hρ0:∀ ρ∈S,ρ≠0) (hz:∀ ρ∈S,z≠ρ):
 logDeriv (fun w:ℂ=>∏ ρ∈S,(1-w/ρ)^Qa ρ) z=
  ∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ):=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  simp [lD]
 | insert a s ha ih=>
  have ha0:a≠0:=hρ0 a (m8 a s)
  have hza:z≠a:=hz a (m8 a s)
  have hkj:Df ℂ (fun w:ℂ=>(1-w/a)^Qa a) z:=by fun_prop
  have hki:Df ℂ (fun w:ℂ=>∏ ρ∈s,(1-w/ρ)^Qa ρ) z:=by
   fun_prop
  have hqm:(1-z/a)^Qa a≠0:=by
   refine pw _ fun h=>hza ?_
   have:z/a=1:=(s3.mp h).symm
   rw [←div_mul_cancel₀ z ha0,this,om]
  have hpJ:∏ ρ∈s,(1-z/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pw _ fun h=>?_
   have hρne:=hρ0 ρ (m4 hρ)
   have hzρ:=hz ρ (m4 hρ)
   have:z/ρ=1:=(s3.mp h).symm
   exact hzρ (by rw [←div_mul_cancel₀ z hρne,this,om])
  have hdw:(fun w:ℂ=>∏ ρ∈insert a s,(1-w/ρ)^Qa ρ)=
   fun w:ℂ=>(1-w/a)^Qa a*∏ ρ∈s,(1-w/ρ)^Qa ρ:=by
   ext w; exact Finset.prod_insert ha
  have ho2:logDeriv (fun w:ℂ=>(1-w/a)^Qa a) z=(Qa a:ℂ)/(z-a):=by
   have hd:Ha (fun w:ℂ=>(1-w/a)^Qa a)
    ((Qa a:ℂ)*(1-z/a)^(Qa a-1)*(-a⁻¹)) z:=by
    have haL:Ha (fun w:ℂ=>1-w/a) (-a⁻¹) z:=by
     simpa [dq] using (hasDerivAt_const z (1:ℂ)).fun_sub
      ((aa z).div_const a)
    exact haL.pow (Qa a)
   rw [lD,hd.deriv]
   cases hm:Qa a with
   | zero=>simp
   | succ m=>
    have hsj:1-z/a≠0:=fun h=>hza (by
     have:z/a=1:=(s3.mp h).symm
     rw [←div_mul_cancel₀ z ha0,this,om])
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [ha0,hsj,sb.mpr hza]
    ring
  have hld:=logDeriv_mul z hqm hpJ hkj hki
  rw [hdw,hld,ho2,
   ih (fun ρ hρ=>hρ0 ρ (m4 hρ))
    (fun ρ hρ=>hz ρ (m4 hρ)),s7 ha]
private lemma Qbq {R:ℝ} (hR:4≤R) {z:ℂ}
 (hzR:‖z‖≤R/4) (hkV:xi z≠0):
 ‖de xi z/xi z-de xi 0-
  ∑ ρ∈(Qc 0 R).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
  192*(2*R+4)*lg (2*R+4)/R^2*‖z‖:=by
 let S:=(Qc 0 R).toFinset
 obtain ⟨g,haD,hbE,hhb,hg0⟩:=QbK R
 set M₀:ℝ:=3*(2*R+4)*lg (2*R+4)
 have hM₀_pos:0<M₀:=by
  have hag:0<lg (2*R+4):=l0 (by linarith)
  positivity
 have hdK:∀ w∈Metric.sphere (0:ℂ) (2*R),‖g w‖≤ep M₀:=by
  intro w hw
  rw [Metric.mem_sphere,ds] at hw
  have hkk:(1:ℝ)≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖:=by
   rw [norm_prod]
   refine Finset.one_le_prod fun ρ hρ=>?_
   rw [norm_pow]
   refine one_le_pow₀ ?_
   have hρ_mem:=(mF _).mp hρ
   have hρ_le:‖ρ‖≤R:=by simpa [md,ds] using hρ_mem.1
   have hρ_pos:0<‖ρ‖:=by
    refine norm_pos_iff.mpr fun h0=>?_
    have:=h0▸(Qk ρ).mp hρ_mem.2
    rw [QaN] at this; exact one_ne_zero this
   have hgL:(2:ℝ)≤‖w/ρ‖:=by
    rw [nm,hw,lv hρ_pos]
    linarith
   have ha4:=norm_sub_norm_le (w/ρ) 1
   rw [norm_sub_rev,norm_one] at ha4
   linarith
  have heq:=cn norm (hbE w)
  rw [n0] at heq
  have hpT:‖xi w‖≤ep M₀:=by
   have:=Qc8 w
   rwa [hw] at this
  calc ‖g w‖≤‖∏ ρ∈S,(1-w/ρ)^Qa ρ‖*‖g w‖:=
        le_mul_of_one_le_left (nn _) hkk
   _=‖xi w‖:=heq.symm
   _≤ep M₀:=hpT
 have hgf:∀ w∈cd (0:ℂ) (2*R),‖g w‖≤ep M₀:=by
  have hqA:frontier (ba (0:ℂ) (2*R))⊆Metric.sphere (0:ℂ) (2*R):=
   Metric.frontier_ball_subset_sphere
  have hcl:closure (ba (0:ℂ) (2*R))=cd (0:ℂ) (2*R):=
   closure_ball 0 (by linarith)
  intro w hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
   haD.diffContOnCl (fun u hu=>hdK u (hqA hu)) (hcl▸hw)
 have hcI:Di ℂ (fun w=>de g w/g w) (ba 0 R):=by
  refine (haD.deriv.differentiableOn).div haD.differentiableOn fun w hw=>?_
  exact hhb w (bl hw)
 obtain ⟨h,hh0,hdl⟩:=hcI.isExactOn_ball.with_val_at 0 0
 have het:Di ℂ h (ba 0 R):=
  fun w hw=>(hdl w hw).differentiableAt.differentiableWithinAt
 have hd8:∀ w∈ba (0:ℂ) R,e3 (h w)=g w:=by
  have hcO:∀ w∈ba (0:ℂ) R,
   Ha (fun u=>g u*e3 (-h u)) 0 w:=by
   intro w hw
   have hd1:Ha g (de g w) w:=(haD w).hasDerivAt
   have hd2:Ha (fun u=>e3 (-h u))
    (e3 (-h w)*-(de g w/g w)) w:=
    ((hdl w hw).neg).cexp
   have hmul:=hd1.fun_mul hd2
   have hgw:g w≠0:=hhb w (bl hw)
   have hzero:de g w*e3 (-h w)+g w*(e3 (-h w)*-(de g w/g w))=0:=by
    field_simp [hgw]; ring
   rwa [hzero] at hmul
  have hconst:∀ w∈ba (0:ℂ) R,
   g w*e3 (-h w)=g 0*e3 (-h 0):=fun w hw=>
   (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero
    (fun u hu=>(hcO u hu).differentiableAt.differentiableWithinAt)
    (fun u hu=>by
     rw [fderivWithin_of_isOpen Metric.isOpen_ball hu,(hcO u hu).hasFDerivAt.fderiv]
     simp)
    hw (Metric.mem_ball_self (by linarith))
  intro w hw
  have h1:=hconst w hw
  rw [hg0,hh0,neg_zero,Complex.exp_zero,m0] at h1
  calc e3 (h w)=(g w*e3 (-h w))*e3 (h w):=by rw [h1,om]
   _=g w*(e3 (-h w)*e3 (h w)):=by ring
   _=g w*e3 (-h w+h w):=by rw [←Complex.exp_add]
   _=g w:=by simp
 have hj6:Set.MapsTo h (ba 0 R) {w:ℂ | w.re≤M₀}:=by
  intro w hw
  change (h w).re≤M₀
  have hb6:‖e3 (h w)‖=ep (h w).re:=Complex.norm_exp (h w)
  rw [hd8 w hw] at hb6
  have hsw:‖g w‖≤ep M₀:=hgf w (by
   rw [md,ds]
   have:‖w‖<R:=by simpa [m6,ds] using hw
   linarith)
  exact Real.exp_le_exp.mp (hb6▸hsw)
 have heS:∀ w∈cd (0:ℂ) (R/2),‖h w‖≤2*M₀:=by
  intro w hw
  have hwn:‖w‖≤R/2:=by simpa [md,ds] using hw
  have hec:w∈ba (0:ℂ) R:=by
   rw [m6,ds]; linarith
  have hbc:=Complex.borelCaratheodory_zero hM₀_pos het hj6 (by linarith) hec hh0
  refine hbc.trans ?_
  rw [df (by linarith : 0<R-‖w‖)]
  nlinarith
 have heP:∀ c∈cd (0:ℂ) (R/4),
  ‖de (de h) c‖≤64*M₀/R^2:=by
  intro c hc
  have hcn:‖c‖≤R/4:=by simpa [md,ds] using hc
  have heN:cd c (R/4)⊆cd 0 (R/2):=by
   intro w hw
   rw [md,d3] at hw
   rw [md,ds]
   have ha4:‖w‖≤‖w-c‖+‖c‖:=norm_le_norm_sub_add w c
   linarith
  have hjs:cd c (R/4)⊆ba 0 R:=fun w hw=>by
   have h1:‖w‖≤R/2:=by simpa [md,ds] using heN hw
   rw [m6,ds]; linarith
  have hgP:=(het.mono hjs).circleIntegral_one_div_sub_center_pow_smul
   (by linarith : 0<R/4) 2
  have hrh:iteratedDeriv 2 h c=de (de h) c:=by
   simp [iteratedDeriv_succ]
  rw [hrh] at hgP
  have hcJ:‖∮ w in C(c,R/4),(1/(w-c)^3)•h w‖≤
   (2*p0*(R/4))*(2*M₀/(R/4)^3):=by
   refine circleIntegral.norm_integral_le_of_norm_le_const (by linarith) fun w hw=>?_
   have hwc:‖w-c‖=R/4:=by
    simpa [Metric.mem_sphere,d3,ab (by linarith : 0<R/4)] using hw
   have hmv:w∈cd 0 (R/2):=
    heN (Metric.sphere_subset_closedBall (by
     simpa [ab (by linarith : 0<R/4)] using hw))
   rw [sm,n0,nm,norm_one,norm_pow,hwc,one_div_mul_eq_div]
   exact dd (heS w hmv) (by positivity)
  have hiE:‖(2*p0*I0/((2:ℕ).factorial:ℂ))•de (de h) c‖=
   p0*‖de (de h) c‖:=by
   rw [sm,n0,nm]
   simp [Nat.factorial,ab ps]
  rw [hgP] at hcJ
  rw [hiE] at hcJ
  have hR4:(0:ℝ)<R/4:=by linarith
  have hpi:0<p0:=ps
  have h1:p0*‖de (de h) c‖≤p0*(64*M₀/R^2):=by
   refine hcJ.trans (le_of_eq ?_)
   field_simp [hR4.ne',(by linarith : R≠0)]
   ring
  exact le_of_mul_le_mul_left h1 hpi
 have hhC:‖de h z-de h 0‖≤(64*M₀/R^2)*‖z‖:=by
  have hkF:∀ w∈cd (0:ℂ) (R/4),Df ℂ (de h) w:=by
   intro w hw
   have hec:w∈ba (0:ℂ) R:=by
    rw [md,ds] at hw
    rw [m6,ds]; linarith
   exact (het.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hec)
  have h:=(convex_closedBall (0:ℂ) (R/4)).norm_image_sub_le_of_norm_deriv_le hkF
   heP (mB (by linarith))
   (by simpa [md,ds] using hzR)
  simpa only [sub_zero] using h
 have hρ0:∀ ρ∈S,ρ≠0:=by
  intro ρ hρ h0
  have:=h0▸(Qk ρ).mp ((mF _).mp hρ).2
  rw [QaN] at this; exact one_ne_zero this
 have hzρ:∀ ρ∈S,z≠ρ:=by
  intro ρ hρ hEq
  exact hkV (hEq▸(Qk ρ).mp ((mF _).mp hρ).2)
 have h0ρ:∀ ρ∈S,(0:ℂ)≠ρ:=fun ρ hρ h0=>hρ0 ρ hρ h0.symm
 have hdJ:∀ w∈ba (0:ℂ) R,(∀ ρ∈S,w≠ρ)→
  de xi w/xi w=(∑ ρ∈S,(Qa ρ:ℂ)/(w-ρ))+de h w:=by
  intro w hw hwρ
  have hng:Df ℂ (fun u=>∏ ρ∈S,(1-u/ρ)^Qa ρ) w:=by
   fun_prop
  have hrx:∏ ρ∈S,(1-w/ρ)^Qa ρ≠0:=by
   refine Finset.prod_ne_zero_iff.mpr fun ρ hρ=>pw _ fun h=>?_
   have:w/ρ=1:=(s3.mp h).symm
   exact hwρ ρ hρ (by rw [←div_mul_cancel₀ w (hρ0 ρ hρ),this,om])
  have hnA:g w≠0:=hhb w (bl hw)
  have hbr:xi=fun u=>(∏ ρ∈S,(1-u/ρ)^Qa ρ)*g u:=funext hbE
  have hld:=logDeriv_mul w hrx hnA hng (haD w)
  rw [←hbr] at hld
  rw [←lD,hld,QbL hρ0 hwρ,lD,
   (hdl w hw).deriv]
 have hmt:z∈ba (0:ℂ) R:=by
  rw [m6,ds]; linarith
 have hms:(0:ℂ)∈ba (0:ℂ) R:=Metric.mem_ball_self (by linarith)
 have hh7:=hdJ z hmt hzρ
 have hl6:=hdJ 0 hms h0ρ
 rw [QaN,div_one] at hl6
 have hpI:de xi z/xi z-de xi 0-
  ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=de h z-de h 0:=by
  rw [hh7,hl6]
  have haW:(∑ ρ∈S,(Qa ρ:ℂ)/(z-ρ))-(∑ ρ∈S,(Qa ρ:ℂ)/(0-ρ))=
   ∑ ρ∈S,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   rw [←s8]
   refine su rfl fun ρ _=>?_
   ring
  linear_combination haW
 rw [hpI]
 refine hhC.trans (le_of_eq ?_)
 dsimp only [M₀]
 ring
lemma Qao (z:ℂ):
 Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=by
 have hbX:Su (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖):=by
  have has:Su (fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2)):=
   Qy.mul_left (2*‖z‖)
  refine Summable.of_norm_bounded_eventually (g:=fun ρ:ℂ=>(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2))
   has ?_
  rw [Filter.eventually_cofinite]
  refine (Qc 0 (2*‖z‖+1)).subset fun ρ hρ=>?_
  simp only [Set.mem_ofPred_eq,not_le] at hρ
  by_contra hnot
  by_cases hm:Qa ρ=0
  ·simp [hm] at hρ
  ·have hJ:0<Qa ρ:=po hm
   have hgt:2*‖z‖+1<‖ρ‖:=by
    by_contra hle; push Not at hle
    exact hnot ⟨by simpa [md,ds] using hle,hJ⟩
   have hρ0:ρ≠0:=norm_pos_iff.mp (by linarith [nn z])
   have hzρ:z-ρ≠0:=by
    intro h; have:z=ρ:=s3.mp h; subst this; linarith [nn z]
   have h1:1/(z-ρ)+1/ρ=z/(ρ*(z-ρ)):=by field_simp [hρ0,hzρ]; ring
   have hgJ:‖ρ‖/2≤‖z-ρ‖:=by
    have ha4:=norm_sub_norm_le ρ z
    rw [norm_sub_rev] at ha4
    linarith
   have hil:‖(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)‖≤
    (2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
    rw [h1,n0,nm,n0,nC]
    have hρpos:0<‖ρ‖:=by linarith [nn z]
    have haN:‖ρ‖*(‖ρ‖/2)≤‖ρ‖*‖z-ρ‖:=
     mf hgJ hρpos.le
    calc (Qa ρ:ℝ)*(‖z‖/(‖ρ‖*‖z-ρ‖))≤(Qa ρ:ℝ)*(‖z‖/(‖ρ‖*(‖ρ‖/2))):=by
          gcongr
     _=(2*‖z‖)*((Qa ρ:ℝ)/‖ρ‖^2):=by
          field_simp [hρpos.ne']
   rw [nf (nn _)] at hρ
   exact not_le_of_gt hρ hil
 exact hbX.of_norm
lemma QaW {z:ℂ} (hz:xi z≠0):
 de xi z/xi z=de xi 0+
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
 have hsum:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)):=
  Qao z
 have hiO:Te (fun n:ℕ=>
  ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
   (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  aT (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=by
  rw [ta]
  intro ε hε
  obtain ⟨F,hF⟩:=(ta.mp hsum.hasSum) ε hε
  let F':=F.filter (fun ρ=>0<Qa ρ)
  obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F',‖ρ‖≤(N:ℝ):=by
   by_cases hne:F'.Nonempty
   ·obtain ⟨N,hN⟩:=exists_nat_ge (F'.sup' hne fun ρ=>‖ρ‖)
    exact ⟨N,fun ρ hρ=>(Finset.le_sup' (f:=fun ρ=>‖ρ‖) hρ).trans hN⟩
   ·rw [np] at hne
    exact ⟨0,by simp [hne]⟩
  refine ⟨N,fun n hn=>?_⟩
  let S_n:=(Qc 0 (n:ℝ)).toFinset
  have hE:F⊆S_n∪F:=Finset.subset_union_right
  have hel:∑ ρ∈S_n,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)=
   ∑ ρ∈S_n∪F,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ):=by
   refine s5 Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hS | hrj
   ·exact absurd hS hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso
     apply hρnot
     rw [mF]
     have hρF':ρ∈F':=mm.mpr ⟨hrj,po hm⟩
     have hle:‖ρ‖≤(n:ℝ):=(hN ρ hρF').trans (Nat.cast_le.mpr hn)
     exact ⟨by simpa [md,ds] using hle,po hm⟩
  rw [hel]
  exact hF (S_n∪F) hE
 have hi7:Te (fun n:ℕ=>
  de xi z/xi z-de xi 0-
   ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ)) aT (𝓝 0):=by
  rw [tz]
  refine s6 (a:=fun n:ℕ=>
   192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖) ?_ ?_
  ·filter_upwards [ee (max 4 (Nat.ceil (4*‖z‖)))] with n hn
   have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast lr (le_max_left _ _) hn
   have hnz:‖z‖≤(n:ℝ)/4:=by
    have h1:4*‖z‖≤(n:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast lr (le_max_right _ _) hn)
    linarith
   rw [nf (nn _)]
   exact Qbq hn4 hnz hz
  ·
   refine s6 (a:=fun n:ℕ=>(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ)))) ?_ ?_
   ·filter_upwards [ee 4] with n hn
    have hn4:(4:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    have h2n:2*(n:ℝ)+4≤3*(n:ℝ):=by linarith
    have hav:lg (2*(n:ℝ)+4)≤2*s0 (3*(n:ℝ)):=by
     have h1:lg (2*(n:ℝ)+4)≤lg (3*(n:ℝ)):=
      ll (by linarith) h2n
     have h2:lg (3*(n:ℝ))=2*lg (s0 (3*(n:ℝ))):=by
      rw [Real.log_sqrt (by linarith)]; ring
     have h3:lg (s0 (3*(n:ℝ)))≤ s0 (3*(n:ℝ))-1:=
      lu (Real.sqrt_pos.mpr (by linarith))
     linarith
    have hva:s0 (3*(n:ℝ))≤2*s0 (n:ℝ):=by
     rw [Real.sqrt_mul (by norm_num)]
     have:s0 3≤2:=by
      rw [Real.sqrt_le_iff]; norm_num
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have hnn:0≤192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖:=by
     have:=ln (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     positivity
    rw [nf hnn]
    have haI:192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)≤
     192*(3*(n:ℝ))*(4*s0 (n:ℝ)):=by
     have hcg:=ln (by linarith : (1 : ℝ)≤2*(n : ℝ)+4)
     have h4s:lg (2*(n:ℝ)+4)≤4*s0 (n:ℝ):=by linarith
     nlinarith [Real.sqrt_nonneg (n:ℝ)]
    calc 192*(2*(n:ℝ)+4)*lg (2*(n:ℝ)+4)/(n:ℝ)^2*‖z‖≤192*(3*(n:ℝ))*(4*s0 (n:ℝ))/(n:ℝ)^2*‖z‖:=by
          gcongr
     _=(384*6*‖z‖)*((n:ℝ)^(-(1/2:ℝ))):=by
          rw [sw,rn (by linarith)]
          have hn0:(n:ℝ)≠0:=by linarith
          have hlx:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=(n:ℝ):=by
           rw [←ro (by linarith)]; norm_num
          have hnR:(n:ℝ)^(1/2:ℝ)≠0:=(rf (by linarith) _).ne'
          field_simp [hn0,hnR]
          rw [sq,hlx]
          ring
   ·have hay:Te (fun n:ℕ=>((n:ℝ))^(-(1/2:ℝ))) aT (𝓝 0):=
     (tp (by norm_num : (0 : ℝ)<1/2)).comp tn
    simpa using (te (x:=384*6*‖z‖)).mul hay
 have hhe:Te (fun n:ℕ=>
  de xi z/xi z-de xi 0-
   ∑ ρ∈(Qc 0 (n:ℝ)).toFinset,
    (Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))
  aT (𝓝 (de xi z/xi z-de xi 0-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(z-ρ)+1/ρ))):=
  te.sub hiO
 have hzero:=td hhe hi7
 exact s3.mp hzero |>sub_eq_iff_eq_add.mp |>fun h=>by
  linear_combination h
lemma QbV (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2=
  2+eu-lg (4*p0):=by
 have h1:=QaW (z:=1) (by rw [Qc4]; exact one_ne_zero)
 rw [Qc4,div_one] at h1
 have haB:∀ ρ:ℂ,(Qa ρ:ℂ)*(1/(1-ρ)+1/ρ)=
  (((Qa ρ:ℝ)/‖ρ‖^2:ℝ):ℂ):=by
  intro ρ
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hzero:xi ρ=0:=(Qk ρ).mp (po hm)
   have hre:ρ.re=1/2:=Qo hRH hzero
   have hρ0:ρ≠0:=by intro h; rw [h] at hre; norm_num at hre
   have h1ρ:1-ρ≠0:=by intro h; have:=s3.mp h; rw [←this] at hre; norm_num at hre
   have he3:1-ρ=sa ℂ ρ:=by
    apply Complex.ext
    ·simp [hre]; norm_num
    ·simp
   have hah:ρ*(1-ρ)=((‖ρ‖^2:ℝ):ℂ):=by
    rw [he3,Complex.mul_conj,nS,Complex.ofReal_pow]
   have hsum:1/(1-ρ)+1/ρ=1/((‖ρ‖^2:ℝ):ℂ):=by
    rw [←hah]
    field_simp [hρ0,h1ρ]
    ring
   rw [hsum,Complex.ofReal_div,ot,Complex.ofReal_pow]
   ring
 simp_rw [haB,←Complex.ofReal_tsum] at h1
 have hre:=cn r7 h1
 rw [Complex.add_re,oa,Qdq,Qct] at hre
 have hag:(l3 (4*p0)).re=lg (4*p0):=by
  rw [←oN,←ou,←oo (by positivity),
   oa]
 simp only [Complex.add_re,Complex.div_ofNat_re,s4,oa,
  o1,n1,hag] at hre
 linarith
lemma Qav (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2<49/1000:=by
 rw [QbV hRH]
 exact Qbm
private lemma Qbc {w:ℂ} (hw:0<w.re):
 Su (fun k:ℕ=>(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 have has:Su (fun k:ℕ=>‖w‖/((k:ℝ)+1)^2):=by
  have:=(Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left ‖w‖
  rw [←si 1] at this
  exact this.congr fun k=>by push_cast; ring
 refine ob has fun k=>?_
 have hk1:((k:ℂ)+1)≠0:=fun h=>by
  have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) k]
 have hkl:w+(k:ℂ)+1≠0:=fun h=>by
  have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) k]
 have haj:(1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)=
  w/(((k:ℂ)+1)*(w+(k:ℂ)+1)):=by field_simp [hk1,hkl]; ring
 rw [haj,nm,n0]
 have h1:‖(k:ℂ)+1‖=(k:ℝ)+1:=by
  rw [←ot,←Complex.ofReal_one,←Complex.ofReal_add,
   na,nr,ab (by positivity)]
 have h2:(k:ℝ)+1≤‖w+(k:ℂ)+1‖:=
  (by simp; linarith : (k:ℝ)+1≤(w+(k:ℂ)+1).re).trans (Complex.re_le_norm _)
 rw [h1,sq]
 exact d1 (nn w) (by positivity)
  (mf h2 (by positivity))
private lemma QcQ {w:ℂ} (hw:0<w.re) {n:ℕ} (hn:n≠0):
 logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
  l3 (n:ℂ)-∑ j∈ra (n+1),(w+(j:ℂ))⁻¹:=by
 have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
 have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
 have hgx:((n.factorial:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have hfo:∀ j:ℕ,w+(j:ℂ)≠0:=fun j h=>by
  have hre:=cn r7 h
  simp only [Complex.add_re,n3,Complex.zero_re] at hre
  linarith [ca (α:=ℝ) j]
 have hiX:Df ℂ (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w:=
  ((dr _).cpow di (Oi (by simp [hX]))).mul_const _
 have hmW:(n:ℂ)^w*(n.factorial:ℂ)≠0:=
  mn (cw.mpr (Oi hnc)) hgx
 have hig:Df ℂ (fun z:ℂ=>∏ j∈ra (n+1),(z+(j:ℂ))) w:=by
  fun_prop
 have heb:∏ j∈ra (n+1),(w+(j:ℂ))≠0:=
  Finset.prod_ne_zero_iff.mpr fun j _=>hfo j
 have hmh:logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)) w=l3 (n:ℂ):=by
  have hd:Ha (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ))
   ((n:ℂ)^w*l3 (n:ℂ)*(n.factorial:ℂ)) w:=by
   simpa using ((aa w).const_cpow (Oi hnc)).mul_const (n.factorial:ℂ)
  rw [lD,hd.deriv]
  field_simp [cw.mpr (Oi hnc),hgx]
 have hmw:∀ m:ℕ,
  logDeriv (fun z:ℂ=>∏ j∈ra m,(z+(j:ℂ))) w=
   ∑ j∈ra m,(w+(j:ℂ))⁻¹:=by
  intro m
  induction m with
  | zero=>simp [lD]
  | succ m ih=>
   have hdw:(fun z:ℂ=>∏ j∈ra (m+1),(z+(j:ℂ)))=
    fun z:ℂ=>(∏ j∈ra m,(z+(j:ℂ)))*(z+(m:ℂ)):=by
    ext z; exact Finset.prod_range_succ _ m
   have htW:logDeriv (fun z:ℂ=>z+(m:ℂ)) w=(w+(m:ℂ))⁻¹:=by
    have hd:Ha (fun z:ℂ=>z+(m:ℂ)) 1 w:=(aa w).add_const _
    rw [lD,hd.deriv,oe]
   rw [hdw,logDeriv_mul w (Finset.prod_ne_zero_iff.mpr fun j _=>hfo j) (hfo m)
    (by fun_prop) (by fun_prop),ih,htW,sn]
 change logDeriv (fun z:ℂ=>(n:ℂ)^z*(n.factorial:ℂ)/
  ∏ j∈ra (n+1),(z+(j:ℂ))) w=_
 rw [logDeriv_div w hmW heb hiX hig,hmh,hmw (n+1)]
lemma Qda {w:ℂ} (hw:0<w.re):
 dg w=-eu-w⁻¹+
  ∑' k:ℕ,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
 let r:ℝ:=w.re/2
 have hr:0<r:=half_pos hw
 have hfH:∀ z∈ba w r,r<z.re∧z.re<3*r:=by
  intro z hz
  rw [m6,d3] at hz
  have hfu:=abs_lt.mp (by simpa [s4] using (a1 (z-w)).trans_lt hz)
  have hvt:w.re=2*r:=by dsimp [r]; ring
  exact ⟨by linarith,by linarith⟩
 let g:ℕ→ℝ→ℝ:=fun n x=>
  |(ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-ep (-x)| *
   (x^(r-1)+x^(3*r-1))
 let dom:ℝ→ℝ:=fun x=>2*ep (-x)*(x^(r-1)+x^(3*r-1))
 have hfj:In dom (Io 0):=by
  have h1:=(Gm hr).const_mul 2
  have h2:=(Gm (by linarith : 0<3*r)).const_mul 2
  exact (h1.add h2).congr (Fi fun x=>by dsimp [dom]; ring)
 have hbJ:∀ n:ℕ,AE (g n) (Me.restrict (Io 0)):=fun n=>
  ((((ct.sub (c1.div_const _)).pow n).aestronglyMeasurable.indicator
   ma).sub (cx.comp continuous_neg).aestronglyMeasurable).norm.mul
  (((c0.rpow_const fun x hx=>Oi (by have : (0 : ℝ)<x:=hx; change x≠0; linarith)).add
   (c0.rpow_const fun x hx=>Oi (by have : (0 : ℝ)<x:=hx; change x≠0; linarith))).aestronglyMeasurable me)
 have hlO:∀ n:ℕ,∀ᵐ x ∂Me.restrict (Io (0:ℝ)),‖g n x‖≤dom x:=fun n=>by
  filter_upwards [ar me] with x hx
  have hx0:0<x:=hx
  have hgH:0≤x^(r-1)+x^(3*r-1):=
   add_nonneg (rp hx0.le _) (rp hx0.le _)
  have hmK: |(ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x-ep (-x)| ≤
   2*ep (-x):=by
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),al]
    have h1:0≤(1-x/(n:ℝ))^n:=
     pe (sub_nonneg.mpr (div_le_one_of_le₀ hxn (ca n))) n
    have h2:=Real.one_sub_div_pow_le_exp_neg hxn
    exact ⟨by linarith [eo (-x)],by linarith [eo (-x)]⟩
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),zero_sub,abs_neg,
     ab (eo (-x))]
    linarith [eo (-x)]
  dsimp only [g,dom]
  rw [nf (mg (ao _) hgH)]
  exact ml hmK hgH
 have hnv:Te (fun n:ℕ=>∫ x in Io (0:ℝ),g n x) aT (𝓝 0):=by
  have h:=tendsto_integral_of_dominated_convergence dom hbJ hfj hlO (by
   filter_upwards [ar me] with x hx
   have hx0:0<x:=hx
   have hrH:Te (fun n:ℕ=>
    (ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x)
    aT (𝓝 (ep (-x))):=by
    have h0:Te (fun n:ℕ=>(1-x/(n:ℝ))^n) aT (𝓝 (ep (-x))):=by
     convert Real.tendsto_one_add_div_pow_exp (-x) using 1
     ext n; rw [neg_div,sub_eq_add_neg]
    refine h0.congr' ?_
    filter_upwards [ee ⌈x⌉₊] with n hn
    rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,Nat.ceil_le.mp hn⟩)]
   simpa [g] using ((hrH.sub te).abs).mul_const (x^(r-1)+x^(3*r-1)))
  simpa using h
 have hqO:TendstoUniformlyOn (fun n z=>Complex.GammaSeq z n) ga aT
  (ba w r):=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hnv.eventually (gt_mem_nhds hε),eventually_ne_atTop 0] with n hoj hn0 z hz
  have ⟨hz1,hz2⟩:=hfH z hz
  have hdF:0<z.re:=hr.trans hz1
  have hs8:Complex.GammaSeq z n=
   ∫ x in Io (0:ℝ),
    (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
     (x:ℂ)^(z-1):=by
   rw [Complex.GammaSeq_eq_approx_Gamma_integral hdF hn0,
    i2 (ca n),
    ←Measure.restrict_restrict_of_subset Iu,
    ←i3 ma]
   refine se me fun x _=>?_
   by_cases haf:x∈ic (0:ℝ) (n:ℝ)<;>simp [haf]
  have hew:ga z=
   ∫ x in Io (0:ℝ),((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1):=by
   rw [Complex.Gamma_eq_integral hdF]; rfl
  have heL:AE (fun x:ℝ=>(x:ℂ)^(z-1)) (Me.restrict (Io 0)):=
   (continuousOn_of_forall_continuousAt fun x hx=>
    cf.continuousAt.cpow continuousAt_const
     (Oi (by simp; exact hx))).aestronglyMeasurable me
  have hbm:In (fun x:ℝ=>
   (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
    (x:ℂ)^(z-1)) (Io 0):=by
   refine (Gm hdF).mono'
    ((cf.comp_aestronglyMeasurable
     (((ct.sub (c1.div_const _)).pow n).aestronglyMeasurable.indicator
      ma)).mul heL) ?_
   filter_upwards [ar me] with x hx
   have hx0:0<x:=hx
   rw [n0,na,nr,
    nc hx0,s4,o1]
   by_cases hxn:x≤(n:ℝ)
   ·rw [Set.indicator_of_mem (show x∈ic (0:ℝ) (n:ℝ) from ⟨hx0,hxn⟩),
     af (pe (sub_nonneg.mpr (div_le_one_of_le₀ hxn (ca n))) n)]
    exact ml (Real.one_sub_div_pow_le_exp_neg hxn)
     (rp hx0.le _)
   ·rw [Set.indicator_of_notMem (fun h=>hxn h.2),abs_zero,zero_mul]
    exact mg (eo _).le (rp hx0.le _)
  have ha9:In (fun x:ℝ=>((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)) (Io 0):=
   (Gm hdF).mono'
    ((cf.comp (cx.comp continuous_neg)).aestronglyMeasurable.mul heL)
    (by filter_upwards [ar me] with x hx
        have hx0:0<x:=hx
        rw [n0,na,nr,ab (eo _),
         nc hx0,s4,o1])
  have hg_int:In (g n) (Io 0):=hfj.mono' (hbJ n) (hlO n)
  rw [d3,hew,hs8,←ib ha9 hbm]
  calc ‖∫ x in Io (0:ℝ),(((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1))‖
   ≤∫ x in Io (0:ℝ),‖((ep (-x):ℝ):ℂ)*(x:ℂ)^(z-1)-
        (((ic (0:ℝ) (n:ℝ)).indicator (fun y=>(1-y/(n:ℝ))^n) x:ℝ):ℂ)*
         (x:ℂ)^(z-1)‖:=ni _
   _≤∫ x in Io (0:ℝ),g n x:=by
        refine sI (ha9.sub hbm).norm hg_int me fun x hx=>?_
        have hx0:0<x:=hx
        rw [←sub_mul,←os,n0,na,nr,
         abs_sub_comm,nc hx0,s4,o1]
        dsimp only [g]
        gcongr
        by_cases hx1:x≤1
        ·exact (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)).trans
          (le_add_of_nonneg_right (rp hx0.le _))
        ·exact (rl (le_of_not_ge hx1) (by linarith)).trans
          (le_add_of_nonneg_left (rp hx0.le _))
   _<ε:=hoj
 have hi2:∀ᶠ n:ℕ in aT,
  Di ℂ (fun z:ℂ=>Complex.GammaSeq z n) (ba w r):=by
  filter_upwards [eventually_ne_atTop 0] with n hn z hz
  have hbD:0<z.re:=hr.trans (hfH z hz).1
  have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
  have haI:Df ℂ (fun u:ℂ=>(n:ℂ)^u*(n.factorial:ℂ)) z:=
   ((dr _).cpow di (Oi (by simp [hX]))).mul_const _
  have heb:∏ j∈ra (n+1),(z+(j:ℂ))≠0:=
   Finset.prod_ne_zero_iff.mpr fun j _ h=>by
    have hre:=cn r7 h
    simp only [Complex.add_re,n3,Complex.zero_re] at hre
    linarith [ca (α:=ℝ) j]
  exact (haI.div (by fun_prop) heb).differentiableWithinAt
 have hjG:Te (fun n:ℕ=>logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w)
  aT (𝓝 (dg w)):=
  Complex.logDeriv_tendsto Metric.isOpen_ball (Metric.mem_ball_self hr)
   hqO.tendstoLocallyUniformlyOn hi2 (Complex.Gamma_ne_zero_of_re_pos hw)
 have hkv:∀ᶠ n:ℕ in aT,
  logDeriv (fun z:ℂ=>Complex.GammaSeq z n) w=
   (((lg (n:ℝ)-(ag n:ℝ)):ℝ):ℂ)-w⁻¹+
    ∑ k∈ra n,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)):=by
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [QcQ hw hn,Finset.sum_range_succ']
  simp only [cz,add_zero,oe]
  rw [s8,os,oo (ca n),
   ot,ag,Rat.cast_sum,Complex.ofReal_sum]
  have hhw:∑ x∈ra n,(((((x+1:ℕ):ℚ)⁻¹:ℚ):ℝ):ℂ)=
   ∑ k∈ra n,((k:ℂ)+1)⁻¹:=
   su rfl fun k _=>by push_cast; rfl
  have haH:∑ k∈ra n,(w+((k+1:ℕ):ℂ))⁻¹=
   ∑ k∈ra n,(w+(k:ℂ)+1)⁻¹:=
   su rfl fun k _=>by push_cast; ring_nf
  rw [hhw,haH]; ring
 have hkA:Te (fun n:ℕ=>(((lg (n:ℝ)-(ag n:ℝ)):ℝ):ℂ))
  aT (𝓝 (-eu:ℂ)):=by
  have h':Te (fun n:ℕ=>lg (n:ℝ)-(ag n:ℝ))
   aT (𝓝 (-eu)):=
   Real.tendsto_harmonic_sub_log.neg.congr fun n=>by ring
  have h'':=(cf.tendsto (-eu)).comp h'
  simpa [Function.comp_def] using h''
 have hbV:=(hkA.sub (te (x:=w⁻¹))).add (Qbc hw).hasSum.tendsto_sum_nat
 exact td hjG (hbV.congr' (hkv.mono fun _ h=>h.symm))
lemma Qah {w:ℂ} (h1:3/4≤w.re) (h2:w.re≤2):
 ‖dg w‖≤lg (|w.im| +2)+9:=by
 have he6:0<w.re:=by linarith
 rw [Qda he6]
 let N:ℕ:=⌊|w.im|⌋₊+1
 have hfE:1≤N:=Nat.succ_le_succ (Nat.zero_le _)
 have hvr: |w.im| <(N:ℝ):=by dsimp [N]; push_cast; exact la |w.im|
 have hqV:(N:ℝ)≤ |w.im| +1:=by dsimp [N]; push_cast; linarith [fl (ao w.im)]
 have had:=((Qbc he6).sum_add_tsum_nat_add N).symm
 have hrR:‖∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤
  lg (|w.im| +2)+3:=by
  have hoM:∑ k∈ra N,‖(1:ℂ)/((k:ℂ)+1)‖=(ag N:ℝ):=by
   rw [ag,Rat.cast_sum]
   refine su rfl fun k _=>?_
   rw [nm,norm_one,←ot,←Complex.ofReal_one,←Complex.ofReal_add,
    na,nr,ab (by positivity)]
   push_cast; rw [oe]
  have hsC:(ag N:ℝ)≤1+lg (N:ℝ):=by
   have hao:=Real.strictAnti_eulerMascheroniSeq'.antitone hfE
   rw [Real.eulerMascheroniSeq'_one] at hao
   unfold Real.eulerMascheroniSeq' at hao
   simp only [Nat.one_le_iff_ne_zero.mp hfE,↓reduceIte] at hao
   linarith
  have hu8:∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤2:=by
   by_cases him:1≤ |w.im|
   ·calc ∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖≤∑ _k∈ra N,(1/ |w.im|):=ss fun k _=>by
          rw [nm,norm_one]
          refine od (by linarith) ?_
          have:(w+(k:ℂ)+1).im=w.im:=by simp
          exact this▸ai _
     _=(N:ℝ)/ |w.im| :=by simp [dq]
     _≤(|w.im| +1)/ |w.im| :=dd hqV (by linarith)
     _≤2:=by rw [df (by linarith)]; linarith
   ·push Not at him
    have hN1:N=1:=by dsimp [N]; rw [Nat.floor_eq_zero.mpr him]
    rw [hN1,Finset.sum_range_one,nm,norm_one]
    have hke:(1:ℝ)≤‖w+(0:ℂ)+1‖:=
     (by simp; linarith : (1 : ℝ)≤(w+(0:ℂ)+1).re).trans (Complex.re_le_norm _)
    linarith [div_le_one_of_le₀ hke (by linarith)]
  calc ‖∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1))‖≤∑ k∈ra N,(‖(1:ℂ)/((k:ℂ)+1)‖+‖(1:ℂ)/(w+(k:ℂ)+1)‖):=
        (norm_sum_le _ _).trans (ss fun _ _=>nb _ _)
   _=(ag N:ℝ)+∑ k∈ra N,‖(1:ℂ)/(w+(k:ℂ)+1)‖:=by
        rw [sj,hoM]
   _≤lg (|w.im| +2)+3:=by
        linarith [ll (by positivity) (by linarith : (N : ℝ)≤ |w.im| +2)]
 have hcA:‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤3:=by
  have hpM:HasSum (fun k:ℕ=>
   (1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)) (1/(N:ℝ)):=by
   rw [aq]
   ·have haV:∀ M:ℕ,∑ k∈ra M,
     ((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
      1/(N:ℝ)-1/((M:ℝ)+(N:ℝ)):=fun M=>by
     induction M with
     | zero=>simp
     | succ M ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun M:ℕ=>(1:ℝ)/((M:ℝ)+(N:ℝ))) aT (𝓝 (0:ℝ)):=
     te.div_atTop (tn.atTop_add te)
    simpa using (te (x:=(1:ℝ)/(N:ℝ))).sub hay
   ·intro k; exact sub_nonneg.mpr (od (by positivity) (by linarith))
  have hau:HasSum (fun k:ℕ=>
   ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))) (‖w‖/(N:ℝ)):=by
   simpa only [mul_one_div] using hpM.mul_left ‖w‖
  have haz:∀ k:ℕ,
   ‖(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)‖≤
    ‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1)):=fun k=>by
   have hk1:(((k+N:ℕ):ℂ)+1)≠0:=fun h=>by
    have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) (k+N)]
   have hkl:w+((k+N:ℕ):ℂ)+1≠0:=fun h=>by
    have hre:=cn r7 h; simp at hre; linarith [ca (α:=ℝ) (k+N)]
   have haj:(1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)=
    w/((((k+N:ℕ):ℂ)+1)*(w+((k+N:ℕ):ℂ)+1)):=by field_simp [hk1,hkl]; ring
   rw [haj,nm,n0]
   have hn1:‖((k+N:ℕ):ℂ)+1‖=(k:ℝ)+(N:ℝ)+1:=by
    rw [←ot,←Complex.ofReal_one,←Complex.ofReal_add,
     na,nr,ab (by positivity)]; push_cast; ring
   have hn2:(k:ℝ)+(N:ℝ)≤‖w+((k+N:ℕ):ℂ)+1‖:=
    (by simp; linarith : (k:ℝ)+(N:ℝ)≤(w+((k+N:ℕ):ℂ)+1).re).trans (Complex.re_le_norm _)
   have hoN:‖w‖*((1:ℝ)/((k:ℝ)+(N:ℝ))-1/((k:ℝ)+(N:ℝ)+1))=
    ‖w‖/(((k:ℝ)+(N:ℝ)+1)*((k:ℝ)+(N:ℝ))):=by
    have ha:(0:ℝ)<(k:ℝ)+(N:ℝ):=by positivity
    have hb:(0:ℝ)<(k:ℝ)+(N:ℝ)+1:=by positivity
    field_simp [ha.ne',hb.ne']; ring
   rw [hn1,hoN]
   exact d1 (nn w) (by positivity)
    (mf hn2 (by positivity))
  have hns:=hau.summable.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1))‖≤‖w‖/(N:ℝ):=(nt hns).trans
        (hau.tsum_eq▸ts haz hns hau.summable)
   _≤3:=by
        have hvh:‖w‖≤w.re+ |w.im| :=by
         have:=n4 w; rwa [ab he6] at this
        rw [df (by positivity)]
        have hN1:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hfE
        linarith
 have hew:‖-(eu:ℂ)‖≤1:=by
  rw [norm_neg,na,nr,
   ab (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]
 have hinv:‖w⁻¹‖≤4/3:=by
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) (h1.trans (Complex.re_le_norm w))).trans (by norm_num)
 rw [had]
 have hvj:=nd (-(eu:ℂ)-w⁻¹)
  ((∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))+
   ∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 have hlK:=nb (-(eu:ℂ)) w⁻¹
 have hqJ:=nd
  (∑ k∈ra N,((1:ℂ)/((k:ℂ)+1)-1/(w+(k:ℂ)+1)))
  (∑' k:ℕ,((1:ℂ)/(((k+N:ℕ):ℂ)+1)-1/(w+((k+N:ℕ):ℂ)+1)))
 linarith
lemma QT {s:ℂ} (hs0:s≠0) (hs1:s≠1)
 (hG:∀ m:ℕ,s/2≠-(m:ℂ)) (hz:ri s≠0):
 de xi s/xi s=1/s+1/(s-1)-l3 (p0:ℂ)/2+
  dg (s/2)/2+de ri s/ri s:=by
 have hlI:ga (s/2)≠0:=Complex.Gamma_ne_zero hG
 have hfV:(p0:ℂ)^(-s/2)≠0:=
  cw.mpr (Oi (oR.mpr ps.ne'))
 have hfJ:Ga s≠0:=by rw [Gd]; exact mn hfV hlI
 have hlZ:Df ℂ (fun u:ℂ=>(p0:ℂ)^(-u/2)) s:=
  (dr _).cpow (di.neg.div_const 2) (Oi (by simp [ps]))
 have ho1:Df ℂ (fun u:ℂ=>ga (u/2)) s:=
  (Complex.differentiableAt_Gamma (s/2) hG).comp s (di.div_const 2)
 have hhk:Df ℂ Ga s:=by
  have hbr:Ga=fun u=>(p0:ℂ)^(-u/2)*ga (u/2):=
   funext Gd
  rw [hbr]; exact hlZ.mul ho1
 have hU:{u:ℂ | u≠0∧u≠1∧Ga u≠0}∈𝓝 s:=
  Filter.inter_mem (isOpen_ne.mem_nhds hs0)
   (Filter.inter_mem (ip.mem_nhds hs1) (hhk.continuousAt.eventually_ne hfJ))
 have hev:xi=ᶠ[𝓝 s] fun u=>u*(u-1)*Ga u*ri u:=by
  filter_upwards [hU] with u ⟨hu0,hu1,huG⟩; exact Qu hu0 hu1 huG
 have hou:logDeriv xi s=
  logDeriv (fun u=>u*(u-1)*Ga u*ri u) s:=by
  rw [lD,lD,hev.deriv_eq,hev.self_of_nhds]
 have hod:logDeriv (fun u:ℂ=>(p0:ℂ)^(-u/2)) s=-l3 (p0:ℂ)/2:=by
  have hd:Ha (fun u:ℂ=>(p0:ℂ)^(-u/2))
   ((p0:ℂ)^(-s/2)*l3 (p0:ℂ)*(-1/2)) s:=by
   have haL:Ha (fun u:ℂ=>-u/2) (-1/2) s:=by
    simpa using (aa s).neg.div_const 2
   exact haL.const_cpow (Oi (oR.mpr ps.ne'))
  rw [lD,hd.deriv]; field_simp [hfV]
 have hrt:logDeriv (fun u:ℂ=>ga (u/2)) s=dg (s/2)/2:=by
  have hd:Ha (fun u:ℂ=>ga (u/2)) (de ga (s/2)*(1/2)) s:=
   (Complex.differentiableAt_Gamma (s/2) hG).hasDerivAt.comp s ((aa s).div_const 2)
  rw [lD,hd.deriv,Complex.digamma_def,lD]; ring
 have hpA:logDeriv Ga s=-l3 (p0:ℂ)/2+dg (s/2)/2:=by
  have hbr:Ga=fun u=>(p0:ℂ)^(-u/2)*ga (u/2):=
   funext Gd
  rw [hbr,logDeriv_mul s hfV hlI hlZ ho1,hod,hrt]
 have heh:s-1≠0:=sb.mpr hs1
 have h1:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)*Ga u) (g:=ri) s
  (mn (mn hs0 heh) hfJ) hz
  ((di.mul (di.sub_const 1)).mul hhk) (dA hs1)
 have h2:=logDeriv_mul (f:=fun u:ℂ=>u*(u-1)) (g:=Ga) s
  (mn hs0 heh) hfJ (di.mul (di.sub_const 1)) hhk
 have h3:=logDeriv_mul (f:=fun u:ℂ=>u) (g:=fun u:ℂ=>u-1) s
  hs0 heh di (di.sub_const 1)
 have ha:logDeriv (fun u:ℂ=>u) s=1/s:=by
  have hd:Ha (fun u:ℂ=>u) 1 s:=aa s
  rw [lD,hd.deriv]
 have hb:logDeriv (fun u:ℂ=>u-1) s=1/(s-1):=by
  have hd:Ha (fun u:ℂ=>u-1) 1 s:=(aa s).sub_const 1
  rw [lD,hd.deriv]
 change logDeriv xi s=_
 rw [hou,h1,h2,h3,ha,hb,hpA,lD]; ring
lemma Qai {s:ℂ} (hs:3/2≤ s.re):
 ‖-de ri s/ri s‖≤6:=by
 have hs1:1<s.re:=by linarith
 rw [←Lr hs1,LSeries]
 have hgK:Su (fun n:ℕ=>((n+2:ℝ))^(-(5/4:ℝ))):=by
  have:=sv.mpr (by norm_num : (1 : ℝ)<5/4)
  rw [←si 2] at this
  exact this.congr fun n=>by
   rw [rn (by positivity),Nat.cast_add]; norm_num
 have haM:=hgK.mul_left (4/ep 1)
 have haH:∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s n=
  ∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s (n+2):=by
  have heV:Su (LS (fun k=>(Λ k:ℂ)) s):=
   ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  rw [heV.tsum_eq_zero_add,((si 1).mpr heV).tsum_eq_zero_add]
  simp only [LS,↓reduceIte,ze,one_ne_zero,
   ArithmeticFunction.vonMangoldt_apply_one,Complex.ofReal_zero,zero_div]
 rw [haH]
 have haz:∀ n:ℕ,
  ‖LS (fun k=>(Λ k:ℂ)) s (n+2)‖≤
   (4/ep 1)*((n+2:ℝ))^(-(5/4:ℝ)):=fun n=>by
  have hX:(0:ℝ)<(n:ℝ)+2:=by positivity
  have hne:n+2≠0:=by omega
  rw [LS,ie hne,nm,na,
   nr,af vo,
   show ((n+2:ℕ):ℂ)=(((n:ℝ)+2:ℝ):ℂ) by push_cast; ring,
   nc hX]
  have hΛ:Λ (n+2)≤lg ((n:ℝ)+2):=by
   simpa using ArithmeticFunction.vonMangoldt_le_log (n:=n+2)
  have hag:lg ((n:ℝ)+2)≤(4/ep 1)*((n:ℝ)+2)^(1/4:ℝ):=by
   have h:=lu (x:=((n:ℝ)+2)^(1/4:ℝ)/ep 1) (by positivity)
   rw [ld (rf hX _).ne' (eo 1).ne',
    l6 hX,lx] at h
   have hmul:(4:ℝ)*(((n:ℝ)+2)^(1/4:ℝ)/ep 1)=
    (4/ep 1)*((n:ℝ)+2)^(1/4:ℝ):=by ring
   linarith
  calc Λ (n+2)/((n:ℝ)+2)^s.re≤((4/ep 1)*((n:ℝ)+2)^(1/4:ℝ))/((n:ℝ)+2)^(3/2:ℝ):=by
        refine (dd (hΛ.trans hag) (by positivity)).trans ?_
        exact d1 (by positivity) (by positivity)
         (rl (by linarith) hs)
   _=(4/ep 1)*((n:ℝ)+2)^(-(5/4:ℝ)):=by
        rw [mul_div_assoc,←rb hX]; norm_num
 have hku:∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ))≤4:=by
  have hau:HasSum (fun n:ℕ=>
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))) 4:=by
   rw [aq]
   ·have haV:∀ N:ℕ,∑ n∈ra N,
     4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ)))=
      4*(1-((N:ℝ)+1)^(-(1/4:ℝ))):=fun N=>by
     induction N with
     | zero=>simp
     | succ N ih=>rw [sn,ih]; push_cast; ring
    simp_rw [haV]
    have hay:Te (fun N:ℕ=>((N:ℝ)+1)^(-(1/4:ℝ))) aT (𝓝 0):=
     (tp (by norm_num : (0 : ℝ)<1/4)).comp
      (tn.atTop_add te)
    simpa using (te (x:=(4:ℝ))).mul ((te (x:=(1:ℝ))).sub hay)
   ·intro n
    exact mg (by norm_num) (sub_nonneg.mpr
     (rd (by positivity) (by linarith) (by norm_num)))
  refine (ts (fun n=>?_) hgK hau.summable).trans (le_of_eq hau.tsum_eq)
  have hint:∫ x in ((n:ℝ)+1)..((n:ℝ)+2),x^(-(5/4:ℝ))=
   4*(((n:ℝ)+1)^(-(1/4:ℝ))-((n:ℝ)+2)^(-(1/4:ℝ))):=by
   rw [integral_rpow (Or.inr ⟨by norm_num,Set.notMem_uIcc_of_lt (by positivity) (by positivity)⟩)]
   ring
  rw [←hint,i2 (by linarith : (n : ℝ)+1≤(n:ℝ)+2)]
  have hc:((n+2:ℝ))^(-(5/4:ℝ))=
   ∫ _ in ic ((n:ℝ)+1) ((n:ℝ)+2),((n+2:ℝ))^(-(5/4:ℝ)):=by
   rw [setIntegral_const,sm,Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [hc]
  refine sI (integrableOn_const (by simp)) ?_ ma fun x hx=>?_
  ·exact (intervalIntegral.intervalIntegrable_rpow
    (Or.inr (Set.notMem_uIcc_of_lt (by positivity) (by positivity)))).1
  ·exact rd (by linarith [hx.1]) hx.2 (by norm_num)
 have hns:=haM.of_nonneg_of_le (fun _=>nn _) haz
 calc ‖∑' n:ℕ,LS (fun k=>(Λ k:ℂ)) s (n+2)‖≤(4/ep 1)*∑' n:ℕ,((n+2:ℝ))^(-(5/4:ℝ)):=by
       rw [←tsum_mul_left]
       exact (nt hns).trans (ts haz hns haM)
  _≤(4/ep 1)*4:=by gcongr
  _≤6:=by
       have he:(2718/1000:ℝ)<ep 1:=by linarith [en]
       rw [dm,df (eo 1)]; linarith
lemma Qaw (t:ℝ):
 ‖-de ri (-1/2+(t:ℂ)*I0)/
  ri (-1/2+(t:ℂ)*I0)‖≤
  lg (|t| /2+2)+19:=by
 let s:ℂ:=-1/2+(t:ℂ)*I0
 have hs0:s≠0:=fun h=>by have hre:=cn r7 h; simp [s] at hre
 have hs1:s≠1:=fun h=>by have hre:=cn r7 h; simp [s] at hre; norm_num at hre
 have hox:1-s≠0:=sb.mpr hs1.symm
 have htE:1-s≠1:=fun h=>hs0 (by linear_combination -h)
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have hre:=cn r7 h
  have hhB:(s/2).re=-1/4:=by simp [s]; ring
  rw [hhB,n1,n3] at hre
  have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
  rw [hm0,cz] at hre; norm_num at hre
 have hsR:∀ m:ℕ,(1-s)/2≠-(m:ℂ):=fun m h=>by
  have hre:=cn r7 h
  have hhB:((1-s)/2).re=3/4:=by simp [s]; ring
  rw [hhB,n1,n3] at hre
  linarith [ca (α:=ℝ) m]
 have ho9:xi s≠0:=QR (by simp [s]; norm_num)
 have hkK:ri s≠0:=fun h=>by
  have hGR:Ga s≠0:=by
   rw [Gd]
   exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qu hs0 hs1 hGR
  rw [h,mul_zero] at this; exact ho9 this
 have h1:=QT hs0 hs1 hGs hkK
 have h2:=QT hox htE hsR
  (rZ (by simp [s]; norm_num))
 have hio:de xi s=-de xi (1-s):=by
  have hqf:Ha (fun u:ℂ=>(1:ℂ)-u) (-1) s:=by
   simpa using (hasDerivAt_const s (1:ℂ)).fun_sub (aa s)
  have hcomp:Ha (fun u:ℂ=>xi (1-u)) (-de xi (1-s)) s:=by
   simpa [Function.comp_def] using (QaM (1-s)).hasDerivAt.comp s hqf
  rw [show (fun u:ℂ=>xi (1-u))=xi from funext Qa7] at hcomp
  exact hcomp.deriv
 have hi8:de xi s/xi s=-(de xi (1-s)/xi (1-s)):=by
  rw [hio,Qa7,neg_div]
 rw [h1,h2] at hi8
 have hnB:(1:ℂ)/s+1/(s-1)+(1/(1-s)+1/(1-s-1))=0:=by
  rw [show (1:ℂ)-s-1=-s by ring]
  field_simp [hs0,sb.mpr hs1,hox]; ring
 have heq:-de ri s/ri s=
  -l3 (p0:ℂ)+
   (dg (s/2)+dg ((1-s)/2))/2+
   de ri (1-s)/ri (1-s):=by
  linear_combination -hi8+hnB
 change ‖-de ri s/ri s‖≤_
 rw [heq]
 have hip:dg (s/2)=dg (s/2+1)-(s/2)⁻¹:=by
  linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
 have hul:‖(s/2)⁻¹‖≤4:=by
  rw [norm_inv]
  have hge:(1/4:ℝ)≤‖s/2‖:=by
   have hre:(s/2).re=-1/4:=by simp [s]; ring
   have:=a1 (s/2); rw [hre] at this; norm_num at this
   simpa [nm] using this
  exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
 have hd1:‖dg (s/2+1)‖≤lg (|t| /2+2)+9:=by
  have hre:(s/2+1).re=3/4:=by simp [s]; ring
  have him: |(s/2+1).im| = |t| /2:=by
   have:(s/2+1).im=t/2:=by simp [s]
   rw [this,abs_div,ab (by norm_num : (0 : ℝ)<2)]
  have h:=Qah (w:=s/2+1) (by linarith) (by linarith)
  rwa [him] at h
 have hd2:‖dg ((1-s)/2)‖≤lg (|t| /2+2)+9:=by
  have hre:((1-s)/2).re=3/4:=by simp [s]; ring
  have him: |((1-s)/2).im| = |t| /2:=by
   have:((1-s)/2).im=-t/2:=by simp [s]
   rw [this,neg_div,abs_neg,abs_div,ab (by norm_num : (0 : ℝ)<2)]
  have h:=Qah (w:=(1-s)/2) (by linarith) (by linarith)
  rwa [him] at h
 have hux:‖-l3 (p0:ℂ)‖≤2:=by
  rw [norm_neg,←oo ps.le,na,nr,
   af (ln (by linarith [Real.two_le_pi])),l8 ps]
  have h2:(2:ℝ)<ep 1:=by linarith [en]
  have h4:(4:ℝ)<ep 2:=by
   rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
  linarith [Real.pi_lt_four]
 have hzr:‖de ri (1-s)/ri (1-s)‖≤6:=by
  have:=Qai (s:=1-s) (by simp [s]; norm_num)
  simpa [neg_div] using this
 have hsz:‖(dg (s/2)+dg ((1-s)/2))/2‖≤
  lg (|t| /2+2)+11:=by
  rw [nm,Complex.norm_ofNat,hip]
  have ha4:=(nd (dg (s/2+1)-(s/2)⁻¹)
   (dg ((1-s)/2))).trans (add_le_add_left (nb _ _) _)
  linarith
 have ha4:=(nd (-l3 (p0:ℂ)+
  (dg (s/2)+dg ((1-s)/2))/2)
  (de ri (1-s)/ri (1-s))).trans
  (add_le_add_left (nd _ _) _)
 linarith
lemma Qas:
 Ie (fun t:ℝ=>(lg (|t| /2+2)+19)/(t^2+1/4))∧
  ∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)≤2*p0*22:=by
 have hde:Ie (fun t:ℝ=>(1:ℝ)/(t^2+1/4)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ)≠0)
  exact (h.const_mul 4).congr (Fi fun t=>by field_simp; ring)
 have hgc:∫ t:ℝ,(1:ℝ)/(t^2+1/4)=2*p0:=by
  have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) (2:ℝ)
  rw [ab (by norm_num : (0 : ℝ)<(2 : ℝ)⁻¹),integral_univ_inv_one_add_sq] at hcomp
  have hak:(fun t:ℝ=>(1:ℝ)/(t^2+1/4))=fun t:ℝ=>4*(1+(2*t)^2)⁻¹:=by
   ext t; field_simp; ring
  rw [hak,ig,hcomp,sm]; ring
 let tail:ℝ→ℝ:=fun t=>
  (Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t+
  (Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)
 have hck:Ie (fun t:ℝ=>(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t):=
  (integrable_indicator_iff me).mpr (ir (by norm_num) (by norm_num))
 have hbx:Ie tail:=hck.add hck.comp_neg
 have hia:∫ t:ℝ,tail t=2:=by
  have hJ:∫ t:ℝ,(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) t=1:=by
   rw [i3 me,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
   have h4:(4:ℝ)^(-(1/2:ℝ))=1/2:=by
    rw [rn (by norm_num),←sw,
     show s0 4=2 from by rw [show (4 : ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    norm_num
   norm_num [h4]
  have hbi:∫ t:ℝ,(Io (4:ℝ)).indicator (fun u=>u^(-(3/2:ℝ))) (-t)=1:=by
   have hcomp:=Measure.integral_comp_mul_left
    (fun u=>(Io (4:ℝ)).indicator (fun y=>y^(-(3/2:ℝ))) u) (-1:ℝ)
   simpa [hJ] using hcomp
  rw [integral_add hck hck.comp_neg,hJ,hbi]
  norm_num
 have hgF:∀ t:ℝ,
  (lg (|t| /2+2)+19)/(t^2+1/4)≤
   21*((1:ℝ)/(t^2+1/4))+2*tail t:=fun t=>by
  have hri:lg 4≤2:=by
   rw [l8 (by norm_num)]
   have h2:(2:ℝ)<ep 1:=by linarith [en]
   have h4:(4:ℝ)<ep 2:=by
    rw [show (2:ℝ)=((2:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]; nlinarith
   linarith
  by_cases ht:4< |t|
  ·have hav:lg (|t| /2+2)≤2* |t| ^(1/2:ℝ):=by
    have h1:lg (|t| /2+2)≤lg |t| :=ll (by positivity) (by linarith)
    have h2:lg |t| =2*lg (|t| ^(1/2:ℝ)):=by
     rw [l6 (by linarith)]; ring
    have h3:=lu (rf (by linarith : 0< |t|) (1/2))
    linarith
   have hkJ:tail t= |t| ^(-(3/2:ℝ)):=by
    dsimp only [tail]
    rcases lt_or_gt_of_ne (by intro h; rw [h,abs_zero] at ht; linarith:t≠0) with hbi | hJ
    ·rw [abs_of_neg hbi] at ht ⊢
     rw [Set.indicator_of_notMem (by simp; linarith),
      Set.indicator_of_mem (mo.mpr ht),ze]
    ·rw [ab hJ] at ht ⊢
     rw [Set.indicator_of_mem (mo.mpr ht),
      Set.indicator_of_notMem (by simp; linarith),add_zero]
   have hca: |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(-(3/2:ℝ)):=by
    calc |t| ^(1/2:ℝ)/(t^2+1/4)≤ |t| ^(1/2:ℝ)/ |t| ^2:=by gcongr; rw [sq_abs]; linarith
     _= |t| ^(-(3/2:ℝ)):=by
          rw [show |t| ^2= |t| ^(2:ℝ) by norm_cast,←rb (by linarith)]
          norm_num
   rw [hkJ]
   calc (lg (|t| /2+2)+19)/(t^2+1/4)≤(2* |t| ^(1/2:ℝ)+21)/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4))+2*(|t| ^(1/2:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2* |t| ^(-(3/2:ℝ)):=by gcongr
  ·push Not at ht
   have hkg:0≤tail t:=
    add_nonneg (Set.indicator_nonneg (fun u hu=>rp (by linarith [hu.out]) _) _)
     (Set.indicator_nonneg (fun u hu=>rp (by linarith [hu.out]) _) _)
   have hav:lg (|t| /2+2)≤2:=
    (ll (by positivity) (by linarith)).trans hri
   calc (lg (|t| /2+2)+19)/(t^2+1/4)≤21/(t^2+1/4):=by gcongr; linarith
    _=21*((1:ℝ)/(t^2+1/4)):=by ring
    _≤21*((1:ℝ)/(t^2+1/4))+2*tail t:=by linarith
 have haP:=(hde.const_mul 21).add (hbx.const_mul 2)
 have hbu:Ie (fun t:ℝ=>(lg (|t| /2+2)+19)/(t^2+1/4)):=
  haP.mono'
   (((Continuous.log (by fun_prop) fun t=>by positivity).add ct).div
    (by fun_prop) (fun t=>by positivity)).aestronglyMeasurable
   (Fi fun t=>by
    rw [nf (dn
     (by linarith [ln (by linarith [ao t]:(1:ℝ)≤ |t| /2+2)])
     (by positivity))]
    exact hgF t)
 refine ⟨hbu,?_⟩
 calc ∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)≤∫ t:ℝ,(21*((1:ℝ)/(t^2+1/4))+2*tail t):=
       integral_mono hbu haP hgF
  _=21*(2*p0)+2*2:=by
       rw [integral_add (hde.const_mul 21) (hbx.const_mul 2),
        ig,ig,hgc,hia]
  _≤2*p0*22:=by linarith [Real.two_le_pi]
private lemma Qap {ρ:ℂ} (hre:ρ.re=1/2) {a:ℝ}
 (him: |ρ.im-a| ≤1/2):
 ρ∈cd (2+(a:ℂ)*I0) (8/5):=by
 rw [md,d3]
 have hsq:‖ρ-(2+(a:ℂ)*I0)‖^2≤(8/5:ℝ)^2:=by
  rw [←nS,nq]
  have hr:(ρ-(2+(a:ℂ)*I0)).re=-3/2:=by simp [hre]; ring
  have hi:(ρ-(2+(a:ℂ)*I0)).im=ρ.im-a:=by simp
  rw [hr,hi]
  have h1:(ρ.im-a)^2≤(1/2:ℝ)^2:=by
   rw [←sq_abs]; exact sq_le_sq' (by linarith [ao (ρ.im-a)]) him
  nlinarith
 exact (sq_le_sq₀ (nn _) (by norm_num)).mp hsq
lemma Qbr (hRH:Ri):
 ∃ C:ℝ,1≤C∧∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C*lg (|a| +10):=by
 let C₀:ℝ:=∑ ρ∈(Qc 0 9).toFinset,(Qa ρ:ℝ)
 refine ⟨max 200 (C₀+1),lr (by norm_num) (le_max_left _ _),fun a F hF=>?_⟩
 have hbL:(1:ℝ)≤lg (|a| +10):=by
  rw [Real.le_log_iff_exp_le (by linarith [ao a])]; linarith [el,ao a]
 by_cases ha:6≤ |a|
 ·let B₁:=(Qc (2+((a-1/2:ℝ):ℂ)*I0) (8/5)).toFinset
  let B₂:=(Qc (2+(a:ℂ)*I0) (8/5)).toFinset
  let B₃:=(Qc (2+((a+1/2:ℝ):ℂ)*I0) (8/5)).toFinset
  have hE:F.filter (fun ρ=>0<Qa ρ)⊆B₁∪B₂∪B₃:=fun ρ hρ=>by
   rcases mm.mp hρ with ⟨hρF,hJ⟩
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hJ)
   have him:=al.mp (hF ρ hρF)
   by_cases h1:ρ.im≤a-1/2
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mF _).mpr
     ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩))
   ·by_cases h2:ρ.im≤a+1/2
    ·exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mF _).mpr
      ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩))
    ·exact Finset.mem_union_right _ ((mF _).mpr
      ⟨Qap hre (al.mpr ⟨by linarith,by linarith⟩),hJ⟩)
  have haG:∀ A B:Finset ℂ,
   ∑ ρ∈A∪B,(Qa ρ:ℝ)≤(∑ ρ∈A,(Qa ρ:ℝ))+∑ ρ∈B,(Qa ρ:ℝ):=fun A B=>by
   rw [←Finset.sum_union_inter]
   linarith [Finset.sum_nonneg (s:=A∩B) fun ρ _=>ca (α:=ℝ) (Qa ρ)]
  have huQ:lg (20*(|a| +6))≤3*lg (|a| +10):=by
   have h1:lg (20*(|a| +6))=lg 20+lg (|a| +6):=
    l5 (by norm_num) (by linarith)
   have h20:lg 20≤2*lg (|a| +10):=by
    rw [show (2:ℝ)*lg (|a| +10)=lg ((|a| +10)^(2:ℕ)) by
     rw [l4]; norm_num]
    exact ll (by norm_num) (by nlinarith [ao a])
   have h6:lg (|a| +6)≤lg (|a| +10):=ll (by linarith) (by linarith)
   linarith
  have hB:∀ b:ℝ, |b-a| ≤1/2→
   ∑ ρ∈(Qc (2+(b:ℂ)*I0) (8/5)).toFinset,
    (Qa ρ:ℝ)≤60*lg (|a| +10):=fun b hb=>by
   have hb5:5≤ |b| :=by
    have:=abs_sub_abs_le_abs_sub a b; rw [abs_sub_comm] at this; linarith
   have hba: |b| ≤ |a| +1:=by
    have:=abs_sub_abs_le_abs_sub b a; linarith
   refine (Qcx hRH hb5).trans ?_
   have:=ll (by positivity) (by linarith : 20*(|b| +5)≤20*(|a| +6))
   linarith
  have hgU:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine s5 (fi _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
   simp [this]
  have hB1:=hB (a-1/2) (by norm_num)
  have hB2:=hB a (by norm_num)
  have hB3:=hB (a+1/2) (by norm_num)
  have hce:∑ ρ∈F,(Qa ρ:ℝ)≤180*lg (|a| +10):=by
   rw [hgU]
   have hoI:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤
    ∑ ρ∈B₁∪B₂∪B₃,(Qa ρ:ℝ):=
    sf hE fun _ _ _=>ca (α:=ℝ) _
   have hh8:=haG (B₁∪B₂) B₃
   have hu3:=haG B₁ B₂
   linarith
  exact hce.trans (ml ((by norm_num : (180 : ℝ)≤200).trans (le_max_left _ _))
   (by linarith))
 ·push Not at ha
  have hE:F.filter (fun ρ=>0<Qa ρ)⊆(Qc 0 9).toFinset:=fun ρ hρ=>by
   rcases mm.mp hρ with ⟨hρF,hJ⟩
   have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp hJ)
   have him: |ρ.im| ≤7:=by
    have h1:=abs_sub_abs_le_abs_sub ρ.im a
    have h2:=hF ρ hρF
    linarith
   rw [mF]
   refine ⟨?_,hJ⟩
   rw [md,ds]
   have hb6:=n4 ρ
   rw [hre,ab (by norm_num : (0 : ℝ)<1/2)] at hb6
   linarith
  have hgU:∑ ρ∈F,(Qa ρ:ℝ)=∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ):=by
   symm; refine s5 (fi _ _) fun ρ _ hnot=>?_
   have:Qa ρ=0:=by by_contra h; exact hnot (mm.mpr ⟨‹_›,po h⟩)
   simp [this]
  rw [hgU]
  have hle:∑ ρ∈F.filter (fun ρ=>0<Qa ρ),(Qa ρ:ℝ)≤C₀:=
   sf hE fun _ _ _=>ca (α:=ℝ) _
  have hu9:0≤C₀:=Finset.sum_nonneg fun _ _=>ca _
  have hqa:C₀≤ max 200 (C₀+1):=lr (by linarith) (le_max_right _ _)
  nlinarith
private lemma Qb4 (hRH:Ri) {C₀:ℝ} (hC₀:1≤C₀)
 (hen:∀ (a:ℝ) (F:Finset ℂ),(∀ ρ∈F, |ρ.im-a| ≤1)→
  ∑ ρ∈F,(Qa ρ:ℝ)≤C₀*lg (|a| +10))
 {k:ℕ} (hk:10≤k):
 ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
  ∀ ρ:ℂ,xi ρ=0→1/(4*C₀*lg ((k:ℝ)+12))≤ |T-ρ.im| :=by
 have hmr:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 let S:Finset ℂ:=(Qc 0 ((k:ℝ)+5)).toFinset.filter
  (fun ρ=>(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1)
 have hur:(S.card:ℝ)≤C₀*lg ((k:ℝ)+11):=by
  have hjP:(S.card:ℝ)≤∑ ρ∈S,(Qa ρ:ℝ):=by
   rw [show (S.card:ℝ)=∑ _ρ∈S,(1:ℝ) by simp]
   exact ss fun ρ hρ=>by
    exact_mod_cast ((mF _).mp (mm.mp hρ).1).2
  refine hjP.trans ((hen ((k:ℝ)+1/2) S fun ρ hρ=>?_).trans ?_)
  ·have hm:=(mm.mp hρ).2; exact al.mpr ⟨by linarith,by linarith⟩
  ·rw [ab (by linarith)]; exact mf
    (ll (by linarith) (by linarith)) (by linarith)
 let M:ℕ:=S.card
 have hq6:∃ j∈ra (M+1),∀ ρ∈S,
  ¬((k:ℝ)+(j:ℝ)/((M:ℝ)+1)≤ρ.im∧ρ.im<(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)):=by
  by_contra hoB; push Not at hoB
  choose f hfS hfI using hoB
  let g:ℕ→ℂ:=fun j=>if h:j∈ra (M+1) then f j h else 0
  have hinj:Set.InjOn g (ra (M+1):Set ℕ):=fun i hi j hj heq=>by
   have hi':i∈ra (M+1):=m3.mp hi
   have hj':j∈ra (M+1):=m3.mp hj
   have hi1:=hfI i hi'
   have hj1:=hfI j hj'
   simp only [g,dif_pos hi',dif_pos hj'] at heq
   rw [heq] at hi1
   have hY:(0:ℝ)<(M:ℝ)+1:=by positivity
   have h1:(i:ℝ)<(j:ℝ)+1:=(div_lt_div_iff_of_pos_right hY).mp (by linarith [hi1.1,hj1.2])
   have h2:(j:ℝ)<(i:ℝ)+1:=(div_lt_div_iff_of_pos_right hY).mp (by linarith [hj1.1,hi1.2])
   have h1':i<j+1:=by exact_mod_cast h1
   have h2':j< i+1:=by exact_mod_cast h2
   omega
  have hlt:=Finset.card_le_card_of_injOn g
   (fun i hi=>by simp only [g,dif_pos (m3.mp hi)]; exact hfS i (m3.mp hi)) hinj
  rw [Finset.card_range] at hlt; omega
 obtain ⟨j,hqh,hj7⟩:=hq6
 have hlV:j<M+1:=mr.mp hqh
 let T:ℝ:=(k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1)
 have haU:(0:ℝ)<(M:ℝ)+1:=by positivity
 have hdV:(k:ℝ)≤T:=by
  dsimp [T]; linarith [dn (by positivity : (0 : ℝ)≤(j : ℝ)+1/2) haU.le]
 have hdW:T≤(k:ℝ)+1:=by
  dsimp [T]
  have hsI:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hlV
  have:((j:ℝ)+1/2)/((M:ℝ)+1)≤1:=(div_le_one haU).mpr (by linarith)
  linarith
 have hbL:(1:ℝ)≤lg ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [el]
 have hoG:2*((M:ℝ)+1)≤4*C₀*lg ((k:ℝ)+12):=by
  have hsh:lg ((k:ℝ)+11)≤lg ((k:ℝ)+12):=
   ll (by linarith) (by linarith)
  dsimp [M]; nlinarith
 refine ⟨T,hdV,hdW,fun ρ hρ=>(od (by positivity) hoG).trans ?_⟩
 have hre:ρ.re=1/2:=Qo hRH hρ
 by_cases hiY:(k:ℝ)≤ρ.im∧ρ.im≤(k:ℝ)+1
 ·have hρS:ρ∈S:=mm.mpr ⟨(mF _).mpr ⟨by
   rw [md,ds]
   have:=n4 ρ
   rw [hre,ab (by norm_num : (0 : ℝ)<1/2),af (by linarith)] at this
   linarith,(Qk ρ).mpr hρ⟩,hiY⟩
  have hnot:=hj7 ρ hρS
  by_cases hlt:ρ.im<(k:ℝ)+(j:ℝ)/((M:ℝ)+1)
  ·have hd:((j:ℝ)+1/2)/((M:ℝ)+1)-(j:ℝ)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haU.ne']; ring
   exact (show 1/(2*((M:ℝ)+1))≤T-ρ.im by dsimp [T]; linarith).trans (le_abs_self _)
  ·push Not at hlt
   have hge:(k:ℝ)+((j:ℝ)+1)/((M:ℝ)+1)≤ρ.im:=by
    by_contra h; push Not at h; exact hnot ⟨hlt,h⟩
   have hd:((j:ℝ)+1)/((M:ℝ)+1)-((j:ℝ)+1/2)/((M:ℝ)+1)=
    1/(2*((M:ℝ)+1)):=by field_simp [haU.ne']; ring
   rw [abs_sub_comm]
   exact (show 1/(2*((M:ℝ)+1))≤ρ.im-T by dsimp [T]; linarith).trans (le_abs_self _)
 ·have hTk:1/(2*((M:ℝ)+1))≤T-(k:ℝ):=by
   dsimp [T]; rw [add_sub_cancel_left,show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by
    field_simp [haU.ne']]
   exact dd (by linarith [ca (α:=ℝ) j]) haU.le
  have hsr:1/(2*((M:ℝ)+1))≤((k:ℝ)+1)-T:=by
   dsimp [T]
   have hsI:(j:ℝ)+1≤(M:ℝ)+1:=by exact_mod_cast hlV
   rw [show ((k:ℝ)+1)-((k:ℝ)+((j:ℝ)+1/2)/((M:ℝ)+1))=
    (((M:ℝ)+1)-((j:ℝ)+1/2))/((M:ℝ)+1) by field_simp [haU.ne']; ring,
    show 1/(2*((M:ℝ)+1))=(1/2)/((M:ℝ)+1) by field_simp [haU.ne']]
   exact dd (by linarith) haU.le
  by_cases hlt:ρ.im<(k:ℝ)
  ·exact (hTk.trans (by linarith)).trans (le_abs_self _)
  ·push Not at hlt
   have hgt:(k:ℝ)+1<ρ.im:=by by_contra h; push Not at h; exact hiY ⟨hlt,h⟩
   rw [abs_sub_comm]; exact (hsr.trans (by linarith)).trans (le_abs_self _)
private lemma QbZ (hRH:Ri):
 ∃ C:ℝ,0<C∧∀ k:ℕ,10≤k→
  ∃ T:ℝ,(k:ℝ)≤T∧T≤(k:ℝ)+1∧
   (∀ ρ:ℂ,xi ρ=0→T≠ρ.im)∧
   ∀ σ∈I1 (-1/2:ℝ) 2,
    ‖-de ri ((σ:ℂ)+(T:ℂ)*I0)/
     ri ((σ:ℂ)+(T:ℂ)*I0)‖≤
     C*(lg ((k:ℝ)+12))^2:=by
 obtain ⟨C₀,hC₀,hen⟩:=Qbr hRH
 have hqx:Su (fun m:ℕ=>((m:ℝ)^(-(3/2:ℝ)))):=by
  refine (sv.mpr (by norm_num : (1 : ℝ)<3/2)).congr fun m=>?_
  rw [rn (ca m)]
 let Cp:ℝ:=∑' m:ℕ,((m:ℝ)^(-(3/2:ℝ)))
 have huW:0≤Cp:=tsum_nonneg fun m=>rp (ca m) _
 refine ⟨10*C₀^2+20*C₀*Cp+30,by positivity,fun k hk=>?_⟩
 have hmr:(10:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 obtain ⟨T,hdV,hdW,hjN⟩:=Qb4 hRH hC₀ hen hk
 have hbL:(1:ℝ)≤lg ((k:ℝ)+12):=by
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith [el]
 refine ⟨T,hdV,hdW,fun ρ hρ hEq=>?_,fun σ hσ=>?_⟩
 ·have hg:=hjN ρ hρ
  rw [hEq,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*lg ((k:ℝ)+12)) by positivity]
 let s:ℂ:=(σ:ℂ)+(T:ℂ)*I0
 let s₂:ℂ:=(2:ℂ)+(T:ℂ)*I0
 have hlU:xi s≠0:=fun h=>by
  have hg:=hjN s h; have:s.im=T:=by simp [s]
  rw [this,sub_self,abs_zero] at hg
  linarith [show (0:ℝ)<1/(4*C₀*lg ((k:ℝ)+12)) by positivity]
 have hpc:xi s₂≠0:=Qbd (by simp [s₂])
 have hkb:de xi s/xi s-de xi s₂/xi s₂=
  ∑' ρ:ℂ,(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ)):=by
  rw [QaW hlU,QaW hpc,add_sub_add_left_eq_sub,
   ←(Qao s).tsum_sub (Qao s₂)]
  exact tsum_congr fun ρ=>by ring
 have hdL:∀ F:Finset ℂ,
  ∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   (10*C₀^2+20*C₀*Cp)*(lg ((k:ℝ)+12))^2:=fun F=>by
  let F0:=F.filter (fun ρ=> |ρ.im-T| ≤1)
  let F1:=F.filter (fun ρ=>1< |ρ.im-T|)
  have hsp:∑ ρ∈F,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=
   (∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖)+
   ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
   rw [←sg F (fun ρ=> |ρ.im-T| ≤1)]
   congr 2; ext ρ; simp [F1]
  rw [hsp]
  have hF0:∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   10*C₀^2*(lg ((k:ℝ)+12))^2:=by
   calc ∑ ρ∈F0,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤∑ ρ∈F0,(Qa ρ:ℝ)*(5*C₀*lg ((k:ℝ)+12)):=ss fun ρ _=>by
         by_cases hm:Qa ρ=0
         ·simp [hm]
         ·have hzero:=(Qk ρ).mp (po hm)
          have hre:=Qo hRH hzero
          have hns:1/(4*C₀*lg ((k:ℝ)+12))≤‖s-ρ‖:=
           (hjN ρ hzero).trans ((by simp [s] : (s-ρ).im=T-ρ.im)▸ai _)
          have hvU:(3/2:ℝ)≤‖s₂-ρ‖:=by
           have hha:(s₂-ρ).re=3/2:=by simp [s₂,hre]; ring
           exact hha▸Complex.re_le_norm (s₂-ρ)
          rw [n0,nC]
          refine mf ((nb _ _).trans ?_) (ca _)
          have h1:‖(1:ℂ)/(s-ρ)‖≤4*C₀*lg ((k:ℝ)+12):=by
           rw [nm,norm_one]; simpa using od (by positivity) hns
          have h2:‖(1:ℂ)/(s₂-ρ)‖≤1:=by
           rw [nm,norm_one]; exact div_le_one_of_le₀ (by linarith) (by linarith)
          nlinarith
    _=(∑ ρ∈F0,(Qa ρ:ℝ))*(5*C₀*lg ((k:ℝ)+12)):=by rw [Finset.sum_mul]
    _≤(C₀*lg (|T| +10))*(5*C₀*lg ((k:ℝ)+12)):=by
         gcongr; exact hen T F0 fun ρ hρ=>(mm.mp hρ).2
    _≤(C₀*lg ((k:ℝ)+12))*(5*C₀*lg ((k:ℝ)+12)):=by
         rw [ab (by linarith)]
         refine ml (mf
          (ll (by linarith) (by linarith)) (by linarith)) (by positivity)
    _≤10*C₀^2*(lg ((k:ℝ)+12))^2:=by nlinarith [sq_nonneg (lg ((k:ℝ)+12))]
  have hF1:∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
   20*C₀*Cp*(lg ((k:ℝ)+12))^2:=by
   obtain ⟨N,hN⟩:∃ N:ℕ,∀ ρ∈F1,⌊|ρ.im-T|⌋₊<N:=by
    by_cases hne:F1.Nonempty
    ·exact ⟨F1.sup' hne (fun ρ=>⌊|ρ.im-T|⌋₊)+1,
      fun ρ hρ=>Nat.lt_succ_of_le (Finset.le_sup' (f:=fun ρ=>⌊|ρ.im-T|⌋₊) hρ)⟩
    ·rw [np] at hne; exact ⟨1,by simp [hne]⟩
   have haV:F1=(Finset.Ico 1 N).biUnion (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=by
    ext ρ; simp only [Finset.mem_biUnion,Finset.mem_Ico,mm]
    exact ⟨fun h=>⟨⌊|ρ.im-T|⌋₊,⟨Nat.le_floor (by exact_mod_cast (mm.mp h).2.le),hN ρ h⟩,h,rfl⟩,
     fun ⟨_,_,h,_⟩=>h⟩
   have hbf:Set.PairwiseDisjoint (Finset.Ico 1 N:Set ℕ)
    (fun m=>F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)):=fun m₁ _ m₂ _ hne=>by
    rw [Function.onFun,Finset.disjoint_left]
    intro ρ h1 h2; exact hne ((mm.mp h1).2.symm.trans (mm.mp h2).2)
   have hju:∀ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
    (5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=fun ρ hρ=>by
    have hgt:1< |ρ.im-T| :=(mm.mp hρ).2
    have hr8:s-ρ≠0:=fun h=>by
     have him:=cn Complex.im h; simp [s] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have hpb:s₂-ρ≠0:=fun h=>by
     have him:=cn Complex.im h; simp [s₂] at him
     have:ρ.im=T:=by linarith
     rw [this,sub_self,abs_zero] at hgt; linarith
    have haj:1/(s-ρ)-1/(s₂-ρ)=(2-(σ:ℂ))/((s-ρ)*(s₂-ρ)):=by
     field_simp [hr8,hpb]; dsimp [s,s₂]; ring
    rw [haj,n0,nm,n0,nC]
    have haI:‖(2:ℂ)-(σ:ℂ)‖≤5/2:=by
     rw [show (2:ℂ)-(σ:ℂ)=((2-σ:ℝ):ℂ) by push_cast; ring,
      na,nr,af (by linarith [hσ.2])]; linarith [hσ.1]
    have hd1: |ρ.im-T| ≤‖s-ρ‖:=by
     have:=ai (s-ρ); rw [show (s-ρ).im=-(ρ.im-T) by simp [s],abs_neg] at this; exact this
    have hd2: |ρ.im-T| ≤‖s₂-ρ‖:=by
     have:=ai (s₂-ρ); rw [show (s₂-ρ).im=-(ρ.im-T) by simp [s₂],abs_neg] at this; exact this
    have hah:(ρ.im-T)^2≤‖s-ρ‖*‖s₂-ρ‖:=by
     rw [←sq_abs,sq]; exact m2 hd1 hd2 (by linarith) (nn _)
    have hc5:0<(ρ.im-T)^2:=by rw [←sq_abs]; exact sq_pos_of_pos (by linarith)
    calc (Qa ρ:ℝ)*(‖(2:ℂ)-(σ:ℂ)‖/(‖s-ρ‖*‖s₂-ρ‖))≤(Qa ρ:ℝ)*((5/2:ℝ)/(ρ.im-T)^2):=by
          refine mf (div_le_div₀ (by norm_num) haI hc5 hah)
           (ca _)
     _=(5/2:ℝ)*(Qa ρ:ℝ)/(ρ.im-T)^2:=by ring
   have hkI:∀ m∈Finset.Ico 1 N,
    ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
     ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖≤
     20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=fun m hm=>by
    have hm1:1≤ m:=(Finset.mem_Ico.mp hm).1
    have haQ:(0:ℝ)<(m:ℝ):=cp.mpr hm1
    have ho4:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm1
    let A:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧0≤ρ.im-T)
    let B:=F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m∧ρ.im-T<0)
    have hAB:F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m)=A∪B:=by
     ext ρ; simp only [A,B,Finset.mem_union,mm]
     exact ⟨fun ⟨h1,h2⟩=>by rcases le_or_gt 0 (ρ.im-T) with h | h<;>tauto,
      fun h=>by rcases h with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩<;>exact ⟨h1,h2⟩⟩
    have hmf:Disjoint A B:=Finset.disjoint_left.mpr fun ρ hA hB=>by
     linarith [(mm.mp hA).2.2,(mm.mp hB).2.2]
    have hA:=hen (T+(m:ℝ)+1/2) A fun ρ hρ=>by
     have ⟨hfl,hnn⟩:=(mm.mp hρ).2
     have h1:(m:ℝ)≤ρ.im-T:=by
      have:=fl (ao (ρ.im-T)); rwa [hfl,af hnn] at this
     have h2:ρ.im-T<(m:ℝ)+1:=by
      have:=la |ρ.im-T|; rwa [hfl,af hnn] at this
     exact al.mpr ⟨by linarith,by linarith⟩
    have hB:=hen (T-(m:ℝ)-1/2) B fun ρ hρ=>by
     have ⟨hfl,hbi⟩:=(mm.mp hρ).2
     have h1:(m:ℝ)≤-(ρ.im-T):=by
      have:=fl (ao (ρ.im-T)); rwa [hfl,abs_of_neg hbi] at this
     have h2:-(ρ.im-T)<(m:ℝ)+1:=by
      have:=la |ρ.im-T|; rwa [hfl,abs_of_neg hbi] at this
     exact al.mpr ⟨by linarith,by linarith⟩
    have hiH:lg ((k:ℝ)+(m:ℝ)+12)≤4*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     have h1:lg ((k:ℝ)+(m:ℝ)+12)≤lg ((k:ℝ)+12)+lg ((m:ℝ)+1):=by
      rw [←l5 (by linarith) (by linarith)]
      exact ll (by linarith) (by nlinarith)
     have h2:lg ((m:ℝ)+1)≤2*(m:ℝ)^(1/2:ℝ):=by
      have ha:=ll (by linarith) (by linarith : (m : ℝ)+1≤2*(m:ℝ))
      have hb:lg (2*(m:ℝ))=lg 2+2*lg ((m:ℝ)^(1/2:ℝ)):=by
       rw [l5 (by norm_num) haQ.ne',l6 haQ]; ring
      have hc:=lu (rf haQ (1/2))
      have hd:lg 2≤1:=by
       rw [l8 (by norm_num)]; linarith [en]
      linarith
     have hs1:(1:ℝ)≤(m:ℝ)^(1/2:ℝ):=Real.one_le_rpow ho4 (by norm_num)
     nlinarith
    have hue:∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ)≤
     8*C₀*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ):=by
     rw [hAB,Finset.sum_union hmf]
     have h1: |T+(m:ℝ)+1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      rw [ab (by linarith)]; linarith
     have h2: |T-(m:ℝ)-1/2| +10≤(k:ℝ)+(m:ℝ)+12:=by
      have: |T-(m:ℝ)-1/2| ≤T+(m:ℝ)+1/2:=by
       rw [al]; constructor<;>linarith
      linarith
     have hl1:=ll (by linarith [ao (T+(m:ℝ)+1/2)]) h1
     have hl2:=ll (by linarith [ao (T-(m:ℝ)-1/2)]) h2
     nlinarith
    calc ∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
          ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖
     ≤∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(5/2:ℝ)*(Qa ρ:ℝ)/(m:ℝ)^2:=
          ss fun ρ hρ=>(hju ρ (mm.mp hρ).1).trans (by
           have hfl:⌊|ρ.im-T|⌋₊=m:=(mm.mp hρ).2
           have hsM:(m:ℝ)≤ |ρ.im-T| :=hfl▸fl (ao _)
           have hsq:(m:ℝ)^2≤(ρ.im-T)^2:=by
            rw [←sq_abs (ρ.im-T)]
            exact sq_le_sq' (by linarith) hsM
           exact d1 (by positivity) (by positivity) hsq)
     _=(5/2:ℝ)*(∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),(Qa ρ:ℝ))/(m:ℝ)^2:=by
          rw [Finset.mul_sum,Finset.sum_div]
     _≤(5/2:ℝ)*(8*C₀*lg ((k:ℝ)+12)*(m:ℝ)^(1/2:ℝ))/(m:ℝ)^2:=by
          gcongr
     _=20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=by
          rw [show (m:ℝ)^2=(m:ℝ)^(2:ℝ) by norm_cast]
          have hpow:(m:ℝ)^(1/2:ℝ)/(m:ℝ)^(2:ℝ)=(m:ℝ)^(-(3/2:ℝ)):=by
           rw [←rb haQ]; norm_num
          rw [←hpow]; ring
   calc ∑ ρ∈F1,‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖=∑ m∈Finset.Ico 1 N,∑ ρ∈F1.filter (fun ρ=>⌊|ρ.im-T|⌋₊=m),
         ‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖:=by
         conv_lhs=>rw [haV]
         exact Finset.sum_biUnion hbf
    _≤∑ m∈Finset.Ico 1 N,20*C₀*lg ((k:ℝ)+12)*((m:ℝ)^(-(3/2:ℝ))):=
         ss hkI
    _=20*C₀*lg ((k:ℝ)+12)*∑ m∈Finset.Ico 1 N,((m:ℝ)^(-(3/2:ℝ))):=by
         rw [Finset.mul_sum]
    _≤20*C₀*lg ((k:ℝ)+12)*Cp:=by
         refine mf (hqx.sum_le_tsum _ fun m _=>
          rp (ca m) _) (by positivity)
    _≤20*C₀*Cp*(lg ((k:ℝ)+12))^2:=by
         have hpf:lg ((k:ℝ)+12)≤(lg ((k:ℝ)+12))^2:=by nlinarith
         have hqr:0≤20*C₀*Cp:=by positivity
         calc 20*C₀*lg ((k:ℝ)+12)*Cp=20*C₀*Cp*lg ((k:ℝ)+12):=by ring
          _≤20*C₀*Cp*(lg ((k:ℝ)+12))^2:=
               mf hpf hqr
  linarith
 have hbX:Su (fun ρ:ℂ=>‖(Qa ρ:ℂ)*(1/(s-ρ)-1/(s₂-ρ))‖):=
  summable_of_sum_le (fun _=>nn _) hdL
 have hqE:‖de xi s/xi s-de xi s₂/xi s₂‖≤
  (10*C₀^2+20*C₀*Cp)*(lg ((k:ℝ)+12))^2:=by
  rw [hkb]
  exact (nt hbX).trans (hbX.tsum_le_of_sum_le hdL)
 have hs0:s≠0:=fun h=>by have:=cn Complex.im h; simp [s] at this; linarith
 have hs1:s≠1:=fun h=>by have:=cn Complex.im h; simp [s] at this; linarith
 have htw:s₂≠0:=fun h=>by have:=cn Complex.im h; simp [s₂] at this; linarith
 have hto:s₂≠1:=fun h=>by have:=cn Complex.im h; simp [s₂] at this; linarith
 have hGs:∀ m:ℕ,s/2≠-(m:ℂ):=fun m h=>by
  have:=cn Complex.im h; simp [s] at this; linarith
 have htr:∀ m:ℕ,s₂/2≠-(m:ℂ):=fun m h=>by
  have:=cn Complex.im h; simp [s₂] at this; linarith
 have hkK:ri s≠0:=fun h=>by
  have hGR:Ga s≠0:=by
   rw [Gd]
   exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
    (Complex.Gamma_ne_zero hGs)
  have:=Qu hs0 hs1 hGR
  rw [h,mul_zero] at this; exact hlU this
 have hcm:-de ri s/ri s=
  -(de xi s/xi s-de xi s₂/xi s₂)+(-de ri s₂/ri s₂)+
   (1/s+1/(s-1)-1/s₂-1/(s₂-1))+
   (dg (s/2)-dg (s₂/2))/2:=by
  have h1:=QT hs0 hs1 hGs hkK
  have h2:=QT htw hto htr (rZ (by simp [s₂]))
  rw [neg_div,neg_div]
  linear_combination h1-h2
 have hdb:∀ w:ℂ,w.im=T→‖(1:ℂ)/w‖≤1:=fun w hw=>by
  rw [nm,norm_one]
  exact div_le_one_of_le₀ (by have:=ai w; rw [hw,ab (by linarith)] at this; linarith) (nn _)
 have hv7:‖1/s+1/(s-1)-1/s₂-1/(s₂-1)‖≤4:=by
  have h1:=hdb s (by simp [s])
  have h2:=hdb (s-1) (by simp [s])
  have h3:=hdb s₂ (by simp [s₂])
  have h4:=hdb (s₂-1) (by simp [s₂])
  have ht1:=nb (1/s+1/(s-1)-1/s₂) (1/(s₂-1))
  have ht2:=nb (1/s+1/(s-1)) (1/s₂)
  have ht3:=nd (1/s) (1/(s-1))
  linarith
 have hsz:‖(dg (s/2)-dg (s₂/2))/2‖≤
  lg ((k:ℝ)+12)+10:=by
  have haH:dg (s/2)=dg (s/2+1)-(s/2)⁻¹:=by
   linear_combination -(Complex.digamma_apply_add_one (s/2) hGs)
  have huK:‖(s/2)⁻¹‖≤1:=by
   rw [norm_inv]
   exact inv_le_one_of_one_le₀ (by
    have:=ai (s/2)
    rw [show (s/2).im=T/2 by simp [s],ab (by linarith)] at this; linarith)
  have hv0:‖dg (s/2+1)‖≤lg (T/2+2)+9:=by
   have him: |(s/2+1).im| =T/2:=by
    rw [show (s/2+1).im=T/2 by simp [s],ab (by linarith)]
   have h:=Qah (w:=s/2+1) (by simp [s]; linarith [hσ.1])
    (by simp [s]; linarith [hσ.2])
   rwa [him] at h
  have hvn:‖dg (s₂/2)‖≤lg (T/2+2)+9:=by
   have him: |(s₂/2).im| =T/2:=by
    rw [show (s₂/2).im=T/2 by simp [s₂],ab (by linarith)]
   have h:=Qah (w:=s₂/2) (by simp [s₂]; norm_num) (by simp [s₂])
   rwa [him] at h
  have hvB:=ll (by linarith) (by linarith : T/2+2≤(k:ℝ)+12)
  rw [nm,Complex.norm_ofNat,haH]
  have ht:=(nb (dg (s/2+1)-(s/2)⁻¹) (dg (s₂/2))).trans
   (add_le_add_left (nb _ _) _)
  linarith
 have huL:=Qai (s:=s₂) (by simp [s₂]; norm_num)
 change ‖-de ri s/ri s‖≤_
 rw [hcm]
 have ht1:=nd (-(de xi s/xi s-de xi s₂/xi s₂)+
  (-de ri s₂/ri s₂)+(1/s+1/(s-1)-1/s₂-1/(s₂-1)))
  ((dg (s/2)-dg (s₂/2))/2)
 have ht2:=nd (-(de xi s/xi s-de xi s₂/xi s₂)+
  (-de ri s₂/ri s₂)) (1/s+1/(s-1)-1/s₂-1/(s₂-1))
 have ht3:=nd (-(de xi s/xi s-de xi s₂/xi s₂)) (-de ri s₂/ri s₂)
 rw [norm_neg] at ht3
 nlinarith [sq_nonneg (lg ((k:ℝ)+12))]
private noncomputable def Qr (f:ℂ→ℂ) (a b c d:ℝ):ℂ:=
 (∫ x:ℝ in a..b,f ((x:ℂ)+(c:ℂ)*I0))-
 (∫ x:ℝ in a..b,f ((x:ℂ)+(d:ℂ)*I0))+
 I0*(∫ y:ℝ in c..d,f ((b:ℂ)+(y:ℂ)*I0))-
 I0*(∫ y:ℝ in c..d,f ((a:ℂ)+(y:ℂ)*I0))
private lemma QaR {f:ℂ→ℂ} {a b c d:ℝ}
 (hf:Di ℂ f (uc a b×ℂ uc c d)):
 Qr f a b c d=0:=by
 have h:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
  ((a:ℂ)+(c:ℂ)*I0) ((b:ℂ)+(d:ℂ)*I0) (by simpa using hf)
 simpa [Qr,sm] using h
private lemma Qcm {a b c d:ℝ} {p:ℂ}
 (hre:p.re∈I2 a b) (him:p.im∈I2 c d):
 Qr (fun s:ℂ=>1/(s-p)) a b c d=2*p0*I0:=by
 let u₁:ℝ:=a-p.re
 let u₂:ℝ:=b-p.re
 let v₁:ℝ:=c-p.im
 let v₂:ℝ:=d-p.im
 have hu₁:u₁<0:=sub_neg.mpr hre.1
 have hu₂:0<u₂:=sub_pos.mpr hre.2
 have hv₁:v₁<0:=sub_neg.mpr him.1
 have hv₂:0<v₂:=sub_pos.mpr him.2
 have haH:Qr (fun s:ℂ=>1/(s-p)) a b c d=
  Qr (fun s:ℂ=>1/s) u₁ u₂ v₁ v₂:=by
  have hp:p=(p.re:ℂ)+(p.im:ℂ)*I0:=(Complex.re_add_im p).symm
  have h1:∀ (y:ℝ),∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(y:ℂ)*I0-p)=
   ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*I0):=fun y=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun x:ℝ=>(1:ℂ)/((x:ℂ)+((y-p.im:ℝ):ℂ)*I0)) p.re]
   refine i0 fun x _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  have h2:∀ (x:ℝ),∫ y:ℝ in c..d,(1:ℂ)/((x:ℂ)+(y:ℂ)*I0-p)=
   ∫ y:ℝ in v₁..v₂,(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*I0):=fun x=>by
   rw [←intervalIntegral.integral_comp_sub_right
    (fun y:ℝ=>(1:ℂ)/(((x-p.re:ℝ):ℂ)+(y:ℂ)*I0)) p.im]
   refine i0 fun y _=>?_
   congr 1; conv_lhs=>rw [hp]
   push_cast; ring
  simp only [Qr,h1,h2]
  rfl
 rw [haH,Qr]
 have hji:∀ (v:ℝ),v≠0→
  ∫ x:ℝ in u₁..u₂,(1:ℂ)/((x:ℂ)+(v:ℂ)*I0)=
   l3 ((u₂:ℂ)+(v:ℂ)*I0)-l3 ((u₁:ℂ)+(v:ℂ)*I0):=by
  intro v hv
  refine il
   (f:=fun x:ℝ=>l3 ((x:ℂ)+(v:ℂ)*I0)) (fun x _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>(t:ℂ)+(v:ℂ)*I0) 1 x:=by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((v:ℂ)*I0)
   have hbH:((x:ℂ)+(v:ℂ)*I0)∈Complex.slitPlane:=Or.inr (by simp [hv])
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x haL
   simpa [Function.comp_def,oe] using hag
  ·exact (Continuous.continuousOn (by
    refine ct.div (by fun_prop) fun x h=>hv ?_
    have:=cn Complex.im h; simp at this; exact this)).intervalIntegrable
 have hnW:I0*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₂:ℂ)+(y:ℂ)*I0)=
  l3 ((u₂:ℂ)+(v₂:ℂ)*I0)-l3 ((u₂:ℂ)+(v₁:ℂ)*I0):=by
  rw [←i1]
  refine il
   (f:=fun y:ℝ=>l3 ((u₂:ℂ)+(y:ℂ)*I0)) (fun y _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>(u₂:ℂ)+(t:ℂ)*I0) I0 y:=by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I0).const_add (u₂:ℂ)
   have hbH:((u₂:ℂ)+(y:ℂ)*I0)∈Complex.slitPlane:=Oi (by simp [hu₂])
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haL
   simpa [Function.comp_def,mul_one_div,mc] using hag
  ·exact (Continuous.continuousOn (ct.mul (ct.div (by fun_prop) fun y h=>by
    have:=cn r7 h; simp at this; linarith))).intervalIntegrable
 have hqF:I0*∫ y:ℝ in v₁..v₂,(1:ℂ)/((u₁:ℂ)+(y:ℂ)*I0)=
  l3 (-((u₁:ℂ)+(v₂:ℂ)*I0))-l3 (-((u₁:ℂ)+(v₁:ℂ)*I0)):=by
  rw [←i1]
  refine il
   (f:=fun y:ℝ=>l3 (-((u₁:ℂ)+(y:ℂ)*I0))) (fun y _=>?_) ?_
  ·have haL:Ha (fun t:ℝ=>-((u₁:ℂ)+(t:ℂ)*I0)) (-I0) y:=by
    simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const I0).const_add (u₁:ℂ)).fun_neg
   have hbH:-((u₁:ℂ)+(y:ℂ)*I0)∈Complex.slitPlane:=Oi (by simp; linarith)
   have hag:=((Complex.hasDerivAt_log hbH).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y haL
   exact hag.congr_deriv (by
    change (-I0)•(-(↑u₁+↑y*I0))⁻¹=_
    rw [sm,inv_neg,neg_mul_neg,oe])
  ·exact (Continuous.continuousOn (ct.mul (ct.div (by fun_prop) fun y h=>by
    have:=cn r7 h; simp at this; linarith))).intervalIntegrable
 rw [hji v₁ hv₁.ne,hji v₂ hv₂.ne',hnW,hqF]
 have hf9:∀ w:ℂ,0<w.im→ l3 w-l3 (-w)=p0*I0:=by
  intro w hw
  rw [l3,l3,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  push_cast; ring
 have hf6:∀ w:ℂ,w.im<0→ l3 w-l3 (-w)=-(p0*I0):=by
  intro w hw
  rw [l3,l3,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hw]
  push_cast; ring
 have h1:=hf9 ((u₁:ℂ)+(v₂:ℂ)*I0) (by simp [hv₂])
 have h2:=hf6 ((u₁:ℂ)+(v₁:ℂ)*I0) (by simp [hv₁])
 linear_combination h1-h2
private lemma QaC {f:ℂ→ℂ} {a b c d:ℝ}
 (hab:a<b) (hcd:c<d) (P:Finset ℂ) (res:ℂ→ℂ)
 (hP:∀ p∈P,p.re∈I2 a b∧p.im∈I2 c d)
 (haj:Di ℂ f ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)))
 (hfB:∀ p∈P,∃ L:ℂ,Te (fun s:ℂ=>f s-res p/(s-p)) (𝓝[≠] p) (𝓝 L)):
 Qr f a b c d=2*p0*I0*∑ p∈P,res p:=by
 let g:ℂ→ℂ:=fun s=>f s-∑ p∈P,res p/(s-p)
 have hqp:∀ p∈P,∃ L:ℂ,Te g (𝓝[≠] p) (𝓝 L):=by
  intro p hp
  obtain ⟨L₀,hL₀⟩:=hfB p hp
  let other:ℂ→ℂ:=fun s=>∑ q∈P.erase p,res q/(s-q)
  have haq:ContinuousAt other p:=
   (DifferentiableAt.fun_sum fun q hq=>
    (dr _).div (di.sub_const q)
     (sb.mpr (Finset.ne_of_mem_erase hq).symm)).continuousAt
  refine ⟨L₀-other p,?_⟩
  refine (hL₀.sub (haq.tendsto.mono_left nh)).congr' ?_
  filter_upwards [sh] with s _
  dsimp only [g,other]
  rw [←Finset.add_sum_erase _ _ hp]
  ring
 let g_ext:ℂ→ℂ:=fun s=>if s∈P then limUnder (𝓝[≠] s) g else g s
 have hdh:Di ℂ g ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)):=by
  refine haj.sub ?_
  refine DifferentiableOn.fun_sum fun p hp=>?_
  refine (differentiableOn_const _).div (dO.sub_const p) fun s hs h0=>?_
  exact hs.2 (m3.mpr (s3.mp h0▸hp))
 have hqD:Di ℂ g_ext (I1 a b×ℂ I1 c d):=by
  intro s hs
  by_cases hsP:s∈P
  ·obtain ⟨L,hL⟩:=hqp s hsP
   have hqI:IsOpen ((I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ)):=
    (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet _).isClosed
   have hoY:s∈(I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ):=
    ⟨hP s hsP,by simp⟩
   have hlJ:(I2 a b×ℂ I2 c d) \ ((P.erase s:Finset ℂ):Set ℂ)∈𝓝 s:=
    hqI.mem_nhds hoY
   have hf5:∀ᶠ u in 𝓝[≠] s,Df ℂ g_ext u:=by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlJ] with u hu hne
    have hes:u∉P:=fun h=>hu.2 (m3.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    have hiv:u∈(I2 a b×ℂ I2 c d) \ (P:Set ℂ):=⟨hu.1,hes⟩
    have hiZ:IsOpen ((I2 a b×ℂ I2 c d) \ (P:Set ℂ)):=
     (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (Finset.finite_toSet P).isClosed
    have hE:(I2 a b×ℂ I2 c d) \ (P:Set ℂ)⊆(I1 a b×ℂ I1 c d) \ (P:Set ℂ):=
     fun z hz=>⟨⟨Set.Ioo_subset_Icc_self hz.1.1,Set.Ioo_subset_Icc_self hz.1.2⟩,hz.2⟩
    have hgd:Df ℂ g u:=
     (hdh.mono hE).differentiableAt (hiZ.mem_nhds hiv)
    refine hgd.congr_of_eventuallyEq ?_
    filter_upwards [hiZ.mem_nhds hiv] with v hv
    simp [g_ext,show v∉P from hv.2]
   have hej:ContinuousAt g_ext s:=by
    rw [continuousAt_iff_punctured_nhds]
    have hco:g_ext s=L:=by simp [g_ext,hsP,hL.limUnder_eq]
    rw [hco]
    refine hL.congr' ?_
    filter_upwards [nh hlJ,sh] with u hu hne
    have hes:u∉P:=fun h=>hu.2 (m3.mpr (Finset.mem_erase.mpr ⟨hne,h⟩))
    simp [g_ext,hes]
   exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hf5 hej).differentiableAt.differentiableWithinAt
  ·have hf1:IsOpen ((P:Set ℂ)ᶜ):=(Finset.finite_toSet P).isClosed.isOpen_compl
   have hdD:(P:Set ℂ)ᶜ∈𝓝 s:=hf1.mem_nhds hsP
   have hev:g_ext=ᶠ[𝓝 s] g:=by
    filter_upwards [hdD] with u hu
    simp [g_ext,show u∉P from hu]
   have hlG:DifferentiableWithinAt ℂ g (I1 a b×ℂ I1 c d) s:=
    (hdh s ⟨hs,hsP⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ hdD)
   exact hlG.congr_of_eventuallyEq (nh hev) (by simp [g_ext,hsP])
 have hzero:Qr g_ext a b c d=0:=by
  refine QaR ?_
  rwa [uI hab.le,uI hcd.le]
 have hbs:∀ s:ℂ,(s.re=a∨s.re=b∨s.im=c∨s.im=d)→s∉P:=fun s hs hry=>by
  have ⟨hr,hi⟩:=hP s hry
  rcases hs with h | h | h | h<;>linarith [hr.1,hr.2,hi.1,hi.2]
 have hgm:Qr g a b c d=0:=by
  rw [←hzero]
  simp only [Qr]
  have h1:∀ y:ℝ,(y=c∨y=d)→
   ∫ x:ℝ in a..b,g ((x:ℂ)+(y:ℂ)*I0)=
    ∫ x:ℝ in a..b,g_ext ((x:ℂ)+(y:ℂ)*I0):=fun y hy=>
   i0 fun x _=>by
    have hnot:(x:ℂ)+(y:ℂ)*I0∉P:=hbs _ (by rcases hy with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  have h2:∀ x:ℝ,(x=a∨x=b)→
   ∫ y:ℝ in c..d,g ((x:ℂ)+(y:ℂ)*I0)=
    ∫ y:ℝ in c..d,g_ext ((x:ℂ)+(y:ℂ)*I0):=fun x hx=>
   i0 fun y _=>by
    have hnot:(x:ℂ)+(y:ℂ)*I0∉P:=hbs _ (by rcases hx with rfl | rfl<;>simp)
    simp [g_ext,hnot]
  rw [h1 c (Oi rfl),h1 d (Or.inr rfl),h2 b (Or.inr rfl),h2 a (Oi rfl)]
 have hgr:Co f ((I1 a b×ℂ I1 c d) \ (P:Set ℂ)):=haj.continuousOn
 have hgu:∀ y:ℝ,(y=c∨y=d)→
  Co (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I0)) (uc a b):=fun y hy=>by
  rw [uI hab.le]
  refine hgr.comp (by fun_prop) fun x hx=>⟨⟨by simpa using hx,?_⟩,
   hbs _ (by rcases hy with rfl | rfl<;>simp)⟩
  rcases hy with rfl | rfl<;>simp [hcd.le]
 have hgy:∀ x:ℝ,(x=a∨x=b)→
  Co (fun y:ℝ=>f ((x:ℂ)+(y:ℂ)*I0)) (uc c d):=fun x hx=>by
  rw [uI hcd.le]
  refine hgr.comp (by fun_prop) fun y hy=>⟨⟨?_,by simpa using hy⟩,
   hbs _ (by rcases hx with rfl | rfl<;>simp)⟩
  rcases hx with rfl | rfl<;>simp [hab.le]
 have heO:∀ p∈P,∀ y:ℝ,(y=c∨y=d)→
  Co (fun x:ℝ=>res p/(((x:ℂ)+(y:ℂ)*I0)-p)) (uc a b):=fun p hp y hy=>
  (ct.div (by fun_prop) fun x h=>by
   exact hbs _ (by rcases hy with rfl | rfl<;>simp) (s3.mp h▸hp)).continuousOn
 have heH:∀ p∈P,∀ x:ℝ,(x=a∨x=b)→
  Co (fun y:ℝ=>res p/(((x:ℂ)+(y:ℂ)*I0)-p)) (uc c d):=fun p hp x hx=>
  (ct.div (by fun_prop) fun y h=>by
   exact hbs _ (by rcases hx with rfl | rfl<;>simp) (s3.mp h▸hp)).continuousOn
 have haL:Qr g a b c d=
  Qr f a b c d-∑ p∈P,res p*Qr (fun s=>1/(s-p)) a b c d:=by
  have had:∀ (u v:ℝ) (γ:ℝ→ℂ),
   It (fun t=>f (γ t)) Me u v→
   (∀ p∈P,It (fun t=>res p/(γ t-p)) Me u v)→
   ∫ t:ℝ in u..v,g (γ t)=
    (∫ t:ℝ in u..v,f (γ t))-∑ p∈P,res p*∫ t:ℝ in u..v,(1:ℂ)/(γ t-p):=by
   intro u v γ hf_int hfh
   dsimp only [g]
   have hdk:It (fun t=>∑ p∈P,res p/(γ t-p)) Me u v:=
    ⟨(IntervalIntegrable.sum P hfh).1.congr_fun (fun _ _=>by simp) ma,
     (IntervalIntegrable.sum P hfh).2.congr_fun (fun _ _=>by simp) ma⟩
   rw [i6 hf_int hdk,intervalIntegral.integral_finsetSum hfh]
   congr 1; refine su rfl fun p _=>?_
   rw [←i1]; exact i0 fun _ _=>by ring
  have hb1:=had a b (fun x=>(x:ℂ)+(c:ℂ)*I0)
   (hgu c (Oi rfl)).intervalIntegrable (fun p hp=>(heO p hp c (Oi rfl)).intervalIntegrable)
  have hb2:=had a b (fun x=>(x:ℂ)+(d:ℂ)*I0)
   (hgu d (Or.inr rfl)).intervalIntegrable (fun p hp=>(heO p hp d (Or.inr rfl)).intervalIntegrable)
  have hv1:=had c d (fun y=>(b:ℂ)+(y:ℂ)*I0)
   (hgy b (Or.inr rfl)).intervalIntegrable (fun p hp=>(heH p hp b (Or.inr rfl)).intervalIntegrable)
  have hv2:=had c d (fun y=>(a:ℂ)+(y:ℂ)*I0)
   (hgy a (Oi rfl)).intervalIntegrable (fun p hp=>(heH p hp a (Oi rfl)).intervalIntegrable)
  have hjq:∑ p∈P,res p*Qr (fun s=>1/(s-p)) a b c d=
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(c:ℂ)*I0-p))-
   (∑ p∈P,res p*∫ x:ℝ in a..b,(1:ℂ)/((x:ℂ)+(d:ℂ)*I0-p))+
   I0*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((b:ℂ)+(y:ℂ)*I0-p))-
   I0*(∑ p∈P,res p*∫ y:ℝ in c..d,(1:ℂ)/((a:ℂ)+(y:ℂ)*I0-p)):=by
   simp only [Qr,mul_sub,mul_add,s8,sj,Finset.mul_sum]
   congr 1; congr 1
   ·congr 1; funext p; ring
   ·exact su rfl fun _ _=>by ring
  rw [hjq]
  simp only [Qr,hb1,hb2,hv1,hv2]
  ring
 rw [haL,s3] at hgm
 rw [hgm,Finset.mul_sum]
 refine su rfl fun p hp=>?_
 rw [Qcm (hP p hp).1 (hP p hp).2,mc]
private lemma QZ {α:ℝ} (hα:0<α):
 Ie (fun t:ℝ=>(1:ℝ)/(α^2+t^2))∧
  ∫ t:ℝ,(1:ℝ)/(α^2+t^2)=p0/α:=by
 have hint:Ie (fun t:ℝ=>(1:ℝ)/(α^2+t^2)):=by
  have h:=integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hα.ne')
  exact (h.const_mul (α^2)⁻¹).congr (Fi fun t=>by field_simp [hα.ne'])
 refine ⟨hint,?_⟩
 have hcomp:=Measure.integral_comp_mul_left (fun u:ℝ=>(1+u^2)⁻¹) α⁻¹
 rw [inv_inv,ab hα,integral_univ_inv_one_add_sq,sm] at hcomp
 have heq:(fun t:ℝ=>(1:ℝ)/(α^2+t^2))=fun t:ℝ=>(α^2)⁻¹*(1+(α⁻¹*t)^2)⁻¹:=by
  ext t; field_simp [hα.ne']
 rw [heq,ig,hcomp]
 field_simp [hα.ne']
private lemma Qcf {y:ℝ} (hy:0<y):
 (1/(2*p0:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
   (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  ((max (y-1) 0:ℝ):ℂ):=by
 let φ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s*(s+1))
 have hφ_int:∀ σ:ℝ,σ≠0→σ≠-1→
  Ie (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0))∧
  ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*I0)‖≤
   y^(σ+1)*p0/min |σ| |σ+1| :=fun σ hσ0 hσ1=>by
  let α:ℝ:=min |σ| |σ+1|
  have hα:0<α:=lt_min (abs_pos.mpr hσ0) (abs_pos.mpr (by intro h; apply hσ1; linarith))
  have hb6:∀ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*I0)‖≤y^(σ+1)*(1/(α^2+t^2)):=fun t=>by
   dsimp only [φ]
   rw [nm,n0,nc hy]
   have hre:((σ:ℂ)+(t:ℂ)*I0+1).re=σ+1:=by simp
   rw [hre,mul_one_div]
   refine d1 (rp hy.le _) (by positivity) ?_
   have h1:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*I0‖^2:=by
    rw [←nS,nq]
    have hr:((σ:ℂ)+(t:ℂ)*I0).re=σ:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*I0).im=t:=by simp
    rw [hr,hi]
    have:α^2≤σ^2:=by
     rw [←sq_abs σ]; exact sq_le_sq' (by linarith [ao σ]) (min_le_left _ _)
    nlinarith
   have h2:α^2+t^2≤‖(σ:ℂ)+(t:ℂ)*I0+1‖^2:=by
    rw [←nS,nq]
    have hr:((σ:ℂ)+(t:ℂ)*I0+1).re=σ+1:=by simp
    have hi:((σ:ℂ)+(t:ℂ)*I0+1).im=t:=by simp
    rw [hr,hi]
    have:α^2≤(σ+1)^2:=by
     rw [←sq_abs (σ+1)]; exact sq_le_sq' (by linarith [ao (σ+1)]) (min_le_right _ _)
    nlinarith
   have hsq:(α^2+t^2)^2≤
    (‖(σ:ℂ)+(t:ℂ)*I0‖*‖(σ:ℂ)+(t:ℂ)*I0+1‖)^2:=by
    rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _)
   exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have haq:Cn (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0)):=by
   refine Continuous.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hy]))
    (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this; exact hσ0 this
   ·have:=cn r7 h2; simp at this; exact hσ1 (by linarith)
  have haP:=(QZ hα).1.const_mul (y^(σ+1))
  have hint_φ:Ie (fun t:ℝ=>φ ((σ:ℂ)+(t:ℂ)*I0)):=
   haP.mono' haq.aestronglyMeasurable (Fi hb6)
  refine ⟨hint_φ,?_⟩
  calc ‖∫ t:ℝ,φ ((σ:ℂ)+(t:ℂ)*I0)‖≤∫ t:ℝ,‖φ ((σ:ℂ)+(t:ℂ)*I0)‖:=ni _
   _≤∫ t:ℝ,y^(σ+1)*(1/(α^2+t^2)):=
        integral_mono hint_φ.norm haP hb6
   _=y^(σ+1)*p0/α:=by
        rw [ig,(QZ hα).2,mul_div_assoc]
 have hfY:∀ (a b:ℝ),a<b→
  Te (fun T:ℝ=>
   (∫ x:ℝ in a..b,φ ((x:ℂ)+((-T:ℝ):ℂ)*I0))-
   (∫ x:ℝ in a..b,φ ((x:ℂ)+(T:ℂ)*I0))) aT (𝓝 0):=fun a b hab=>by
  let M:ℝ:=max (y^(a+1)) (y^(b+1))
  have hd7:∀ (s:ℝ), |s| =1→Te (fun T:ℝ=>
   ∫ x:ℝ in a..b,φ ((x:ℂ)+((s*T:ℝ):ℂ)*I0)) aT (𝓝 0):=fun s hs=>by
   rw [tz]
   refine s6 (a:=fun T:ℝ=>M*(b-a)/T^2) ?_ ?_
   ·filter_upwards [ee (1:ℝ)] with T hT
    rw [nf (nn _)]
    have hbound:∀ x∈Set.uIoc a b,‖φ ((x:ℂ)+((s*T:ℝ):ℂ)*I0)‖≤M/T^2:=by
     intro x hx
     rw [uo hab.le] at hx
     dsimp only [φ]
     rw [nm,n0,nc hy]
     have hre:((x:ℂ)+((s*T:ℝ):ℂ)*I0+1).re=x+1:=by simp
     rw [hre]
     have heT:y^(x+1)≤M:=by
      by_cases hy1:1≤y
      ·exact (rl hy1 (by linarith [hx.2])).trans (le_max_right _ _)
      ·exact (Real.rpow_le_rpow_of_exponent_ge hy (le_of_not_ge hy1) (by linarith [hx.1])).trans (le_max_left _ _)
     have hd1:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0‖:=by
      have:=ai ((x:ℂ)+((s*T:ℝ):ℂ)*I0)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,au,hs,om,
       ab (by linarith : 0<T)] at this
      exact this
     have hd2:T≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0+1‖:=by
      have:=ai ((x:ℂ)+((s*T:ℝ):ℂ)*I0+1)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,Complex.one_im,
       au,hs,om,ab (by linarith : 0<T)] at this
      exact this
     have hah:T^2≤‖(x:ℂ)+((s*T:ℝ):ℂ)*I0‖*
      ‖(x:ℂ)+((s*T:ℝ):ℂ)*I0+1‖:=by
      rw [sq]; exact m2 hd1 hd2 (by linarith) (nn _)
     exact div_le_div₀ (by positivity) heT (by positivity) hah
    have hni:=n5 hbound
    rw [ab (sub_pos.mpr hab)] at hni
    refine hni.trans (le_of_eq (by ring))
   ·have hay:Te (fun T:ℝ=>(T:ℝ)^2) aT aT:=
     tendsto_pow_atTop (by norm_num)
    simpa using te.div_atTop hay
  have hm1:=hd7 (-1) (by norm_num)
  have hp1:=hd7 1 (by norm_num)
  simpa [neg_one_mul,om] using hm1.sub hp1
 have heJ:∀ (a b:ℝ) (hab:a<b) (ha0:a≠0) (ha1:a≠-1) (hb0:b≠0) (hb1:b≠-1)
  (P:Finset ℂ) (res:ℂ→ℂ),
  (∀ p∈P,p.re∈I2 a b∧p.im=0)→
  (∀ s∈(I1 a b×ℂ Set.univ) \ (P:Set ℂ),Df ℂ φ s)→
  (∀ p∈P,∃ L:ℂ,Te (fun s=>φ s-res p/(s-p)) (𝓝[≠] p) (𝓝 L))→
  (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))-
  (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0))=
   ∑ p∈P,res p:=by
  intro a b hab ha0 ha1 hb0 hb1 P res hP haj hfB
  have hrJ:∀ T:ℝ,1≤T→
   Qr φ a b (-T) T=2*p0*I0*∑ p∈P,res p:=fun T hT=>
   QaC hab (by linarith) P res
    (fun p hp=>⟨(hP p hp).1,by rw [(hP p hp).2]; exact ⟨by linarith,by linarith⟩⟩)
    (fun s hs=>(haj s ⟨⟨hs.1.1,trivial⟩,hs.2⟩).differentiableWithinAt) hfB
  have hqt:Te (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((b:ℂ)+(t:ℂ)*I0))
   aT (𝓝 (∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))):=
   intervalIntegral_tendsto_integral (hφ_int b hb0 hb1).1 tendsto_neg_atTop_atBot tendsto_id
  have hpC:Te (fun T:ℝ=>∫ t:ℝ in (-T)..T,φ ((a:ℂ)+(t:ℂ)*I0))
   aT (𝓝 (∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0))):=
   intervalIntegral_tendsto_integral (hφ_int a ha0 ha1).1 tendsto_neg_atTop_atBot tendsto_id
  have hh9:Te (fun T:ℝ=>Qr φ a b (-T) T) aT
   (𝓝 (I0*(∫ t:ℝ,φ ((b:ℂ)+(t:ℂ)*I0))-
    I0*(∫ t:ℝ,φ ((a:ℂ)+(t:ℂ)*I0)))):=by
   have h1:=((hfY a b hab).add ((te (x:=I0)).mul hqt)).sub
    ((te (x:=I0)).mul hpC)
   simpa [Qr] using h1
  have hg4:Te (fun T:ℝ=>Qr φ a b (-T) T) aT
   (𝓝 (2*p0*I0*∑ p∈P,res p)):=
   te.congr' (by filter_upwards [ee (1 : ℝ)] with T hT; exact (hrJ T hT).symm)
  have heq:=td hh9 hg4
  have hkq:(2*p0*I0:ℂ)≠0:=by
   exact mn (mn two_ne_zero (oR.mpr ps.ne')) Complex.I_ne_zero
  have hpi:(2*p0:ℂ)≠0:=mn two_ne_zero (oR.mpr ps.ne')
  have hdi:∀ A B:ℂ,(1/(2*p0:ℂ))*A-(1/(2*p0:ℂ))*B=
   (I0*A-I0*B)/(2*p0*I0):=fun A B=>by
   field_simp [hpi,Complex.I_ne_zero]
  rw [hdi,heq,m7 _ hkq]
 have hφ_diff:∀ s:ℂ,s≠0→s≠-1→Df ℂ φ s:=fun s hs0 hs1=>
  ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
   (di.mul (di.add_const 1))
   (mn hs0 (by intro h; apply hs1; linear_combination h))
 have hmi:(1/(2*p0:ℂ))*
  ∫ t:ℝ,(y:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
   (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  (1/(2*p0:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0):=by
  congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [φ]; congr 1
  ·congr 1; ring
  ·ring
 rw [hmi]
 by_cases hy1:y≤1
 ·rw [max_eq_right (by linarith),Complex.ofReal_zero]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*p0:ℂ))*∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0)=
    (1/(2*p0:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0):=fun R hR=>by
   have h:=heJ 2 R (by linarith) (by norm_num) (by norm_num) (by linarith) (by linarith) ∅ 0
    (by simp)
    (fun s hs=>hφ_diff s (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this)
     (fun h=>by have:=hs.1.1.1; rw [h] at this; norm_num at this))
    (by simp)
   have h0:(1/(2*p0:ℂ))*(∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0))-
    (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))=0:=by simpa using h
   exact (s3.mp h0).symm
  have hbF:Te (fun R:ℝ=>(1/(2*p0:ℂ))*∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0))
   aT (𝓝 0):=by
   rw [tz]
   refine s6 (a:=fun R:ℝ=>1/(2*R)) ?_ ?_
   ·filter_upwards [ee (3:ℝ)] with R hR
    rw [nf (nn _),n0,nm,norm_one,
     show ‖(2*p0:ℂ)‖=2*p0 by
      rw [←oN,←ou,na,nr,
       ab (by positivity)]]
    have hb:=(hφ_int R (by linarith) (by linarith)).2
    have hcy:min |R| |R+1| =R:=by
     rw [ab (by linarith),ab (by linarith),min_eq_left (by linarith)]
    rw [hcy] at hb
    have heT:y^(R+1)≤1:=Real.rpow_le_one hy.le hy1 (by linarith)
    calc 1/(2*p0)*‖∫ t:ℝ,φ ((R:ℂ)+(t:ℂ)*I0)‖≤1/(2*p0)*(y^(R+1)*p0/R):=by gcongr
     _≤1/(2*p0)*(1*p0/R):=by gcongr
     _=1/(2*R):=by field_simp [ps.ne']
   ·simpa using (te (x:=(1:ℝ))).div_atTop
     (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) tendsto_id)
  exact td (te.congr' (by filter_upwards [ee (3 : ℝ)] with R hR3; exact hR R hR3)) hbF
 ·push Not at hy1
  rw [max_eq_left (by linarith)]
  let P:Finset ℂ:={0,-1}
  let res:ℂ→ℂ:=fun p=>if p=0 then (y:ℂ) else -1
  have hli:∑ p∈P,res p=((y-1:ℝ):ℂ):=by
   have hne:(0:ℂ)≠-1:=by norm_num
   simp [P,res,Finset.sum_pair hne,sub_eq_add_neg]
  have hR:∀ R:ℝ,3≤R→
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0))=
    ((y-1:ℝ):ℂ):=fun R hR=>by
   rw [←hli]
   refine heJ (-R) 2 (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) P res
    (fun p hp=>by
     rcases mi.mp hp with rfl | hp'
     ·exact ⟨⟨by simp; linarith,by simp⟩,by simp⟩
     ·rcases Finset.mem_singleton.mp hp' with rfl
      exact ⟨⟨by simp; linarith,by norm_num⟩,by simp⟩)
    (fun s hs=>hφ_diff s (fun h=>hs.2 (by simp [P,h])) (fun h=>hs.2 (by simp [P,h])))
    (fun p hp=>?_)
   rcases mi.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/(s+1)
    have hd:Df ℂ ψ 0:=
     ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
      (di.add_const 1) (by norm_num)
    refine ⟨de ψ 0,?_⟩
    have hfb:=hd.hasDerivAt.tendsto_slope_zero
    refine hfb.congr' ?_
    filter_upwards [sh] with s hs
    have hs0:s≠0:=hs
    have hψ0:ψ 0=(y:ℂ):=by simp [ψ]
    simp only [res,↓reduceIte,φ,ψ,sm,hψ0,ze]
    field_simp [hs0]; ring
   ·rw [Finset.mem_singleton.mp hp']
    let ψ:ℂ→ℂ:=fun s=>(y:ℂ)^(s+1)/s
    have hd:Df ℂ ψ (-1):=
     ((dr _).cpow (di.add_const 1) (Oi (by simp [hy]))).div
      di (by norm_num)
    refine ⟨de ψ (-1),?_⟩
    have hfb:=ak.mp hd.hasDerivAt
    refine hfb.congr' ?_
    filter_upwards [sh] with s hs
    have hs1:s-(-1)≠0:=sb.mpr hs
    have hψ1:ψ (-1)=-1:=by simp [ψ]
    simp only [res,(by norm_num : (-1 : ℂ)≠0),↓reduceIte,φ,ψ,slope_def_field,hψ1]
    have heh:s+1≠0:=by simpa [sub_neg_eq_add] using hs1
    field_simp [hs1,heh]
    ring
  have hbF:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)) aT (𝓝 0):=by
   rw [tz]
   refine s6 (a:=fun R:ℝ=>1/(2*(R-1))) ?_ ?_
   ·filter_upwards [ee (3:ℝ)] with R hR
    rw [nf (nn _),n0,nm,norm_one,
     show ‖(2*p0:ℂ)‖=2*p0 by
      rw [←oN,←ou,na,nr,
       ab (by positivity)]]
    have hb:=(hφ_int (-R) (by linarith) (by linarith)).2
    have hcy:min |-R| |-R+1| =R-1:=by
     rw [abs_neg,ab (by linarith),abs_of_neg (by linarith),min_eq_right (by linarith)]
     ring
    rw [hcy] at hb
    have heT:y^(-R+1)≤1:=r9 hy1.le (by linarith)
    calc 1/(2*p0)*‖∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)‖≤1/(2*p0)*(y^(-R+1)*p0/(R-1)):=by gcongr
     _≤1/(2*p0)*(1*p0/(R-1)):=
          mf (dd (ml heT ps.le) (by linarith)) (by positivity)
     _=1/(2*(R-1)):=by field_simp [ps.ne']
   ·have hay:Te (fun R:ℝ=>2*(R-1)) aT aT:=
     Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) (tendsto_id.atTop_add te)
    simpa using (te (x:=(1:ℝ))).div_atTop hay
  have hjE:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)))
   aT (𝓝 ((1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-0)):=
   (te (x:=(1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0)))).sub hbF
  have hop:Te (fun R:ℝ=>
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ ((2:ℂ)+(t:ℂ)*I0))-
   (1/(2*p0:ℂ))*(∫ t:ℝ,φ (((-R:ℝ):ℂ)+(t:ℂ)*I0)))
   aT (𝓝 ((y-1:ℝ):ℂ)):=
   te.congr' (by filter_upwards [ee (3 : ℝ)] with R hR3; exact (hR R hR3).symm)
  simpa using td hjE hop
private lemma Qdb {x:ℝ} (hx:0≤x):
 Qp x=∑ n∈Ic 1 ⌊x⌋₊,Λ n*(x-(n:ℝ)):=by
 have hmI:∀ u∈I1 (0:ℝ) x,
  Qb u=∑ n∈Ic 1 ⌊x⌋₊,(if (n:ℝ)≤u then Λ n else 0):=fun u hu=>by
  unfold Qb
  have hE:Ic 1 ⌊u⌋₊⊆Ic 1 ⌊x⌋₊:=
   Ib (fo hu.2)
  rw [←s5 hE]
  ·refine su rfl fun n hn=>?_
   rw [if_pos ((Nat.le_floor_iff hu.1).mp (mI.mp hn).2)]
  ·intro n hn hnot
   rw [mI] at hn hnot
   have hgt:¬(n:ℝ)≤u:=fun h=>hnot ⟨hn.1,(Nat.le_floor_iff hu.1).mpr h⟩
   rw [ie hgt]
 have hdv:∀ n∈Ic 1 ⌊x⌋₊,
  It (fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0) Me 0 x:=fun n _=>by
  rw [i8 hx]
  have har:MeasurableSet {u:ℝ | (n:ℝ)≤u}:=measurableSet_Ici
  have hbr:(fun u:ℝ=>if (n:ℝ)≤u then Λ n else 0)=
   {u:ℝ | (n:ℝ)≤u}.indicator (fun _=>Λ n):=by ext u; simp [ia]
  rw [hbr]
  exact (integrableOn_const (by simp)).indicator har
 have hkT:∀ n∈Ic 1 ⌊x⌋₊,
  ∫ u:ℝ in (0:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=fun n hn=>by
  have hh5:(n:ℝ)≤x:=(Nat.le_floor_iff hx).mp (mI.mp hn).2
  have hhM:(0:ℝ)≤(n:ℝ):=ca n
  rw [←ij
   ((hdv n hn).mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hhM hh5)))
   ((hdv n hn).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hhM hh5)))]
  have h1:∫ u:ℝ in (0:ℝ)..(n:ℝ),(if (n:ℝ)≤u then Λ n else 0)=0:=by
   rw [i2 hhM,integral_Ioc_eq_integral_Ioo]
   refine setIntegral_eq_zero_of_forall_eq_zero fun u hu=>ie (not_le_of_gt hu.2)
  have h2:∫ u:ℝ in (n:ℝ)..x,(if (n:ℝ)≤u then Λ n else 0)=Λ n*(x-(n:ℝ)):=by
   rw [i0 fun u hu=>
    if_pos (by rw [uI hh5] at hu; exact hu.1),
    i4,sm,mc]
  rw [h1,ze,h2]
 unfold Qp
 rw [i0 fun u hu=>hmI u (by rwa [uI hx] at hu),
  intervalIntegral.integral_finsetSum hdv]
 exact su rfl hkT
private lemma QcN {x:ℝ} (hx:1≤x):
 (Qp x:ℂ)=
  (1/(2*p0:ℂ))*
   ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
    ri ((2:ℂ)+(t:ℂ)*I0))*
    (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
    (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0)):=by
 have hx0:0<x:=by linarith
 let K:ℝ→ℂ:=fun t=>(x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
  (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))
 let F:ℕ→ℝ→ℂ:=fun n t=>LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n*K t
 have hgG:∀ t:ℝ,‖K t‖≤x^3*(1/(4+t^2)):=fun t=>by
  dsimp only [K]
  rw [nm,n0,nc hx0]
  have hre:((3:ℂ)+(t:ℂ)*I0).re=3:=by simp
  rw [hre,Real.rpow_ofNat,mul_one_div]
  refine d1 (by positivity) (by positivity) ?_
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have h2:4+t^2≤‖(3:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have hsq:(4+t^2)^2≤
   (‖(2:ℂ)+(t:ℂ)*I0‖*‖(3:ℂ)+(t:ℂ)*I0‖)^2:=by
   rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _)
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
 have hfd:∀ n:ℕ,Ie (F n):=fun n=>by
  have haq:Cn (F n):=by
   by_cases hn:n=0
   ·subst hn; simp [F,LS]; exact ct
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have h1:Cn (fun t:ℝ=>LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n):=by
     simp only [LS,hn,↓reduceIte]
     exact ct.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hX]))
      fun t=>cw.mpr (Oi (Nat.cast_ne_zero.mpr hn))
    have h2:Cn K:=by
     refine Continuous.div (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))
      (by fun_prop) fun t h=>?_
     rcases mul_eq_zero.mp h with ha | hb
     ·have:=cn r7 ha; simp at this
     ·have:=cn r7 hb; simp at this
    exact h1.mul h2
  have hbound:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]
   rw [n0]
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have htn:‖LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LS,hn,↓reduceIte,nm,na,nr,
      af vo,
      ←ot,nc hX]
     simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mf (hgG t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  exact ((QZ (by norm_num : (0 : ℝ)<2)).1.congr
   (Fi fun t=>by norm_num)).const_mul _ |>.mono'
   haq.aestronglyMeasurable (Fi hbound)
 have hdk:Su (fun n:ℕ=>∫ t:ℝ,‖F n t‖):=by
  have hΛ_sum:Su (fun n:ℕ=>Λ n/(n:ℝ)^2):=by
   have h:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=2) (by norm_num)).norm
   refine h.congr fun n=>?_
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·simp only [LS,hn,↓reduceIte,nm,na,nr,
     af vo]
    rw [←ot,nc (cp.mpr (po hn))]
    simp
  refine (hΛ_sum.mul_right (x^3*(p0/2))).of_nonneg_of_le
   (fun n=>integral_nonneg fun _=>nn _) fun n=>?_
  have hhI:Ie (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QZ (by norm_num : (0 : ℝ)<2)).1.congr (Fi fun t=>by norm_num)
  have hrn:∫ t:ℝ,(1:ℝ)/(4+t^2)=p0/2:=by
   simpa [show (2:ℝ)^2=4 by norm_num] using (QZ (by norm_num : (0 : ℝ)<2)).2
  have hbound:∀ t:ℝ,‖F n t‖≤(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=fun t=>by
   dsimp only [F]; rw [n0]
   by_cases hn:n=0
   ·subst hn; simp [LS]
   ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
    have htn:‖LS (fun k=>(Λ k:ℂ)) ((2:ℂ)+(t:ℂ)*I0) n‖=Λ n/(n:ℝ)^2:=by
     simp only [LS,hn,↓reduceIte,nm,na,nr,
      af vo,
      ←ot,nc hX]; simp
    rw [htn]
    calc (Λ n/(n:ℝ)^2)*‖K t‖≤(Λ n/(n:ℝ)^2)*(x^3*(1/(4+t^2))):=
          mf (hgG t) (by positivity)
     _=(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=by ring
  calc ∫ t:ℝ,‖F n t‖≤∫ t:ℝ,(Λ n/(n:ℝ)^2*x^3)*(1/(4+t^2)):=
        integral_mono (hfd n).norm (hhI.const_mul _) hbound
   _=Λ n/(n:ℝ)^2*(x^3*(p0/2)):=by rw [ig,hrn]; ring
 have htk:=MeasureTheory.integral_tsum (fun n=>(hfd n).aestronglyMeasurable)
  (by
   have hbM:∑' n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ<⊤:=by
    have hct:∀ n:ℕ,∫⁻ t:ℝ,‖F n t‖ₑ=o0 (∫ t:ℝ,‖F n t‖):=fun n=>
     (ofReal_integral_norm_eq_lintegral_enorm (hfd n)).symm
    simp_rw [hct,←ENNReal.ofReal_tsum_of_nonneg (fun _=>integral_nonneg fun _=>nn _) hdk]
    exact ENNReal.ofReal_lt_top
   exact hbM.ne)
 have hj9:∀ t:ℝ,∑' n:ℕ,F n t=
  (-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t:=fun t=>by
  dsimp only [F]
  rw [tsum_mul_right,←LSeries,Lr (by simp)]
 have hir:∀ n:ℕ,
  (1/(2*p0:ℂ))*∫ t:ℝ,F n t=
   if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0:=fun n=>by
  by_cases hn:n=0
  ·subst hn; simp [F,LS]
  ·have hX:(0:ℝ)<(n:ℝ):=cp.mpr (po hn)
   have hFn:∀ t:ℝ,F n t=((Λ n*(n:ℝ):ℝ):ℂ)*
    (((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*I0)/
     (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))):=fun t=>by
    dsimp only [F,K]
    simp only [LS,hn,↓reduceIte,ou,ot]
    have hbG:((x/(n:ℝ):ℝ):ℂ)^((3:ℂ)+(t:ℂ)*I0)=
     (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/(n:ℂ)^((3:ℂ)+(t:ℂ)*I0):=by
     have hxc:(x:ℂ)≠0:=oR.mpr hx0.ne'
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     have hqT:((x/(n:ℝ):ℝ):ℂ)≠0:=oR.mpr (d0 hx0 hX).ne'
     rw [c2 hqT,c2 hxc,
      c2 hnc,←ot,
      ←oo (d0 hx0 hX).le,←oo hx0.le,
      ←oo hX.le,ld hx0.ne' hX.ne',
      os,sub_mul,Complex.exp_sub]
    have hpD:(n:ℂ)^((3:ℂ)+(t:ℂ)*I0)=
     (n:ℂ)*(n:ℂ)^((2:ℂ)+(t:ℂ)*I0):=by
     have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
     rw [show (3:ℂ)+(t:ℂ)*I0=1+((2:ℂ)+(t:ℂ)*I0) by ring,
      Complex.cpow_add _ _ hnc,Complex.cpow_one]
    rw [hbG,hpD]
    have hnc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
    have hnp:(n:ℂ)^((2:ℂ)+(t:ℂ)*I0)≠0:=
     cw.mpr (Oi hnc)
    field_simp [hnc,hnp]
   simp_rw [hFn]
   rw [ig,←m1,mc (1/(2*p0:ℂ)),m1,
    Qcf (d0 hx0 hX)]
   by_cases hle:n≤⌊x⌋₊
   ·have h1n:1≤n:=po hn
    have hnx:(n:ℝ)≤x:=(Nat.le_floor_iff hx0.le).mp hle
    rw [if_pos ⟨h1n,hle⟩,max_eq_left (by rw [sub_nonneg,one_le_div hX]; exact hnx)]
    push_cast; field_simp [hX.ne']
   ·rw [ie (fun h=>hle h.2)]
    have hxn:x<(n:ℝ):=by
     by_contra h; push Not at h; exact hle ((Nat.le_floor_iff hx0.le).mpr h)
    rw [max_eq_right (by rw [sub_nonpos,div_le_one hX]; exact hxn.le)]
    simp
 have hm9:(1/(2*p0:ℂ))*
  ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t=
  ∑' n:ℕ,(if 1≤n∧n≤⌊x⌋₊ then ((Λ n*(x-(n:ℝ)):ℝ):ℂ) else 0):=by
  simp_rw [←hj9]
  rw [htk,←tsum_mul_left]
  exact tsum_congr hir
 rw [Qdb hx0.le,Complex.ofReal_sum]
 have hei:∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
  ri ((2:ℂ)+(t:ℂ)*I0))*
  (x:ℂ)^((3:ℂ)+(t:ℂ)*I0)/
  (((2:ℂ)+(t:ℂ)*I0)*((3:ℂ)+(t:ℂ)*I0))=
  ∫ t:ℝ,(-de ri ((2:ℂ)+(t:ℂ)*I0)/
   ri ((2:ℂ)+(t:ℂ)*I0))*K t:=
  integral_congr_ae (Fi fun t=>by dsimp only [K]; rw [mul_div_assoc])
 rw [hei,hm9,tsum_eq_sum (s:=Ic 1 ⌊x⌋₊) fun n hn=>by
  rw [ie (by simpa [mI] using hn)]]
 exact su rfl fun n hn=>by rw [if_pos (mI.mp hn)]
noncomputable def Qs (x:ℝ):ℂ:=
 (1/(2*p0:ℂ))*
  ∫ t:ℝ,(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))
lemma Qa4 {x:ℝ} (hx:1≤x):
 ‖Qs x‖≤22*s0 x:=by
 have hx0:0<x:=by linarith
 have hfA:∀ t:ℝ,
  ‖(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))‖≤
  s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=fun t=>by
  rw [nm,n0,nc hx0]
  have hre:((1/2:ℂ)+(t:ℂ)*I0).re=1/2:=by simp
  have haN:‖(-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0)‖=t^2+1/4:=by
   have hah:(-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0)=
    -(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hah,norm_neg,na,nr,ab (by positivity)]
  rw [hre,←sw,haN]
  calc ‖-de ri (-1/2+(t:ℂ)*I0)/ri (-1/2+(t:ℂ)*I0)‖*
        s0 x/(t^2+1/4)
   ≤(lg (|t| /2+2)+19)*s0 x/(t^2+1/4):=by
        gcongr; exact Qaw t
   _=s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have haq:Cn (fun t:ℝ=>
  (-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))):=by
  have haO:∀ t:ℝ,ri (-1/2+(t:ℂ)*I0)≠0:=fun t h=>by
   have hs0:-1/2+(t:ℂ)*I0≠0:=fun h0=>by
    have:=cn r7 h0; simp at this
   have hs1:-1/2+(t:ℂ)*I0≠1:=fun h1=>by
    have:=cn r7 h1; simp at this; norm_num at this
   have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*I0)/2≠-(m:ℂ):=fun m hm=>by
    have hre:=cn r7 hm
    have:((-1/2+(t:ℂ)*I0)/2).re=-1/4:=by simp; ring
    rw [this,n1,n3] at hre
    have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
    rw [hm0,cz] at hre; norm_num at hre
   have hGR:Ga (-1/2+(t:ℂ)*I0)≠0:=by
    rw [Gd]
    exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
     (Complex.Gamma_ne_zero hGs)
   have hxi:=Qu hs0 hs1 hGR
   rw [h,mul_zero] at hxi
   exact QR (by simp; norm_num) hxi
  have ha6:Di ℂ ri {s:ℂ | s.re<0}:=
   fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
  have hkS:Cn (fun t:ℝ=>de ri (-1/2+(t:ℂ)*I0)):=
   (ha6.deriv (iO cr ct)).continuousOn.comp_continuous
    (by fun_prop) (fun t=>by simp; norm_num)
  have hcc:Cn (fun t:ℝ=>ri (-1/2+(t:ℂ)*I0)):=
   ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
  refine ((hkS.neg.div hcc haO).mul
   (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
  rcases mul_eq_zero.mp h with h1 | h2
  ·have:=cn r7 h1; simp at this
  ·have:=cn r7 h2; simp at this
 have haP:=Qas.1.const_mul (s0 x)
 have hnU:=haP.mono' haq.aestronglyMeasurable (Fi hfA)
 unfold Qs
 rw [n0,nm,norm_one,
  show ‖(2*p0:ℂ)‖=2*p0 by
   rw [←oN,←ou,na,nr,
    ab (by positivity)]]
 have hum:∫ t:ℝ,
  ‖(-de ri (-1/2+(t:ℂ)*I0)/
   ri (-1/2+(t:ℂ)*I0))*
   (x:ℂ)^((1/2:ℂ)+(t:ℂ)*I0)/
   ((-1/2+(t:ℂ)*I0)*(1/2+(t:ℂ)*I0))‖≤
  ∫ t:ℝ,s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=
  integral_mono hnU.norm haP hfA
 calc 1/(2*p0)*‖∫ t:ℝ,_‖≤1/(2*p0)*∫ t:ℝ,‖_‖:=by gcongr; exact ni _
  _≤1/(2*p0)*∫ t:ℝ,s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by
       gcongr
  _=1/(2*p0)*(s0 x*∫ t:ℝ,(lg (|t| /2+2)+19)/(t^2+1/4)):=by
       rw [ig]
  _≤1/(2*p0)*(s0 x*(2*p0*22)):=by
       gcongr; exact Qas.2
  _=22*s0 x:=by field_simp [ps.ne']
lemma Qa2 (hRH:Ri) {x:ℝ} (hx:1≤x):
 (Qp x:ℂ)=
  (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
   (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+
   Qs x:=by
 have hx0:0<x:=by linarith
 let F:ℂ→ℂ:=fun s=>
  (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))
 have hnb:∀ s:ℂ,s≠1→F (sa ℂ s)=sa ℂ (F s):=fun s hs1=>by
  have hdz:de ri (sa ℂ s)=sa ℂ (de ri s):=by
   have hcomp:∀ z:ℂ,ri z=sa ℂ (ri (sa ℂ z)):=fun z=>by
    rw [riemannZeta_conj,RingHomCompTriple.comp_apply,RingHom.id_apply]
   have hd:=(dA hs1).hasDerivAt
   have hd':Ha (fun z:ℂ=>sa ℂ (ri (sa ℂ z)))
    (sa ℂ (de ri s)) (sa ℂ s):=by
    have:=hd.conj_conj
    simpa [Function.comp_def] using this
   have hbr:(fun z:ℂ=>sa ℂ (ri (sa ℂ z)))=ri:=
    funext fun z=>(hcomp z).symm
   rw [hbr] at hd'
   exact hd'.deriv
  have hbG:(x:ℂ)^(sa ℂ s+1)=sa ℂ ((x:ℂ)^(s+1)):=by
   have hkR:(x:ℂ).arg≠p0:=by
    rw [Complex.arg_ofReal_of_nonneg hx0.le]; exact ps.ne
   have h:=Complex.conj_cpow (x:ℂ) (sa ℂ s+1) hkR
   rw [Complex.conj_ofReal,map_add,map_one,RingHomCompTriple.comp_apply,RingHom.id_apply] at h
   exact h
  dsimp only [F]
  rw [hdz,riemannZeta_conj,hbG]
  simp
 have hgW:Su (fun ρ:ℂ=>(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=by
  refine ob (Qy.mul_left (x^(3/2:ℝ))) fun ρ=>?_
  by_cases hm:Qa ρ=0
  ·simp [hm]
  ·have hre:ρ.re=1/2:=Qo hRH ((Qk ρ).mp (po hm))
   have hge:‖ρ‖≤‖ρ+1‖:=by
    have hsq:‖ρ‖^2≤‖ρ+1‖^2:=by
     rw [←nS,←nS,nq,
      nq]
     simp [hre]; nlinarith
    exact (sq_le_sq₀ (nn _) (nn _)).mp hsq
   rw [nm,n0,n0,nC,nc hx0]
   have hef:(ρ+1).re=3/2:=by simp [hre]; norm_num
   rw [hef]
   have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
   calc (Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ+1‖)≤(Qa ρ:ℝ)*x^(3/2:ℝ)/(‖ρ‖*‖ρ‖):=by gcongr
    _=x^(3/2:ℝ)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
 obtain ⟨Ch,hCh,hjQ⟩:=QbZ hRH
 choose Tseq hdV hdW hiw hkz using hjQ
 let T:ℕ→ℝ:=fun k=>if h:10≤k then Tseq k h else 10
 have hcB:∀ k:ℕ,10≤k→
  (k:ℝ)≤T k∧T k≤(k:ℝ)+1∧(∀ ρ:ℂ,xi ρ=0→T k≠ρ.im)∧
  ∀ σ∈I1 (-1/2:ℝ) 2,
   ‖-de ri ((σ:ℂ)+(T k:ℂ)*I0)/
    ri ((σ:ℂ)+(T k:ℂ)*I0)‖≤
    Ch*(lg ((k:ℝ)+12))^2:=fun k hk=>by
  simp only [T,dif_pos hk]
  exact ⟨hdV k hk,hdW k hk,hiw k hk,hkz k hk⟩
 have hnk:∀ k:ℕ,10≤k→
  Qr F (-1/2) 2 (-(T k)) (T k)=
   2*p0*I0*
    ((x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
     ∑ ρ∈(Qc 0 (T k+2)).toFinset.filter
      (fun ρ=> |ρ.im| <T k),
      (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))):=fun k hk=>by
  obtain ⟨hqe,hpg,hii,_⟩:=hcB k hk
  have huC:0<T k:=by linarith [show (10 : ℝ)≤(k:ℝ) by exact_mod_cast hk]
  let Zk:Finset ℂ:=(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  let P:Finset ℂ:=insert 0 (insert 1 Zk)
  let res:ℂ→ℂ:=fun p=>
   if p=0 then -l3 (2*p0)*(x:ℂ)
   else if p=1 then (x:ℂ)^2/2
   else -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))
  have hfK:(0:ℂ)∉Zk:=fun h=>by
   have:=((mF _).mp (mm.mp h).1).2
   rw [Qk,QaN] at this; exact one_ne_zero this
  have hfz:(1:ℂ)∉Zk:=fun h=>by
   have:=((mF _).mp (mm.mp h).1).2
   rw [Qk,Qc4] at this; exact one_ne_zero this
  have hqg:∑ p∈P,res p=
   (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
    ∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   have hpw:(0:ℂ)∉insert 1 Zk:=by simp [hfK]
   rw [s7 hpw,s7 hfz]
   have hnJ:∑ p∈Zk,res p=
    -∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
    rw [←Finset.sum_neg_distrib]
    refine su rfl fun ρ hρ=>?_
    have hρ0:ρ≠0:=fun h=>hfK (h▸hρ)
    have hρ1:ρ≠1:=fun h=>hfz (h▸hρ)
    simp only [res,ie hρ0,ie hρ1]; ring
   simp only [res,↓reduceIte,(by norm_num : (1 : ℂ)≠0),hnJ]
   ring
  rw [←hqg]
  refine QaC (by norm_num) (by linarith) P res ?_ ?_ ?_
  ·
   intro p hp
   rcases mi.mp hp with rfl | hp'
   ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
   ·rcases mi.mp hp' with rfl | hhN
    ·exact ⟨⟨by norm_num,by norm_num⟩,⟨by simp; linarith,by simp; linarith⟩⟩
    ·have hJ:=((mF _).mp (mm.mp hhN).1).2
     have hre:=Qo hRH ((Qk p).mp hJ)
     have him:=abs_lt.mp (mm.mp hhN).2
     exact ⟨⟨by linarith,by linarith⟩,him⟩
  ·
   intro s hs
   have hvF:-1/2≤ s.re∧s.re≤2:=hs.1.1
   have hrT:-(T k)≤ s.im∧s.im≤T k:=hs.1.2
   have hs0:s≠0:=fun h=>hs.2 (m3.mpr (h▸m8 0 _))
   have hs1:s≠1:=fun h=>hs.2 (m3.mpr (h▸m4 (m8 1 _)))
   have hmA:s+1≠0:=fun h=>by
    have:=cn r7 h; simp at this; linarith
   have haO:ri s≠0:=fun hz=>by
    have hjF:s.re=1/2:=hRH s hz (fun ⟨n,hn⟩=>by
     have:=cn r7 hn; simp at this; linarith [ca (α:=ℝ) n]) hs1
    have hkH:xi s=0:=(Qaq (by linarith) (by linarith)).mpr hz
    have hpB: |s.im| <T k:=by
     have hle: |s.im| ≤T k:=al.mpr hrT
     refine lt_of_le_of_ne hle fun heq=>?_
     rcases le_or_gt 0 s.im with hnn | hbi
     ·rw [af hnn] at heq; exact hii s hkH heq.symm
     ·rw [abs_of_neg hbi] at heq
      have hpy:xi (sa ℂ s)=0:=by rw [QdP,hkH,_root_.map_zero]
      exact hii (sa ℂ s) hpy (by simp; linarith)
    have hnq:s∈cd (0:ℂ) (T k+2):=by
     rw [md,ds]
     have:=n4 s
     rw [hjF,ab (by norm_num : (0 : ℝ)<1/2)] at this; linarith
    exact hs.2 (m3.mpr (m4 (m4
     (mm.mpr ⟨(mF _).mpr ⟨hnq,(Qk s).mpr hkH⟩,hpB⟩))))
   have htN:Df ℂ ri s:=dA hs1
   have hsa:Df ℂ (de ri) s:=
    (differentiableOn_riemannZeta.deriv ip).differentiableAt
     (ip.mem_nhds hs1)
   have htc:Df ℂ (fun u:ℂ=>(x:ℂ)^(u+1)) s:=
    (dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))
   exact (((hsa.neg.div htN haO).mul htc).div
    (di.mul (di.add_const 1))
    (mn hs0 hmA)).differentiableWithinAt
  ·
   intro p hp
   rcases mi.mp hp with rfl | hp'
   ·
    let ψ:ℂ→ℂ:=fun s=>(-de ri s/ri s)*(x:ℂ)^(s+1)/(s+1)
    have hd_ψ:Df ℂ ψ 0:=by
     have hz0:ri 0≠0:=by rw [riemannZeta_zero]; norm_num
     have hdz:Df ℂ (de ri) 0:=
      (differentiableOn_riemannZeta.deriv ip).differentiableAt
       (ip.mem_nhds (by norm_num))
     exact (((hdz.neg.div (dA (by norm_num)) hz0).mul
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0])))).div
      (di.add_const 1) (by norm_num))
    have hψ0:ψ 0=-l3 (2*p0)*(x:ℂ):=by
     dsimp only [ψ]
     rw [deriv_riemannZeta_zero,riemannZeta_zero,ze,Complex.cpow_one,div_one]
     ring
    refine ⟨de ψ 0,?_⟩
    refine hd_ψ.hasDerivAt.tendsto_slope_zero.congr' ?_
    filter_upwards [sh] with s hs
    have hs0:s≠0:=hs
    simp only [res,↓reduceIte,F,ψ,sm,hψ0,ze]
    field_simp [hs0]; ring
   ·rcases mi.mp hp' with rfl | hhN
    ·
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have hfO:Df ℂ w 1:=
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))).div
       (di.mul (di.add_const 1)) (by norm_num)
     have hw1:w 1=(x:ℂ)^2/2:=by
      dsimp only [w]; rw [show (1:ℂ)+1=(2:ℕ) by norm_num,Complex.cpow_natCast]; ring
     have hr5:Df ℂ (fun s=>de rm s/rm s) 1:=
      (da.deriv 1).div (da 1)
       (by simp [riemannZeta₁_one])
     refine ⟨de w 1-(de rm 1/rm 1)*w 1,?_⟩
     have h1:Te (fun s=>(w s-w 1)/(s-1)) (𝓝[≠] 1) (𝓝 (de w 1)):=
      (ak.mp hfO.hasDerivAt).congr fun s=>by simp [slope_def_field]
     have h2:Te (fun s=>(de rm s/rm s)*w s) (𝓝[≠] 1)
      (𝓝 ((de rm 1/rm 1)*w 1)):=
      (hr5.continuousAt.mul hfO.continuousAt).tendsto.mono_left nh
     refine (h1.sub h2).congr' ?_
     filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add,sh] with s hld hs
     have hs1:s-1≠0:=sb.mpr hs
     simp only [res,(by norm_num : (1 : ℂ)≠0),↓reduceIte,F] at*
     rw [show (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-de ri s/ri s)*w s by dsimp only [w]; ring,
      neg_div,hld,←hw1]
     field_simp [hs1]
     ring
    ·
     have hJ:=((mF _).mp (mm.mp hhN).1).2
     have hre:=Qo hRH ((Qk p).mp hJ)
     have hp0:p≠0:=fun h=>by rw [h] at hre; norm_num at hre
     have hp1:p≠1:=fun h=>by rw [h] at hre; norm_num at hre
     have hny:p+1≠0:=fun h=>by have:=cn r7 h; simp [hre] at this; norm_num at this
     have hb7:an ri p=(Qa p:ℕ∞):=by
      have hcj:an ri p≠⊤:=fun hfn=>by
       have heq:Set.EqOn ri 0 ({1}ᶜ:Set ℂ):=
        ay.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
         (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hp1
         (analyticOrderAt_eq_top.mp hfn)
       exact rZ (by norm_num : (1 : ℝ)≤(2 : ℂ).re) (heq (by norm_num))
      rw [Qak (by linarith) (by linarith),ENat.natCast_toNat hcj]
     obtain ⟨g,hdc,hgp,hbj⟩:=(ay p hp1).analyticOrderAt_eq_natCast.mp hb7
     let w:ℂ→ℂ:=fun s=>(x:ℂ)^(s+1)/(s*(s+1))
     have hfO:Df ℂ w p:=
      ((dr _).cpow (di.add_const 1) (Oi (by simp [hx0]))).div
       (di.mul (di.add_const 1)) (mn hp0 hny)
     have hlG:Df ℂ (fun s=>de g s/g s) p:=
      (hdc.deriv.differentiableAt).div hdc.differentiableAt hgp
     refine ⟨-(Qa p:ℂ)*de w p-(de g p/g p)*w p,?_⟩
     have h1:Te (fun s=>-(Qa p:ℂ)*((w s-w p)/(s-p))) (𝓝[≠] p)
      (𝓝 (-(Qa p:ℂ)*de w p)):=
      te.mul ((ak.mp hfO.hasDerivAt).congr fun s=>by simp [slope_def_field])
     have h2:Te (fun s=>(de g s/g s)*w s) (𝓝[≠] p)
      (𝓝 ((de g p/g p)*w p)):=
      (hlG.continuousAt.mul hfO.continuousAt).tendsto.mono_left nh
     refine (h1.sub h2).congr' ?_
     have hkE:∀ᶠ s in 𝓝 p,g s≠0:=hdc.continuousAt.eventually_ne hgp
     have hg8:∀ᶠ s in 𝓝 p,Df ℂ g s:=
      hdc.eventually_analyticAt.mono fun _ h=>h.differentiableAt
     have heE:∀ᶠ s in 𝓝 p,ri=ᶠ[𝓝 s] fun u=>(u-p)^Qa p*g u:=by
      have:=hbj.eventually_nhds
      filter_upwards [this] with s hs
      filter_upwards [hs] with u hu; simpa [sm] using hu
     filter_upwards [nh heE,nh hkE,
      nh hg8,sh] with s hsf hpU hlq hs
     have hsp:s-p≠0:=sb.mpr hs
     have hh7:de ri s/ri s=
      (Qa p:ℂ)/(s-p)+de g s/g s:=by
      rw [hsf.deriv_eq,hsf.self_of_nhds]
      dsimp only
      have hp4:Ha (fun u:ℂ=>(u-p)^Qa p)
       ((Qa p:ℂ)*(s-p)^(Qa p-1)) s:=by
       simpa using ((aa s).sub_const p).fun_pow (Qa p)
      have hpX:=hp4.fun_mul hlq.hasDerivAt
      rw [hpX.deriv]
      have haQ:1≤Qa p:=hJ
      have hgB:(s-p)^Qa p≠0:=pw _ hsp
      have hhr:(s-p)^Qa p=(s-p)^(Qa p-1)*(s-p):=by
       conv_lhs=>rw [←Nat.sub_add_cancel haQ,pow_succ]
      rw [hhr]
      have hbC:(s-p)^(Qa p-1)≠0:=pw _ hsp
      have h1:(Qa p:ℂ)*(s-p)^(Qa p-1)*g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=(Qa p:ℂ)/(s-p):=by
       rw [mul_div_mul_right _ _ hpU,mc (Qa p:ℂ),mul_div_mul_left _ _ hbC]
      have h2:(s-p)^(Qa p-1)*(s-p)*de g s/
       ((s-p)^(Qa p-1)*(s-p)*g s)=de g s/g s:=
       mul_div_mul_left _ _ (mn hbC hsp)
      rw [add_div,h1,h2]
     simp only [res,ie hp0,ie hp1,F]
     rw [show (-de ri s/ri s)*(x:ℂ)^(s+1)/(s*(s+1))=
      (-de ri s/ri s)*w s by dsimp only [w]; ring,
      show -(Qa p:ℂ)*(x:ℂ)^(p+1)/(p*(p+1))=-(Qa p:ℂ)*w p by dsimp only [w]; ring,
      neg_div,hh7]
     field_simp [hsp]
     ring
 have hhf:Te (fun k:ℕ=>
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0))-
  (∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0))) aT (𝓝 0):=by
  rw [tz]
  refine s6 (a:=fun k:ℕ=>
   5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2) ?_ ?_
  ·filter_upwards [ee 10] with k hk
   obtain ⟨hqe,hpg,_,hTb⟩:=hcB k hk
   have hbz:(0:ℝ)<(k:ℝ):=cp.mpr (by omega)
   have hd7:∀ ε:ℝ,(ε=1∨ε=-1)→
    ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖≤
     (5/2:ℝ)*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun ε hε=>by
    have hpt:∀ σ∈Set.uIoc (-1/2:ℝ) 2,
     ‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖≤
      Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=fun σ hσ=>by
     rw [uo (by norm_num)] at hσ
     have hσIcc:σ∈I1 (-1/2:ℝ) 2:=⟨hσ.1.le,hσ.2⟩
     have hbN:‖F ((σ:ℂ)+((ε*T k:ℝ):ℂ)*I0)‖=
      ‖F ((σ:ℂ)+((T k:ℝ):ℂ)*I0)‖:=by
      rcases hε with rfl | rfl
      ·simp
      ·have hc:(σ:ℂ)+(((-1)*T k:ℝ):ℂ)*I0=
        sa ℂ ((σ:ℂ)+((T k:ℝ):ℂ)*I0):=by simp
       have hbC:(σ:ℂ)+((T k:ℝ):ℂ)*I0≠1:=fun h=>by
        have:=cn Complex.im h; simp at this; linarith
       rw [hc,hnb _ hbC,Complex.norm_conj]
     rw [hbN]
     dsimp only [F]
     rw [nm,n0,n0,nc hx0]
     have hre:((σ:ℂ)+((T k:ℝ):ℂ)*I0+1).re=σ+1:=by simp
     rw [hre]
     have hqK:x^(σ+1)≤x^3:=by
      rw [←Real.rpow_ofNat]; exact rl hx (by linarith [hσIcc.2])
     have hd1:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0‖:=by
      have:=ai ((σ:ℂ)+((T k:ℝ):ℂ)*I0)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,
       ab (by linarith : 0<T k)] at this
      linarith
     have hd2:(k:ℝ)≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0+1‖:=by
      have:=ai ((σ:ℂ)+((T k:ℝ):ℂ)*I0+1)
      simp only [Complex.add_im,o2,Complex.mul_im,Complex.I_re,mul_zero,
       oa,Complex.I_im,m0,add_zero,ze,Complex.one_im,
       ab (by linarith : 0<T k)] at this
      linarith
     have hah:(k:ℝ)^2≤‖(σ:ℂ)+((T k:ℝ):ℂ)*I0‖*
      ‖(σ:ℂ)+((T k:ℝ):ℂ)*I0+1‖:=by
      rw [sq]; exact m2 hd1 hd2 hbz.le (nn _)
     exact div_le_div₀ (by positivity) (m2 (hTb σ hσIcc) hqK (by positivity) (by positivity))
      (by positivity) hah
    have hni:=n5 hpt
    rw [show |(2:ℝ)-(-1/2)| =5/2 by norm_num] at hni
    exact hni.trans (le_of_eq (by ring))
   rw [nf (nn _)]
   have h1:=hd7 (-1) (Or.inr rfl)
   have h2:=hd7 1 (Oi rfl)
   simp only [neg_one_mul,om,og] at h1 h2
   calc ‖(∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0))-
         ∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0)‖
    ≤‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+(-(T k):ℂ)*I0)‖+
         ‖∫ σ:ℝ in (-1/2:ℝ)..2,F ((σ:ℂ)+((T k):ℂ)*I0)‖:=nb _ _
    _≤_:=add_le_add h1 h2
    _=5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2:=by ring
  ·
   refine s6 (a:=fun k:ℕ=>(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ)))) ?_ ?_
   ·filter_upwards [ee 12] with k hk
    have hv4:(12:ℝ)≤(k:ℝ):=by exact_mod_cast hk
    have hav:lg ((k:ℝ)+12)≤4*(k:ℝ)^(1/2:ℝ):=by
     have h1:lg ((k:ℝ)+12)≤lg (2*(k:ℝ)):=
      ll (by linarith) (by linarith)
     have h2:lg (2*(k:ℝ))=lg 2+2*lg ((k:ℝ)^(1/2:ℝ)):=by
      rw [l5 (by norm_num) (by linarith),l6 (by linarith)]; ring
     have h3:=lu (rf (by linarith : (0 : ℝ)<(k : ℝ)) (1/2))
     have haA:lg 2≤1:=by
      rw [l8 (by norm_num)]; linarith [en]
     linarith [rp (by linarith : (0 : ℝ)≤(k : ℝ)) (1/2)]
    have hud:(lg ((k:ℝ)+12))^2≤16*(k:ℝ):=by
     have h1:(lg ((k:ℝ)+12))^2≤(4*(k:ℝ)^(1/2:ℝ))^2:=
      sq_le_sq' (by linarith [ln (by linarith : (1 : ℝ)≤(k : ℝ)+12)]) hav
     refine h1.trans (le_of_eq ?_)
     rw [mul_pow,show ((k:ℝ)^(1/2:ℝ))^2=(k:ℝ) by
      rw [←rt,←ru (by linarith)]; norm_num]
     norm_num
    rw [nf (by positivity)]
    calc 5*Ch*(lg ((k:ℝ)+12))^2*x^3/(k:ℝ)^2≤5*Ch*(16*(k:ℝ))*x^3/(k:ℝ)^2:=by gcongr
     _=(80*Ch*x^3)*((k:ℝ)^(-(1:ℝ))):=by
          rw [Real.rpow_neg_one]; field_simp [(by linarith : (k : ℝ)≠0)]; ring
   ·have hay:Te (fun k:ℕ=>((k:ℝ))^(-(1:ℝ))) aT (𝓝 0):=
     (tp zero_lt_one).comp tn
    simpa using (te (x:=80*Ch*x^3)).mul hay
 have hcx:Te T aT aT:=
  tendsto_atTop_mono' aT (by filter_upwards [ee 10] with k hk; exact (hcB k hk).1)
   tn
 have hoP:Ie (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*I0)):=by
  have haq:Cn (fun t:ℝ=>F ((2:ℂ)+(t:ℂ)*I0)):=by
   have ha6:Di ℂ ri {s:ℂ | 1<s.re}:=
    fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have hcd:Cn (fun t:ℝ=>de ri ((2:ℂ)+(t:ℂ)*I0)):=
    (ha6.deriv (iO ct cr)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp)
   have hcz:Cn (fun t:ℝ=>ri ((2:ℂ)+(t:ℂ)*I0)):=
    ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp)
   refine ((hcd.neg.div hcz fun t=>rZ (by simp)).mul
    (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this
   ·have:=cn r7 h2; simp at this; norm_num at this
  have hhI:Ie (fun t:ℝ=>(1:ℝ)/(4+t^2)):=
   (QZ (by norm_num : (0 : ℝ)<2)).1.congr (Fi fun t=>by norm_num)
  refine (hhI.const_mul (6*x^3)).mono'
   haq.aestronglyMeasurable (Fi fun t=>?_)
  dsimp only [F]
  rw [nm,n0,n0,nc hx0]
  have hre:((2:ℂ)+(t:ℂ)*I0+1).re=3:=by simp; norm_num
  rw [hre,Real.rpow_ofNat,mul_one_div]
  have h1:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have h2:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0+1‖^2:=by
   rw [←nS,nq]; simp; nlinarith
  have hah:4+t^2≤‖(2:ℂ)+(t:ℂ)*I0‖*‖(2:ℂ)+(t:ℂ)*I0+1‖:=
   (sq_le_sq₀ (by positivity) (by positivity)).mp (by rw [sq,mul_pow]; exact m2 h1 h2 (by positivity) (sq_nonneg _))
  exact div_le_div₀ (by positivity) (ml
   (Qai (by simp; norm_num)) (by positivity)) (by positivity) hah
 have hg3:Ie (fun t:ℝ=>F (-1/2+(t:ℂ)*I0)):=by
  have has:=Qas.1.const_mul (s0 x)
  have haq:Cn (fun t:ℝ=>F (-1/2+(t:ℂ)*I0)):=by
   have ha6:Di ℂ ri {s:ℂ | s.re<0}:=
    fun s hs=>(dA (fun h=>by rw [h] at hs; norm_num at hs)).differentiableWithinAt
   have haO:∀ t:ℝ,ri (-1/2+(t:ℂ)*I0)≠0:=fun t h=>by
    have hs0:-1/2+(t:ℂ)*I0≠0:=fun h0=>by have:=cn r7 h0; simp at this
    have hs1:-1/2+(t:ℂ)*I0≠1:=fun h1=>by have:=cn r7 h1; simp at this; norm_num at this
    have hGs:∀ m:ℕ,(-1/2+(t:ℂ)*I0)/2≠-(m:ℂ):=fun m hm=>by
     have hre:=cn r7 hm
     have:((-1/2+(t:ℂ)*I0)/2).re=-1/4:=by simp; ring
     rw [this,n1,n3] at hre
     have hm0:m=0:=Nat.lt_one_iff.mp (by exact_mod_cast (show (m:ℝ)<1 by linarith))
     rw [hm0,cz] at hre; norm_num at hre
    have hGR:Ga (-1/2+(t:ℂ)*I0)≠0:=by
     rw [Gd]
     exact mn (cw.mpr (Oi (oR.mpr ps.ne')))
      (Complex.Gamma_ne_zero hGs)
    have hxi:=Qu hs0 hs1 hGR
    rw [h,mul_zero] at hxi; exact QR (by simp; norm_num) hxi
   have hcd:Cn (fun t:ℝ=>de ri (-1/2+(t:ℂ)*I0)):=
    (ha6.deriv (iO cr ct)).continuousOn.comp_continuous
     (by fun_prop) (fun t=>by simp; norm_num)
   have hcz:Cn (fun t:ℝ=>ri (-1/2+(t:ℂ)*I0)):=
    ha6.continuousOn.comp_continuous (by fun_prop) (fun t=>by simp; norm_num)
   refine ((hcd.neg.div hcz haO).mul
    (ct.cpow (by fun_prop) fun _=>Oi (by simp [hx0]))).div (by fun_prop) fun t h=>?_
   rcases mul_eq_zero.mp h with h1 | h2
   ·have:=cn r7 h1; simp at this
   ·have:=cn r7 h2; simp at this; norm_num at this
  refine has.mono' haq.aestronglyMeasurable (Fi fun t=>?_)
  dsimp only [F]
  rw [nm,n0,nc hx0]
  have hre:(-1/2+(t:ℂ)*I0+1).re=1/2:=by simp; norm_num
  have haN:‖(-1/2+(t:ℂ)*I0)*(-1/2+(t:ℂ)*I0+1)‖=t^2+1/4:=by
   have hp:(-1/2+(t:ℂ)*I0)*(-1/2+(t:ℂ)*I0+1)=-(((t^2+1/4:ℝ):ℂ)):=by
    push_cast; linear_combination t^2*Complex.I_sq
   rw [hp,norm_neg,na,nr,ab (by positivity)]
  rw [hre,←sw,haN]
  calc ‖-de ri (-1/2+(t:ℂ)*I0)/ri (-1/2+(t:ℂ)*I0)‖*
        s0 x/(t^2+1/4)
   ≤(lg (|t| /2+2)+19)*s0 x/(t^2+1/4):=by
        gcongr; exact Qaw t
   _=s0 x*((lg (|t| /2+2)+19)/(t^2+1/4)):=by ring
 have hnh:Te (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F ((2:ℂ)+(t:ℂ)*I0))
  aT (𝓝 (∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0))):=
  intervalIntegral_tendsto_integral hoP (tendsto_neg_atTop_atBot.comp hcx) hcx
 have hmx:Te (fun k:ℕ=>∫ t:ℝ in (-(T k))..(T k),F (-1/2+(t:ℂ)*I0))
  aT (𝓝 (∫ t:ℝ,F (-1/2+(t:ℂ)*I0))):=
  intervalIntegral_tendsto_integral hg3 (tendsto_neg_atTop_atBot.comp hcx) hcx
 have hdm:Te (fun k:ℕ=>Qr F (-1/2) 2 (-(T k)) (T k)) aT
  (𝓝 (I0*(∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0))-
   I0*(∫ t:ℝ,F (-1/2+(t:ℂ)*I0)))):=by
  have h1:=(hhf.add ((te (x:=I0)).mul hnh)).sub
   ((te (x:=I0)).mul hmx)
  simpa [Qr] using h1
 have hhc:Te (fun k:ℕ=>
  ∑ ρ∈(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k),
   (Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))
  aT (𝓝 (∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))):=by
  rw [ta]
  intro ε hε
  obtain ⟨S,hS⟩:=(ta.mp hgW.hasSum) ε hε
  let S':=S.filter (fun ρ=>0<Qa ρ)
  obtain ⟨K,hK⟩:∃ K:ℕ,10≤K∧∀ ρ∈S', |ρ.im| <(K:ℝ):=by
   by_cases hne:S'.Nonempty
   ·obtain ⟨M,hM⟩:=exists_nat_gt (S'.sup' hne fun ρ=> |ρ.im|)
    exact ⟨max 10 M,le_max_left _ _,fun ρ hρ=>
     (Finset.le_sup' (f:=fun ρ=> |ρ.im|) hρ).trans_lt
      (hM.trans_le (by exact_mod_cast le_max_right 10 M))⟩
   ·rw [np] at hne; exact ⟨10,le_rfl,by simp [hne]⟩
  refine ⟨K,fun k hk=>?_⟩
  have hsD:10≤k:=hK.1.trans hk
  let Zk:=(Qc 0 (T k+2)).toFinset.filter (fun ρ=> |ρ.im| <T k)
  have hel:∑ ρ∈Zk,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))=
   ∑ ρ∈Zk∪S,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
   refine s5 Finset.subset_union_left fun ρ hρU hρnot=>?_
   rcases Finset.mem_union.mp hρU with hZ | hrG
   ·exact absurd hZ hρnot
   ·by_cases hm:Qa ρ=0
    ·simp [hm]
    ·exfalso; apply hρnot
     have hJ:0<Qa ρ:=po hm
     have hre:=Qo hRH ((Qk ρ).mp hJ)
     have him: |ρ.im| <T k:=
      (hK.2 ρ (mm.mpr ⟨hrG,hJ⟩)).trans_le
       ((Nat.cast_le.mpr hk).trans (hcB k hsD).1)
     have hhn:ρ∈cd (0:ℂ) (T k+2):=by
      rw [md,ds]
      have:=n4 ρ
      rw [hre,ab (by norm_num : (0 : ℝ)<1/2)] at this; linarith
     exact mm.mpr ⟨(mF _).mpr ⟨hhn,hJ⟩,him⟩
  rw [hel]
  exact hS (Zk∪S) Finset.subset_union_right
 have hbV:Te (fun k:ℕ=>Qr F (-1/2) 2 (-(T k)) (T k)) aT
  (𝓝 (2*p0*I0*
   ((x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
    ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))))):=
  (te.mul (te.sub hhc)).congr'
   (by filter_upwards [ee 10] with k hk; exact (hnk k hk).symm)
 have hmo:=td hdm hbV
 have hkq:(2*p0*I0:ℂ)≠0:=
  mn (mn two_ne_zero (oR.mpr ps.ne')) Complex.I_ne_zero
 have hpi:(2*p0:ℂ)≠0:=mn two_ne_zero (oR.mpr ps.ne')
 have hmL:=QcN hx
 have hF2:(1/(2*p0:ℂ))*∫ t:ℝ,F ((2:ℂ)+(t:ℂ)*I0)=(Qp x:ℂ):=by
  rw [hmL]; congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hFm:(1/(2*p0:ℂ))*∫ t:ℝ,F (-1/2+(t:ℂ)*I0)=Qs x:=by
  unfold Qs; congr 1; refine integral_congr_ae (Fi fun t=>?_)
  dsimp only [F]; congr 1
  ·congr 1; congr 1; ring
  ·ring
 have hdi:∀ A B:ℂ,(1/(2*p0:ℂ))*A-(1/(2*p0:ℂ))*B=
  (I0*A-I0*B)/(2*p0*I0):=fun A B=>by
  field_simp [hpi,Complex.I_ne_zero]
 have hdiv:(Qp x:ℂ)-Qs x=
  (x:ℂ)^2/2-l3 (2*p0)*(x:ℂ)-
   ∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)):=by
  rw [←hF2,←hFm,hdi,hmo,m7 _ hkq]
 linear_combination hdiv
theorem Qbo (hRH:Ri):
 ∀ x:ℝ,3000≤x→
  |Qp x-x^2/2+lg (2*p0)*x| ≤(3/50:ℝ)*x^((3:ℝ)/2):=by
 intro x hx
 have hx1:1≤x:=by linarith
 have hx0:0<x:=by linarith
 have haC:=Qa2 hRH hx1
 have haj:((Qp x-x^2/2+lg (2*p0)*x:ℝ):ℂ)=
  -(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qs x:=by
  have hag:l3 (2*p0)=((lg (2*p0):ℝ):ℂ):=by
   rw [←oN,←ou,←oo (by positivity)]
  rw [hag] at haC
  push_cast
  linear_combination haC
 have hbN: |Qp x-x^2/2+lg (2*p0)*x| =
  ‖-(∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1)))+Qs x‖:=by
  rw [←haj,na,nr]
 rw [hbN]
 have hiz:‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
  (49/1000:ℝ)*x^((3:ℝ)/2):=by
  have haz:∀ ρ:ℂ,
   ‖(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤
    x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=fun ρ=>by
   by_cases hm:Qa ρ=0
   ·simp [hm]
   ·have hre:=Qo hRH ((Qk ρ).mp (po hm))
    have hge:‖ρ‖≤‖ρ+1‖:=(sq_le_sq₀ (nn _) (nn _)).mp (by
     rw [←nS,←nS,nq,
      nq]; simp [hre]; nlinarith)
    have hρ_pos:0<‖ρ‖:=norm_pos_iff.mpr fun h=>by rw [h] at hre; norm_num at hre
    rw [nm,n0,n0,nC,nc hx0,
     show (ρ+1).re=(3:ℝ)/2 by simp [hre]; norm_num]
    calc (Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ+1‖)≤(Qa ρ:ℝ)*x^((3:ℝ)/2)/(‖ρ‖*‖ρ‖):=by gcongr
     _=x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=by rw [sq]; ring
  have has:=Qy.mul_left (x^((3:ℝ)/2))
  have hns:=has.of_nonneg_of_le (fun _=>nn _) haz
  calc ‖∑' ρ:ℂ,(Qa ρ:ℂ)*(x:ℂ)^(ρ+1)/(ρ*(ρ+1))‖≤∑' ρ:ℂ,x^((3:ℝ)/2)*((Qa ρ:ℝ)/‖ρ‖^2):=
        (nt hns).trans (ts haz hns has)
   _=x^((3:ℝ)/2)*∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2:=tsum_mul_left
   _≤x^((3:ℝ)/2)*(49/1000:ℝ):=by
        gcongr; exact (Qav hRH).le
   _=(49/1000:ℝ)*x^((3:ℝ)/2):=by ring
 have hnt:‖Qs x‖≤(22/3000:ℝ)*x^((3:ℝ)/2):=by
  refine (Qa4 hx1).trans ?_
  have hpow:x^((3:ℝ)/2)=x*s0 x:=by
   rw [show ((3:ℝ)/2)=1+1/2 by norm_num,ro hx0,r8,
    ←sw]
  rw [hpow]
  nlinarith [Real.sqrt_nonneg x]
 exact (nd _ _).trans (by rw [norm_neg]; linarith [rp hx0.le ((3:ℝ)/2)])
lemma Qz:Monotone Qb:=by
 intro a b hab
 unfold Qb
 exact sf (Ib (fo hab))
  fun _ _ _=>vo
lemma Qam (x:ℝ):0≤Qb x:=
 Finset.sum_nonneg fun _ _=>vo
lemma QaG (a b:ℝ):
 Qp b-Qp a=∫ u:ℝ in a..b,Qb u:=by
 unfold Qp
 have h:=ij
  (a:=(0:ℝ)) (b:=a) (c:=b)
  (Qz.intervalIntegrable (μ:=Me)) (Qz.intervalIntegrable (μ:=Me))
 linarith
end OMA.RobinHadamard


namespace OMA.VonKoch

open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma sum_j_plus_two_div_two_pow (M : ℕ) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 2) / (2 : ℝ) ^ j ≤ 6 := by
  have hexact : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, ((j : ℝ) + 2) / (2 : ℝ) ^ j =
        6 - (2 * (m : ℝ) + 6) / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [pow_succ]
      field_simp [h2]
      ring
  rw [hexact M]
  have hnn : 0 ≤ (2 * (M : ℝ) + 6) / (2 : ℝ) ^ M := by positivity
  linarith

private lemma zero_diff_small {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) /
        (ρ * (ρ + 1))‖ ≤
      h * Real.sqrt (x + h) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖) := by
  have hx0 : 0 < x := by linarith
  have hρ_ne : ρ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hρ1_ne : ρ + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp [hre] at this; norm_num at this
  have hdiff : ∀ u ∈ Set.uIcc x (x + h),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (ρ + 1)) ((ρ + 1) * (u : ℂ) ^ ρ) u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hx0 hu.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (ρ + 1)) ((ρ + 1) * (u : ℂ) ^ ((ρ + 1) - 1) * 1) (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simp [hu0]))
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (ρ + 1)) ((ρ + 1) * (u : ℂ) ^ ((ρ + 1) - 1) * 1) u :=
      h1.comp_ofReal
    simpa [add_sub_cancel_right, mul_one] using h2
  have hcont : ContinuousOn (fun u : ℝ => (ρ + 1) * (u : ℂ) ^ ρ) (Set.uIcc x (x + h)) := by
    rw [Set.uIcc_of_le (by linarith)]
    refine continuousOn_const.mul ?_
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le hx0 hu.1
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) ^ ρ) u :=
      (((hasDerivAt_id (u : ℂ)).cpow_const (Or.inl (by simp [hu0]))).comp_ofReal).continuousAt
    exact hc.continuousWithinAt
  have hint_eq : ((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1) =
      ∫ u in x..(x + h), (ρ + 1) * (u : ℂ) ^ ρ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hcont.intervalIntegrable
    simpa using h.symm
  have hbd : ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖ ≤
      ‖ρ + 1‖ * Real.sqrt (x + h) * h := by
    rw [hint_eq]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
      (C := ‖ρ + 1‖ * Real.sqrt (x + h)) (f := fun u : ℝ => (ρ + 1) * (u : ℂ) ^ ρ)
      (fun u hu => by
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu0 : 0 < u := lt_trans hx0 hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.2) (norm_nonneg _))
    rw [show |x + h - x| = h by rw [add_sub_cancel_left, abs_of_pos hh]] at h1
    exact h1
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
  have hρ1pos : 0 < ‖ρ + 1‖ := norm_pos_iff.mpr hρ1_ne
  calc (OMA.RobinHadamard.Qa ρ : ℝ) * ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖ /
        (‖ρ‖ * ‖ρ + 1‖)
      ≤ (OMA.RobinHadamard.Qa ρ : ℝ) * (‖ρ + 1‖ * Real.sqrt (x + h) * h) /
        (‖ρ‖ * ‖ρ + 1‖) := by gcongr
    _ = h * Real.sqrt (x + h) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖) := by
        field_simp [hρpos.ne', hρ1pos.ne']

private lemma zero_diff_large {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hhx : h ≤ x)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) /
        (ρ * (ρ + 1))‖ ≤
      4 * x ^ (3 / 2 : ℝ) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hxh0 : 0 < x + h := by linarith
  have hρ_ne : ρ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; norm_num at hre
  have hρ_le_ρ1 : ‖ρ‖ ≤ ‖ρ + 1‖ := by
    have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, hre]
      nlinarith
    nlinarith [norm_nonneg ρ, norm_nonneg (ρ + 1)]
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
  have hnum : ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖ ≤ 4 * x ^ (3 / 2 : ℝ) := by
    have hre1 : (ρ + 1).re = 3 / 2 := by simp [hre]; norm_num
    have h1 : ‖((x + h : ℝ) : ℂ) ^ (ρ + 1)‖ = (x + h) ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxh0, hre1]
    have h2 : ‖(x : ℂ) ^ (ρ + 1)‖ = x ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre1]
    have hxh_le : (x + h) ^ (3 / 2 : ℝ) ≤ (2 * x) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hxh0.le (by linarith) (by norm_num)
    have h2_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
    have h2x : (2 * x) ^ (3 / 2 : ℝ) ≤ 3 * x ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hx0.le _)
    calc ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖
        ≤ ‖((x + h : ℝ) : ℂ) ^ (ρ + 1)‖ + ‖(x : ℂ) ^ (ρ + 1)‖ := norm_sub_le _ _
      _ = (x + h) ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ) := by rw [h1, h2]
      _ ≤ 3 * x ^ (3 / 2 : ℝ) + x ^ (3 / 2 : ℝ) := by linarith
      _ = 4 * x ^ (3 / 2 : ℝ) := by ring
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
  calc (OMA.RobinHadamard.Qa ρ : ℝ) * ‖((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)‖ /
        (‖ρ‖ * ‖ρ + 1‖)
      ≤ (OMA.RobinHadamard.Qa ρ : ℝ) * (4 * x ^ (3 / 2 : ℝ)) / (‖ρ‖ * ‖ρ‖) := by
        apply div_le_div₀ (by positivity)
        · exact mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
        · exact mul_pos hρpos hρpos
        · exact mul_le_mul_of_nonneg_left hρ_le_ρ1 hρpos.le
    _ = 4 * x ^ (3 / 2 : ℝ) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2) := by
        rw [sq]; ring

private lemma count_bound_clean {R : ℝ} (hR : 1 ≤ R) :
    ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 R).toFinset, (OMA.RobinHadamard.Qa ρ : ℝ) ≤
      36 * R * Real.log (6 * R) := by
  have h1 := OMA.RobinHadamard.QbD hR
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3log2 : 3 / Real.log 2 ≤ 6 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2R4 : 2 * R + 4 ≤ 6 * R := by linarith
  have hlog_le : Real.log (2 * R + 4) ≤ Real.log (6 * R) :=
    Real.log_le_log (by linarith) h2R4
  calc ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 R).toFinset, (OMA.RobinHadamard.Qa ρ : ℝ)
      ≤ (3 / Real.log 2) * (2 * R + 4) * Real.log (2 * R + 4) := h1
    _ ≤ 6 * (6 * R) * Real.log (6 * R) := by
        have h1' : (3 / Real.log 2) * (2 * R + 4) ≤ 6 * (6 * R) :=
          mul_le_mul h3log2 h2R4 (by linarith) (by norm_num)
        exact mul_le_mul h1' hlog_le (Real.log_nonneg (by linarith)) (by linarith)
    _ = 36 * R * Real.log (6 * R) := by ring

private lemma sum_inv_norm_small (hRH : RiemannHypothesis) {T : ℝ} (hT : 4 ≤ T) :
    ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 T).toFinset, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ≤
      1200 * Real.log T ^ 2 := by
  let K : ℕ := ⌈Real.log T / Real.log 2⌉₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogT_ge : 1 ≤ Real.log T := by
    have h1 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h4 : (1 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    linarith
  have hT_le_2K : T ≤ (2 : ℝ) ^ K := by
    have h1 : Real.log T / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : Real.log T ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h1
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff (by linarith) (by positivity)).mp h2
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * T := by
    by_cases hK0 : K = 0
    · simp [hK0]; linarith
    · have hKm : ((K - 1 : ℕ) : ℝ) < Real.log T / Real.log 2 :=
        Nat.lt_ceil.mp (show K - 1 < K by omega)
      have h1 : ((K - 1 : ℕ) : ℝ) * Real.log 2 < Real.log T := (lt_div_iff₀ hlog2_pos).mp hKm
      rw [← Real.log_pow] at h1
      have h2 : (2 : ℝ) ^ (K - 1) < T := (Real.log_lt_log_iff (by positivity) (by linarith)).mp h1
      have h3 : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      linarith
  have hK_le : (K : ℝ) + 1 ≤ 4 * Real.log T := by
    have h1 : (K : ℝ) < Real.log T / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log T / Real.log 2 ≤ 2 * Real.log T := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_gt, hlogT_ge]
    linarith only [h1, h2, hlogT_ge]
  let S := (OMA.RobinHadamard.Qc 0 T).toFinset
  let shell (k : ℕ) : Finset ℂ :=
    if k = 0 then S.filter (fun ρ => ‖ρ‖ ≤ 1)
    else S.filter (fun ρ => (2 : ℝ) ^ (k - 1) < ‖ρ‖ ∧ ‖ρ‖ ≤ (2 : ℝ) ^ k)
  have hcover : ∀ ρ ∈ S, ∃ k ∈ Finset.range (K + 1), ρ ∈ shell k := by
    intro ρ hρ
    have hmem : ρ ∈ Metric.closedBall (0 : ℂ) T ∧ 0 < OMA.RobinHadamard.Qa ρ := by
      simpa [S, Set.Finite.mem_toFinset] using hρ
    have hnorm_le : ‖ρ‖ ≤ (2 : ℝ) ^ K := by
      have : ‖ρ‖ ≤ T := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.1
      exact this.trans hT_le_2K
    by_cases h1 : ‖ρ‖ ≤ 1
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp [shell, hρ, h1]⟩
    · push Not at h1
      have hex : ∃ k : ℕ, ‖ρ‖ ≤ (2 : ℝ) ^ k := ⟨K, hnorm_le⟩
      let k := Nat.find hex
      have hk_spec : ‖ρ‖ ≤ (2 : ℝ) ^ k := Nat.find_spec hex
      have hk_le : k ≤ K := Nat.find_min' hex hnorm_le
      have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, pow_zero] at hk_spec; linarith
      have hk_prev : (2 : ℝ) ^ (k - 1) < ‖ρ‖ := by
        by_contra hle; push Not at hle
        exact Nat.find_min hex (show k - 1 < k by omega) hle
      exact ⟨k, Finset.mem_range.mpr (by omega), by simp [shell, hk_ne, hρ, hk_prev, hk_spec]⟩
  have hsub : S ⊆ (Finset.range (K + 1)).biUnion shell := by
    intro ρ hρ; obtain ⟨k, hk, hmem⟩ := hcover ρ hρ
    exact Finset.mem_biUnion.mpr ⟨k, hk, hmem⟩
  have hsum_le : ∑ ρ ∈ S, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ≤
      ∑ k ∈ Finset.range (K + 1), ∑ ρ ∈ shell k, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ := by
    calc ∑ ρ ∈ S, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ (Finset.range (K + 1)).biUnion shell, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ ρ ∈ shell k, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
  have hshell_bd : ∀ k ∈ Finset.range (K + 1),
      ∑ ρ ∈ shell k, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ≤ 288 * Real.log T := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k_le_2T : (2 : ℝ) ^ k ≤ 2 * T :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk_le).trans h2K_le
    have hlog6 : Real.log (6 * (2 : ℝ) ^ k) ≤ 4 * Real.log T := by
      have h1 : 6 * (2 : ℝ) ^ k ≤ 12 * T := by linarith
      have hT3 : 12 ≤ T ^ 3 := by calc (12 : ℝ) ≤ 4 ^ 3 := by norm_num
        _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      have h2 : 12 * T ≤ T ^ 4 := by
        calc 12 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right hT3 (by linarith)
          _ = T ^ 4 := by ring
      have h3 : Real.log (6 * (2 : ℝ) ^ k) ≤ Real.log (T ^ 4) :=
        Real.log_le_log (by positivity) (h1.trans h2)
      rw [Real.log_pow] at h3; push_cast at h3; exact h3
    have hsub_Qc : shell k ⊆ (OMA.RobinHadamard.Qc 0 ((2 : ℝ) ^ k)).toFinset := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset]
      by_cases hk0 : k = 0
      · simp only [shell, hk0, ite_true, Finset.mem_filter] at hρ
        have hm : ρ ∈ Metric.closedBall (0 : ℂ) T ∧ 0 < OMA.RobinHadamard.Qa ρ := by
          simpa [S, Set.Finite.mem_toFinset] using hρ.1
        refine ⟨?_, hm.2⟩
        rw [hk0, pow_zero]
        simpa [Metric.mem_closedBall, dist_zero_right] using hρ.2
      · simp only [shell, hk0, ite_false, Finset.mem_filter] at hρ
        have hm : ρ ∈ Metric.closedBall (0 : ℂ) T ∧ 0 < OMA.RobinHadamard.Qa ρ := by
          simpa [S, Set.Finite.mem_toFinset] using hρ.1
        refine ⟨?_, hm.2⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hρ.2.2
    have hnorm_lo : ∀ ρ ∈ shell k, (2 : ℝ) ^ k / 2 ≤ ‖ρ‖ := by
      intro ρ hρ
      by_cases hk0 : k = 0
      · simp only [shell, hk0, ite_true, Finset.mem_filter] at hρ
        have hm : ρ ∈ Metric.closedBall (0 : ℂ) T ∧ 0 < OMA.RobinHadamard.Qa ρ := by
          simpa [S, Set.Finite.mem_toFinset] using hρ.1
        have hre : ρ.re = 1 / 2 :=
          OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp hm.2)
        have := Complex.abs_re_le_norm ρ
        rw [hre, abs_of_pos (by norm_num)] at this
        simpa [hk0] using this
      · simp only [shell, hk0, ite_false, Finset.mem_filter] at hρ
        have hpow : (2 : ℝ) ^ k / 2 = (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow]; exact hρ.2.1.le
    calc ∑ ρ ∈ shell k, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ shell k, (OMA.RobinHadamard.Qa ρ : ℝ) / ((2 : ℝ) ^ k / 2) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hnorm_lo ρ hρ)
      _ = (∑ ρ ∈ shell k, (OMA.RobinHadamard.Qa ρ : ℝ)) / ((2 : ℝ) ^ k / 2) := by
          rw [Finset.sum_div]
      _ ≤ (∑ ρ ∈ (OMA.RobinHadamard.Qc 0 ((2 : ℝ) ^ k)).toFinset,
            (OMA.RobinHadamard.Qa ρ : ℝ)) / ((2 : ℝ) ^ k / 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Qc fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (36 * (2 : ℝ) ^ k * Real.log (6 * (2 : ℝ) ^ k)) / ((2 : ℝ) ^ k / 2) := by
          refine div_le_div_of_nonneg_right
            (count_bound_clean (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) (by positivity)
      _ = 72 * Real.log (6 * (2 : ℝ) ^ k) := by
          have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [h2ne]; ring
      _ ≤ 72 * (4 * Real.log T) := by linarith
      _ = 288 * Real.log T := by ring
  calc ∑ ρ ∈ S, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖
      ≤ ∑ k ∈ Finset.range (K + 1), (288 * Real.log T) :=
        hsum_le.trans (Finset.sum_le_sum hshell_bd)
    _ = ((K : ℝ) + 1) * (288 * Real.log T) := by simp
    _ ≤ (4 * Real.log T) * (288 * Real.log T) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 1152 * Real.log T ^ 2 := by ring
    _ ≤ 1200 * Real.log T ^ 2 := by nlinarith only [hlogT_ge]

private lemma tsum_inv_norm_sq_tail {T : ℝ} (hT : 4 ≤ T) :
    (∑' ρ : ℂ, if ρ ∈ (OMA.RobinHadamard.Qc 0 T).toFinset then (0 : ℝ)
      else (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2) ≤
      2000 * Real.log T / T := by
  let S := (OMA.RobinHadamard.Qc 0 T).toFinset
  let g : ℂ → ℝ := fun ρ => if ρ ∈ S then 0 else (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2
  have hg_nn : ∀ ρ, 0 ≤ g ρ := fun ρ => by dsimp [g]; split_ifs <;> positivity
  have hg_sum : Summable g :=
    OMA.RobinHadamard.Qy.of_nonneg_of_le hg_nn (fun ρ => by
      dsimp [g]; split_ifs
      · positivity
      · exact le_rfl)
  have hlogT_ge : 1 ≤ Real.log T := by
    have h1 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have h4 : (1 : ℝ) < Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    linarith
  refine le_of_tendsto hg_sum.hasSum (Filter.Eventually.of_forall fun F => ?_)
  let F' := F.filter (fun ρ => ρ ∉ S ∧ 0 < OMA.RobinHadamard.Qa ρ)
  have hF_eq : ∑ ρ ∈ F, g ρ = ∑ ρ ∈ F', (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => ρ ∉ S ∧ 0 < OMA.RobinHadamard.Qa ρ)]
    have hrest : ∑ ρ ∈ F.filter (fun ρ => ¬ (ρ ∉ S ∧ 0 < OMA.RobinHadamard.Qa ρ)), g ρ = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ => ?_
      have hnot := (Finset.mem_filter.mp hρ).2
      dsimp [g]
      by_cases hm : ρ ∈ S
      · simp [hm]
      · simp only [hm, ite_false]
        have hq0 : OMA.RobinHadamard.Qa ρ = 0 := by
          by_contra hne; exact hnot ⟨hm, Nat.pos_of_ne_zero hne⟩
        simp [hq0]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h1 := (Finset.mem_filter.mp hρ).2
    simp [g, h1.1]
  rw [hF_eq]
  have hM : ∃ M : ℕ, ∀ ρ ∈ F', ‖ρ‖ ≤ (2 : ℝ) ^ M * T := by
    by_cases hne : F'.Nonempty
    · let B := F'.sup' hne (fun ρ => ‖ρ‖)
      obtain ⟨M, hM⟩ := exists_nat_gt (B / T)
      refine ⟨M, fun ρ hρ => ?_⟩
      have h1 : ‖ρ‖ ≤ B := Finset.le_sup' (fun ρ => ‖ρ‖) hρ
      have h2 : B ≤ (M : ℝ) * T := by
        have := (div_lt_iff₀ (by linarith : 0 < T)).mp hM; linarith
      have h3 : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      nlinarith only [h1, h2, h3, hT]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun ρ hρ => by simp [hne] at hρ⟩
  obtain ⟨M, hM⟩ := hM
  let sh (j : ℕ) : Finset ℂ :=
    (OMA.RobinHadamard.Qc 0 ((2 : ℝ) ^ (j + 1) * T)).toFinset.filter
      (fun ρ => (2 : ℝ) ^ j * T < ‖ρ‖)
  have hF'_sub : F' ⊆ (Finset.range M).biUnion sh := by
    intro ρ hρ
    have hinfo := (Finset.mem_filter.mp hρ).2
    have hgtT : T < ‖ρ‖ := by
      by_contra hle; push Not at hle
      exact hinfo.1 (by
        rw [Set.Finite.mem_toFinset]
        exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hinfo.2⟩)
    have hleM : ‖ρ‖ ≤ (2 : ℝ) ^ M * T := hM ρ hρ
    have hex : ∃ m : ℕ, ‖ρ‖ ≤ (2 : ℝ) ^ m * T := ⟨M, hleM⟩
    let m := Nat.find hex
    have hm_spec : ‖ρ‖ ≤ (2 : ℝ) ^ m * T := Nat.find_spec hex
    have hm_le : m ≤ M := Nat.find_min' hex hleM
    have hm_ne : m ≠ 0 := by
      intro h0; rw [h0, pow_zero, one_mul] at hm_spec; linarith
    have hm_prev : (2 : ℝ) ^ (m - 1) * T < ‖ρ‖ := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (show m - 1 < m by omega) hle
    refine Finset.mem_biUnion.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨?_, hinfo.2⟩, hm_prev⟩
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hm1]
    simpa [Metric.mem_closedBall, dist_zero_right] using hm_spec
  have hsh_bd : ∀ j : ℕ,
      ∑ ρ ∈ sh j, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 ≤
        288 * (Real.log T / T) * (((j : ℝ) + 2) / (2 : ℝ) ^ j) := by
    intro j
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hR_ge : 1 ≤ (2 : ℝ) ^ (j + 1) * T := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith only [this, hT]
    have hlog_bd : Real.log (6 * ((2 : ℝ) ^ (j + 1) * T)) ≤ 4 * ((j : ℝ) + 2) * Real.log T := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlog6 : Real.log 6 ≤ 2 * Real.log T := by
        have h1 : (6 : ℝ) ≤ T ^ 2 := by nlinarith only [hT]
        have h2 : Real.log 6 ≤ Real.log (T ^ 2) := Real.log_le_log (by norm_num) h1
        rw [Real.log_pow] at h2; push_cast at h2; exact h2
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by linarith), Real.log_pow]
      push_cast
      have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith only [hlog2, hlog6, hlogT_ge, hj_nn]
    calc ∑ ρ ∈ sh j, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2
        ≤ ∑ ρ ∈ sh j, (OMA.RobinHadamard.Qa ρ : ℝ) / ((2 : ℝ) ^ j * T) ^ 2 := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hgt : (2 : ℝ) ^ j * T < ‖ρ‖ := (Finset.mem_filter.mp hρ).2
          have hsq : ((2 : ℝ) ^ j * T) ^ 2 ≤ ‖ρ‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hgt.le 2
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hsq
      _ = (∑ ρ ∈ sh j, (OMA.RobinHadamard.Qa ρ : ℝ)) / ((2 : ℝ) ^ j * T) ^ 2 := by
          rw [Finset.sum_div]
      _ ≤ (∑ ρ ∈ (OMA.RobinHadamard.Qc 0 ((2 : ℝ) ^ (j + 1) * T)).toFinset,
            (OMA.RobinHadamard.Qa ρ : ℝ)) / ((2 : ℝ) ^ j * T) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Nat.cast_nonneg _
      _ ≤ (36 * ((2 : ℝ) ^ (j + 1) * T) * Real.log (6 * ((2 : ℝ) ^ (j + 1) * T))) /
            ((2 : ℝ) ^ j * T) ^ 2 := by
          exact div_le_div_of_nonneg_right (count_bound_clean hR_ge) (by positivity)
      _ ≤ (36 * ((2 : ℝ) ^ (j + 1) * T) * (4 * ((j : ℝ) + 2) * Real.log T)) /
            ((2 : ℝ) ^ j * T) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = 288 * (Real.log T / T) * (((j : ℝ) + 2) / (2 : ℝ) ^ j) := by
          rw [pow_succ]
          field_simp [h2j_pos.ne', (by linarith : T ≠ 0)]
          ring
  calc ∑ ρ ∈ F', (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2
      ≤ ∑ ρ ∈ (Finset.range M).biUnion sh, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hF'_sub fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.range M, ∑ ρ ∈ sh j, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2 :=
        sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ j ∈ Finset.range M, 288 * (Real.log T / T) * (((j : ℝ) + 2) / (2 : ℝ) ^ j) :=
        Finset.sum_le_sum fun j _ => hsh_bd j
    _ = 288 * (Real.log T / T) * ∑ j ∈ Finset.range M, ((j : ℝ) + 2) / (2 : ℝ) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ 288 * (Real.log T / T) * 6 := by
        exact mul_le_mul_of_nonneg_left (sum_j_plus_two_div_two_pow M) (by positivity)
    _ = 1728 * Real.log T / T := by ring
    _ ≤ 2000 * Real.log T / T := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith only [hlogT_ge]

private lemma qp_diff_bound (hRH : RiemannHypothesis) {x h : ℝ}
    (hx : 16 ≤ x) (hh_lo : Real.sqrt x / 2 ≤ h) (hh_hi : h ≤ Real.sqrt x) :
    |(OMA.Qp (x + h) - OMA.Qp x) / h - x| ≤ 30000 * Real.sqrt x * Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxh1 : 1 ≤ x + h := by linarith [Real.sqrt_nonneg x]
  have hsqx_ge : 4 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; linarith
  have hh_pos : 0 < h := by linarith
  have hh_le_x : h ≤ x := by
    have h1 : Real.sqrt x ≤ x := by
      have : Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith only [hx])
      rwa [Real.sqrt_mul_self hx0.le] at this
    linarith
  have hlogx_ge : 2 ≤ Real.log x := by
    have h1 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h16 : (2 : ℝ) ≤ Real.log 16 := by
      have : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [this, Real.log_pow]; push_cast
      linarith [Real.log_two_gt_d9]
    linarith
  have hqa_xh := OMA.RobinHadamard.Qa2 hRH hxh1
  have hqa_x := OMA.RobinHadamard.Qa2 hRH hx1
  have hsum_term : ∀ y : ℝ, 1 ≤ y →
      Summable (fun ρ : ℂ => (OMA.RobinHadamard.Qa ρ : ℂ) * (y : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) := by
    intro y hy
    refine Summable.of_norm_bounded (OMA.RobinHadamard.Qy.mul_left (y ^ (3 / 2 : ℝ))) fun ρ => ?_
    by_cases hm : OMA.RobinHadamard.Qa ρ = 0
    · simp [hm]
    · have hre : ρ.re = 1 / 2 :=
        OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm))
      have hre1 : (ρ + 1).re = 3 / 2 := by simp [hre]; norm_num
      have hρ_le_ρ1 : ‖ρ‖ ≤ ‖ρ + 1‖ := by
        have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply, hre]; nlinarith
        nlinarith [norm_nonneg ρ, norm_nonneg (ρ + 1)]
      have hρ_ne : ρ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; norm_num at hre
      have hρpos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre1]
      calc (OMA.RobinHadamard.Qa ρ : ℝ) * y ^ (3 / 2 : ℝ) / (‖ρ‖ * ‖ρ + 1‖)
          ≤ (OMA.RobinHadamard.Qa ρ : ℝ) * y ^ (3 / 2 : ℝ) / (‖ρ‖ * ‖ρ‖) := by
            apply div_le_div_of_nonneg_left (by positivity) (mul_pos hρpos hρpos)
              (mul_le_mul_of_nonneg_left hρ_le_ρ1 hρpos.le)
        _ = y ^ (3 / 2 : ℝ) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2) := by rw [sq]; ring
  let f : ℂ → ℂ := fun ρ =>
    (OMA.RobinHadamard.Qa ρ : ℂ) * (((x + h : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) /
      (ρ * (ρ + 1))
  have hf_sum : Summable f := by
    have hsub := (hsum_term (x + h) hxh1).sub (hsum_term x hx1)
    exact hsub.congr fun ρ => by dsimp [f]; ring
  have htsum_sub :
      (∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * ((x + h : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) -
      (∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (x : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
      ∑' ρ : ℂ, f ρ := by
    rw [← (hsum_term (x + h) hxh1).tsum_sub (hsum_term x hx1)]
    exact tsum_congr fun ρ => by dsimp [f]; ring
  have hdiff_sub : ((OMA.Qp (x + h) - OMA.Qp x - x * h : ℝ) : ℂ) =
      ((h ^ 2 / 2 : ℝ) : ℂ) - Complex.log (2 * Real.pi) * (h : ℂ) -
        (∑' ρ : ℂ, f ρ) + (OMA.RobinHadamard.Qs (x + h) - OMA.RobinHadamard.Qs x) := by
    have h1 := congrArg₂ (· - ·) hqa_xh hqa_x
    push_cast at h1 htsum_sub ⊢
    linear_combination h1 - htsum_sub
  let T : ℝ := Real.sqrt x
  let S := (OMA.RobinHadamard.Qc 0 T).toFinset
  have hf_split : ∑' ρ : ℂ, f ρ = (∑ ρ ∈ S, f ρ) + ∑' ρ : ℂ, if ρ ∈ S then 0 else f ρ := by
    have h1 : Summable (fun ρ : ℂ => if ρ ∈ S then f ρ else 0) :=
      summable_of_ne_finset_zero (s := S) (fun ρ hρ => by simp [hρ])
    have h2 : Summable (fun ρ : ℂ => if ρ ∈ S then 0 else f ρ) :=
      (hf_sum.sub h1).congr fun ρ => by by_cases hm : ρ ∈ S <;> simp [hm]
    have h3 := (h1.tsum_add h2).symm
    have h4 : (fun ρ : ℂ => (if ρ ∈ S then f ρ else 0) + (if ρ ∈ S then 0 else f ρ)) = f := by
      ext ρ; by_cases hm : ρ ∈ S <;> simp [hm]
    rw [h4] at h3
    have h5 : (∑' ρ : ℂ, if ρ ∈ S then f ρ else 0) = ∑ ρ ∈ S, f ρ := by
      rw [tsum_eq_sum (s := S) (fun ρ hρ => by simp [hρ])]
      exact Finset.sum_congr rfl fun ρ hρ => by simp [hρ]
    rw [← h3, h5]
  have hsmall_bd : ‖∑ ρ ∈ S, f ρ‖ ≤ h * Real.sqrt (x + h) * (1200 * Real.log T ^ 2) := by
    calc ‖∑ ρ ∈ S, f ρ‖
        ≤ ∑ ρ ∈ S, ‖f ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, h * Real.sqrt (x + h) * ((OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hm : ρ ∈ Metric.closedBall (0 : ℂ) T ∧ 0 < OMA.RobinHadamard.Qa ρ := by
            simpa [S, Set.Finite.mem_toFinset] using hρ
          have hre : ρ.re = 1 / 2 :=
            OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp hm.2)
          exact zero_diff_small hx1 hh_pos hre
      _ = h * Real.sqrt (x + h) * ∑ ρ ∈ S, (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ := by
          rw [← Finset.mul_sum]
      _ ≤ h * Real.sqrt (x + h) * (1200 * Real.log T ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_norm_small hRH hsqx_ge) (by positivity)
  have hlarge_bd : ‖∑' ρ : ℂ, if ρ ∈ S then 0 else f ρ‖ ≤
      4 * x ^ (3 / 2 : ℝ) * (2000 * Real.log T / T) := by
    let tailR : ℂ → ℝ := fun ρ =>
      if ρ ∈ S then 0 else (OMA.RobinHadamard.Qa ρ : ℝ) / ‖ρ‖ ^ 2
    have htailR_sum : Summable tailR :=
      OMA.RobinHadamard.Qy.of_nonneg_of_le (fun ρ => by dsimp [tailR]; split_ifs <;> positivity)
        (fun ρ => by dsimp [tailR]; split_ifs; positivity; exact le_rfl)
    have hnorm_le : ∀ ρ : ℂ, ‖if ρ ∈ S then (0 : ℂ) else f ρ‖ ≤ 4 * x ^ (3 / 2 : ℝ) * tailR ρ := by
      intro ρ
      dsimp [tailR]
      by_cases hm : ρ ∈ S
      · simp [hm]
      · simp only [hm, ite_false]
        by_cases hq0 : OMA.RobinHadamard.Qa ρ = 0
        · simp [f, hq0]
        · have hre : ρ.re = 1 / 2 :=
            OMA.RobinHadamard.Qo hRH ((OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hq0))
          exact zero_diff_large hx1 hh_pos hh_le_x hre
    calc ‖∑' ρ : ℂ, if ρ ∈ S then 0 else f ρ‖
        ≤ ∑' ρ : ℂ, ‖if ρ ∈ S then (0 : ℂ) else f ρ‖ := norm_tsum_le_tsum_norm
          ((htailR_sum.mul_left (4 * x ^ (3 / 2 : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le)
      _ ≤ ∑' ρ : ℂ, 4 * x ^ (3 / 2 : ℝ) * tailR ρ :=
          ((htailR_sum.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le).tsum_le_tsum
            hnorm_le (htailR_sum.mul_left _)
      _ = 4 * x ^ (3 / 2 : ℝ) * ∑' ρ : ℂ, tailR ρ := tsum_mul_left
      _ ≤ 4 * x ^ (3 / 2 : ℝ) * (2000 * Real.log T / T) :=
          mul_le_mul_of_nonneg_left (tsum_inv_norm_sq_tail hsqx_ge) (by positivity)
  have hlog2pi : ‖Complex.log (2 * Real.pi)‖ ≤ 3 := by
    have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs]
    have hgt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [abs_of_nonneg (Real.log_nonneg hgt1)]
    have hlt : 2 * Real.pi ≤ Real.exp 3 := by
      have he3 : (2 : ℝ) ^ 3 ≤ Real.exp 3 := by
        rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      linarith [Real.pi_lt_four]
    exact (Real.log_le_iff_le_exp hpos).mpr hlt
  have hQs_bd : ‖OMA.RobinHadamard.Qs (x + h) - OMA.RobinHadamard.Qs x‖ ≤ 66 * Real.sqrt x := by
    have h1 := OMA.RobinHadamard.Qa4 hxh1
    have h2 := OMA.RobinHadamard.Qa4 hx1
    have h3 : Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    calc ‖OMA.RobinHadamard.Qs (x + h) - OMA.RobinHadamard.Qs x‖
        ≤ ‖OMA.RobinHadamard.Qs (x + h)‖ + ‖OMA.RobinHadamard.Qs x‖ := norm_sub_le _ _
      _ ≤ 22 * Real.sqrt (x + h) + 22 * Real.sqrt x := add_le_add h1 h2
      _ ≤ 22 * (2 * Real.sqrt x) + 22 * Real.sqrt x := by linarith
      _ = 66 * Real.sqrt x := by ring
  have hnorm_total : |OMA.Qp (x + h) - OMA.Qp x - x * h| ≤
      h ^ 2 / 2 + 3 * h + h * Real.sqrt (x + h) * (1200 * Real.log T ^ 2) +
        4 * x ^ (3 / 2 : ℝ) * (2000 * Real.log T / T) + 66 * Real.sqrt x := by
    have hleft : |OMA.Qp (x + h) - OMA.Qp x - x * h| =
        ‖((OMA.Qp (x + h) - OMA.Qp x - x * h : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hleft, hdiff_sub]
    have hA : ‖((h ^ 2 / 2 : ℝ) : ℂ)‖ = h ^ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hB : ‖Complex.log (2 * Real.pi) * (h : ℂ)‖ ≤ 3 * h := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
      exact mul_le_mul_of_nonneg_right hlog2pi hh_pos.le
    have hC : ‖∑' ρ : ℂ, f ρ‖ ≤
        h * Real.sqrt (x + h) * (1200 * Real.log T ^ 2) +
        4 * x ^ (3 / 2 : ℝ) * (2000 * Real.log T / T) := by
      rw [hf_split]
      exact (norm_add_le _ _).trans (add_le_add hsmall_bd hlarge_bd)
    calc ‖((h ^ 2 / 2 : ℝ) : ℂ) - Complex.log (2 * Real.pi) * (h : ℂ) -
            (∑' ρ : ℂ, f ρ) + (OMA.RobinHadamard.Qs (x + h) - OMA.RobinHadamard.Qs x)‖
        ≤ ‖((h ^ 2 / 2 : ℝ) : ℂ) - Complex.log (2 * Real.pi) * (h : ℂ) - (∑' ρ : ℂ, f ρ)‖ +
            ‖OMA.RobinHadamard.Qs (x + h) - OMA.RobinHadamard.Qs x‖ := norm_add_le _ _
      _ ≤ ‖((h ^ 2 / 2 : ℝ) : ℂ) - Complex.log (2 * Real.pi) * (h : ℂ)‖ +
            ‖∑' ρ : ℂ, f ρ‖ + 66 * Real.sqrt x := by
            linarith [norm_sub_le (((h ^ 2 / 2 : ℝ) : ℂ) - Complex.log (2 * Real.pi) * (h : ℂ))
              (∑' ρ : ℂ, f ρ)]
      _ ≤ ‖((h ^ 2 / 2 : ℝ) : ℂ)‖ + ‖Complex.log (2 * Real.pi) * (h : ℂ)‖ +
            ‖∑' ρ : ℂ, f ρ‖ + 66 * Real.sqrt x := by
            linarith [norm_sub_le ((h ^ 2 / 2 : ℝ) : ℂ) (Complex.log (2 * Real.pi) * (h : ℂ))]
      _ ≤ h ^ 2 / 2 + 3 * h + h * Real.sqrt (x + h) * (1200 * Real.log T ^ 2) +
            4 * x ^ (3 / 2 : ℝ) * (2000 * Real.log T / T) + 66 * Real.sqrt x := by linarith
  have hdiv_eq : |(OMA.Qp (x + h) - OMA.Qp x) / h - x| =
      |OMA.Qp (x + h) - OMA.Qp x - x * h| / h := by
    rw [show (OMA.Qp (x + h) - OMA.Qp x) / h - x = (OMA.Qp (x + h) - OMA.Qp x - x * h) / h by
      field_simp [hh_pos.ne'], abs_div, abs_of_pos hh_pos]
  rw [hdiv_eq, div_le_iff₀ hh_pos]
  have hlogT_eq : Real.log T = Real.log x / 2 := by
    dsimp [T]; rw [Real.log_sqrt hx0.le]
  have hsq_xh : Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hterm4 : 4 * x ^ (3 / 2 : ℝ) * (2000 * Real.log T / T) = 4000 * x * Real.log x := by
    rw [hx32, hlogT_eq]
    have hTne : Real.sqrt x ≠ 0 := by linarith
    dsimp [T]; field_simp [hTne]; ring
  have hlogsq_ge : 1 ≤ Real.log x ^ 2 := by nlinarith only [hlogx_ge]
  have hsq_logsq_ge : 1 ≤ Real.sqrt x * Real.log x ^ 2 := by nlinarith only [hsqx_ge, hlogsq_ge]
  have hterm4_le : 4000 * x * Real.log x ≤ 8000 * h * Real.sqrt x * Real.log x ^ 2 := by
    have h1 : x ≤ 2 * h * Real.sqrt x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      nlinarith only [hsq, hh_lo, hsqx_ge]
    have h2 : Real.log x ≤ Real.log x ^ 2 := by nlinarith only [hlogx_ge]
    calc 4000 * x * Real.log x
        ≤ 4000 * (2 * h * Real.sqrt x) * Real.log x ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by linarith) (by positivity)
      _ = 8000 * h * Real.sqrt x * Real.log x ^ 2 := by ring
  have hterm3 : h * Real.sqrt (x + h) * (1200 * Real.log T ^ 2) ≤
      600 * h * Real.sqrt x * Real.log x ^ 2 := by
    rw [hlogT_eq]
    have h1 : Real.sqrt (x + h) * (1200 * (Real.log x / 2) ^ 2) ≤
        2 * Real.sqrt x * (300 * Real.log x ^ 2) := by
      calc Real.sqrt (x + h) * (1200 * (Real.log x / 2) ^ 2)
          = Real.sqrt (x + h) * (300 * Real.log x ^ 2) := by ring
        _ ≤ (2 * Real.sqrt x) * (300 * Real.log x ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_xh (by positivity)
    calc h * Real.sqrt (x + h) * (1200 * (Real.log x / 2) ^ 2)
        = h * (Real.sqrt (x + h) * (1200 * (Real.log x / 2) ^ 2)) := by ring
      _ ≤ h * (2 * Real.sqrt x * (300 * Real.log x ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hh_pos.le
      _ = 600 * h * Real.sqrt x * Real.log x ^ 2 := by ring
  have hterm1 : h ^ 2 / 2 ≤ h * Real.sqrt x * Real.log x ^ 2 := by
    have h1 : h ^ 2 / 2 ≤ h * Real.sqrt x := by nlinarith only [hh_pos, hh_hi]
    have h2 : h * Real.sqrt x ≤ h * Real.sqrt x * Real.log x ^ 2 :=
      le_mul_of_one_le_right (by positivity) hlogsq_ge
    linarith only [h1, h2]
  have hterm2 : 3 * h ≤ 3 * h * Real.sqrt x * Real.log x ^ 2 := by
    calc 3 * h = (3 * h) * 1 := (mul_one _).symm
      _ ≤ (3 * h) * (Real.sqrt x * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_logsq_ge (by positivity)
      _ = 3 * h * Real.sqrt x * Real.log x ^ 2 := by ring
  have hterm5 : 66 * Real.sqrt x ≤ 132 * h * Real.sqrt x * Real.log x ^ 2 := by
    have hh1 : (1 : ℝ) ≤ h := by linarith only [hh_lo, hsqx_ge]
    have h1 : (1 : ℝ) ≤ h * Real.log x ^ 2 := by nlinarith only [hh1, hlogsq_ge]
    calc 66 * Real.sqrt x = (66 * Real.sqrt x) * 1 := (mul_one _).symm
      _ ≤ (66 * Real.sqrt x) * (h * Real.log x ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 132 * h * Real.sqrt x * Real.log x ^ 2 := by
          have : 0 ≤ h * Real.sqrt x * Real.log x ^ 2 := by positivity
          linarith only [this]
  have hpos_rhs : 0 ≤ h * Real.sqrt x * Real.log x ^ 2 := by positivity
  linarith only [hnorm_total, hterm4, hterm4_le, hterm3, hterm1, hterm2, hterm5, hpos_rhs]

theorem von_koch_psi (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 36 ≤ x → |Chebyshev.psi x - x| ≤ 35000 * Real.sqrt x * Real.log x ^ 2 := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsqx_ge : 6 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; linarith
  have hlogx_ge : 2 ≤ Real.log x := by
    have h1 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    have h16 : (2 : ℝ) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_gt_d9]
    linarith
  have hpsi_eq : Chebyshev.psi x = OMA.Qb x := by
    rw [Chebyshev.psi, OMA.Qb]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hpsi_eq]
  have hmono := OMA.RobinHadamard.Qz
  have hQp_sub : ∀ a b : ℝ, a ≤ b →
      (b - a) * OMA.Qb a ≤ OMA.Qp b - OMA.Qp a ∧ OMA.Qp b - OMA.Qp a ≤ (b - a) * OMA.Qb b := by
    intro a b hab
    rw [OMA.RobinHadamard.QaG a b]
    have hint : IntervalIntegrable OMA.Qb volume a b :=
      hmono.intervalIntegrable
    constructor
    · calc (b - a) * OMA.Qb a = ∫ _ in a..b, OMA.Qb a := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ u in a..b, OMA.Qb u :=
            intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
              (fun u hu => hmono hu.1)
    · calc ∫ u in a..b, OMA.Qb u ≤ ∫ _ in a..b, OMA.Qb b :=
            intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
              (fun u hu => hmono hu.2)
        _ = (b - a) * OMA.Qb b := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
  have hup : OMA.Qb x - x ≤ 35000 * Real.sqrt x * Real.log x ^ 2 := by
    let h := Real.sqrt x
    have hh_pos : 0 < h := by linarith
    have h1 := (hQp_sub x (x + h) (by linarith)).1
    rw [add_sub_cancel_left] at h1
    have h2 : OMA.Qb x ≤ (OMA.Qp (x + h) - OMA.Qp x) / h := (le_div_iff₀ hh_pos).mpr (by linarith)
    have h3 := (abs_le.mp (qp_diff_bound hRH (x := x) (h := h) (by linarith) (by dsimp [h]; linarith) le_rfl)).2
    have hpos : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
    linarith only [h2, h3, hpos]
  have hlo : -(35000 * Real.sqrt x * Real.log x ^ 2) ≤ OMA.Qb x - x := by
    let h := Real.sqrt x
    let y := x - h
    have hy_ge : 16 ≤ y := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      have : h ≤ x / 2 := by dsimp [h]; nlinarith only [hsq, hsqx_ge]
      dsimp [y]; linarith
    have hy_le : y ≤ x := by dsimp [y]; linarith
    have hsqy_le : Real.sqrt y ≤ h := Real.sqrt_le_sqrt hy_le
    have hsqy_ge : h / 2 ≤ Real.sqrt y := by
      have h1 : x / 4 ≤ y := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        dsimp [y, h]; nlinarith only [hsq, hsqx_ge]
      have h2 : Real.sqrt (x / 4) ≤ Real.sqrt y := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_div hx0.le, show Real.sqrt 4 = 2 by norm_num] at h2
      exact h2
    let h' := Real.sqrt y
    let y' := x - h'
    have hh'_pos : 0 < h' := by linarith
    have hh'_le_h : h' ≤ h := hsqy_le
    have hy'_ge : 16 ≤ y' := by dsimp [y']; linarith
    have hy'_le : y' ≤ x := by dsimp [y']; linarith
    have hsqy'_le_h' : Real.sqrt y' / 2 ≤ h' := by
      have : Real.sqrt y' ≤ h := Real.sqrt_le_sqrt hy'_le
      linarith
    have hh'_le_sqy' : h' ≤ Real.sqrt y' :=
      Real.sqrt_le_sqrt (by dsimp [y, y']; linarith)
    have h1 := (hQp_sub y' x hy'_le).2
    have hxy' : x - y' = h' := by dsimp [y']; ring
    rw [hxy'] at h1
    have h2 : (OMA.Qp (y' + h') - OMA.Qp y') / h' ≤ OMA.Qb x := by
      rw [show y' + h' = x by dsimp [y']; ring]
      exact (div_le_iff₀ hh'_pos).mpr (by linarith)
    have h3 := (abs_le.mp (qp_diff_bound hRH hy'_ge hsqy'_le_h' hh'_le_sqy')).1
    have hlog_le : Real.log y' ≤ Real.log x := Real.log_le_log (by linarith) hy'_le
    have hsq_le : Real.sqrt y' ≤ Real.sqrt x := Real.sqrt_le_sqrt hy'_le
    have hlog_y'_nn : 0 ≤ Real.log y' := Real.log_nonneg (by linarith)
    have hbd_le : 30000 * Real.sqrt y' * Real.log y' ^ 2 ≤ 30000 * Real.sqrt x * Real.log x ^ 2 := by
      have hsqlog : Real.log y' ^ 2 ≤ Real.log x ^ 2 := by nlinarith only [hlog_y'_nn, hlog_le]
      have hnn : 0 ≤ Real.sqrt y' := Real.sqrt_nonneg y'
      nlinarith only [hsq_le, hsqlog, hnn, hlog_y'_nn, hlogx_ge]
    have hlogsq : 1 ≤ Real.log x ^ 2 := by nlinarith only [hlogx_ge]
    have hterm_h' : h' ≤ Real.sqrt x * Real.log x ^ 2 := by
      have h1' : h' ≤ Real.sqrt x := hh'_le_h
      have h2' : Real.sqrt x ≤ Real.sqrt x * Real.log x ^ 2 :=
        le_mul_of_one_le_right (by positivity) hlogsq
      linarith only [h1', h2']
    have hsub : y' = x - h' := rfl
    have hpos_r : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
    linarith only [h2, h3, hbd_le, hsub, hterm_h', hpos_r]
  exact abs_le.mpr ⟨hlo, hup⟩

end OMA.VonKoch


namespace OMA.Laguerre506313
open Real MeasureTheory Filter Topology Finset

noncomputable def L0 (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * t ^ k / (k.factorial : ℝ)

noncomputable def L1 (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (Nat.choose (n + 1) (k + 1) : ℝ) * t ^ k / (k.factorial : ℝ)

noncomputable def L2 (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 2) : ℝ) * t ^ k / (k.factorial : ℝ)

private lemma nat_succ_mul_choose (n k : ℕ) :
    ((n : ℝ) + 1) * (Nat.choose n k : ℝ) = ((k : ℝ) + 1) * (Nat.choose (n + 1) (k + 1) : ℝ) := by
  by_cases h : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
    rw [Nat.succ_sub_succ] at h2
    have h1R : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast h1
    have h2R : (Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - k).factorial : ℝ) = ((n + 1).factorial : ℝ) := by
      exact_mod_cast h2
    have hfn : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul : (((n : ℝ) + 1) * (Nat.choose n k : ℝ)) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (((k : ℝ) + 1) * (Nat.choose (n + 1) (k + 1) : ℝ)) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      calc _ = ((n : ℝ) + 1) * ((Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
        _ = ((n : ℝ) + 1) * (n.factorial : ℝ) := by rw [h1R]
        _ = ((n + 1).factorial : ℝ) := hfn.symm
        _ = (Nat.choose (n + 1) (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - k).factorial : ℝ) := h2R.symm
        _ = (((k : ℝ) + 1) * (Nat.choose (n + 1) (k + 1) : ℝ)) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
            rw [hfk]; ring
    exact mul_right_cancel₀ (mul_ne_zero hkf hnkf) hmul
  · have h1 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose (n + 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma L1_zero_val (n : ℕ) : L1 n 0 = (n : ℝ) + 1 := by
  dsimp only [L1]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, zero_add, Nat.choose_one_right, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one, one_mul, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div,
    Finset.sum_const_zero, zero_add]
  push_cast; ring

lemma hasDerivAt_L1_succ (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => L1 (n + 1) x) (-L2 n t) t := by
  have hterm : ∀ k ∈ Finset.range (n + 2),
      HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 1) : ℝ) * x ^ k / (k.factorial : ℝ))
        ((-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 1) : ℝ) * ((k : ℝ) * t ^ (k - 1)) / (k.factorial : ℝ)) t :=
    fun k _ => ((hasDerivAt_pow k t).const_mul _).div_const _
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
  dsimp only [L2]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; field_simp [hk1, hkf]

lemma L1_add_L2 (n : ℕ) (t : ℝ) : L1 (n + 1) t + L2 n t = L2 (n + 1) t := by
  dsimp only [L1, L2]
  rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)]
  have hsum : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 1) : ℝ) * t ^ k / (k.factorial : ℝ)) +
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 2) : ℝ) * t ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose (n + 3) (k + 2) : ℝ) * t ^ k / (k.factorial : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (Nat.choose (n + 3) (k + 2) : ℝ) =
        (Nat.choose (n + 2) (k + 1) : ℝ) + (Nat.choose (n + 2) (k + 2) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (n + 2) (k + 1)
    rw [hp]; ring
  have htop : (Nat.choose (n + 2) (n + 2) : ℝ) = (Nat.choose (n + 3) (n + 3) : ℝ) := by
    simp [Nat.choose_self]
  linarith [show (-1 : ℝ) ^ (n + 1) * (Nat.choose (n + 2) (n + 2) : ℝ) * t ^ (n + 1) / ((n + 1).factorial : ℝ) =
    (-1 : ℝ) ^ (n + 1) * (Nat.choose (n + 3) (n + 3) : ℝ) * t ^ (n + 1) / ((n + 1).factorial : ℝ) by rw [htop]]

lemma hasDerivAt_exp_neg_mul_L1 (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.exp (-x) * L1 n x) (-Real.exp (-t) * L2 n t) t := by
  have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h1
  cases n with
  | zero =>
    have hfn : (fun x : ℝ => Real.exp (-x) * L1 0 x) = fun x => Real.exp (-x) := by ext x; simp [L1]
    have hL2 : L2 0 t = 1 := by simp [L2]
    rw [hfn, hL2, mul_one]; exact hd_exp
  | succ m =>
    have hd2 := hasDerivAt_L1_succ m t
    refine (hd_exp.mul hd2).congr_deriv ?_
    have hsum := L1_add_L2 m t
    linear_combination -Real.exp (-t) * hsum

lemma t_mul_L1_eq (n : ℕ) (t : ℝ) :
    t * L1 n t = ((n : ℝ) + 1) * (L0 n t - L0 (n + 1) t) := by
  dsimp only [L0, L1]
  rw [Finset.sum_range_succ (n := n + 1)]
  have hsub : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * t ^ k / (k.factorial : ℝ)) -
      ((∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * t ^ k / (k.factorial : ℝ)) +
        (-1 : ℝ) ^ (n + 1) * (Nat.choose (n + 1) (n + 1) : ℝ) * t ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * ((Nat.choose n (k + 1) : ℝ) - (Nat.choose (n + 1) (k + 1) : ℝ)) * t ^ (k + 1) / ((k + 1).factorial : ℝ)) -
        (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [Nat.choose_self, ← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, sub_self, add_zero]
      refine Finset.sum_congr rfl fun _ _ => by ring
    · simp
  rw [hsub, Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.sum_range_succ (n := n)]
  have hmain : ∑ k ∈ Finset.range n,
      ((n : ℝ) + 1) * ((-1 : ℝ) ^ (k + 1) * ((Nat.choose n (k + 1) : ℝ) - (Nat.choose (n + 1) (k + 1) : ℝ)) *
        t ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      ∑ k ∈ Finset.range n,
      t * ((-1 : ℝ) ^ k * (Nat.choose (n + 1) (k + 1) : ℝ) * t ^ k / (k.factorial : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp : (Nat.choose (n + 1) (k + 1) : ℝ) = (Nat.choose n k : ℝ) + (Nat.choose n (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    have hdiff : (Nat.choose n (k + 1) : ℝ) - (Nat.choose (n + 1) (k + 1) : ℝ) = -(Nat.choose n k : ℝ) := by
      linarith
    have hmul := nat_succ_mul_choose n k
    rw [hdiff, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast; field_simp [hk1, hkf]
    linear_combination t * t ^ k * hmul
  rw [hmain]
  have hlast : t * ((-1 : ℝ) ^ n * (Nat.choose (n + 1) (n + 1) : ℝ) * t ^ n / (n.factorial : ℝ)) =
      -(((n : ℝ) + 1) * ((-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
    rw [Nat.choose_self, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast; field_simp [hn1, hnf]
  linarith

noncomputable def lagDiff (k : ℕ) (t : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | m + 1 => L0 (m + 1) t - L0 m t

private lemma lagDiff_eq_neg_t_mul_L1 (m : ℕ) (t : ℝ) :
    ((m : ℝ) + 1) * lagDiff (m + 1) t = -t * L1 m t := by
  dsimp only [lagDiff]; linarith [t_mul_L1_eq m t]

lemma lagDiff_zero (t : ℝ) : lagDiff 0 t = 1 := rfl

lemma lagDiff_one (t : ℝ) : lagDiff 1 t = -t := by
  simp only [lagDiff, L0, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

private lemma L0_three_term (j : ℕ) (t : ℝ) :
    ((j : ℝ) + 2) * L0 (j + 2) t =
      (2 * (j : ℝ) + 3 - t) * L0 (j + 1) t - ((j : ℝ) + 1) * L0 j t := by
  dsimp only [L0]
  have hpad1 : ∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (Nat.choose (j + 1) i : ℝ) * t ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range (j + 3), (-1 : ℝ) ^ i * (Nat.choose (j + 1) i : ℝ) * t ^ i / (i.factorial : ℝ) := by
    symm; rw [Finset.sum_range_succ]; simp
  have hpad2 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * t ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range (j + 3), (-1 : ℝ) ^ i * (Nat.choose j i : ℝ) * t ^ i / (i.factorial : ℝ) := by
    symm; rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [Nat.choose_eq_zero_of_lt (show j < j + 2 by omega)]
  have hsum_t : t * ∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (Nat.choose (j + 1) i : ℝ) * t ^ i / (i.factorial : ℝ) =
      ∑ i ∈ Finset.range (j + 3),
        if i = 0 then 0 else (-1 : ℝ) ^ (i - 1) * (Nat.choose (j + 1) (i - 1) : ℝ) * t ^ i / ((i - 1).factorial : ℝ) := by
    rw [Finset.sum_range_succ' (n := j + 2), Finset.mul_sum]
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  rw [show (2 * (j : ℝ) + 3 - t) * _ =
      (2 * (j : ℝ) + 3) * (∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (Nat.choose (j + 1) i : ℝ) * t ^ i / (i.factorial : ℝ)) -
      t * (∑ i ∈ Finset.range (j + 2), (-1 : ℝ) ^ i * (Nat.choose (j + 1) i : ℝ) * t ^ i / (i.factorial : ℝ)) by ring]
  rw [hsum_t, hpad1, hpad2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | zero =>
    simp only [↓reduceIte, pow_zero, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, sub_zero]
    ring
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hA : (Nat.choose (j + 2) (r + 1) : ℝ) = (Nat.choose (j + 1) r : ℝ) + (Nat.choose (j + 1) (r + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ (j + 1) r
    have hB : (Nat.choose (j + 1) (r + 1) : ℝ) = (Nat.choose j r : ℝ) + (Nat.choose j (r + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ j r
    have hC := nat_succ_mul_choose j r
    have hD := nat_succ_mul_choose (j + 1) r
    push_cast at hD
    have hbin : ((j : ℝ) + 2) * (Nat.choose (j + 2) (r + 1) : ℝ) =
        (2 * (j : ℝ) + 3) * (Nat.choose (j + 1) (r + 1) : ℝ) +
        ((r : ℝ) + 1) * (Nat.choose (j + 1) r : ℝ) -
        ((j : ℝ) + 1) * (Nat.choose j (r + 1) : ℝ) := by
      nlinarith [hA, hB, hC, hD]
    rw [Nat.factorial_succ, Nat.cast_mul]
    simp_rw [pow_succ (a := (-1 : ℝ)), pow_succ (a := t)]
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    push_cast; field_simp [hr1, hrf]
    linear_combination -(t * t ^ r) * hbin

lemma lagDiff_rec (k : ℕ) (t : ℝ) :
    ((k : ℝ) + 2) * lagDiff (k + 2) t =
      (2 * ((k : ℝ) + 1) - t) * lagDiff (k + 1) t - (k : ℝ) * lagDiff k t := by
  cases k with
  | zero =>
    have h0 := L0_three_term 0 t
    have hL00 : L0 0 t = 1 := by simp [L0]
    have hL01 : L0 1 t = 1 - t := by simp [L0, Finset.sum_range_succ]; ring
    simp only [lagDiff, Nat.cast_zero, zero_add, mul_zero] at h0 ⊢
    rw [show (1 + 1 : ℕ) = 2 by rfl]
    rw [hL00, hL01] at h0 ⊢
    nlinarith
  | succ j =>
    have h1 := L0_three_term (j + 1) t
    have h0 := L0_three_term j t
    dsimp only [lagDiff]
    push_cast at h1 h0 ⊢
    linarith

private lemma deriv_one_sub_sq_iter (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => (1 - z) ^ 2) 0 =
      match j with
      | 0 => (1 : ℂ)
      | 1 => -2
      | 2 => 2
      | _ + 3 => 0 := by
  have hd1 : deriv (fun z : ℂ => (1 - z) ^ 2) = fun z => -2 * (1 - z) := by
    ext z
    have h : HasDerivAt (fun w : ℂ => (1 - w) ^ 2) (2 * (1 - z) ^ (2 - 1) * (0 - 1)) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).pow 2
    rw [h.deriv]; ring
  have hd2 : deriv (fun z : ℂ => -2 * (1 - z)) = fun _ => (2 : ℂ) := by
    ext z
    have h : HasDerivAt (fun w : ℂ => -2 * (1 - w)) (-2 * (0 - 1)) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).const_mul (-2 : ℂ)
    rw [h.deriv]; ring
  have hd3 : deriv (fun _ : ℂ => (2 : ℂ)) = fun _ => (0 : ℂ) := deriv_const' 2
  have hiter3 : ∀ m : ℕ, iteratedDeriv (m + 3) (fun z : ℂ => (1 - z) ^ 2) = fun _ => (0 : ℂ) := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
    | succ q ih =>
      rw [show q + 1 + 3 = (q + 3) + 1 by omega, iteratedDeriv_succ, ih, deriv_const']
  match j with
  | 0 => simp
  | 1 => rw [iteratedDeriv_one, hd1]; ring
  | 2 => rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  | m + 3 => rw [hiter3 m]

private lemma lag_ode_taylor_rec (t : ℝ) (f : ℂ → ℂ) (r : ℝ) (hr0 : 0 < r)
    (hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) r, (1 - z) ^ 2 * deriv f z = -(t : ℂ) * f z)
    (k : ℕ) :
    ((k : ℂ) + 2) * (iteratedDeriv (k + 2) f 0 / ((k + 2).factorial : ℂ)) =
      (2 * ((k : ℂ) + 1) - (t : ℂ)) * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)) -
      (k : ℂ) * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  have heq_ev : (fun z => (1 - z) ^ 2 * deriv f z) =ᶠ[𝓝 (0 : ℂ)] (fun z => -(t : ℂ) * f z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with z hz
    exact hode z hz
  have h0_id : iteratedDeriv (k + 1) (fun z => (1 - z) ^ 2 * deriv f z) 0 =
      iteratedDeriv (k + 1) (fun z => -(t : ℂ) * f z) 0 :=
    (heq_ev.iteratedDeriv (k + 1)).eq_of_nhds
  have h1_sm : ContDiffAt ℂ (k + 1) (fun z : ℂ => (1 - z) ^ 2) 0 := by fun_prop
  have h2_sm : ContDiffAt ℂ (k + 1) (deriv f) 0 :=
    ((hf_an 0 (Metric.mem_ball_self hr0)).deriv).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul h1_sm h2_sm, iteratedDeriv_const_mul_field] at h0_id
  have hid_deriv : ∀ m : ℕ, iteratedDeriv m (deriv f) 0 = iteratedDeriv (m + 1) f 0 := fun m => by
    rw [← iteratedDeriv_succ']
  have hsum_leib : ∑ j ∈ Finset.range (k + 2),
      ((k + 1).choose j : ℂ) * iteratedDeriv j (fun z : ℂ => (1 - z) ^ 2) 0 *
        iteratedDeriv (k + 1 - j) (deriv f) 0 =
      iteratedDeriv (k + 2) f 0 -
      2 * ((k : ℂ) + 1) * iteratedDeriv (k + 1) f 0 +
      ((k : ℂ) + 1) * (k : ℂ) * iteratedDeriv k f 0 := by
    cases k with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add, Nat.choose_zero_right, Nat.choose_self, deriv_one_sub_sq_iter, hid_deriv]
      push_cast; ring
    | succ m =>
      have hsplit : ∑ j ∈ Finset.range (m + 3),
          ((m + 2).choose j : ℂ) * iteratedDeriv j (fun z : ℂ => (1 - z) ^ 2) 0 *
            iteratedDeriv (m + 2 - j) (deriv f) 0 =
          ∑ j ∈ Finset.range 3,
            ((m + 2).choose j : ℂ) * iteratedDeriv j (fun z : ℂ => (1 - z) ^ 2) 0 *
              iteratedDeriv (m + 2 - j) (deriv f) 0 := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
        have hj3 : 3 ≤ j := by simp only [Finset.mem_range] at hj; omega
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hj3
        rw [show 3 + q = q + 3 by omega, deriv_one_sub_sq_iter]; simp
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, deriv_one_sub_sq_iter, hid_deriv]
      have hch2 : ((m + 2).choose 2 : ℂ) = (((m : ℂ) + 2) * ((m : ℂ) + 1)) / 2 := by
        have h1 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd
        have h2 : (2 : ℂ) * ((m + 2).choose 2 : ℂ) = ((m : ℂ) + 2) * ((m : ℂ) + 1) := by exact_mod_cast h1
        linear_combination h2 / 2
      rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, Nat.sub_zero, hch2]
      push_cast; ring
  rw [hsum_leib] at h0_id
  have hfk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
  have hk2 : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne'
  have hfac1 : ((k + 1).factorial : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac2 : ((k + 2).factorial : ℂ) = ((k : ℂ) + 2) * (((k : ℂ) + 1) * (k.factorial : ℂ)) := by
    rw [Nat.factorial_succ]; push_cast; rw [hfac1]; ring
  rw [hfac2, hfac1]
  have hcancel : ((k : ℂ) + 2) * (iteratedDeriv (k + 2) f 0 / (((k : ℂ) + 2) * (((k : ℂ) + 1) * (k.factorial : ℂ)))) =
      iteratedDeriv (k + 2) f 0 / (((k : ℂ) + 1) * (k.factorial : ℂ)) := by
    field_simp [hfk0, hk1, hk2]
  rw [hcancel]
  field_simp [hfk0, hk1]
  linear_combination h0_id

lemma hasSum_lagDiff_cpow {t : ℝ} {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun k : ℕ => (lagDiff k t : ℂ) * u ^ k) (Complex.exp (-(t : ℂ) * u / (1 - u))) := by
  let f : ℂ → ℂ := fun z => Complex.exp (-(t : ℂ) * z / (1 - z))
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro z hz
    have hne : 1 - z ≠ 0 := by
      intro h; have : z = 1 := by linear_combination -h
      rw [this] at hz; simp [Metric.mem_ball] at hz
    exact (((differentiableAt_const _).mul differentiableAt_id).div
      ((differentiableAt_const _).sub differentiableAt_id) hne).cexp.differentiableWithinAt
  obtain ⟨r, hur, hr1⟩ := exists_between hu
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg u) hur
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball 0 r) :=
    ⟨hdiff.mono (Metric.ball_subset_ball hr1.le), by
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact (hdiff.mono (Metric.closedBall_subset_ball hr1)).continuousOn⟩
  let rNN : NNReal := ⟨r, hr0.le⟩
  have hrNN : (0 : NNReal) < rNN := hr0
  have hps_r := hdiff_cl.hasFPowerSeriesOnBall hrNN
  let c : ℕ → ℂ := fun k => cauchyPowerSeries f 0 rNN k (fun _ => 1)
  have hz_enorm : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖z‖ₑ < (rNN : ENNReal) := by
    intro z hz
    have hzn : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [← ofReal_norm, ENNReal.coe_nnreal_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hzn
  have hsum_c : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun k : ℕ => c k * z ^ k) (f z) := by
    intro z hz
    have h1 := hps_r.hasSum (by rw [Metric.mem_eball, edist_zero_right]; exact hz_enorm z hz)
    rw [zero_add] at h1
    refine h1.congr_fun fun k => ?_
    have hsm : (fun _ : Fin k => z) = (fun _ : Fin k => z • (1 : ℂ)) := by ext; simp
    rw [hsm, ContinuousMultilinearMap.map_smul_univ]
    simp [c, Finset.prod_const, smul_eq_mul, mul_comm]
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) r, (1 - z) ^ 2 * deriv f z = -(t : ℂ) * f z := by
    intro z hz
    have hne : 1 - z ≠ 0 := by
      intro h; have : z = 1 := by linear_combination -h
      rw [this] at hz; simp [Metric.mem_ball] at hz; linarith
    have hq : HasDerivAt (fun w : ℂ => -(t : ℂ) * w / (1 - w)) (-(t : ℂ) / (1 - z) ^ 2) z := by
      have h1 := ((hasDerivAt_id z).const_mul (-(t : ℂ))).div ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)) hne
      refine h1.congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; field_simp [hne]; ring
    have hf' : HasDerivAt f (f z * (-(t : ℂ) / (1 - z) ^ 2)) z := by simpa [f] using hq.cexp
    rw [hf'.deriv]; field_simp [hne]
  have hc_eq_id : ∀ k : ℕ, c k = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
    intro k
    have h1 := hps_r.factorial_smul (1 : ℂ) k
    rw [← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at h1
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [c]
    field_simp [hkf]; linear_combination h1
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 r) :=
    fun z hz => hps_r.analyticAt_of_mem (by rw [Metric.mem_eball, edist_zero_right]; exact hz_enorm z hz)
  have hc0 : c 0 = 1 := by rw [hc_eq_id 0]; simp [f]
  have hc1 : c 1 = -(t : ℂ) := by
    rw [hc_eq_id 1]
    have h0 := hode 0 (Metric.mem_ball_self hr0)
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0] at h0
    simp only [sub_zero, one_pow, one_mul, mul_one] at h0
    simp [iteratedDeriv_one, h0]
  have hc_eq_lag : ∀ k : ℕ, c k = (lagDiff k t : ℂ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [hc0, lagDiff_zero]
      | 1 => simp [hc1, lagDiff_one]
      | m + 2 =>
        have h1 := lag_ode_taylor_rec t f r hr0 hf_an hode m
        rw [← hc_eq_id (m + 2), ← hc_eq_id (m + 1), ← hc_eq_id m] at h1
        have h2C : ((m : ℂ) + 2) * (lagDiff (m + 2) t : ℂ) =
            (2 * ((m : ℂ) + 1) - (t : ℂ)) * (lagDiff (m + 1) t : ℂ) - (m : ℂ) * (lagDiff m t : ℂ) := by
          exact_mod_cast lagDiff_rec m t
        rw [ih (m + 1) (by omega), ih m (by omega)] at h1
        have hm2 : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne'
        exact mul_left_cancel₀ hm2 (h1.trans h2C.symm)
  exact (hsum_c u (by simpa [Metric.mem_ball, dist_zero_right] using hur)).congr_fun fun k => by rw [hc_eq_lag k]

private lemma exp_neg_t_circle_le {t r : ℝ} (ht : 0 < t) (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖Complex.exp (-(t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ Real.exp (t / 2) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnz : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1mz : 1 - z ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this, norm_one] at hnz; linarith
  have hzr : z.re = r * Real.cos θ := by
    simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have hzi : z.im = r * Real.sin θ := by
    simp [z, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [hzr, hzi]; nlinarith [hsc]
  have hre_div : (-(t : ℂ) * z / (1 - z)).re = t * (r ^ 2 - r * Real.cos θ) / ‖1 - z‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_inv,
      show (-(t : ℂ) * z) * (starRingEnd ℂ (1 - z) * ((‖1 - z‖ ^ 2 : ℝ) : ℂ)⁻¹) =
        ((-(t : ℂ) * z * starRingEnd ℂ (1 - z)) / ((‖1 - z‖ ^ 2 : ℝ) : ℂ)) by ring,
      Complex.div_ofReal_re]
    congr 1
    simp [Complex.mul_re, Complex.mul_im, hzr, hzi]
    have hcomb : t * (r * Real.sin θ) * (r * Real.sin θ) - t * (r * Real.cos θ) * (1 - r * Real.cos θ) =
        t * (r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - r * Real.cos θ) := by ring
    rw [hcomb, hsc]; ring
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  rw [hre_div, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1mz)), hnorm_sq]
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  nlinarith [ht, hr2]

private lemma circle_parseval_finite (t r : ℝ) (M : ℕ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ^ 2 =
    ∑ k ∈ Finset.range (M + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) := by
  have hmode : ∀ j k : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
      if j = k then (2 * Real.pi : ℂ) else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [hjk, ↓reduceIte]
      set m : ℤ := (j : ℤ) - (k : ℤ)
      have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by omega))
      have hmi : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero hm0 Complex.I_ne_zero
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x : ℝ => Complex.exp ((m : ℂ) * ((x : ℂ) * Complex.I)) / ((m : ℂ) * Complex.I))
            (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I))) θ := by
        intro θ _
        have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * ((x : ℂ) * Complex.I)) ((m : ℂ) * Complex.I) θ := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_mul (m : ℂ)
          simpa using this
        refine (h1.cexp.div_const ((m : ℂ) * Complex.I)).congr_deriv ?_
        field_simp [hmi]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).continuousOn.intervalIntegrable)]
      have hper : Complex.exp ((m : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
        rw [show (m : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hper]; simp
  have hexp_sq : ∀ θ : ℝ,
      (‖∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ^ 2 : ℝ) =
      (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re := by
    intro θ
    set S : ℂ := ∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k
    have h1 : (‖S‖ ^ 2 : ℝ) = (S * starRingEnd ℂ S).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1]; congr 1; dsimp only [S]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_pow, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    rw [show (lagDiff j t : ℂ) * ((r : ℂ) ^ j * Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I))) *
        ((lagDiff k t : ℂ) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * -Complex.I)))) =
        ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
        (Complex.exp ((j : ℂ) * ((θ : ℂ) * Complex.I)) * Complex.exp ((k : ℂ) * ((θ : ℂ) * -Complex.I))) by
      push_cast; rw [pow_add]; ring]
    congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hexp_sq]
  have hint_sum : IntervalIntegrable
      (fun θ : ℝ => ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hre_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).re :=
    Complex.reCLM.intervalIntegral_comp_comm hint_sum
  rw [hre_int, intervalIntegral.integral_finsetSum (fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hinner : ∀ j ∈ Finset.range (M + 1),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ k ∈ Finset.range (M + 1),
          ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
      ((lagDiff j t ^ 2 * r ^ (2 * j) * (2 * Real.pi) : ℝ) : ℂ) := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hterm : ∀ k ∈ Finset.range (M + 1),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((lagDiff j t * lagDiff k t * r ^ (j + k) : ℝ) : ℂ) *
            Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        if j = k then ((lagDiff j t ^ 2 * r ^ (2 * j) * (2 * Real.pi) : ℝ) : ℂ) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, hmode j k]
      split_ifs with hjk
      · subst hjk; push_cast; rw [show j + j = 2 * j by omega, sq]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hj]
  rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

private lemma continuous_lagPoly_norm_sq (t r : ℝ) (M : ℕ) :
    Continuous (fun θ : ℝ =>
      ‖∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ^ 2) := by
  have h1 : Continuous (fun θ : ℝ =>
      ∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) :=
    continuous_finsetSum (Finset.range (M + 1)) fun k _ =>
      continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).pow k)
  exact h1.norm.pow 2

private lemma lagDiff_sq_r_le_of_bound {t r B : ℝ} (M : ℕ)
    (hS_bd : ∀ θ : ℝ, ‖∑ k ∈ Finset.range (M + 1),
      (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ≤ B) :
    ∑ k ∈ Finset.range (M + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) ≤ B ^ 2 := by
  rw [← circle_parseval_finite t r M]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ^ 2 ≤
      (2 * Real.pi) * B ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume) (by positivity)
      ((continuous_lagPoly_norm_sq t r M).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hS_bd θ) 2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  calc (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ^ 2
      ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * B ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = B ^ 2 := by field_simp [hpi.ne']

private lemma summable_lagDiff_norm_mul_pow {t r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ‖(lagDiff k t : ℂ) * ((r : ℂ) ^ k)‖) := by
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr1
  have hr'0 : 0 < r' := lt_trans hr0 hrr'
  have hsum' := hasSum_lagDiff_cpow (t := t) (u := (r' : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr'0.le]; exact hr'1)
  obtain ⟨C, hC⟩ := hsum'.summable.tendsto_atTop_zero.norm.bddAbove_range
  have hgeo : Summable (fun k : ℕ => max C 0 * (r / r') ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hr'0.le) ((div_lt_one hr'0).mpr hrr')).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeo
  have h1 : ‖(lagDiff k t : ℂ) * (r' : ℂ) ^ k‖ ≤ C := hC ⟨k, rfl⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr'0.le] at h1
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_pow]
  have hpow_pos : 0 < r' ^ k := pow_pos hr'0 k
  calc ‖lagDiff k t‖ * r ^ k
      = (‖lagDiff k t‖ * r' ^ k) * (r ^ k / r' ^ k) := by field_simp [hpow_pos.ne']
    _ ≤ max C 0 * (r ^ k / r' ^ k) :=
        mul_le_mul_of_nonneg_right (h1.trans (le_max_left C 0)) (by positivity)

private lemma lagPoly_circle_bound {t r η : ℝ} (ht : 0 < t) (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ)
    (hs_r : Summable (fun k : ℕ => ‖(lagDiff k t : ℂ) * ((r : ℂ) ^ k)‖))
    (hM_tail : ∑' k : ℕ, ‖(lagDiff (k + (M + 1)) t : ℂ) * (r : ℂ) ^ (k + (M + 1))‖ ≤ η) (θ : ℝ) :
    ‖∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ≤
      Real.exp (t / 2) + η := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnz : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsumz := hasSum_lagDiff_cpow (t := t) (u := z) (by rw [hnz]; exact hr1)
  have hsz_eq : ∀ k : ℕ, ‖(lagDiff k t : ℂ) * z ^ k‖ = ‖(lagDiff k t : ℂ) * (r : ℂ) ^ k‖ := fun k => by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hnz, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hsz_norm : Summable (fun k : ℕ => ‖(lagDiff k t : ℂ) * z ^ k‖) := hs_r.congr fun k => (hsz_eq k).symm
  have hsplit := hsumz.summable.sum_add_tsum_nat_add (M + 1)
  rw [hsumz.tsum_eq] at hsplit
  have hdiff_eq : (∑ k ∈ Finset.range (M + 1), (lagDiff k t : ℂ) * z ^ k) =
      Complex.exp (-(t : ℂ) * z / (1 - z)) - ∑' k : ℕ, (lagDiff (k + (M + 1)) t : ℂ) * z ^ (k + (M + 1)) :=
    eq_sub_of_add_eq hsplit
  rw [hdiff_eq]
  have htail_norm : ‖∑' k : ℕ, (lagDiff (k + (M + 1)) t : ℂ) * z ^ (k + (M + 1))‖ ≤ η := by
    calc ‖∑' k : ℕ, (lagDiff (k + (M + 1)) t : ℂ) * z ^ (k + (M + 1))‖
        ≤ ∑' k : ℕ, ‖(lagDiff (k + (M + 1)) t : ℂ) * z ^ (k + (M + 1))‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff (M + 1)).mpr hsz_norm)
      _ = ∑' k : ℕ, ‖(lagDiff (k + (M + 1)) t : ℂ) * (r : ℂ) ^ (k + (M + 1))‖ :=
          tsum_congr fun k => hsz_eq (k + (M + 1))
      _ ≤ η := hM_tail
  have hexp_le : ‖Complex.exp (-(t : ℂ) * z / (1 - z))‖ ≤ Real.exp (t / 2) :=
    exp_neg_t_circle_le ht hr0 hr1 θ
  exact (norm_sub_le _ _).trans (add_le_add hexp_le htail_norm)

private lemma lagDiff_sq_r_le {t r : ℝ} (ht : 0 < t) (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) ≤ Real.exp t := by
  have hs_r := summable_lagDiff_norm_mul_pow (t := t) hr0 hr1
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * r ^ (2 * k)) - Real.exp t
  have hδ0 : 0 < δ := by linarith
  have htail_tend : Tendsto (fun M : ℕ => ∑' k : ℕ, ‖(lagDiff (k + (M + 1)) t : ℂ) * (r : ℂ) ^ (k + (M + 1))‖) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun k => ‖(lagDiff k t : ℂ) * (r : ℂ) ^ k‖)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨η, hη0, hη_sq⟩ : ∃ η : ℝ, 0 < η ∧ (Real.exp (t / 2) + η) ^ 2 < Real.exp t + δ := by
    refine ⟨min 1 (δ / (4 * Real.exp (t / 2) + 2)), by positivity, ?_⟩
    have h1 : min 1 (δ / (4 * Real.exp (t / 2) + 2)) ≤ 1 := min_le_left _ _
    have h2 : min 1 (δ / (4 * Real.exp (t / 2) + 2)) ≤ δ / (4 * Real.exp (t / 2) + 2) := min_le_right _ _
    have hsq : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
    have h3 : min 1 (δ / (4 * Real.exp (t / 2) + 2)) * (4 * Real.exp (t / 2) + 2) ≤ δ :=
      (le_div_iff₀ (by positivity)).mp h2
    have hnn : 0 ≤ min 1 (δ / (4 * Real.exp (t / 2) + 2)) := by positivity
    nlinarith [Real.exp_pos (t / 2)]
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp htail_tend) η hη0
  obtain ⟨M, hMN, hM_tail⟩ : ∃ M : ℕ, N ≤ M ∧
      ∑' k : ℕ, ‖(lagDiff (k + (M + 1)) t : ℂ) * (r : ℂ) ^ (k + (M + 1))‖ < η := by
    refine ⟨max N M0, le_max_left N M0, ?_⟩
    have := hM0 (max N M0) (le_max_right N M0)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at this
  have hM_le : ∑ k ∈ Finset.range (M + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) ≤ (Real.exp (t / 2) + η) ^ 2 :=
    lagDiff_sq_r_le_of_bound (t := t) (r := r) (B := Real.exp (t / 2) + η) M
      (lagPoly_circle_bound ht hr0 hr1 M hs_r hM_tail.le)
  have hmono : ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) ≤
      ∑ k ∈ Finset.range (M + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hMN)) (fun _ _ _ => by positivity)
  have hlt_final : ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) < Real.exp t + δ :=
    lt_of_le_of_lt (hmono.trans hM_le) hη_sq
  have heq_δ : Real.exp t + δ = ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * r ^ (2 * k) := by
    dsimp only [δ]; ring
  rw [heq_δ] at hlt_final
  exact lt_irrefl _ hlt_final

theorem tendsto_L1_div_succ {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => L1 n t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 ≤ Real.exp t := by
    intro N
    have hcont : Continuous (fun r : ℝ => ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * r ^ (2 * k)) := by
      fun_prop
    have hr_t : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h1
    have htend : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2 * (1 - 1 / ((m : ℝ) + 2)) ^ (2 * k))
        atTop (𝓝 (∑ k ∈ Finset.range (N + 1), (lagDiff k t) ^ 2)) := by
      simpa [Function.comp_def] using (hcont.tendsto 1).comp hr_t
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun m => ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h1 : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
      rw [sub_pos, div_lt_one hm_pos]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : 1 - 1 / ((m : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hm_pos]
    exact lagDiff_sq_r_le ht h1 h2 N
  have hsumm : Summable (fun k : ℕ => (lagDiff k t) ^ 2) :=
    summable_of_sum_range_le (c := Real.exp t) (fun _ => sq_nonneg _) fun n => by
      cases n with
      | zero => simp; positivity
      | succ m => exact hsum_le m
  have hsq_zero : Tendsto (fun k : ℕ => (lagDiff k t) ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  have hlag_zero : Tendsto (fun k : ℕ => lagDiff k t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsq_zero ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsq_zero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (lagDiff k t), abs_nonneg (lagDiff k t)]
  have hshift : Tendsto (fun n : ℕ => -lagDiff (n + 1) t / t) atTop (𝓝 0) := by
    simpa using ((hlag_zero.comp (tendsto_add_atTop_nat 1)).neg).div_const t
  refine hshift.congr fun n => ?_
  have h1 := lagDiff_eq_neg_t_mul_L1 n t
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [ht.ne', hn1]
  linarith

private lemma iteratedDeriv_exp_neg (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun x : ℝ => Real.exp (-x)) t = (-1 : ℝ) ^ j * Real.exp (-t) := by
  induction j generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun x : ℝ => Real.exp (-x)) = fun x => (-1 : ℝ) ^ m * Real.exp (-x) from funext ih]
    have hd_e : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    rw [(hd_e.const_mul ((-1 : ℝ) ^ m)).deriv, pow_succ]; ring

private lemma iteratedDeriv_pow_nat (m j : ℕ) (x : ℝ) (hj : j ≤ m) :
    iteratedDeriv j (fun y : ℝ => y ^ m) x = ((m.descFactorial j : ℕ) : ℝ) * x ^ (m - j) := by
  induction j generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv r (fun y : ℝ => y ^ m) = fun y => ((m.descFactorial r : ℕ) : ℝ) * y ^ (m - r) :=
      funext fun y => ih y (by omega)
    rw [hfn]
    have hd := (hasDerivAt_pow (m - r) x).const_mul ((m.descFactorial r : ℕ) : ℝ)
    rw [hd.deriv, Nat.descFactorial_succ, Nat.cast_mul, show m - (r + 1) = m - r - 1 by omega]; ring

lemma rodrigues_L2 (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x : ℝ => x ^ (n + 2) * Real.exp (-x)) t =
      (n.factorial : ℝ) * t ^ 2 * Real.exp (-t) * L2 n t := by
  have h1 : ContDiffAt ℝ n (fun x : ℝ => x ^ (n + 2)) t := (contDiff_id.pow (n + 2)).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℝ n (fun x : ℝ => Real.exp (-x)) t := (Real.contDiff_exp.comp contDiff_neg).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul h1 h2]
  dsimp only [L2]
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rw [iteratedDeriv_pow_nat (n + 2) (n - k) t (by omega), iteratedDeriv_exp_neg k t,
    show n + 2 - (n - k) = k + 2 by omega, Nat.choose_symm hkn]
  have hfac_eq : (Nat.choose n k : ℝ) * ((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ) =
      (n.factorial : ℝ) * (Nat.choose (n + 2) (k + 2) : ℝ) / (k.factorial : ℝ) := by
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2f : ((k + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have h2 : (Nat.choose (n + 2) (k + 2) : ℝ) * ((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ) = ((n + 2).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show k + 2 ≤ n + 2 by omega)
      rw [show n + 2 - (k + 2) = n - k by omega] at this
      exact_mod_cast this
    have h3 : ((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ) * ((k + 2).factorial : ℝ) = ((n + 2).factorial : ℝ) := by
      have := Nat.factorial_mul_descFactorial (show n - k ≤ n + 2 by omega)
      rw [show n + 2 - (n - k) = k + 2 by omega] at this
      have h3' : ((k + 2).factorial : ℝ) * ((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ) = ((n + 2).factorial : ℝ) := by
        exact_mod_cast this
      linarith
    field_simp [hkf]
    have hLHS : (Nat.choose n k : ℝ) * ((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ) * (k.factorial : ℝ) *
        (((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by
      calc _ = ((Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
              (((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ) * ((k + 2).factorial : ℝ)) := by ring
        _ = (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by rw [h1, h3]
    have hRHS : (n.factorial : ℝ) * (Nat.choose (n + 2) (k + 2) : ℝ) *
        (((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by
      calc _ = (n.factorial : ℝ) * ((Nat.choose (n + 2) (k + 2) : ℝ) * ((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
        _ = (n.factorial : ℝ) * ((n + 2).factorial : ℝ) := by rw [h2]
    exact mul_right_cancel₀ (mul_ne_zero h2f hnkf) (hLHS.trans hRHS.symm)
  calc (Nat.choose n k : ℝ) * (((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ) * t ^ (k + 2)) *
        ((-1 : ℝ) ^ k * Real.exp (-t))
      = ((Nat.choose n k : ℝ) * ((Nat.descFactorial (n + 2) (n - k) : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ k * t ^ (k + 2) * Real.exp (-t)) := by ring
    _ = ((n.factorial : ℝ) * (Nat.choose (n + 2) (k + 2) : ℝ) / (k.factorial : ℝ)) *
        ((-1 : ℝ) ^ k * t ^ (k + 2) * Real.exp (-t)) := by rw [hfac_eq]
    _ = (n.factorial : ℝ) * t ^ 2 * Real.exp (-t) *
        ((-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 2) : ℝ) * t ^ k / (k.factorial : ℝ)) := by
        rw [pow_add]; ring

theorem integral_L2_sq (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) * (L2 n t) ^ 2 =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
  let g : ℝ → ℝ := fun x => x ^ (n + 2) * Real.exp (-x)
  have hpow_exp_int : ∀ m : ℕ, IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-x)) (Set.Ioi 0) := fun m => by
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((m : ℝ) + 1 - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by positivity)
    refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, Real.rpow_natCast]; ring
  have hpow_exp_zero : ∀ m : ℕ, Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
  have hg_form : ∀ j : ℕ, j ≤ n →
      ∀ x : ℝ, iteratedDeriv j g x =
        ∑ r ∈ Finset.range (j + 1),
          ((j.choose r : ℝ) * ((n + 2).descFactorial r : ℝ) * (-1 : ℝ) ^ (j - r)) *
            (x ^ (n + 2 - r) * Real.exp (-x)) := by
    intro j hj x
    have h1 : ContDiffAt ℝ j (fun y : ℝ => y ^ (n + 2)) x := (contDiff_id.pow (n + 2)).contDiffAt.of_le le_top
    have h2 : ContDiffAt ℝ j (fun y : ℝ => Real.exp (-y)) x := (Real.contDiff_exp.comp contDiff_neg).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_mul h1 h2]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [iteratedDeriv_pow_nat (n + 2) r x (by omega), iteratedDeriv_exp_neg (j - r) x]; ring
  have hL2_deriv : ∀ k : ℕ, k ≤ n →
      ∀ x : ℝ, iteratedDeriv k (L2 n) x =
        ∑ m ∈ Finset.range (n + 1 - k),
          (-1 : ℝ) ^ (m + k) * (Nat.choose (n + 2) (m + k + 2) : ℝ) * x ^ m / (m.factorial : ℝ) := by
    intro k hk
    induction k with
    | zero => intro x; simp [L2]
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv j (L2 n) = fun y =>
        ∑ m ∈ Finset.range (n + 1 - j),
          (-1 : ℝ) ^ (m + j) * (Nat.choose (n + 2) (m + j + 2) : ℝ) * y ^ m / (m.factorial : ℝ)
        from funext (ih (by omega))]
      have hterm : ∀ m ∈ Finset.range (n + 1 - j),
          HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ (m + j) * (Nat.choose (n + 2) (m + j + 2) : ℝ) * y ^ m / (m.factorial : ℝ))
            ((-1 : ℝ) ^ (m + j) * (Nat.choose (n + 2) (m + j + 2) : ℝ) * ((m : ℝ) * x ^ (m - 1)) / (m.factorial : ℝ)) x :=
        fun m _ => ((hasDerivAt_pow m x).const_mul _).div_const _
      rw [(HasDerivAt.fun_sum hterm).deriv]
      rw [show n + 1 - j = (n + 1 - (j + 1)) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, show m + 1 + j = m + (j + 1) by omega]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast; field_simp [hm1, hmf]
  have hL2_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) (L2 n) := by
    unfold L2; fun_prop
  have hg_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) g := by
    dsimp only [g]; fun_prop
  have hibp_step : ∀ k : ℕ, k < n →
      ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv k (L2 n) t * iteratedDeriv (n - k) g t =
        -(∫ t in Set.Ioi (0 : ℝ), iteratedDeriv (k + 1) (L2 n) t * iteratedDeriv (n - k - 1) g t) := by
    intro k hk
    let u := iteratedDeriv k (L2 n)
    let u' := iteratedDeriv (k + 1) (L2 n)
    let v := iteratedDeriv (n - k - 1) g
    let v' := iteratedDeriv (n - k) g
    have hu_diff : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => by
      have hd := (hL2_sm.differentiable_iteratedDeriv k (by simp)).differentiableAt (x := t)
      have heq : deriv u t = u' t := (iteratedDeriv_succ (f := L2 n) (n := k)).symm ▸ rfl
      exact heq ▸ hd.hasDerivAt
    have hv_diff : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
      have hd := (hg_sm.differentiable_iteratedDeriv (n - k - 1) (by simp)).differentiableAt (x := t)
      have heq : deriv v t = v' t := by
        dsimp only [v, v']; rw [← iteratedDeriv_succ, show n - k - 1 + 1 = n - k by omega]
      exact heq ▸ hd.hasDerivAt
    have hv0 : v 0 = 0 := by
      dsimp only [v]; rw [hg_form (n - k - 1) (by omega) 0]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrle : r ≤ n - k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpos : n + 2 - r ≠ 0 := by omega
      simp [zero_pow hpos]
    have hint_prod : ∀ a b : ℕ, a ≤ n → b ≤ n →
        IntegrableOn (fun t : ℝ => iteratedDeriv a (L2 n) t * iteratedDeriv b g t) (Set.Ioi 0) := by
      intro a b ha hb
      have hfn : (fun t : ℝ => iteratedDeriv a (L2 n) t * iteratedDeriv b g t) =
          fun t => ∑ m ∈ Finset.range (n + 1 - a), ∑ r ∈ Finset.range (b + 1),
            ((-1 : ℝ) ^ (m + a) * (Nat.choose (n + 2) (m + a + 2) : ℝ) / (m.factorial : ℝ) *
              ((b.choose r : ℝ) * ((n + 2).descFactorial r : ℝ) * (-1 : ℝ) ^ (b - r))) *
            (t ^ (m + (n + 2 - r)) * Real.exp (-t)) := by
        ext t
        rw [hL2_deriv a ha t, hg_form b hb t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]; ring
      rw [hfn]
      exact MeasureTheory.integrable_finsetSum _ fun m _ => MeasureTheory.integrable_finsetSum _ fun r _ =>
        (hpow_exp_int _).const_mul _
    have huv_zero : Tendsto (fun t : ℝ => u t * v t) atTop (𝓝 0) := by
      have hfn : (fun t : ℝ => u t * v t) =
          fun t => ∑ m ∈ Finset.range (n + 1 - k), ∑ r ∈ Finset.range (n - k - 1 + 1),
            ((-1 : ℝ) ^ (m + k) * (Nat.choose (n + 2) (m + k + 2) : ℝ) / (m.factorial : ℝ) *
              (((n - k - 1).choose r : ℝ) * ((n + 2).descFactorial r : ℝ) * (-1 : ℝ) ^ (n - k - 1 - r))) *
            (t ^ (m + (n + 2 - r)) * Real.exp (-t)) := by
        ext t; dsimp only [u, v]
        rw [hL2_deriv k (by omega) t, hg_form (n - k - 1) (by omega) t, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_add]; ring
      rw [hfn]
      have ht0 : Tendsto (fun t : ℝ => ∑ m ∈ Finset.range (n + 1 - k), ∑ r ∈ Finset.range (n - k - 1 + 1),
          ((-1 : ℝ) ^ (m + k) * (Nat.choose (n + 2) (m + k + 2) : ℝ) / (m.factorial : ℝ) *
            (((n - k - 1).choose r : ℝ) * ((n + 2).descFactorial r : ℝ) * (-1 : ℝ) ^ (n - k - 1 - r))) *
          (t ^ (m + (n + 2 - r)) * Real.exp (-t))) atTop (𝓝 (∑ _m ∈ Finset.range (n + 1 - k), ∑ _r ∈ Finset.range (n - k - 1 + 1), (0 : ℝ))) :=
        tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun r _ => by
          simpa using (hpow_exp_zero (m + (n + 2 - r))).const_mul _
      simpa using ht0
    have hint1 := hint_prod k (n - k) (by omega) (by omega)
    have hint2 := hint_prod (k + 1) (n - k - 1) (by omega) (by omega)
    have hftc : ∀ R : ℝ, 0 ≤ R →
        (∫ t in (0 : ℝ)..R, u t * v' t) + (∫ t in (0 : ℝ)..R, u' t * v t) = u R * v R := by
      intro R _
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun x => u x * v x) (u' t * v t + u t * v' t) t :=
        fun t _ => (hu_diff t).mul (hv_diff t)
      have hc1 : Continuous u' := hL2_sm.continuous_iteratedDeriv (k + 1) le_top
      have hc2 : Continuous v := hg_sm.continuous_iteratedDeriv (n - k - 1) le_top
      have hc3 : Continuous u := hL2_sm.continuous_iteratedDeriv k le_top
      have hc4 : Continuous v' := hg_sm.continuous_iteratedDeriv (n - k) le_top
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc1.mul hc2).add (hc3.mul hc4)).continuousOn.intervalIntegrable
      rw [intervalIntegral.integral_add (f := fun t => u' t * v t) (g := fun t => u t * v' t)
        (hc1.mul hc2).continuousOn.intervalIntegrable (hc3.mul hc4).continuousOn.intervalIntegrable,
        hv0, mul_zero, sub_zero] at h1
      linarith
    have ht1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) (μ := volume) hint1 tendsto_id
    have ht2 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) (μ := volume) hint2 tendsto_id
    have hsum_t := ht1.add ht2
    have hsum_0 : Tendsto (fun R : ℝ => (∫ t in (0 : ℝ)..R, u t * v' t) + ∫ t in (0 : ℝ)..R, u' t * v t)
        atTop (𝓝 0) := huv_zero.congr' (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR; exact (hftc R hR).symm)
    linarith [tendsto_nhds_unique hsum_t hsum_0]
  have hiter : ∀ k : ℕ, k ≤ n →
      ∫ t in Set.Ioi (0 : ℝ), L2 n t * iteratedDeriv n g t =
        (-1 : ℝ) ^ k * ∫ t in Set.Ioi (0 : ℝ), iteratedDeriv k (L2 n) t * iteratedDeriv (n - k) g t := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [ih (by omega), hibp_step j (by omega), show n - j - 1 = n - (j + 1) by omega, pow_succ]
      ring
  have htop := hiter n le_rfl
  rw [Nat.sub_self, iteratedDeriv_zero] at htop
  have hDn_L2 : ∀ t : ℝ, iteratedDeriv n (L2 n) t = (-1 : ℝ) ^ n := fun t => by
    rw [hL2_deriv n le_rfl t]; simp [Nat.choose_self]
  simp_rw [hDn_L2] at htop
  rw [MeasureTheory.integral_const_mul] at htop
  have hgamma : ∫ t in Set.Ioi (0 : ℝ), g t = ((n + 2).factorial : ℝ) := by
    dsimp only [g]
    have h1 := Real.Gamma_eq_integral (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + 1 by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h1
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]; ring
  rw [hgamma] at htop
  have hLHS : ∫ t in Set.Ioi (0 : ℝ), L2 n t * iteratedDeriv n g t =
      (n.factorial : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) * (L2 n t) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [rodrigues_L2 n t]; ring
  rw [hLHS] at htop
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hfac2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hres : (n.factorial : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) * (L2 n t) ^ 2 =
      (n.factorial : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    calc _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ((n + 2).factorial : ℝ)) := htop
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n + 2).factorial : ℝ) := by ring
      _ = (n.factorial : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by rw [hsign, one_mul, hfac2]; ring
  exact mul_left_cancel₀ hnf hres

end OMA.Laguerre506313


namespace OMA.Cramer506313
open Real MeasureTheory Filter Topology Finset

lemma chebyshev_psi_eq_Qb {x : ℝ} (_hx : 0 ≤ x) : Chebyshev.psi x = OMA.Qb x := by
  rw [Chebyshev.psi, OMA.Qb]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega

lemma psi_exp_sub_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |Chebyshev.psi (Real.exp t) - Real.exp t| ≤ C * Real.exp (t / 2) * (t ^ 2 + 1) := by
  have hvk := OMA.VonKoch.von_koch_psi hRH
  refine ⟨max 35000 (OMA.Qb 36 + 36), by positivity, fun t ht => ?_⟩
  by_cases h36 : 36 ≤ Real.exp t
  · have h1 := hvk (Real.exp t) h36
    rw [Real.log_exp, Real.sqrt_eq_rpow, ← Real.exp_mul, show t * (1 / 2 : ℝ) = t / 2 by ring] at h1
    have hC : (35000 : ℝ) ≤ max 35000 (OMA.Qb 36 + 36) := le_max_left _ _
    have ht_le : t ^ 2 ≤ t ^ 2 + 1 := by linarith
    calc |Chebyshev.psi (Real.exp t) - Real.exp t|
        ≤ 35000 * Real.exp (t / 2) * t ^ 2 := h1
      _ ≤ max 35000 (OMA.Qb 36 + 36) * Real.exp (t / 2) * (t ^ 2 + 1) := by gcongr
  · push Not at h36
    rw [chebyshev_psi_eq_Qb (Real.exp_pos t).le]
    have hqb_nn : 0 ≤ OMA.Qb (Real.exp t) := OMA.RobinHadamard.Qam _
    have hqb_le : OMA.Qb (Real.exp t) ≤ OMA.Qb 36 := OMA.RobinHadamard.Qz h36.le
    have habs : |OMA.Qb (Real.exp t) - Real.exp t| ≤ OMA.Qb 36 + 36 := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos t]
    have hC : OMA.Qb 36 + 36 ≤ max 35000 (OMA.Qb 36 + 36) := le_max_right _ _
    have he1 : (1 : ℝ) ≤ Real.exp (t / 2) := Real.one_le_exp (by linarith)
    have ht1 : (1 : ℝ) ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg t]
    calc |OMA.Qb (Real.exp t) - Real.exp t|
        ≤ OMA.Qb 36 + 36 := habs
      _ ≤ max 35000 (OMA.Qb 36 + 36) * 1 * 1 := by linarith
      _ ≤ max 35000 (OMA.Qb 36 + 36) * Real.exp (t / 2) * (t ^ 2 + 1) := by gcongr

lemma integrableOn_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-a * t)) (Set.Ioi 0) := by
  have hint : Integrable (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x) * x ^ k) u) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (k : ℝ) + 1)).congr_fun
        (fun x _ => by simp [Real.rpow_natCast]) measurableSet_Ioi)
  have hcomp := (hint.comp_mul_left' ha.ne').const_mul (a ^ k)⁻¹
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hcomp.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · have hat : 0 < a * t := mul_pos ha ht
    simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr hat)]
    rw [mul_pow, show -(a * t) = -a * t by ring]
    have hak : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
    field_simp [hak]
  · have hat : ¬ 0 < a * t := fun h => ht (pos_of_mul_pos_right h ha.le)
    simp [Set.indicator, ht, hat]

noncomputable def laplaceErr (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * ((Chebyshev.psi (Real.exp t) - Real.exp t : ℝ) : ℂ)

lemma measurable_psi_exp : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t)) := by
  have h1 : Measurable (fun t : ℝ => OMA.Qb (Real.exp t)) :=
    OMA.RobinHadamard.Qz.measurable.comp Real.continuous_exp.measurable
  have heq : (fun t : ℝ => Chebyshev.psi (Real.exp t)) = fun t => OMA.Qb (Real.exp t) :=
    funext fun t => chebyshev_psi_eq_Qb (Real.exp_pos t).le
  rwa [heq]

lemma integrableOn_laplaceErr (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((Chebyshev.psi (Real.exp t) - Real.exp t : ℝ) : ℂ))
      (Set.Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := psi_exp_sub_bound hRH
  set a : ℝ := s.re - 1 / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hdom : IntegrableOn (fun t : ℝ => C * (t ^ 2 * Real.exp (-a * t) + Real.exp (-a * t))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg ha 2).add (by simpa using integrableOn_pow_mul_exp_neg ha 0)).const_mul C
  have hmeas : Measurable (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((Chebyshev.psi (Real.exp t) - Real.exp t : ℝ) : ℂ)) :=
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-s * (t : ℂ)))).measurable.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_psi_exp.sub Real.continuous_exp.measurable))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre]
  calc Real.exp (-s.re * t) * |Chebyshev.psi (Real.exp t) - Real.exp t|
      ≤ Real.exp (-s.re * t) * (C * Real.exp (t / 2) * (t ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left (hbd t ht.out.le) (Real.exp_pos _).le
    _ = C * (t ^ 2 * (Real.exp (-s.re * t) * Real.exp (t / 2)) + (Real.exp (-s.re * t) * Real.exp (t / 2))) := by ring
    _ = C * (t ^ 2 * Real.exp (-a * t) + Real.exp (-a * t)) := by
        rw [← Real.exp_add, show -s.re * t + t / 2 = -a * t by dsimp only [a]; ring]

lemma analyticOnNhd_laplaceErr (hRH : RiemannHypothesis) :
    AnalyticOnNhd ℂ laplaceErr {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ => ?_) hopen
  obtain ⟨C, _, hbd⟩ := psi_exp_sub_bound hRH
  set r : ℝ := (s₀.re - 1 / 2) / 2
  have hr : 0 < r := by dsimp only [r]; linarith [hs₀.out]
  let F : ℂ → ℝ → ℂ := fun s t => Complex.exp (-s * (t : ℂ)) * ((Chebyshev.psi (Real.exp t) - Real.exp t : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t => -(t : ℂ) * Complex.exp (-s * (t : ℂ)) * ((Chebyshev.psi (Real.exp t) - Real.exp t : ℝ) : ℂ)
  let bound : ℝ → ℝ := fun t => C * (t ^ 3 * Real.exp (-r * t) + t * Real.exp (-r * t))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    exact (integrableOn_laplaceErr hRH hs).aestronglyMeasurable
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi 0)) := integrableOn_laplaceErr hRH hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi 0)) := by
    have h2 : Continuous (fun t : ℝ => -(t : ℂ)) := by fun_prop
    exact (h2.aestronglyMeasurable.mul hF_int.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun t => by dsimp only [F, F', Pi.mul_apply]; ring)
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (((integrableOn_pow_mul_exp_neg hr 3).add (integrableOn_pow_mul_exp_neg hr 1)).const_mul C).congr
      (Filter.Eventually.of_forall fun t => by simp [bound])
  have hbound_le : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ s ∈ Metric.ball s₀ r, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := ht.out
    have hsre : 1 / 2 + r ≤ s.re := by
      have hdist : |s.re - s₀.re| < r := (Complex.abs_re_le_norm (s - s₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
      dsimp only [r] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
      Real.norm_of_nonneg ht0.le, Real.norm_eq_abs]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]
    have hexp_le : Real.exp (-s.re * t) ≤ Real.exp (-(1 / 2 + r) * t) := Real.exp_le_exp.mpr (by nlinarith)
    calc t * Real.exp (-s.re * t) * |Chebyshev.psi (Real.exp t) - Real.exp t|
        ≤ t * Real.exp (-(1 / 2 + r) * t) * (C * Real.exp (t / 2) * (t ^ 2 + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le ht0.le) (hbd t ht0.le) (abs_nonneg _) (by positivity)
      _ = C * (t ^ 3 * (Real.exp (-(1 / 2 + r) * t) * Real.exp (t / 2)) + t * (Real.exp (-(1 / 2 + r) * t) * Real.exp (t / 2))) := by ring
      _ = C * (t ^ 3 * Real.exp (-r * t) + t * Real.exp (-r * t)) := by
          rw [← Real.exp_add, show -(1 / 2 + r) * t + t / 2 = -r * t by ring]
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ s ∈ Metric.ball s₀ r, HasDerivAt (fun z => F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ s _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun z : ℂ => -z * (t : ℂ)) (-(t : ℂ)) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const (t : ℂ))
    exact (h1.cexp.mul_const _).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    hF_meas hF_int hF'_meas hbound_le hbound_int hderiv).2.differentiableAt.differentiableWithinAt

private lemma integral_cexp_Ioi {z : ℂ} (hz : 0 < z.re) (a : ℝ) :
    ∫ t in Set.Ioi a, Complex.exp (-z * (t : ℂ)) = Complex.exp (-z * (a : ℂ)) / z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi a) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-z.re * t)) (Set.Ioi a) :=
      integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) a
    refine h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]; simp
  have htend := intervalIntegral_tendsto_integral_Ioi (a := a) (μ := volume) hint tendsto_id
  have hftc : ∀ R : ℝ, ∫ t in a..R, Complex.exp (-z * (t : ℂ)) =
      (Complex.exp (-z * (a : ℂ)) - Complex.exp (-z * (R : ℂ))) / z := fun R => by
    have hd : ∀ t ∈ Set.uIcc a R,
        HasDerivAt (fun x : ℝ => -Complex.exp (-z * (x : ℂ)) / z) (Complex.exp (-z * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      refine (h1.cexp.neg.div_const z).congr_deriv ?_; field_simp [hz0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).continuousOn.intervalIntegrable)]
    ring
  have hlim : Tendsto (fun R : ℝ => (Complex.exp (-z * (a : ℂ)) - Complex.exp (-z * (R : ℂ))) / z)
      atTop (𝓝 (Complex.exp (-z * (a : ℂ)) / z)) := by
    have hexp0 : Tendsto (fun R : ℝ => Complex.exp (-z * (R : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun R : ℝ => Real.exp (-z.re * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -z.re < 0) tendsto_id)
      refine h1.congr fun R => by rw [Complex.norm_exp]; simp
    simpa using (tendsto_const_nhds.sub hexp0).div_const z
  exact tendsto_nhds_unique htend (hlim.congr fun R => (hftc R).symm)

lemma laplaceErr_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    laplaceErr s = -deriv riemannZeta s / (s * riemannZeta s) - 1 / (s - 1) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hsre0 : 0 < s.re := by linarith
  have hint_e : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * ((Real.exp t : ℝ) : ℂ)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(s.re - 1) * t)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (a := -(s.re - 1)) (by linarith) 0
    refine h1.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, ← Real.exp_add]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre, show -s.re * t + t = -(s.re - 1) * t by ring]
  have hval_e : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * ((Real.exp t : ℝ) : ℂ) = 1 / (s - 1) := by
    have hcongr : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) * ((Real.exp t : ℝ) : ℂ) = Complex.exp (-(s - 1) * (t : ℂ)) := fun t => by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
    simp_rw [hcongr]
    simpa using integral_cexp_Ioi (z := s - 1) (by simp; linarith) 0
  -- Termwise series for ψ(e^t)
  let term : ℕ → ℝ → ℂ := fun m t =>
    if 1 ≤ m ∧ Real.log (m : ℝ) ≤ t then Complex.exp (-s * (t : ℂ)) * (ArithmeticFunction.vonMangoldt m : ℂ) else 0
  have hterm_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) (volume.restrict (Set.Ioi 0)) := fun m => by
    dsimp only [term]
    by_cases hm : 1 ≤ m
    · simp only [hm, true_and]
      have hcont : Continuous (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (ArithmeticFunction.vonMangoldt m : ℂ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
      exact (hcont.aestronglyMeasurable.indicator (measurableSet_Ici (a := Real.log (m : ℝ)))).congr
        (Filter.Eventually.of_forall fun t => by by_cases h : Real.log (m : ℝ) ≤ t <;> simp [h, Set.indicator])
    · simp only [hm, false_and, ↓reduceIte]; exact aestronglyMeasurable_const
  have hterm_int : ∀ m : ℕ, ∫ t in Set.Ioi (0 : ℝ), term m t =
      LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) s m / s := fun m => by
    dsimp only [term]
    by_cases hm : m = 0
    · subst hm; simp [LSeries.term]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have heq : (fun t : ℝ => if 1 ≤ m ∧ Real.log (m : ℝ) ≤ t then
          Complex.exp (-s * (t : ℂ)) * (ArithmeticFunction.vonMangoldt m : ℂ) else 0) =
          (Set.Ici (Real.log (m : ℝ))).indicator (fun t => Complex.exp (-s * (t : ℂ)) * (ArithmeticFunction.vonMangoldt m : ℂ)) := by
        ext t; by_cases h : Real.log (m : ℝ) ≤ t <;> simp [hm1, h, Set.indicator]
      rw [heq, MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hinter : ((Set.Ici (Real.log (m : ℝ)) ∩ Set.Ioi (0 : ℝ)) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log (m : ℝ)) := by
        have h1 : Set.Ioi (Real.log (m : ℝ)) ⊆ Set.Ici (Real.log (m : ℝ)) ∩ Set.Ioi (0 : ℝ) :=
          fun t ht => ⟨ht.out.le, lt_of_le_of_lt hlog_nn ht.out⟩
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
        · have hdiff : (Set.Ici (Real.log (m : ℝ)) ∩ Set.Ioi (0 : ℝ)) \ Set.Ioi (Real.log (m : ℝ)) ⊆ {Real.log (m : ℝ)} := by
            intro t ⟨⟨h1', _⟩, h2'⟩; simp only [Set.mem_Ioi, not_lt] at h2'; exact le_antisymm h2' h1'
          exact measure_mono_null hdiff (measure_singleton _)
        · rw [Set.sdiff_eq_empty.mpr h1]; exact measure_empty
      rw [Measure.restrict_congr_set hinter, MeasureTheory.integral_mul_const, integral_cexp_Ioi hsre0 (Real.log (m : ℝ))]
      have hpow : Complex.exp (-s * ((Real.log (m : ℝ) : ℝ) : ℂ)) = ((m : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm), ← Complex.exp_neg]
        congr 1
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hmpos.le]; ring
      rw [hpow, LSeries.term, if_neg hm]
      field_simp [hs0]
  have hterm_norm : ∀ m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term m t‖ₑ =
      ENNReal.ofReal (ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) / s.re) := fun m => by
    by_cases hm : m = 0
    · subst hm; simp [term]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have hint_c : IntegrableOn (term m) (Set.Ioi 0) := by
        have h1 : IntegrableOn (fun t : ℝ => Real.exp (-s.re * t) * ArithmeticFunction.vonMangoldt m) (Set.Ioi 0) :=
          (integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0).mul_const _
        refine h1.mono' (hterm_meas m) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        dsimp only [term]
        split_ifs
        · rw [norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
          rw [hre]
        · rw [norm_zero]; positivity
      rw [← ofReal_integral_norm_eq_lintegral_enorm hint_c]
      congr 1
      have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), ‖term m t‖ =
          (Set.Ici (Real.log (m : ℝ))).indicator (fun t => Real.exp (-s.re * t) * ArithmeticFunction.vonMangoldt m) t := by
        intro t _; dsimp only [term]
        by_cases h : Real.log (m : ℝ) ≤ t
        · simp only [hm1, h, and_self, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr h),
            norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
          rw [hre]
        · simp [hm1, h, Set.indicator]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
      have hinter : ((Set.Ici (Real.log (m : ℝ)) ∩ Set.Ioi (0 : ℝ)) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log (m : ℝ)) := by
        have h1 : Set.Ioi (Real.log (m : ℝ)) ⊆ Set.Ici (Real.log (m : ℝ)) ∩ Set.Ioi (0 : ℝ) :=
          fun t ht => ⟨ht.out.le, lt_of_le_of_lt hlog_nn ht.out⟩
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
        · exact measure_mono_null (fun t ⟨⟨h1', _⟩, h2'⟩ => by
            simp only [Set.mem_Ioi, not_lt] at h2'; exact le_antisymm h2' h1') (measure_singleton _)
        · rw [Set.sdiff_eq_empty.mpr h1]; exact measure_empty
      rw [Measure.restrict_congr_set hinter, MeasureTheory.integral_mul_const]
      have hexp_int : ∫ t in Set.Ioi (Real.log (m : ℝ)), Real.exp (-s.re * t) =
          Real.exp (-s.re * Real.log (m : ℝ)) / s.re := by
        have := integral_exp_mul_Ioi (a := -s.re) (by linarith) (Real.log (m : ℝ))
        simpa [div_eq_mul_inv] using this
      rw [hexp_int, Real.rpow_def_of_pos hmpos, show Real.log (m : ℝ) * -s.re = -s.re * Real.log (m : ℝ) by ring]
      ring
  have hsum_enorm : ∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term m t‖ₑ ≠ ⊤ := by
    simp_rw [hterm_norm]
    have hsumm : Summable (fun m : ℕ => ArithmeticFunction.vonMangoldt m * (m : ℝ) ^ (-s.re) / s.re) := by
      have hLS := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.div_const s.re
      refine hLS.congr fun m => ?_
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term]
      · have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [LSeries.term, if_neg hm, norm_div, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmpos,
          Real.rpow_neg hmpos.le, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hpsi_sum : ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * (Chebyshev.psi (Real.exp t) : ℂ) = ∑' m : ℕ, term m t := by
    intro t ht
    rw [chebyshev_psi_eq_Qb (Real.exp_pos t).le, OMA.Qb, Complex.ofReal_sum, Finset.mul_sum]
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have ⟨hm1, hmt⟩ := Finset.mem_Icc.mp hm
      have hlog_le : Real.log (m : ℝ) ≤ t := by
        have hle : (m : ℝ) ≤ Real.exp t := (Nat.cast_le.mpr hmt).trans (Nat.floor_le (Real.exp_pos t).le)
        calc Real.log (m : ℝ) ≤ Real.log (Real.exp t) := Real.log_le_log (Nat.cast_pos.mpr hm1) hle
          _ = t := Real.log_exp t
      simp [term, hm1, hlog_le]
    · intro m hm
      dsimp only [term]
      rw [if_neg]
      rintro ⟨hm1, hlog_le⟩
      apply hm
      refine Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor ?_⟩
      calc (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr hm1)).symm
        _ ≤ Real.exp t := Real.exp_le_exp.mpr hlog_le
  have hint_psi : IntegrableOn (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (Chebyshev.psi (Real.exp t) : ℂ)) (Set.Ioi 0) := by
    have hmeas : Measurable (fun t : ℝ => Complex.exp (-s * (t : ℂ)) * (Chebyshev.psi (Real.exp t) : ℂ)) :=
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (-s * (t : ℂ)))).measurable.mul
        (Complex.continuous_ofReal.measurable.comp measurable_psi_exp)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-s * (t : ℂ)) * (Chebyshev.psi (Real.exp t) : ℂ)‖ₑ ≤
        ∑' m : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖term m t‖ₑ := by
      rw [← MeasureTheory.lintegral_tsum (fun m => (hterm_meas m).enorm)]
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hpsi_sum t ht]
      exact enorm_tsum_le_tsum_enorm
    exact lt_of_le_of_lt hle hsum_enorm.lt_top
  have hval_psi : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (Chebyshev.psi (Real.exp t) : ℂ) =
      -deriv riemannZeta s / (s * riemannZeta s) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpsi_sum,
      MeasureTheory.integral_tsum hterm_meas hsum_enorm]
    simp_rw [hterm_int]
    rw [tsum_div_const, ← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    ring
  dsimp only [laplaceErr]
  have hsub_fn : ∀ t : ℝ, Complex.exp (-s * (t : ℂ)) * ((Chebyshev.psi (Real.exp t) - Real.exp t : ℝ) : ℂ) =
      Complex.exp (-s * (t : ℂ)) * (Chebyshev.psi (Real.exp t) : ℂ) -
      Complex.exp (-s * (t : ℂ)) * ((Real.exp t : ℝ) : ℂ) := fun t => by push_cast; ring
  simp_rw [hsub_fn]
  rw [MeasureTheory.integral_sub hint_psi hint_e, hval_psi, hval_e]

/-- Identity theorem: `laplaceErr s = -ζ'(s)/(s ζ(s)) - 1/(s-1)` for all `1/2 < s.re` with `s ≠ 1`. -/
lemma laplaceErr_eq_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    laplaceErr s = -deriv riemannZeta s / (s * riemannZeta s) - 1 / (s - 1) := by
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hU_conn : IsPreconnected U := by
    -- Every z ∈ U joins to 2 ∈ U by a path in U (using vertical/horizontal segments)!
    have hpc : IsPathConnected U := by
      refine ⟨(2 : ℂ), ⟨by norm_num, by norm_num⟩, fun z hz => ?_⟩
      -- Join z to 2 via z → (z.re + (if z.im = 0 then 1 else z.im) * I) → (2 + ... * I) → 2
      have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
          JoinedIn U a b := fun a b h => by
        refine ⟨⟨⟨fun t => (1 - (t.1 : ℂ)) * a + (t.1 : ℂ) * b, by fun_prop⟩, by simp, by simp⟩,
          fun t => h t.1 ⟨t.2.1, t.2.2⟩⟩
      by_cases him : z.im = 0
      · have h1 : JoinedIn U z (z + Complex.I) := hseg z (z + Complex.I) fun t ht => by
          constructor
          · have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + Complex.I)).re = z.re := by simp; ring
            rw [hre]; exact hz.1
          · intro heq
            have hi := congrArg Complex.im heq
            simp [him] at hi
            have hr := congrArg Complex.re heq
            simp [hi] at hr
            exact hz.2 (Complex.ext hr him)
        have h2 : JoinedIn U (z + Complex.I) (2 + Complex.I) := hseg (z + Complex.I) (2 + Complex.I) fun t ht => by
          constructor
          · have hre : ((1 - (t : ℂ)) * (z + Complex.I) + (t : ℂ) * (2 + Complex.I)).re = (1 - t) * z.re + 2 * t := by simp; ring
            have h1t : 0 ≤ 1 - t := by linarith [ht.2]
            have hzre : (1 / 2 : ℝ) < z.re := hz.1
            rw [hre]
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have hmul : (1 - t) * (1 / 2 : ℝ) ≤ (1 - t) * z.re := mul_le_mul_of_nonneg_left hzre.le h1t
              linarith
          · intro heq; have hi := congrArg Complex.im heq; simp [him] at hi
        have h3 : JoinedIn U (2 + Complex.I) 2 := hseg (2 + Complex.I) 2 fun t ht => by
          constructor
          · have hre : ((1 - (t : ℂ)) * (2 + Complex.I) + (t : ℂ) * 2).re = 2 := by simp; ring
            rw [hre]; norm_num
          · intro heq; have hr := congrArg Complex.re heq; simp at hr; linarith
        exact ((h1.trans h2).trans h3).symm
      · have h1 : JoinedIn U z (2 + (z.im : ℂ) * Complex.I) := hseg z (2 + (z.im : ℂ) * Complex.I) fun t ht => by
          constructor
          · have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (2 + (z.im : ℂ) * Complex.I)).re = (1 - t) * z.re + 2 * t := by simp; ring
            have h1t : 0 ≤ 1 - t := by linarith [ht.2]
            have hzre : (1 / 2 : ℝ) < z.re := hz.1
            rw [hre]
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have hmul : (1 - t) * (1 / 2 : ℝ) ≤ (1 - t) * z.re := mul_le_mul_of_nonneg_left hzre.le h1t
              linarith
          · intro heq; have hi := congrArg Complex.im heq; simp at hi; exact him (by linarith)
        have h2 : JoinedIn U (2 + (z.im : ℂ) * Complex.I) 2 := hseg (2 + (z.im : ℂ) * Complex.I) 2 fun t ht => by
          constructor
          · have hre : ((1 - (t : ℂ)) * (2 + (z.im : ℂ) * Complex.I) + (t : ℂ) * 2).re = 2 := by simp; ring
            rw [hre]; norm_num
          · intro heq; have hr := congrArg Complex.re heq; simp at hr; linarith
        exact (h1.trans h2).symm
    exact (IsPathConnected.isConnected hpc).isPreconnected
  have hRHS_an : AnalyticOnNhd ℂ (fun z => -deriv riemannZeta z / (z * riemannZeta z) - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz0 : z ≠ 0 := by intro h; have hre := hz.1; rw [h] at hre; norm_num at hre
    have hz1 : z ≠ 1 := hz.2
    have hζ_ne : riemannZeta z ≠ 0 := by
      intro h0
      have hnt : ¬ ∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, rfl⟩
        have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
        linarith [hz.1, Nat.cast_nonneg (α := ℝ) n]
      have hre := hRH z h0 hnt hz1
      linarith [hz.1]
    have hζ_an : AnalyticAt ℂ riemannZeta z := by
      have hd : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} := fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_ne) z hz1
    have hdζ : DifferentiableAt ℂ (deriv riemannZeta) z := hζ_an.deriv.differentiableAt
    have hζd : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz1
    exact (((hdζ.neg.div (differentiableAt_id.mul hζd) (mul_ne_zero hz0 hζ_ne)).sub
      ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hz1)))).differentiableWithinAt
  have hLHS_an : AnalyticOnNhd ℂ laplaceErr U :=
    (analyticOnNhd_laplaceErr hRH).mono fun z hz => hz.1
  have hev : laplaceErr =ᶠ[𝓝 (2 : ℂ)] (fun z => -deriv riemannZeta z / (z * riemannZeta z) - 1 / (z - 1)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact laplaceErr_eq_of_one_lt_re hz
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_conn ⟨by norm_num, by norm_num⟩ hev ⟨hs, hs1⟩

private lemma digamma_shift_one {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma (w + 1) - Complex.digamma w = 1 / w := by
  have hw1 : 0 < (w + 1).re := by simp; linarith
  rw [OMA.RobinHadamard.Qda hw1, OMA.RobinHadamard.Qda hw]
  have htele : HasSum (fun k : ℕ => (1 : ℂ) / (w + (k : ℂ) + 1) - 1 / (w + (k : ℂ) + 2)) (1 / (w + 1)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((1 : ℂ) / (w + (k : ℂ) + 1) - 1 / (w + (k : ℂ) + 2)) =
          1 / (w + 1) - 1 / (w + (N : ℂ) + 1) := by
        intro N; induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℂ) / (w + (N : ℂ) + 1)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
            Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0))
        rw [norm_div, norm_one]
        have hre_ge : (N : ℝ) + 1 ≤ ‖w + (N : ℂ) + 1‖ := by
          have := Complex.re_le_norm (w + (N : ℂ) + 1); simp at this; linarith
        exact one_div_le_one_div_of_le (by positivity) hre_ge
      simpa using tendsto_const_nhds.sub h0
    · have h2 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      rw [← summable_nat_add_iff 1] at h2
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h2
      have h1 : w + (k : ℂ) + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2' : w + (k : ℂ) + 2 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have heq : (1 : ℂ) / (w + (k : ℂ) + 1) - 1 / (w + (k : ℂ) + 2) = 1 / ((w + (k : ℂ) + 1) * (w + (k : ℂ) + 2)) := by
        field_simp [h1, h2']; ring
      rw [heq, norm_div, norm_one, norm_mul]
      have ha : (k : ℝ) + 1 ≤ ‖w + (k : ℂ) + 1‖ := by have := Complex.re_le_norm (w + (k : ℂ) + 1); simp at this; linarith
      have hb : (k : ℝ) + 1 ≤ ‖w + (k : ℂ) + 2‖ := by have := Complex.re_le_norm (w + (k : ℂ) + 2); simp at this; linarith
      have hprod : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ‖w + (k : ℂ) + 1‖ * ‖w + (k : ℂ) + 2‖ := by
        push_cast; rw [sq]; exact mul_le_mul ha hb (by positivity) (norm_nonneg _)
      exact one_div_le_one_div_of_le (by positivity) hprod
  have hdiff_s : (∑' k : ℕ, ((1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + 1 + (k : ℂ) + 1))) -
      (∑' k : ℕ, ((1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + (k : ℂ) + 1))) = 1 / (w + 1) := by
    have hsA : Summable (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + 1 + (k : ℂ) + 1)) := by
      have h2 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left ‖w + 1‖
      rw [← summable_nat_add_iff 1] at h2
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h2)
      have ha : ((k : ℂ) + 1) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hb : w + 1 + (k : ℂ) + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have heq : (1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + 1 + (k : ℂ) + 1) = (w + 1) / (((k : ℂ) + 1) * (w + 1 + (k : ℂ) + 1)) := by
        field_simp [ha, hb]; ring
      rw [heq, norm_div, norm_mul]
      have h1' : (k : ℝ) + 1 ≤ ‖(k : ℂ) + 1‖ := by have := Complex.re_le_norm ((k : ℂ) + 1); simp at this; linarith
      have h2' : (k : ℝ) + 1 ≤ ‖w + 1 + (k : ℂ) + 1‖ := by have := Complex.re_le_norm (w + 1 + (k : ℂ) + 1); simp at this; linarith
      rw [show ‖w + 1‖ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) = ‖w + 1‖ / ((k : ℝ) + 1) ^ 2 by push_cast; ring]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by rw [sq]; exact mul_le_mul h1' h2' (by positivity) (norm_nonneg _))
    have hsB : Summable (fun k : ℕ => (1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + (k : ℂ) + 1)) := by
      have h2 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left ‖w‖
      rw [← summable_nat_add_iff 1] at h2
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) h2)
      have ha : ((k : ℂ) + 1) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hb : w + (k : ℂ) + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
      have heq : (1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + (k : ℂ) + 1) = w / (((k : ℂ) + 1) * (w + (k : ℂ) + 1)) := by
        field_simp [ha, hb]; ring
      rw [heq, norm_div, norm_mul]
      have h1' : (k : ℝ) + 1 ≤ ‖(k : ℂ) + 1‖ := by have := Complex.re_le_norm ((k : ℂ) + 1); simp at this; linarith
      have h2' : (k : ℝ) + 1 ≤ ‖w + (k : ℂ) + 1‖ := by have := Complex.re_le_norm (w + (k : ℂ) + 1); simp at this; linarith
      rw [show ‖w‖ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) = ‖w‖ / ((k : ℝ) + 1) ^ 2 by push_cast; ring]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by rw [sq]; exact mul_le_mul h1' h2' (by positivity) (norm_nonneg _))
    rw [← hsA.tsum_sub hsB, ← htele.tsum_eq]
    exact tsum_congr fun k => by ring
  calc (-↑Real.eulerMascheroniConstant - (w + 1)⁻¹ + ∑' k : ℕ, ((1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + 1 + (k : ℂ) + 1))) -
        (-↑Real.eulerMascheroniConstant - w⁻¹ + ∑' k : ℕ, ((1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + (k : ℂ) + 1)))
      = w⁻¹ - (w + 1)⁻¹ + ((∑' k : ℕ, ((1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + 1 + (k : ℂ) + 1))) -
          (∑' k : ℕ, ((1 : ℂ) / ((k : ℂ) + 1) - 1 / (w + (k : ℂ) + 1)))) := by ring
    _ = w⁻¹ - (w + 1)⁻¹ + 1 / (w + 1) := by rw [hdiff_s]
    _ = 1 / w := by rw [one_div, one_div]; ring

private lemma xi_logDeriv_diff_bound (hRH : RiemannHypothesis) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hen : ∀ (a : ℝ) (F : Finset ℂ), (∀ ρ ∈ F, |ρ.im - a| ≤ 1) →
      ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C₀ * Real.log (|a| + 10))
    {δ τ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    let s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
    let s₂ : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
    ‖deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
      deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂‖ ≤
    (20 * C₀ * (∑' m : ℕ, ((m : ℝ) ^ (-(3 / 2 : ℝ)))) + C₀) * Real.log (|τ| + 10) +
    ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 (|τ| + 3)).toFinset.filter (fun ρ => |ρ.im - τ| ≤ 1),
      (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
  have hqx : Summable (fun m : ℕ => ((m : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun m => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg m), one_div]
  set Cp : ℝ := ∑' m : ℕ, ((m : ℝ) ^ (-(3 / 2 : ℝ)))
  set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  set s₂ : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 + δ := by simp [s]
  have hxis : OMA.RobinHadamard.xi s ≠ 0 := fun h => by
    have := OMA.RobinHadamard.Qo hRH h; linarith
  have hxis₂ : OMA.RobinHadamard.xi s₂ ≠ 0 := OMA.RobinHadamard.Qbd (by simp [s₂])
  have hxi_diff : deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
      deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂ =
      ∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ)) := by
    rw [OMA.RobinHadamard.QaW hxis, OMA.RobinHadamard.QaW hxis₂, add_sub_add_left_eq_sub,
      ← (OMA.RobinHadamard.Qao s).tsum_sub (OMA.RobinHadamard.Qao s₂)]
    exact tsum_congr fun ρ => by ring
  dsimp only
  rw [hxi_diff]
  let S_near : Finset ℂ := (OMA.RobinHadamard.Qc 0 (|τ| + 3)).toFinset.filter (fun ρ => |ρ.im - τ| ≤ 1)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (|τ| + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg τ])]
    linarith [Real.exp_one_lt_d9, abs_nonneg τ]
  have hfin : ∀ F : Finset ℂ,
      ∑ ρ ∈ F, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ ≤
      (20 * C₀ * Cp + C₀) * Real.log (|τ| + 10) +
      ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
    intro F
    let F0 := F.filter (fun ρ => |ρ.im - τ| ≤ 1)
    let F1 := F.filter (fun ρ => 1 < |ρ.im - τ|)
    have hsp : ∑ ρ ∈ F, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ =
        (∑ ρ ∈ F0, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖) +
        ∑ ρ ∈ F1, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => |ρ.im - τ| ≤ 1)]
      congr 2; ext ρ; simp [F1]
    rw [hsp]
    have hF0 : ∑ ρ ∈ F0, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ ≤
        C₀ * Real.log (|τ| + 10) +
        ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
      have hpt : ∀ ρ ∈ F0, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ ≤
          (OMA.RobinHadamard.Qa ρ : ℝ) +
          (if ρ ∈ S_near then (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) else 0) := by
        intro ρ hρ
        by_cases hm : OMA.RobinHadamard.Qa ρ = 0
        · simp [hm]
        · have hzero : OMA.RobinHadamard.xi ρ = 0 := (OMA.RobinHadamard.Qk ρ).mp (Nat.pos_of_ne_zero hm)
          have hre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH hzero
          have him_le : |ρ.im - τ| ≤ 1 := (Finset.mem_filter.mp hρ).2
          have hρ_in : ρ ∈ S_near := by
            refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨?_, Nat.pos_of_ne_zero hm⟩, him_le⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            have h1 := Complex.norm_le_abs_re_add_abs_im ρ
            have h2 : |ρ.im| ≤ |τ| + 1 := by linarith [abs_sub_abs_le_abs_sub ρ.im τ]
            rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
            linarith
          simp only [hρ_in, ↓reduceIte]
          have hnorm_s : ‖s - ρ‖ = Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            have hr : (s - ρ).re = δ := by simp [s, hre]
            have hi : (s - ρ).im = τ - ρ.im := by simp [s]
            rw [hr, hi, sq, sq]
          have hnorm_s₂ : (3 / 2 : ℝ) ≤ ‖s₂ - ρ‖ := by
            have hr : (s₂ - ρ).re = 3 / 2 := by simp [s₂, hre]; ring
            exact hr ▸ Complex.re_le_norm (s₂ - ρ)
          rw [norm_mul, Complex.norm_natCast]
          have htri : ‖(1 : ℂ) / (s - ρ) - 1 / (s₂ - ρ)‖ ≤ 1 / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) + 1 := by
            calc ‖(1 : ℂ) / (s - ρ) - 1 / (s₂ - ρ)‖
                ≤ ‖(1 : ℂ) / (s - ρ)‖ + ‖(1 : ℂ) / (s₂ - ρ)‖ := norm_sub_le _ _
              _ = 1 / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) + 1 / ‖s₂ - ρ‖ := by rw [norm_div, norm_div, norm_one, hnorm_s]
              _ ≤ 1 / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) + 1 := by
                  gcongr; exact div_le_one_of_le₀ (by linarith) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (α := ℝ) (OMA.RobinHadamard.Qa ρ))
          have hrew : (OMA.RobinHadamard.Qa ρ : ℝ) * (1 / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) + 1) =
              (OMA.RobinHadamard.Qa ρ : ℝ) + (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by ring
          exact hmul.trans_eq hrew
      calc ∑ ρ ∈ F0, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖
          ≤ ∑ ρ ∈ F0, ((OMA.RobinHadamard.Qa ρ : ℝ) +
              if ρ ∈ S_near then (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) else 0) :=
            Finset.sum_le_sum hpt
        _ = (∑ ρ ∈ F0, (OMA.RobinHadamard.Qa ρ : ℝ)) +
              ∑ ρ ∈ F0.filter (· ∈ S_near), (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        _ ≤ C₀ * Real.log (|τ| + 10) +
              ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
            refine add_le_add (hen τ F0 fun ρ hρ => (Finset.mem_filter.mp hρ).2) ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (fun _ _ _ => by positivity)
    have hF1 : ∑ ρ ∈ F1, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ ≤
        20 * C₀ * Cp * Real.log (|τ| + 10) := by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ρ ∈ F1, ⌊|ρ.im - τ|⌋₊ < N := by
        by_cases hne : F1.Nonempty
        · exact ⟨F1.sup' hne (fun ρ => ⌊|ρ.im - τ|⌋₊) + 1,
            fun ρ hρ => Nat.lt_succ_of_le (Finset.le_sup' (f := fun ρ => ⌊|ρ.im - τ|⌋₊) hρ)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ⟨1, by simp [hne]⟩
      have hbi : F1 = (Finset.Ico 1 N).biUnion (fun m => F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m)) := by
        ext ρ; simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
        exact ⟨fun h => ⟨⌊|ρ.im - τ|⌋₊, ⟨Nat.le_floor (by exact_mod_cast (Finset.mem_filter.mp h).2.le), hN ρ h⟩, h, rfl⟩,
          fun ⟨_, _, h, _⟩ => h⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 N : Set ℕ) (fun m => F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m)) :=
        fun m₁ _ m₂ _ hne => by
          rw [Function.onFun, Finset.disjoint_left]; intro ρ h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hshell : ∀ m ∈ Finset.Ico 1 N,
          ∑ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m),
            ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ ≤
          20 * C₀ * Real.log (|τ| + 10) * ((m : ℝ) ^ (-(3 / 2 : ℝ))) := fun m hm => by
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        let A := F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m ∧ 0 ≤ ρ.im - τ)
        let B := F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m ∧ ρ.im - τ < 0)
        have hAB : F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m) = A ∪ B := by
          ext ρ; simp only [A, B, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => by rcases le_or_gt 0 (ρ.im - τ) with h | h <;> tauto,
            fun h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩⟩
        have hA := hen (τ + (m : ℝ) + 1 / 2) A fun ρ hρ => by
          have ⟨hfl, hnn⟩ := (Finset.mem_filter.mp hρ).2
          have h1 : (m : ℝ) ≤ ρ.im - τ := by have := Nat.floor_le (abs_nonneg (ρ.im - τ)); rwa [hfl, abs_of_nonneg hnn] at this
          have h2 : ρ.im - τ < (m : ℝ) + 1 := by have := Nat.lt_floor_add_one |ρ.im - τ|; rwa [hfl, abs_of_nonneg hnn] at this
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hB := hen (τ - (m : ℝ) - 1 / 2) B fun ρ hρ => by
          have ⟨hfl, hneg⟩ := (Finset.mem_filter.mp hρ).2
          have h1 : (m : ℝ) ≤ -(ρ.im - τ) := by have := Nat.floor_le (abs_nonneg (ρ.im - τ)); rwa [hfl, abs_of_neg hneg] at this
          have h2 : -(ρ.im - τ) < (m : ℝ) + 1 := by have := Nat.lt_floor_add_one |ρ.im - τ|; rwa [hfl, abs_of_neg hneg] at this
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hlog_m : Real.log (|τ| + (m : ℝ) + 11) ≤ 4 * Real.log (|τ| + 10) * (m : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : Real.log (|τ| + (m : ℝ) + 11) ≤ Real.log (|τ| + 10) + Real.log ((m : ℝ) + 1) := by
            rw [← Real.log_mul (by linarith [abs_nonneg τ]) (by positivity)]
            exact Real.log_le_log (by linarith [abs_nonneg τ]) (by nlinarith [abs_nonneg τ])
          have h2 : Real.log ((m : ℝ) + 1) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
            have ha := Real.log_le_log (by positivity) (by linarith : (m : ℝ) + 1 ≤ 2 * (m : ℝ))
            have hb : Real.log (2 * (m : ℝ)) = Real.log 2 + 2 * Real.log ((m : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [Real.log_mul (by norm_num) hmpos.ne', Real.log_rpow hmpos]; ring
            have hc := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmpos (1 / 2))
            have hd : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
            linarith
          have hs1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1R (by norm_num)
          nlinarith
        have hpt : ∀ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m),
            ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ ≤
            (2 : ℝ) * (OMA.RobinHadamard.Qa ρ : ℝ) / (m : ℝ) ^ 2 := fun ρ hρ => by
          have ⟨hρF1, hfl⟩ := Finset.mem_filter.mp hρ
          have hgt : 1 < |ρ.im - τ| := (Finset.mem_filter.mp hρF1).2
          have hm_le : (m : ℝ) ≤ |ρ.im - τ| := by have := Nat.floor_le (abs_nonneg (ρ.im - τ)); rwa [hfl] at this
          have hns : s - ρ ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp [s] at this
            have : ρ.im = τ := by linarith
            rw [this, sub_self, abs_zero] at hgt; linarith
          have hns₂ : s₂ - ρ ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp [s₂] at this
            have : ρ.im = τ := by linarith
            rw [this, sub_self, abs_zero] at hgt; linarith
          have haj : 1 / (s - ρ) - 1 / (s₂ - ρ) = (2 - ((1 / 2 + δ : ℝ) : ℂ)) / ((s - ρ) * (s₂ - ρ)) := by
            field_simp [hns, hns₂]; dsimp only [s, s₂]; ring
          rw [haj, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
          have hnum : ‖(2 : ℂ) - ((1 / 2 + δ : ℝ) : ℂ)‖ ≤ 2 := by
            rw [show (2 : ℂ) - ((1 / 2 + δ : ℝ) : ℂ) = ((3 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            linarith
          have hd1 : (m : ℝ) ≤ ‖s - ρ‖ := hm_le.trans (by
            have := Complex.abs_im_le_norm (s - ρ); rw [show (s - ρ).im = -(ρ.im - τ) by simp [s], abs_neg] at this; exact this)
          have hd2 : (m : ℝ) ≤ ‖s₂ - ρ‖ := hm_le.trans (by
            have := Complex.abs_im_le_norm (s₂ - ρ); rw [show (s₂ - ρ).im = -(ρ.im - τ) by simp [s₂], abs_neg] at this; exact this)
          have hmul_den : (m : ℝ) ^ 2 ≤ ‖s - ρ‖ * ‖s₂ - ρ‖ := by
            rw [sq]; exact mul_le_mul hd1 hd2 hmpos.le (norm_nonneg _)
          calc (OMA.RobinHadamard.Qa ρ : ℝ) * (‖(2 : ℂ) - ((1 / 2 + δ : ℝ) : ℂ)‖ / (‖s - ρ‖ * ‖s₂ - ρ‖))
              ≤ (OMA.RobinHadamard.Qa ρ : ℝ) * (2 / (m : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hnum (sq_pos_of_pos hmpos) hmul_den) (Nat.cast_nonneg _)
            _ = 2 * (OMA.RobinHadamard.Qa ρ : ℝ) / (m : ℝ) ^ 2 := by ring
        have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun ρ h1 h2 => by
          linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
        have hsum_qa : ∑ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m), (OMA.RobinHadamard.Qa ρ : ℝ) ≤
            2 * C₀ * Real.log (|τ| + (m : ℝ) + 11) := by
          rw [hAB, Finset.sum_union hdisjAB]
          have hA' : Real.log (|τ + (m : ℝ) + 1 / 2| + 10) ≤ Real.log (|τ| + (m : ℝ) + 11) :=
            Real.log_le_log (by positivity) (by
              have h1 := abs_add_le (τ + (m : ℝ)) (1 / 2); have h2 := abs_add_le τ (m : ℝ)
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1; rw [abs_of_pos hmpos] at h2; linarith)
          have hB' : Real.log (|τ - (m : ℝ) - 1 / 2| + 10) ≤ Real.log (|τ| + (m : ℝ) + 11) :=
            Real.log_le_log (by positivity) (by
              have h1 := abs_sub (τ - (m : ℝ)) (1 / 2); have h2 := abs_sub τ (m : ℝ)
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1; rw [abs_of_pos hmpos] at h2; linarith)
          nlinarith
        have hrpow_id : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2 = (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [show (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hmpos]; norm_num
        calc ∑ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m),
              ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖
            ≤ ∑ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m), (2 : ℝ) * (OMA.RobinHadamard.Qa ρ : ℝ) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum hpt
          _ = (2 / (m : ℝ) ^ 2) * ∑ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m), (OMA.RobinHadamard.Qa ρ : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (2 / (m : ℝ) ^ 2) * (2 * C₀ * Real.log (|τ| + (m : ℝ) + 11)) :=
              mul_le_mul_of_nonneg_left hsum_qa (by positivity)
          _ ≤ (2 / (m : ℝ) ^ 2) * (2 * C₀ * (4 * Real.log (|τ| + 10) * (m : ℝ) ^ (1 / 2 : ℝ))) := by
              gcongr
          _ = 16 * C₀ * Real.log (|τ| + 10) * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ 2) := by ring
          _ = 16 * C₀ * Real.log (|τ| + 10) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow_id]
          _ ≤ 20 * C₀ * Real.log (|τ| + 10) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
              have : 0 ≤ C₀ * Real.log (|τ| + 10) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
              linarith
      rw [hbi, Finset.sum_biUnion hdisj]
      calc ∑ m ∈ Finset.Ico 1 N, ∑ ρ ∈ F1.filter (fun ρ => ⌊|ρ.im - τ|⌋₊ = m),
            ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖
          ≤ ∑ m ∈ Finset.Ico 1 N, (20 * C₀ * Real.log (|τ| + 10)) * ((m : ℝ) ^ (-(3 / 2 : ℝ))) :=
            Finset.sum_le_sum hshell
        _ = (20 * C₀ * Real.log (|τ| + 10)) * ∑ m ∈ Finset.Ico 1 N, ((m : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [← Finset.mul_sum]
        _ ≤ (20 * C₀ * Real.log (|τ| + 10)) * Cp := by
            gcongr
            exact hqx.sum_le_tsum (Finset.Ico 1 N) (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
        _ = 20 * C₀ * Cp * Real.log (|τ| + 10) := by ring
    exact (add_le_add hF0 hF1).trans_eq (by ring)
  have hsumm_norm : Summable (fun ρ : ℂ => ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  calc ‖∑' ρ : ℂ, (OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖
      ≤ ∑' ρ : ℂ, ‖(OMA.RobinHadamard.Qa ρ : ℂ) * (1 / (s - ρ) - 1 / (s₂ - ρ))‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ (20 * C₀ * Cp + C₀) * Real.log (|τ| + 10) +
        ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) :=
        hsumm_norm.tsum_le_of_sum_le hfin

/-- Pointwise bound on `‖-ζ'(s)/ζ(s) - 1/(s-1)‖` on `s = (1/2 + δ) + τ * I` (`0 < δ ≤ 1/4`). -/
private lemma logDeriv_zeta_strip_bound (hRH : RiemannHypothesis) :
    ∃ C₁ C₀ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₀ ∧
      (∀ (a : ℝ) (F : Finset ℂ), (∀ ρ ∈ F, |ρ.im - a| ≤ 1) →
        ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C₀ * Real.log (|a| + 10)) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∀ τ : ℝ,
        let s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
        ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖ ≤
          C₁ * Real.log (|τ| + 10) +
          ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 (|τ| + 3)).toFinset.filter (fun ρ => |ρ.im - τ| ≤ 1),
            (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
  obtain ⟨C₀, hC₀, hen⟩ := OMA.RobinHadamard.Qbr hRH
  set Cp : ℝ := ∑' m : ℕ, ((m : ℝ) ^ (-(3 / 2 : ℝ)))
  have hCp_nn : 0 ≤ Cp := tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  refine ⟨20 * C₀ * Cp + C₀ + 40, C₀, by nlinarith, hC₀, hen, fun δ hδ0 hδ4 τ => ?_⟩
  set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  set s₂ : ℂ := (2 : ℂ) + (τ : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 + δ := by simp [s]
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
  have hs₂0 : s₂ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₂] at this
  have hs₂1 : s₂ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₂] at this
  have hG_s : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm => by
    have := congrArg Complex.re hm; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_s₂ : ∀ m : ℕ, s₂ / 2 ≠ -(m : ℂ) := fun m hm => by
    have := congrArg Complex.re hm; simp [s₂] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hζs : riemannZeta s ≠ 0 := by
    intro h0
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, h⟩; have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have := hRH s h0 hnt hs1; linarith
  have hζs₂ : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp [s₂])
  have hQT_s : deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s =
      1 / s + 1 / (s - 1) - Complex.log (Real.pi : ℂ) / 2 +
      Complex.digamma (s / 2) / 2 + deriv riemannZeta s / riemannZeta s :=
    OMA.RobinHadamard.QT hs0 hs1 hG_s hζs
  have hQT_s₂ : deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂ =
      1 / s₂ + 1 / (s₂ - 1) - Complex.log (Real.pi : ℂ) / 2 +
      Complex.digamma (s₂ / 2) / 2 + deriv riemannZeta s₂ / riemannZeta s₂ :=
    OMA.RobinHadamard.QT hs₂0 hs₂1 hG_s₂ hζs₂
  have hrel : -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) =
      -(deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
        deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂) +
      (-deriv riemannZeta s₂ / riemannZeta s₂ - 1 / (s₂ - 1)) +
      (1 / s - 1 / s₂) +
      (Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2 := by
    linear_combination hQT_s - hQT_s₂
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (|τ| + 10) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg τ])]
    linarith [Real.exp_one_lt_d9, abs_nonneg τ]
  have hdg_bd : ‖(Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2‖ ≤ Real.log (|τ| + 10) + 12 := by
    have h1 := digamma_shift_one (w := s / 2) (by simp [s]; linarith)
    have h2 : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - 1 / (s / 2) := by linear_combination -h1
    have hbd1 : ‖Complex.digamma (s / 2 + 1)‖ ≤ Real.log (|(s / 2 + 1).im| + 2) + 9 :=
      OMA.RobinHadamard.Qah (by simp [s]; linarith) (by simp [s]; linarith)
    have hbd2 : ‖Complex.digamma (s₂ / 2)‖ ≤ Real.log (|(s₂ / 2).im| + 2) + 9 :=
      OMA.RobinHadamard.Qah (by norm_num [s₂]) (by norm_num [s₂])
    have hinv_bd : ‖(1 : ℂ) / (s / 2)‖ ≤ 4 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (div_ne_zero hs0 two_ne_zero))]
      have hre := Complex.re_le_norm (s / 2)
      have hs2re : (s / 2).re = (1 / 2 + δ) / 2 := by simp [s]
      linarith
    have him1 : |(s / 2 + 1).im| + 2 ≤ |τ| + 10 := by
      have : (s / 2 + 1).im = τ / 2 := by simp [s]
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg τ]
    have him2 : |(s₂ / 2).im| + 2 ≤ |τ| + 10 := by
      have : (s₂ / 2).im = τ / 2 := by simp [s₂]
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg τ]
    have hl1 : Real.log (|(s / 2 + 1).im| + 2) ≤ Real.log (|τ| + 10) := Real.log_le_log (by positivity) him1
    have hl2 : Real.log (|(s₂ / 2).im| + 2) ≤ Real.log (|τ| + 10) := Real.log_le_log (by positivity) him2
    rw [h2, norm_div, Complex.norm_ofNat]
    have htr : ‖Complex.digamma (s / 2 + 1) - 1 / (s / 2) - Complex.digamma (s₂ / 2)‖ ≤
        ‖Complex.digamma (s / 2 + 1)‖ + ‖(1 : ℂ) / (s / 2)‖ + ‖Complex.digamma (s₂ / 2)‖ := by
      calc _ ≤ ‖Complex.digamma (s / 2 + 1) - 1 / (s / 2)‖ + ‖Complex.digamma (s₂ / 2)‖ := norm_sub_le _ _
        _ ≤ ‖Complex.digamma (s / 2 + 1)‖ + ‖(1 : ℂ) / (s / 2)‖ + ‖Complex.digamma (s₂ / 2)‖ := by gcongr; exact norm_sub_le _ _
    linarith
  have hxi_bd := xi_logDeriv_diff_bound hRH hC₀ hen (δ := δ) (τ := τ) hδ0 hδ4
  dsimp only at hxi_bd
  have hs₂_zeta : ‖-deriv riemannZeta s₂ / riemannZeta s₂‖ ≤ 6 := OMA.RobinHadamard.Qai (by simp [s₂]; norm_num)
  have hs₂_pole : ‖(1 : ℂ) / (s₂ - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ (by have := Complex.re_le_norm (s₂ - 1); simp [s₂] at this; linarith) (norm_nonneg _)
  have hs_inv : ‖(1 : ℂ) / s‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hs0)]
    have := Complex.re_le_norm s; linarith
  have hs₂_inv : ‖(1 : ℂ) / s₂‖ ≤ 1 := by
    rw [norm_div, norm_one]; exact div_le_one_of_le₀ (by have := Complex.re_le_norm s₂; simp [s₂] at this; linarith) (norm_nonneg _)
  dsimp only
  rw [hrel]
  have htri : ‖-(deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
        deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂) +
      (-deriv riemannZeta s₂ / riemannZeta s₂ - 1 / (s₂ - 1)) +
      (1 / s - 1 / s₂) +
      (Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2‖ ≤
      ‖deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
        deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂‖ +
      ‖-deriv riemannZeta s₂ / riemannZeta s₂‖ + ‖(1 : ℂ) / (s₂ - 1)‖ +
      ‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / s₂‖ +
      ‖(Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2‖ := by
    have h1 := norm_add_le (-(deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
        deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂) +
      (-deriv riemannZeta s₂ / riemannZeta s₂ - 1 / (s₂ - 1)) + (1 / s - 1 / s₂))
      ((Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2)
    have h2 := norm_add_le (-(deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
        deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂) +
      (-deriv riemannZeta s₂ / riemannZeta s₂ - 1 / (s₂ - 1))) (1 / s - 1 / s₂)
    have h3 := norm_add_le (-(deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
        deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂)) (-deriv riemannZeta s₂ / riemannZeta s₂ - 1 / (s₂ - 1))
    have h4 := norm_sub_le (-deriv riemannZeta s₂ / riemannZeta s₂) (1 / (s₂ - 1))
    have h5 := norm_sub_le ((1 : ℂ) / s) (1 / s₂)
    rw [norm_neg] at h3
    linarith
  have hrest : ‖-deriv riemannZeta s₂ / riemannZeta s₂‖ + ‖(1 : ℂ) / (s₂ - 1)‖ +
      ‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / s₂‖ +
      ‖(Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2‖ ≤ 40 * Real.log (|τ| + 10) := by
    linarith
  have htot := htri.trans (by
    have hadd := add_le_add hxi_bd hrest
    have hrew : ((20 * C₀ * Cp + C₀) * Real.log (|τ| + 10) +
        ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 (|τ| + 3)).toFinset.filter (fun ρ => |ρ.im - τ| ≤ 1),
          (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) + 40 * Real.log (|τ| + 10) =
        (20 * C₀ * Cp + C₀ + 40) * Real.log (|τ| + 10) +
        ∑ ρ ∈ (OMA.RobinHadamard.Qc 0 (|τ| + 3)).toFinset.filter (fun ρ => |ρ.im - τ| ≤ 1),
          (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by ring
    calc _ = ‖deriv OMA.RobinHadamard.xi s / OMA.RobinHadamard.xi s -
            deriv OMA.RobinHadamard.xi s₂ / OMA.RobinHadamard.xi s₂‖ +
          (‖-deriv riemannZeta s₂ / riemannZeta s₂‖ + ‖(1 : ℂ) / (s₂ - 1)‖ +
            ‖(1 : ℂ) / s‖ + ‖(1 : ℂ) / s₂‖ +
            ‖(Complex.digamma (s / 2) - Complex.digamma (s₂ / 2)) / 2‖) := by ring
      _ ≤ _ := hadd
      _ = _ := hrew)
  exact htot

private lemma integral_inv_sq_add_shift {δ γ : ℝ} (hδ : 0 < δ) :
    ∫ τ : ℝ, 1 / (δ ^ 2 + (τ - γ) ^ 2) = Real.pi / δ := by
  rw [MeasureTheory.integral_sub_right_eq_self (f := fun x : ℝ => 1 / (δ ^ 2 + x ^ 2)) γ]
  have hrew : (fun x : ℝ => 1 / (δ ^ 2 + x ^ 2)) = fun x : ℝ => (δ ^ 2)⁻¹ * (1 + (δ⁻¹ * x) ^ 2)⁻¹ := by
    ext x
    have h1 : 0 < δ ^ 2 + x ^ 2 := by positivity
    have h2 : 0 < 1 + (δ⁻¹ * x) ^ 2 := by positivity
    field_simp [hδ.ne', h1.ne', h2.ne']
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) δ⁻¹,
    integral_univ_inv_one_add_sq, smul_eq_mul, inv_inv, abs_of_pos hδ]
  field_simp [hδ.ne']

private lemma log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have h1 : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hu]; ring
  have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
  linarith

private lemma log_sq_le_sixteen_rpow_half {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ^ 2 ≤ 16 * u ^ (1 / 2 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have h1 := log_le_four_rpow_quarter hu0
  have hnn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hsq : (4 * u ^ (1 / 4 : ℝ)) ^ 2 = 16 * u ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hu0.le]
    norm_num
  nlinarith

private lemma integrable_log_sq_div_quad :
    Integrable (fun τ : ℝ => Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4)) := by
  have ha : Integrable (fun τ : ℝ => (1 : ℝ) / (τ ^ 2 + 1 / 4)) := by
    have h := integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)
    exact (h.const_mul 4).congr (Filter.Eventually.of_forall fun t => by field_simp; ring)
  have hb1 : Integrable (fun t : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) t) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num))
  have hdom : Integrable (fun τ : ℝ => (64 : ℝ) * (1 / (τ ^ 2 + 1 / 4) +
      ((Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) τ +
       (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) (-τ)))) :=
    (ha.add (hb1.add hb1.comp_neg)).const_mul 64
  have hcont : Continuous (fun τ : ℝ => Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4)) := by
    have hlog : Continuous (fun τ : ℝ => Real.log (|τ| + 10)) :=
      Real.continuousOn_log.comp_continuous (continuous_abs.add continuous_const) fun τ =>
        (by linarith [abs_nonneg τ] : (0 : ℝ) < |τ| + 10).ne'
    exact (hlog.pow 2).div ((continuous_id.pow 2).add continuous_const) fun τ => by positivity
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hlog2 : Real.log (|τ| + 10) ^ 2 ≤ 16 * (|τ| + 10) ^ (1 / 2 : ℝ) :=
    log_sq_le_sixteen_rpow_half (by linarith [abs_nonneg τ])
  have hind_nn1 : 0 ≤ (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) τ :=
    Set.indicator_nonneg (fun u hu => Real.rpow_nonneg (by linarith [hu.out]) _) _
  have hind_nn2 : 0 ≤ (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) (-τ) :=
    Set.indicator_nonneg (fun u hu => Real.rpow_nonneg (by linarith [hu.out]) _) _
  by_cases hτ : |τ| ≤ 1
  · have h11 : (|τ| + 10) ^ (1 / 2 : ℝ) ≤ 4 := by
      have h1 : (|τ| + 10) ^ (1 / 2 : ℝ) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith [abs_nonneg τ]) (by linarith) (by norm_num)
      have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hnum : Real.log (|τ| + 10) ^ 2 ≤ 64 := by linarith
    have h1 : Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4) ≤ 64 * (1 / (τ ^ 2 + 1 / 4)) := by
      rw [show 64 * (1 / (τ ^ 2 + 1 / 4)) = 64 / (τ ^ 2 + 1 / 4) by ring]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    linarith
  · push Not at hτ
    have hτ0 : 0 < |τ| := by linarith
    have h16 : (|τ| + 10) ^ (1 / 2 : ℝ) ≤ 4 * |τ| ^ (1 / 2 : ℝ) := by
      have h1 : (|τ| + 10) ^ (1 / 2 : ℝ) ≤ (16 * |τ|) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hτ0.le] at h1
      have h16' : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hpow_id : |τ| ^ (1 / 2 : ℝ) / |τ| ^ 2 = |τ| ^ (-(3 / 2 : ℝ)) := by
      rw [show |τ| ^ 2 = |τ| ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hτ0]; norm_num
    have hden : |τ| ^ 2 ≤ τ ^ 2 + 1 / 4 := by rw [sq_abs]; linarith
    have hind_eq : |τ| ^ (-(3 / 2 : ℝ)) ≤
        (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) τ +
        (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(3 / 2 : ℝ))) (-τ) := by
      rcases le_or_gt 0 τ with h | h
      · rw [abs_of_nonneg h] at hτ ⊢
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hτ)]; linarith
      · rw [abs_of_neg h] at hτ ⊢
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hτ)]; linarith
    have hq : Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4) ≤ 64 * |τ| ^ (-(3 / 2 : ℝ)) := by
      calc Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4)
          ≤ (64 * |τ| ^ (1 / 2 : ℝ)) / |τ| ^ 2 :=
            div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hτ0) hden
        _ = 64 * (|τ| ^ (1 / 2 : ℝ) / |τ| ^ 2) := by ring
        _ = 64 * |τ| ^ (-(3 / 2 : ℝ)) := by rw [hpow_id]
    have hpos1 : 0 ≤ (1 : ℝ) / (τ ^ 2 + 1 / 4) := by positivity
    linarith

private noncomputable def zeroShell (m : ℕ) : Finset ℂ :=
  (OMA.RobinHadamard.Qc 0 ((m : ℝ) + 2)).toFinset.filter (fun ρ => ⌊|ρ.im|⌋₊ = m)

private lemma summable_zeroShell_weights {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hen : ∀ (a : ℝ) (F : Finset ℂ), (∀ ρ ∈ F, |ρ.im - a| ≤ 1) →
      ∑ ρ ∈ F, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ C₀ * Real.log (|a| + 10)) :
    Summable (fun m : ℕ =>
      ∑ ρ ∈ zeroShell m, 10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) := by
  have hw_nn : ∀ m : ℕ, 0 ≤
      ∑ ρ ∈ zeroShell m, 10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4) := fun m =>
    Finset.sum_nonneg fun ρ _ => by
      have hlog : 0 ≤ Real.log (|ρ.im| + 11) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
      positivity
  have hbase : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun m => by
        rw [Real.rpow_neg (Nat.cast_nonneg m), one_div]
    exact (summable_nat_add_iff 1).mpr h1
  refine Summable.of_nonneg_of_le hw_nn (fun m => ?_) (hbase.mul_left (6400 * C₀ ^ 2))
  let Zp := (zeroShell m).filter (fun ρ => 0 ≤ ρ.im)
  let Zn := (zeroShell m).filter (fun ρ => ρ.im < 0)
  have hZ_eq : zeroShell m = Zp ∪ Zn := by
    ext ρ; simp only [Zp, Zn, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by rcases le_or_gt 0 ρ.im with hp | hn <;> tauto,
      fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1⟩
  have hdisj : Disjoint Zp Zn := Finset.disjoint_left.mpr fun ρ h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hZp := hen ((m : ℝ) + 1 / 2) Zp fun ρ hρ => by
    have ⟨hZm, hnn⟩ := Finset.mem_filter.mp hρ
    have hfl : ⌊|ρ.im|⌋₊ = m := (Finset.mem_filter.mp hZm).2
    have h1 : (m : ℝ) ≤ ρ.im := by have := Nat.floor_le (abs_nonneg ρ.im); rwa [hfl, abs_of_nonneg hnn] at this
    have h2 : ρ.im < (m : ℝ) + 1 := by have := Nat.lt_floor_add_one |ρ.im|; rwa [hfl, abs_of_nonneg hnn] at this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hZn := hen (-((m : ℝ) + 1 / 2)) Zn fun ρ hρ => by
    have ⟨hZm, hneg⟩ := Finset.mem_filter.mp hρ
    have hfl : ⌊|ρ.im|⌋₊ = m := (Finset.mem_filter.mp hZm).2
    have h1 : (m : ℝ) ≤ -ρ.im := by have := Nat.floor_le (abs_nonneg ρ.im); rwa [hfl, abs_of_neg hneg] at this
    have h2 : -ρ.im < (m : ℝ) + 1 := by have := Nat.lt_floor_add_one |ρ.im|; rwa [hfl, abs_of_neg hneg] at this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_qa : ∑ ρ ∈ zeroShell m, (OMA.RobinHadamard.Qa ρ : ℝ) ≤ 2 * C₀ * Real.log ((m : ℝ) + 12) := by
    rw [hZ_eq, Finset.sum_union hdisj]
    have hl : Real.log (|(m : ℝ) + 1 / 2| + 10) ≤ Real.log ((m : ℝ) + 12) :=
      Real.log_le_log (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
    have hl' : Real.log (|-((m : ℝ) + 1 / 2)| + 10) ≤ Real.log ((m : ℝ) + 12) := by
      rw [abs_neg]; exact hl
    nlinarith
  have hpt : ∀ ρ ∈ zeroShell m,
      10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4) ≤
      (10 * C₀ * Real.log ((m : ℝ) + 12) / ((m : ℝ) ^ 2 + 1 / 4)) * (OMA.RobinHadamard.Qa ρ : ℝ) := by
    intro ρ hρ
    have hfl : ⌊|ρ.im|⌋₊ = m := (Finset.mem_filter.mp hρ).2
    have h1 : (m : ℝ) ≤ |ρ.im| := by have := Nat.floor_le (abs_nonneg ρ.im); rwa [hfl] at this
    have h2 : |ρ.im| < (m : ℝ) + 1 := by have := Nat.lt_floor_add_one |ρ.im|; rwa [hfl] at this
    have hsq : (m : ℝ) ^ 2 ≤ ρ.im ^ 2 := by rw [← sq_abs ρ.im]; exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) m]) h1
    have hlog : Real.log (|ρ.im| + 11) ≤ Real.log ((m : ℝ) + 12) :=
      Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 12) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [show (10 * C₀ * Real.log ((m : ℝ) + 12) / ((m : ℝ) ^ 2 + 1 / 4)) * (OMA.RobinHadamard.Qa ρ : ℝ) =
      (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log ((m : ℝ) + 12)) / ((m : ℝ) ^ 2 + 1 / 4) by ring]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
  have hlog2_m : Real.log ((m : ℝ) + 12) ^ 2 ≤ 64 * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1 := log_sq_le_sixteen_rpow_half (u := (m : ℝ) + 12) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have h2 : ((m : ℝ) + 12) ^ (1 / 2 : ℝ) ≤ (16 * ((m : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
    have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h5m : ((m : ℝ) + 1) ^ 2 ≤ 5 * ((m : ℝ) ^ 2 + 1 / 4) := by
    nlinarith [sq_nonneg (2 * (m : ℝ) - 1 / 2)]
  have hpow_m : ((m : ℝ) + 1) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    push_cast
    rw [show ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_sub (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    norm_num
  calc ∑ ρ ∈ zeroShell m, 10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)
      ≤ ∑ ρ ∈ zeroShell m, (10 * C₀ * Real.log ((m : ℝ) + 12) / ((m : ℝ) ^ 2 + 1 / 4)) * (OMA.RobinHadamard.Qa ρ : ℝ) :=
        Finset.sum_le_sum hpt
    _ = (10 * C₀ * Real.log ((m : ℝ) + 12) / ((m : ℝ) ^ 2 + 1 / 4)) * ∑ ρ ∈ zeroShell m, (OMA.RobinHadamard.Qa ρ : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (10 * C₀ * Real.log ((m : ℝ) + 12) / ((m : ℝ) ^ 2 + 1 / 4)) * (2 * C₀ * Real.log ((m : ℝ) + 12)) :=
        mul_le_mul_of_nonneg_left hsum_qa (by
          have : 0 ≤ Real.log ((m : ℝ) + 12) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
          positivity)
    _ = 20 * C₀ ^ 2 * (Real.log ((m : ℝ) + 12) ^ 2 / ((m : ℝ) ^ 2 + 1 / 4)) := by ring
    _ ≤ 20 * C₀ ^ 2 * (320 * ((m : ℝ) + 1) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ = 6400 * C₀ ^ 2 * (((m : ℝ) + 1) ^ (1 / 2 : ℝ) / ((m : ℝ) + 1) ^ 2) := by ring
    _ = 6400 * C₀ ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow_m]

private lemma integrable_inv_sq_add_shift {δ : ℝ} (hδ0 : 0 < δ) (γ : ℝ) :
    Integrable (fun τ : ℝ => 1 / (δ ^ 2 + (τ - γ) ^ 2)) := by
  have h1 : Integrable (fun x : ℝ => (1 + (δ⁻¹ * x) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hδ0.ne')
  have h2 : Integrable (fun x : ℝ => 1 / (δ ^ 2 + x ^ 2)) :=
    (h1.const_mul (δ ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun x => by
      have ha : 0 < δ ^ 2 + x ^ 2 := by positivity
      have hb : 0 < 1 + (δ⁻¹ * x) ^ 2 := by positivity
      field_simp [hδ0.ne', ha.ne', hb.ne'])
  exact h2.comp_sub_right γ

/-- `L^2` bound on the critical-strip line `s = (1/2 + δ) + τ * I`: `∫ ‖laplaceErr s‖^2 dτ ≤ C / δ`. -/
lemma laplaceErr_L2_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      Integrable (fun τ : ℝ => ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) ∧
      ∫ τ : ℝ, ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 ≤ C / δ := by
  obtain ⟨C₁, C₀, hC₁, hC₀, hen, hstrip⟩ := logDeriv_zeta_strip_bound hRH
  have hint_log2 := integrable_log_sq_div_quad
  let w : ℕ → ℝ := fun m =>
    ∑ ρ ∈ zeroShell m, 10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m =>
    Finset.sum_nonneg fun ρ _ => by
      have hlog : 0 ≤ Real.log (|ρ.im| + 11) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
      positivity
  have hw_summ : Summable w := summable_zeroShell_weights hC₀ hen
  set A_int : ℝ := ∫ τ : ℝ, 2 * ((C₁ + 1) ^ 2 * (Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4)))
  set W_sum : ℝ := ∑' m : ℕ, w m
  have hA_int_nn : 0 ≤ A_int := integral_nonneg fun τ => by positivity
  have hW_nn : 0 ≤ W_sum := tsum_nonneg hw_nn
  refine ⟨A_int + 2 * Real.pi * W_sum + 1, by positivity, fun δ hδ0 hδ4 => ?_⟩
  let A : ℝ → ℝ := fun τ => 2 * ((C₁ + 1) ^ 2 * (Real.log (|τ| + 10) ^ 2 / (τ ^ 2 + 1 / 4)))
  have hA_int : Integrable A := (hint_log2.const_mul ((C₁ + 1) ^ 2)).const_mul 2
  let g : ℕ → ℝ → ℝ := fun m τ =>
    2 * ∑ ρ ∈ zeroShell m, (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) /
      (δ ^ 2 + (τ - ρ.im) ^ 2)
  have hg_nn : ∀ m τ, 0 ≤ g m τ := fun m τ => by
    dsimp only [g]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ρ _ => ?_)
    have hlog : 0 ≤ Real.log (|ρ.im| + 11) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
    positivity
  have hg_cont : ∀ m, Continuous (g m) := fun m => by
    dsimp only [g]
    exact continuous_const.mul (continuous_finsetSum (zeroShell m) fun ρ _ =>
      continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) fun τ => by positivity)
  have hg_int : ∀ m, Integrable (g m) := fun m => by
    dsimp only [g]
    refine (MeasureTheory.integrable_finsetSum (zeroShell m) fun ρ _ => ?_).const_mul 2
    exact ((integrable_inv_sq_add_shift hδ0 ρ.im).const_mul
      (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4))).congr
      (Filter.Eventually.of_forall fun τ => by ring)
  have hg_val : ∀ m, ∫ τ : ℝ, g m τ = (2 * Real.pi / δ) * w m := fun m => by
    dsimp only [g, w]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
    · have hterm : ∀ ρ ∈ zeroShell m,
          ∫ τ : ℝ, (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) /
            (δ ^ 2 + (τ - ρ.im) ^ 2) =
          (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) * (Real.pi / δ) := by
        intro ρ _
        have hrew : (fun τ : ℝ => (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) /
            (δ ^ 2 + (τ - ρ.im) ^ 2)) =
            fun τ => (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) *
              (1 / (δ ^ 2 + (τ - ρ.im) ^ 2)) := funext fun τ => by ring
        rw [hrew, MeasureTheory.integral_const_mul, integral_inv_sq_add_shift hδ0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; ring
    · intro ρ _
      exact ((integrable_inv_sq_add_shift hδ0 ρ.im).const_mul
        (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4))).congr
        (Filter.Eventually.of_forall fun τ => by ring)
  -- Pointwise ENNReal bound for every τ : ℝ
  have hpt_enorm : ∀ τ : ℝ,
      ENNReal.ofReal (‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) ≤
      ENNReal.ofReal (A τ) + ∑' m : ℕ, ENNReal.ofReal (g m τ) := by
    intro τ
    set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
    have hs_re : 1 / 2 < s.re := by simp [s]; linarith
    have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hlap_eq : laplaceErr s = (1 / s) * (-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)) - 1 / s := by
      rw [laplaceErr_eq_of_rh hRH hs_re hs1]
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hs0, hs1']; ring
    have hnorm_s_sq : τ ^ 2 + 1 / 4 ≤ ‖s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr : s.re = 1 / 2 + δ := by simp [s]
      have hi : s.im = τ := by simp [s]
      rw [hr, hi]; nlinarith
    have hlog1 : (1 : ℝ) ≤ Real.log (|τ| + 10) := by
      rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg τ])]
      linarith [Real.exp_one_lt_d9, abs_nonneg τ]
    let S_near : Finset ℂ := (OMA.RobinHadamard.Qc 0 (|τ| + 3)).toFinset.filter (fun ρ => |ρ.im - τ| ≤ 1)
    have hsb := hstrip δ hδ0 hδ4 τ
    dsimp only at hsb
    have hnorm_le : ‖laplaceErr s‖ ≤
        (1 / ‖s‖) * ((C₁ + 1) * Real.log (|τ| + 10) +
          ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) := by
      rw [hlap_eq]
      have h1 : ‖(1 / s) * (-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)) - 1 / s‖ ≤
          ‖(1 / s) * (-deriv riemannZeta s / riemannZeta s - 1 / (s - 1))‖ + ‖1 / s‖ := norm_sub_le _ _
      rw [norm_mul, norm_div, norm_one] at h1
      have hstep : ‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖ + 1 ≤
          (C₁ + 1) * Real.log (|τ| + 10) +
          ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by
        have h1' : C₁ * Real.log (|τ| + 10) + 1 ≤ (C₁ + 1) * Real.log (|τ| + 10) := by linarith
        exact (add_le_add hsb le_rfl).trans (by
          calc _ = (C₁ * Real.log (|τ| + 10) + 1) +
                ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) := by ring
            _ ≤ _ := add_le_add h1' le_rfl)
      calc ‖(1 / s) * (-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)) - 1 / s‖
          ≤ (1 / ‖s‖) * (‖-deriv riemannZeta s / riemannZeta s - 1 / (s - 1)‖ + 1) := by linarith
        _ ≤ (1 / ‖s‖) * ((C₁ + 1) * Real.log (|τ| + 10) +
              ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
    have hsq_le : ‖laplaceErr s‖ ^ 2 ≤
        A τ + (2 / (τ ^ 2 + 1 / 4)) *
          (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have h2 : ((1 / ‖s‖) * ((C₁ + 1) * Real.log (|τ| + 10) +
            ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2))) ^ 2 ≤
          (2 / (τ ^ 2 + 1 / 4)) * (((C₁ + 1) * Real.log (|τ| + 10)) ^ 2 +
            (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2) := by
        rw [mul_pow, one_div, inv_pow]
        have hinv : (‖s‖ ^ 2)⁻¹ ≤ 1 / (τ ^ 2 + 1 / 4) := by
          rw [one_div]; exact inv_anti₀ (by positivity) hnorm_s_sq
        have h2ab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by nlinarith [sq_nonneg (x - y)]
        calc (‖s‖ ^ 2)⁻¹ * ((C₁ + 1) * Real.log (|τ| + 10) +
              ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2
            ≤ (1 / (τ ^ 2 + 1 / 4)) * (2 * (((C₁ + 1) * Real.log (|τ| + 10)) ^ 2 +
              (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2)) :=
              mul_le_mul hinv (h2ab _ _) (sq_nonneg _) (by positivity)
          _ = _ := by ring
      have hAeq : (2 / (τ ^ 2 + 1 / 4)) * (((C₁ + 1) * Real.log (|τ| + 10)) ^ 2 +
            (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2) =
          A τ + (2 / (τ ^ 2 + 1 / 4)) *
            (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2 := by
        dsimp only [A]; ring
      exact (h1.trans h2).trans_eq hAeq
    have hcs : (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2 ≤
        (C₀ * Real.log (|τ| + 10)) * ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / (δ ^ 2 + (τ - ρ.im) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_near
        (fun ρ => Real.sqrt (OMA.RobinHadamard.Qa ρ : ℝ))
        (fun ρ => Real.sqrt (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2))
      have hlhs : ∑ ρ ∈ S_near, Real.sqrt (OMA.RobinHadamard.Qa ρ : ℝ) *
            (Real.sqrt (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) =
          ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2) :=
        Finset.sum_congr rfl fun ρ _ => by
          rw [mul_div_assoc', Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have hr1 : ∑ ρ ∈ S_near, Real.sqrt (OMA.RobinHadamard.Qa ρ : ℝ) ^ 2 =
          ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) :=
        Finset.sum_congr rfl fun ρ _ => Real.sq_sqrt (Nat.cast_nonneg _)
      have hr2 : ∑ ρ ∈ S_near, (Real.sqrt (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2 =
          ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / (δ ^ 2 + (τ - ρ.im) ^ 2) :=
        Finset.sum_congr rfl fun ρ _ => by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
      rw [hlhs, hr1, hr2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (hen τ S_near fun ρ hρ => (Finset.mem_filter.mp hρ).2)
        (Finset.sum_nonneg fun ρ _ => by positivity))
    set K : ℕ := ⌊|τ|⌋₊ + 3
    have hS_sub : S_near ⊆ (Finset.range K).biUnion zeroShell := by
      intro ρ hρ
      have ⟨hQc, him⟩ := Finset.mem_filter.mp hρ
      have ⟨_, hqa⟩ := (Set.Finite.mem_toFinset _).mp hQc
      have hzero : OMA.RobinHadamard.xi ρ = 0 := (OMA.RobinHadamard.Qk ρ).mp hqa
      have hre : ρ.re = 1 / 2 := OMA.RobinHadamard.Qo hRH hzero
      have habs : |ρ.im| ≤ |τ| + 1 := by linarith [abs_sub_abs_le_abs_sub ρ.im τ]
      refine Finset.mem_biUnion.mpr ⟨⌊|ρ.im|⌋₊, Finset.mem_range.mpr ?_, ?_⟩
      · have hfl_le : (⌊|ρ.im|⌋₊ : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
        have hτ_lt : |τ| < (⌊|τ|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |τ|
        have hltR : (⌊|ρ.im|⌋₊ : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
        exact_mod_cast hltR
      · refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨?_, hqa⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := Complex.norm_le_abs_re_add_abs_im ρ
        rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
        have h2 : |ρ.im| < (⌊|ρ.im|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |ρ.im|
        linarith
    have hdisjZ : Set.PairwiseDisjoint (Finset.range K : Set ℕ) zeroShell := fun m₁ _ m₂ _ hne => by
      rw [Function.onFun, Finset.disjoint_left]; intro ρ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hnear_le : (2 / (τ ^ 2 + 1 / 4)) *
          ((C₀ * Real.log (|τ| + 10)) * ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / (δ ^ 2 + (τ - ρ.im) ^ 2)) ≤
        ∑ m ∈ Finset.range K, g m τ := by
      have hrew : (2 / (τ ^ 2 + 1 / 4)) *
            ((C₀ * Real.log (|τ| + 10)) * ∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / (δ ^ 2 + (τ - ρ.im) ^ 2)) =
          2 * ∑ ρ ∈ S_near, (C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|τ| + 10) / (τ ^ 2 + 1 / 4)) /
            (δ ^ 2 + (τ - ρ.im) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
      rw [hrew]
      have hptS : ∀ ρ ∈ S_near,
          (C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|τ| + 10) / (τ ^ 2 + 1 / 4)) / (δ ^ 2 + (τ - ρ.im) ^ 2) ≤
          (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) / (δ ^ 2 + (τ - ρ.im) ^ 2) := by
        intro ρ hρ
        have him : |ρ.im - τ| ≤ 1 := (Finset.mem_filter.mp hρ).2
        have hlog : Real.log (|τ| + 10) ≤ Real.log (|ρ.im| + 11) :=
          Real.log_le_log (by linarith [abs_nonneg τ]) (by linarith [abs_sub_abs_le_abs_sub τ ρ.im, abs_sub_comm τ ρ.im])
        have hquad : ρ.im ^ 2 + 1 / 4 ≤ 10 * (τ ^ 2 + 1 / 4) := by
          have h1 : (ρ.im - τ) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (ρ.im - τ)]
          nlinarith [sq_nonneg (ρ.im - 2 * τ)]
        have hdiv : 1 / (τ ^ 2 + 1 / 4) ≤ 10 / (ρ.im ^ 2 + 1 / 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|τ| + 10) ≤
            C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) := by gcongr
        calc C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|τ| + 10) / (τ ^ 2 + 1 / 4)
            = (C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|τ| + 10)) * (1 / (τ ^ 2 + 1 / 4)) := by ring
          _ ≤ (C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11)) * (10 / (ρ.im ^ 2 + 1 / 4)) :=
              mul_le_mul h1 hdiv (by positivity) (by
                have : 0 ≤ Real.log (|ρ.im| + 11) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
                positivity)
          _ = 10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4) := by ring
      calc 2 * ∑ ρ ∈ S_near, (C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|τ| + 10) / (τ ^ 2 + 1 / 4)) /
              (δ ^ 2 + (τ - ρ.im) ^ 2)
          ≤ 2 * ∑ ρ ∈ S_near, (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) /
              (δ ^ 2 + (τ - ρ.im) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hptS) (by norm_num)
        _ ≤ 2 * ∑ ρ ∈ (Finset.range K).biUnion zeroShell,
              (10 * C₀ * (OMA.RobinHadamard.Qa ρ : ℝ) * Real.log (|ρ.im| + 11) / (ρ.im ^ 2 + 1 / 4)) /
              (δ ^ 2 + (τ - ρ.im) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ => by
              have : 0 ≤ Real.log (|ρ.im| + 11) := Real.log_nonneg (by linarith [abs_nonneg ρ.im])
              positivity) (by norm_num)
        _ = ∑ m ∈ Finset.range K, g m τ := by rw [Finset.sum_biUnion hdisjZ, Finset.mul_sum]
    have hreal_le : ‖laplaceErr s‖ ^ 2 ≤ A τ + ∑ m ∈ Finset.range K, g m τ := by
      have hstep : (2 / (τ ^ 2 + 1 / 4)) *
          (∑ ρ ∈ S_near, (OMA.RobinHadamard.Qa ρ : ℝ) / Real.sqrt (δ ^ 2 + (τ - ρ.im) ^ 2)) ^ 2 ≤
          ∑ m ∈ Finset.range K, g m τ :=
        (mul_le_mul_of_nonneg_left hcs (by positivity)).trans hnear_le
      exact hsq_le.trans (add_le_add le_rfl hstep)
    calc ENNReal.ofReal (‖laplaceErr s‖ ^ 2)
        ≤ ENNReal.ofReal (A τ + ∑ m ∈ Finset.range K, g m τ) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (A τ) + ENNReal.ofReal (∑ m ∈ Finset.range K, g m τ) :=
          ENNReal.ofReal_add (by dsimp only [A]; positivity) (Finset.sum_nonneg fun m _ => hg_nn m τ)
      _ = ENNReal.ofReal (A τ) + ∑ m ∈ Finset.range K, ENNReal.ofReal (g m τ) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => hg_nn m τ)]
      _ ≤ ENNReal.ofReal (A τ) + ∑' m : ℕ, ENNReal.ofReal (g m τ) := by
          gcongr; exact ENNReal.sum_le_tsum (Finset.range K)
  -- Integrate the ENNReal bound!
  have hcont_lap : Continuous (fun τ : ℝ => ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) := by
    have h1 : Continuous (fun τ : ℝ => laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun τ => ?_
      have hAn := (analyticOnNhd_laplaceErr hRH) (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) (by simp; linarith)
      have hlin : Continuous (fun x : ℝ => ((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (g := laplaceErr) (f := fun x : ℝ => ((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * Complex.I)
        hAn.continuousAt hlin.continuousAt
    exact h1.norm.pow 2
  have hlint_le : ∫⁻ τ : ℝ, ENNReal.ofReal (‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) ≤
      ENNReal.ofReal ((A_int + 2 * Real.pi * W_sum + 1) / δ) := by
    have h1 : ∫⁻ τ : ℝ, ENNReal.ofReal (‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) ≤
        (∫⁻ τ : ℝ, ENNReal.ofReal (A τ)) + ∑' m : ℕ, ∫⁻ τ : ℝ, ENNReal.ofReal (g m τ) := by
      calc _ ≤ ∫⁻ τ : ℝ, (ENNReal.ofReal (A τ) + ∑' m : ℕ, ENNReal.ofReal (g m τ)) :=
            MeasureTheory.lintegral_mono hpt_enorm
        _ = (∫⁻ τ : ℝ, ENNReal.ofReal (A τ)) + ∫⁻ τ : ℝ, ∑' m : ℕ, ENNReal.ofReal (g m τ) :=
            MeasureTheory.lintegral_add_left' (hA_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) _
        _ = (∫⁻ τ : ℝ, ENNReal.ofReal (A τ)) + ∑' m : ℕ, ∫⁻ τ : ℝ, ENNReal.ofReal (g m τ) := by
            rw [MeasureTheory.lintegral_tsum fun m => (hg_cont m).measurable.ennreal_ofReal.aemeasurable]
    have hA_eq : ∫⁻ τ : ℝ, ENNReal.ofReal (A τ) = ENNReal.ofReal A_int :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hA_int (Filter.Eventually.of_forall fun τ => by dsimp only [A]; positivity)).symm
    have hg_eq : ∀ m, ∫⁻ τ : ℝ, ENNReal.ofReal (g m τ) = ENNReal.ofReal ((2 * Real.pi / δ) * w m) := fun m => by
      rw [← hg_val m]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hg_int m) (Filter.Eventually.of_forall fun τ => hg_nn m τ)).symm
    rw [hA_eq] at h1
    simp_rw [hg_eq] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (hw_nn m)) (hw_summ.mul_left _),
      tsum_mul_left, ← ENNReal.ofReal_add hA_int_nn (by positivity)] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hA_le : A_int ≤ A_int / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith
    have hrew : (A_int + 2 * Real.pi * W_sum + 1) / δ = A_int / δ + (2 * Real.pi / δ) * W_sum + 1 / δ := by ring
    rw [hrew]; have : 0 < 1 / δ := by positivity
    linarith
  have hint : Integrable (fun τ : ℝ => ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) := by
    refine ⟨hcont_lap.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun τ : ℝ => ‖‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2‖ₑ) =
        fun τ : ℝ => ENNReal.ofReal (‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) := by
      ext τ; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hcont_lap.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le

/-- Gaussian Parseval inequality: `∫_0^∞ e^{-(1+2δ)u} (ψ(e^u) - e^u)^2 du ≤ (1/(2π)) ∫_ℝ ‖laplaceErr((1/2+δ)+iτ)‖^2 dτ`. -/
lemma gaussian_parseval_cramer (hRH : RiemannHypothesis) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      IntegrableOn (fun u : ℝ => Real.exp (-(1 + 2 * δ) * u) * (Chebyshev.psi (Real.exp u) - Real.exp u) ^ 2) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + 2 * δ) * u) * (Chebyshev.psi (Real.exp u) - Real.exp u) ^ 2 ≤ C' / δ := by
  obtain ⟨C, hC0, hL2⟩ := laplaceErr_L2_bound hRH
  obtain ⟨Cp, hCp0, hpsi_bd⟩ := psi_exp_sub_bound hRH
  refine ⟨C / (2 * Real.pi), by positivity, fun δ hδ0 hδ4 => ?_⟩
  let g : ℝ → ℝ := fun u => Real.exp (-(1 / 2 + δ) * u) * (Chebyshev.psi (Real.exp u) - Real.exp u)
  -- g is bounded and integrable on Ioi 0
  have hg_meas : Measurable g :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-(1 / 2 + δ) * u))).measurable.mul
      (measurable_psi_exp.sub Real.continuous_exp.measurable)
  have hg_bdd : ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 0 ≤ u → |g u| ≤ M := by
    refine ⟨Cp * (2 / δ ^ 2 + 1), by positivity, fun u hu => ?_⟩
    dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := hpsi_bd u hu
    have hexp_u : Real.exp (-(1 / 2 + δ) * u) * Real.exp (u / 2) = Real.exp (-δ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hu2 : (δ * u) ^ 2 / 2 ≤ Real.exp (δ * u) := by
      have := Real.sum_le_exp_of_nonneg (mul_nonneg hδ0.le hu) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this; linarith [mul_nonneg hδ0.le hu]
    have hprod : Real.exp (-δ * u) * u ^ 2 ≤ 2 / δ ^ 2 := by
      rw [show -δ * u = -(δ * u) by ring, Real.exp_neg]
      have hpos : 0 < Real.exp (δ * u) := Real.exp_pos _
      rw [inv_mul_le_iff₀ hpos, ← div_le_iff₀ (by positivity : (0 : ℝ) < 2 / δ ^ 2)]
      rw [show u ^ 2 / (2 / δ ^ 2) = (δ * u) ^ 2 / 2 by field_simp [hδ0.ne']]
      exact hu2
    have hprod1 : Real.exp (-δ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-(1 / 2 + δ) * u) * |Chebyshev.psi (Real.exp u) - Real.exp u|
        ≤ Real.exp (-(1 / 2 + δ) * u) * (Cp * Real.exp (u / 2) * (u ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Cp * (Real.exp (-δ * u) * u ^ 2 + Real.exp (-δ * u)) := by
          rw [← hexp_u]; ring
      _ ≤ Cp * (2 / δ ^ 2 + 1) := by gcongr
  obtain ⟨M, hM0, hM_le⟩ := hg_bdd
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => Cp * (u ^ 2 * Real.exp (-δ * u) + Real.exp (-δ * u))) (Set.Ioi 0) :=
      ((integrableOn_pow_mul_exp_neg hδ0 2).add (by simpa using integrableOn_pow_mul_exp_neg hδ0 0)).const_mul Cp
    refine hdom.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]; dsimp only [g]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(1 / 2 + δ) * u) * |Chebyshev.psi (Real.exp u) - Real.exp u|
        ≤ Real.exp (-(1 / 2 + δ) * u) * (Cp * Real.exp (u / 2) * (u ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (hpsi_bd u hu.out.le) (Real.exp_pos _).le
      _ = Cp * (u ^ 2 * (Real.exp (-(1 / 2 + δ) * u) * Real.exp (u / 2)) +
            (Real.exp (-(1 / 2 + δ) * u) * Real.exp (u / 2))) := by ring
      _ = Cp * (u ^ 2 * Real.exp (-δ * u) + Real.exp (-δ * u)) := by
          rw [← Real.exp_add, show -(1 / 2 + δ) * u + u / 2 = -δ * u by ring]
  have hg2_eq : ∀ u : ℝ, Real.exp (-(1 + 2 * δ) * u) * (Chebyshev.psi (Real.exp u) - Real.exp u) ^ 2 = (g u) ^ 2 := by
    intro u; dsimp only [g]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hg2_int : IntegrableOn (fun u : ℝ => (g u) ^ 2) (Set.Ioi 0) := by
    refine (hg_int.norm.const_mul M).mono' (hg_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hM_le u hu.out.le) (abs_nonneg _)
  refine ⟨hg2_int.congr_fun (fun u _ => (hg2_eq u).symm) measurableSet_Ioi, ?_⟩
  simp_rw [hg2_eq]
  -- Define smoothed convolution h_ε u = (1 / (2 √(πε))) ∫_{v>0} g v * exp(-(v-u)^2/(4ε)) dv
  let h : ℝ → ℝ → ℝ := fun ε u =>
    ∫ v in Set.Ioi (0 : ℝ), g v * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε))
  -- Step 1: For every ε > 0, ∫_{u>0} g u * h ε u ≤ (C / δ) / (2π) via Fubini + integral_cexp_quadratic!
  have hstep1 : ∀ ε : ℝ, 0 < ε →
      ∫ u in Set.Ioi (0 : ℝ), g u * h ε u ≤ (C / (2 * Real.pi)) / δ := by
    intro ε hε0
    obtain ⟨hL2_int, hL2_le⟩ := hL2 δ hδ0 hδ4
    -- Upper bound: ∫ τ, exp(-ε τ^2) * ‖laplaceErr s(τ)‖^2 ≤ C / δ
    have hI_le : ∫ τ : ℝ, Real.exp (-ε * τ ^ 2) *
        ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 ≤ C / δ := by
      have hint_e : Integrable (fun τ : ℝ => Real.exp (-ε * τ ^ 2) *
          ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2) := by
        refine hL2_int.mono' ((by fun_prop : Continuous (fun τ : ℝ => Real.exp (-ε * τ ^ 2))).aestronglyMeasurable.mul
          hL2_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun τ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : Real.exp (-ε * τ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg τ])
        nlinarith [sq_nonneg ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖]
      calc ∫ τ : ℝ, Real.exp (-ε * τ ^ 2) * ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2
          ≤ ∫ τ : ℝ, ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 :=
            MeasureTheory.integral_mono hint_e hL2_int fun τ => by
              have h1 : Real.exp (-ε * τ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg τ])
              nlinarith [sq_nonneg ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖]
        _ ≤ C / δ := hL2_le
    -- Rewrite laplaceErr ((1/2+δ)+iτ) in terms of g
    have hlap_g : ∀ τ : ℝ, laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        ∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := fun τ => by
      dsimp only [laplaceErr, g]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      have harg : -(((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * (u : ℂ) =
          ((-(1 / 2 + δ) * u : ℝ) : ℂ) + (-Complex.I * (τ : ℂ) * (u : ℂ)) := by push_cast; ring
      rw [harg, Complex.exp_add]; ring
    have hconj_g : ∀ τ : ℝ, starRingEnd ℂ (laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) =
        ∫ v in Set.Ioi (0 : ℝ), (g v : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ)) := fun τ => by
      rw [hlap_g τ, ← integral_conj]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    -- Fubini on ℝ × (Ioi 0 × Ioi 0)
    let μ₀ := volume.restrict (Set.Ioi (0 : ℝ))
    let K : ℝ → ℝ × ℝ → ℂ := fun τ p =>
      ((Real.exp (-ε * τ ^ 2) : ℝ) : ℂ) * ((g p.1 : ℂ) * (g p.2 : ℂ)) *
        Complex.exp (Complex.I * (τ : ℂ) * ((p.2 - p.1 : ℝ) : ℂ))
    have hK_int : Integrable (Function.uncurry K) (volume.prod (μ₀.prod μ₀)) := by
      have hg_int_c : Integrable (fun u : ℝ => (g u : ℂ)) μ₀ := Complex.ofRealCLM.integrable_comp hg_int
      have hprod_g : Integrable (fun p : ℝ × ℝ => (g p.1 : ℂ) * (g p.2 : ℂ)) (μ₀.prod μ₀) :=
        hg_int_c.mul_prod hg_int_c
      have hgauss_int : Integrable (fun τ : ℝ => Real.exp (-ε * τ ^ 2)) volume :=
        integrable_exp_neg_mul_sq hε0
      have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => Real.exp (-ε * q.1 ^ 2) * ‖(g q.2.1 : ℂ) * (g q.2.2 : ℂ)‖)
          (volume.prod (μ₀.prod μ₀)) :=
        hgauss_int.mul_prod hprod_g.norm
      have hmeasK : Measurable (Function.uncurry K) := by
        dsimp only [Function.uncurry, K]
        have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) => ((Real.exp (-ε * q.1 ^ 2) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp ((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).measurable)
        have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) => (g q.2.1 : ℂ) * (g q.2.2 : ℂ)) :=
          (Complex.continuous_ofReal.measurable.comp (hg_meas.comp (measurable_fst.comp measurable_snd))).mul
            (Complex.continuous_ofReal.measurable.comp (hg_meas.comp (measurable_snd.comp measurable_snd)))
        have hm3 : Measurable (fun q : ℝ × (ℝ × ℝ) => Complex.exp (Complex.I * (q.1 : ℂ) * ((q.2.2 - q.2.1 : ℝ) : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
              (Complex.continuous_ofReal.measurable.comp ((measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd))))
        exact (hm1.mul hm2).mul hm3
      refine hdom.mono' hmeasK.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [Function.uncurry, K]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : ‖Complex.exp (Complex.I * (q.1 : ℂ) * ((q.2.2 - q.2.1 : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * (q.1 : ℂ) * ((q.2.2 - q.2.1 : ℝ) : ℂ) = ((q.1 * (q.2.2 - q.2.1) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, mul_one]
    have hswap := MeasureTheory.integral_integral_swap hK_int
    -- Compute LHS of hswap: ∫ τ, ∫ p, K τ p = ∫ τ, exp(-ε τ^2) * ‖laplaceErr s(τ)‖^2 (as ℂ)
    have hlhs : ∫ τ : ℝ, ∫ p : ℝ × ℝ, K τ p ∂(μ₀.prod μ₀) =
        ((∫ τ : ℝ, Real.exp (-ε * τ ^ 2) * ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      have hof : ((∫ τ : ℝ, Real.exp (-ε * τ ^ 2) * ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
          ∫ τ : ℝ, ((Real.exp (-ε * τ ^ 2) * ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hof]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      have hfac : ∀ p : ℝ × ℝ, K τ p =
          ((Real.exp (-ε * τ ^ 2) : ℝ) : ℂ) *
            (((g p.1 : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (p.1 : ℂ))) *
             ((g p.2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (p.2 : ℂ)))) := fun p => by
        dsimp only [K]
        rw [mul_assoc ((g p.1 : ℂ)), mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
        have harg : -Complex.I * (τ : ℂ) * (p.1 : ℂ) + Complex.I * (τ : ℂ) * (p.2 : ℂ) =
            Complex.I * (τ : ℂ) * ((p.2 - p.1 : ℝ) : ℂ) := by push_cast; ring
        rw [harg]; ring
      simp_rw [hfac]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_prod_mul
          (f := fun u : ℝ => (g u : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)))
          (g := fun v : ℝ => (g v : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (v : ℂ))),
        ← hlap_g τ, ← hconj_g τ]
      rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    -- Compute RHS of hswap: ∫ p, ∫ τ, K τ p = (2π : ℂ) * ∫ u, g u * h ε u
    have hquad_eval : ∀ p : ℝ × ℝ, ∫ τ : ℝ, K τ p =
        (((2 * Real.pi : ℝ) : ℂ) * ((g p.1 * (g p.2 * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε))) : ℝ) : ℂ)) := by
      intro p
      have hrew : (fun τ : ℝ => K τ p) = fun τ : ℝ =>
          ((g p.1 : ℂ) * (g p.2 : ℂ)) *
            Complex.exp ((-(ε : ℂ)) * (τ : ℂ) ^ 2 + (Complex.I * ((p.2 - p.1 : ℝ) : ℂ)) * (τ : ℂ) + 0) := by
        ext τ; dsimp only [K]
        rw [Complex.ofReal_exp]
        have hreord : Complex.exp ((-ε * τ ^ 2 : ℝ) : ℂ) * ((g p.1 : ℂ) * (g p.2 : ℂ)) *
              Complex.exp (Complex.I * (τ : ℂ) * ((p.2 - p.1 : ℝ) : ℂ)) =
            ((g p.1 : ℂ) * (g p.2 : ℂ)) *
              (Complex.exp ((-ε * τ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * ((p.2 - p.1 : ℝ) : ℂ))) := by ring
        rw [hreord, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hrew, MeasureTheory.integral_const_mul, integral_cexp_quadratic (b := -(ε : ℂ)) (by rw [Complex.neg_re, Complex.ofReal_re]; linarith)]
      have hsqrt : ((Real.pi : ℂ) / -(-(ε : ℂ))) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) := by
        have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
        rw [neg_neg, ← Complex.ofReal_div, h12, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
      have hexp : Complex.exp (0 - (Complex.I * ((p.2 - p.1 : ℝ) : ℂ)) ^ 2 / (4 * -(ε : ℂ))) =
          ((Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1
        rw [mul_pow, Complex.I_sq]; push_cast
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
        field_simp [hεc]; ring
      rw [hsqrt, hexp]
      have hpi_eq : Real.sqrt (Real.pi / ε) = 2 * Real.pi * (1 / (2 * Real.sqrt (Real.pi * ε))) := by
        have h1 : 0 < Real.pi := Real.pi_pos
        have h2 : 0 < Real.sqrt (Real.pi * ε) := Real.sqrt_pos.mpr (by positivity)
        rw [Real.sqrt_div h1.le, Real.sqrt_mul h1.le]
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt h1.le
        field_simp [h2.ne', (Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr hε0).ne']
        nlinarith [hsq]
      rw [hpi_eq]; push_cast; ring
    have hrhs_int : Integrable (fun p : ℝ × ℝ =>
        g p.1 * (g p.2 * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε)))) (μ₀.prod μ₀) := by
      have hdom : Integrable (fun p : ℝ × ℝ => (1 / (2 * Real.sqrt (Real.pi * ε))) * (‖g p.1‖ * ‖g p.2‖)) (μ₀.prod μ₀) :=
        (hg_int.norm.mul_prod hg_int.norm).const_mul _
      have hm : Measurable (fun p : ℝ × ℝ =>
          g p.1 * (g p.2 * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε)))) :=
        (hg_meas.comp measurable_fst).mul (((hg_meas.comp measurable_snd).mul measurable_const).mul
          (Real.continuous_exp.measurable.comp ((((measurable_snd.sub measurable_fst).pow_const 2).neg).div_const _)))
      refine hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (Real.pi * ε))),
        abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hnn : 0 ≤ |g p.1| * (|g p.2| * (1 / (2 * Real.sqrt (Real.pi * ε)))) := by positivity
      calc |g p.1| * (|g p.2| * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε)))
          = (|g p.1| * (|g p.2| * (1 / (2 * Real.sqrt (Real.pi * ε))))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε)) := by ring
        _ ≤ (|g p.1| * (|g p.2| * (1 / (2 * Real.sqrt (Real.pi * ε))))) * 1 := mul_le_mul_of_nonneg_left hexp1 hnn
        _ = 1 / (2 * Real.sqrt (Real.pi * ε)) * (|g p.1| * |g p.2|) := by ring
    have hrhs : ∫ p : ℝ × ℝ, ∫ τ : ℝ, K τ p ∂volume ∂(μ₀.prod μ₀) =
        ((2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), g u * h ε u : ℝ) : ℂ) := by
      simp_rw [hquad_eval]
      rw [MeasureTheory.integral_const_mul]
      have hof : ∫ p : ℝ × ℝ,
            ((g p.1 * (g p.2 * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε))) : ℝ) : ℂ) ∂(μ₀.prod μ₀) =
          ((∫ p : ℝ × ℝ,
            g p.1 * (g p.2 * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(p.2 - p.1) ^ 2 / (4 * ε))) ∂(μ₀.prod μ₀) : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ)
      rw [hof, MeasureTheory.integral_prod _ hrhs_int]
      simp_rw [MeasureTheory.integral_const_mul]
      push_cast; rfl
    have heqR : ∫ τ : ℝ, Real.exp (-ε * τ ^ 2) *
        ‖laplaceErr (((1 / 2 + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 =
        2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), g u * h ε u := by
      have hC := hlhs.symm.trans (hswap.trans hrhs)
      exact Complex.ofReal_injective hC
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [show (C / (2 * Real.pi)) / δ = (C / δ) / (2 * Real.pi) by ring, le_div_iff₀' h2pi]
    linarith
  -- Step 2: Take ε = 1 / (n + 1) → 0 via Dominated Convergence!
  have hcont_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), ContinuousAt g u := by
    have hnull : volume (Set.range (fun k : ℕ => Real.log (k : ℝ))) = 0 :=
      (Set.countable_range _).measure_zero volume
    have hnot_mem : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), u ∉ Set.range (fun k : ℕ => Real.log (k : ℝ)) := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have h1 : ∀ᵐ u ∂volume, u ∉ Set.range (fun k : ℕ => Real.log (k : ℝ)) := by
        rw [ae_iff]; simpa [Set.range] using hnull
      filter_upwards [h1] with u hu _ using hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnot_mem] with u hu hnot
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    set k : ℕ := ⌊Real.exp u⌋₊
    have hk_lt : (k : ℝ) < Real.exp u := by
      refine lt_of_le_of_ne (Nat.floor_le hexp_pos.le) fun heq => hnot ⟨k, ?_⟩
      dsimp only; rw [heq, Real.log_exp]
    have hlt_k1 : Real.exp u < (k : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp u)
    have hopen : IsOpen {v : ℝ | (k : ℝ) < Real.exp v ∧ Real.exp v < (k : ℝ) + 1} :=
      (isOpen_lt continuous_const Real.continuous_exp).inter (isOpen_lt Real.continuous_exp continuous_const)
    have hconst_ev : (fun v => Chebyshev.psi (Real.exp v)) =ᶠ[𝓝 u] (fun _ => OMA.Qb (k : ℝ)) := by
      filter_upwards [hopen.mem_nhds ⟨hk_lt, hlt_k1⟩] with v ⟨hv1, hv2⟩
      rw [chebyshev_psi_eq_Qb (Real.exp_pos v).le, OMA.Qb, OMA.Qb]
      have hfl : ⌊Real.exp v⌋₊ = k := (Nat.floor_eq_iff (Real.exp_pos v).le).mpr ⟨hv1.le, hv2⟩
      rw [hfl, Nat.floor_natCast]
    have hpsi_cont : ContinuousAt (fun v => Chebyshev.psi (Real.exp v)) u :=
      continuousAt_const.congr hconst_ev.symm
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).mul
      (hpsi_cont.sub Real.continuous_exp.continuousAt)
  -- Pointwise convergence h (1/(n+1)) u → g u whenever u > 0 and ContinuousAt g u
  have hh_tendsto : ∀ u : ℝ, 0 < u → ContinuousAt g u →
      Tendsto (fun n : ℕ => h (1 / ((n : ℝ) + 1)) u) atTop (𝓝 (g u)) := by
    intro u hu hcu
    have hrew : ∀ n : ℕ, h (1 / ((n : ℝ) + 1)) u =
        (1 / Real.sqrt Real.pi) *
          ∫ w : ℝ, (if 0 < u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w then
              g (u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w) else 0) * Real.exp (-w ^ 2) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε0 : 0 < ε := by positivity
      set a : ℝ := 2 * Real.sqrt ε
      have ha0 : 0 < a := by positivity
      dsimp only [h]
      have hind : ∫ v in Set.Ioi (0 : ℝ), g v * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε)) =
          ∫ v : ℝ, (if 0 < v then g v else 0) * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε)) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        by_cases hv : 0 < v <;> simp [Set.indicator, hv]
      rw [hind, ← MeasureTheory.integral_add_left_eq_self _ u]
      have hsub := MeasureTheory.Measure.integral_comp_mul_left
        (fun y : ℝ => (if 0 < u + y then g (u + y) else 0) * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-y ^ 2 / (4 * ε))) a
      simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr ha0)] at hsub
      have hsimp : ∫ y : ℝ, (if 0 < u + y then g (u + y) else 0) * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-y ^ 2 / (4 * ε)) =
          a * ∫ w : ℝ, (if 0 < u + a * w then g (u + a * w) else 0) * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(a * w) ^ 2 / (4 * ε)) := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
      rw [show (fun x : ℝ => (if 0 < u + x then g (u + x) else 0) * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(u + x - u) ^ 2 / (4 * ε))) =
          (fun y : ℝ => (if 0 < u + y then g (u + y) else 0) * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-y ^ 2 / (4 * ε))) by
        ext x; ring_nf]
      rw [hsimp, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have hexp_eq : -(a * w) ^ 2 / (4 * ε) = -w ^ 2 := by
        dsimp only [a]; rw [mul_pow, mul_pow, Real.sq_sqrt hε0.le]; field_simp [hε0.ne']; ring
      rw [hexp_eq, Real.sqrt_mul Real.pi_pos.le]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
      dsimp only [a]; field_simp [hsp, hse]
    simp_rw [hrew]
    have hlim_int : Tendsto (fun n : ℕ =>
        ∫ w : ℝ, (if 0 < u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w then
            g (u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w) else 0) * Real.exp (-w ^ 2))
        atTop (𝓝 (∫ w : ℝ, g u * Real.exp (-w ^ 2))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun w : ℝ => M * Real.exp (-w ^ 2)) ?_ ?_ ?_ ?_
      · intro n
        have hlin : Measurable (fun w : ℝ => u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w) := by fun_prop
        have hm : Measurable (fun w : ℝ => (if 0 < u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w then
            g (u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w) else 0) * Real.exp (-w ^ 2)) :=
          (Measurable.ite (measurableSet_lt measurable_const hlin) (hg_meas.comp hlin) measurable_const).mul
            (by fun_prop : Continuous (fun w : ℝ => Real.exp (-w ^ 2))).measurable
        exact hm.aestronglyMeasurable
      · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1) |>.congr
          (Filter.Eventually.of_forall fun w => by ring_nf)).const_mul M
      · intro n
        refine Filter.Eventually.of_forall fun w => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        split_ifs with hpos
        · exact hM_le _ hpos.le
        · rw [abs_zero]; exact hM0.le
      · refine Filter.Eventually.of_forall fun w => ?_
        have harg : Tendsto (fun n : ℕ => u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w) atTop (𝓝 u) := by
          have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 : Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
            have h := (Real.continuous_sqrt.tendsto 0).comp h0
            rwa [Real.sqrt_zero] at h
          simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
        have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w :=
          harg.eventually (Ioi_mem_nhds hu)
        have hite_tend : Tendsto (fun n : ℕ =>
            if 0 < u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w then
              g (u + 2 * Real.sqrt (1 / ((n : ℝ) + 1)) * w) else 0) atTop (𝓝 (g u)) :=
          (hcu.tendsto.comp harg).congr' (by filter_upwards [hpos_ev] with n hn; simp only [Function.comp_apply, hn, ↓reduceIte])
        exact hite_tend.mul tendsto_const_nhds
    have hgauss1 : ∫ w : ℝ, Real.exp (-w ^ 2) = Real.sqrt Real.pi := by
      have := integral_gaussian (1 : ℝ)
      simpa using this
    have hval : (1 / Real.sqrt Real.pi) * ∫ w : ℝ, g u * Real.exp (-w ^ 2) = g u := by
      rw [MeasureTheory.integral_const_mul, hgauss1]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hsp]
    rw [← hval]
    exact hlim_int.const_mul _
  -- Uniform bound |h ε u| ≤ M for all ε > 0 and u ∈ ℝ
  have hh_bd : ∀ ε : ℝ, 0 < ε → ∀ u : ℝ, |h ε u| ≤ M := by
    intro ε hε0 u
    dsimp only [h]
    have hint_k : Integrable (fun v : ℝ => M * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε))) volume := by
      have h1 : Integrable (fun y : ℝ => Real.exp (-(1 / (4 * ε)) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      exact ((h1.comp_sub_right u).const_mul (M * (1 / (2 * Real.sqrt (Real.pi * ε))))).congr
        (Filter.Eventually.of_forall fun v => by congr 2; ring)
    have hle : ‖∫ v in Set.Ioi (0 : ℝ), g v * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε))‖ ≤
        ∫ v in Set.Ioi (0 : ℝ), M * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono_ae ?_ hint_k.integrableOn ?_
      · refine hint_k.integrableOn.mono' ?_ ?_
        · exact ((hg_meas.mul measurable_const).mul
            (by fun_prop : Continuous (fun v : ℝ => Real.exp (-(v - u) ^ 2 / (4 * ε)))).measurable).aestronglyMeasurable.norm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (Real.pi * ε))),
            abs_of_pos (Real.exp_pos _)]
          gcongr; exact hM_le v hv.out.le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (Real.pi * ε))),
          abs_of_pos (Real.exp_pos _)]
        gcongr; exact hM_le v hv.out.le
    have hval_k : ∫ v : ℝ, M * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε)) = M := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (f := fun y : ℝ => Real.exp (-y ^ 2 / (4 * ε))) u]
      have hg1 : ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * ε)) = Real.sqrt (4 * Real.pi * ε) := by
        have := integral_gaussian (1 / (4 * ε))
        have hrew : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * ε))) = fun y => Real.exp (-(1 / (4 * ε)) * y ^ 2) := by
          ext y; congr 1; ring
        rw [hrew, this, show Real.pi / (1 / (4 * ε)) = 4 * Real.pi * ε by field_simp [hε0.ne']]
      have hsqrt4 : Real.sqrt (4 * Real.pi * ε) = 2 * Real.sqrt (Real.pi * ε) := by
        rw [show 4 * Real.pi * ε = 2 ^ 2 * (Real.pi * ε) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hg1, hsqrt4]
      have hpos : Real.sqrt (Real.pi * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpos]
    rw [Real.norm_eq_abs] at hle
    calc |∫ v in Set.Ioi (0 : ℝ), g v * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε))|
        ≤ ∫ v in Set.Ioi (0 : ℝ), M * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε)) := hle
      _ ≤ ∫ v : ℝ, M * (1 / (2 * Real.sqrt (Real.pi * ε))) * Real.exp (-(v - u) ^ 2 / (4 * ε)) :=
          MeasureTheory.setIntegral_le_integral hint_k (Filter.Eventually.of_forall fun v => by positivity)
      _ = M := hval_k
  -- Apply DCT in u on Set.Ioi 0!
  have hdct_u : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), g u * h (1 / ((n : ℝ) + 1)) u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), (g u) ^ 2)) := by
    have hcongr_sq : (fun u : ℝ => g u * g u) = fun u => (g u) ^ 2 := funext fun u => (sq (g u)).symm
    rw [← hcongr_sq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun u : ℝ => M * |g u|) ?_ ?_ ?_ ?_
    · intro n
      have hm_prod : Measurable (fun p : ℝ × ℝ =>
          g p.2 * (1 / (2 * Real.sqrt (Real.pi * (1 / ((n : ℝ) + 1))))) *
            Real.exp (-(p.2 - p.1) ^ 2 / (4 * (1 / ((n : ℝ) + 1))))) :=
        ((hg_meas.comp measurable_snd).mul measurable_const).mul
          (Real.continuous_exp.measurable.comp ((((measurable_snd.sub measurable_fst).pow_const 2).neg).div_const _))
      have hm_h : StronglyMeasurable (h (1 / ((n : ℝ) + 1))) :=
        hm_prod.stronglyMeasurable.integral_prod_right'
      exact hg_meas.aestronglyMeasurable.mul hm_h.aestronglyMeasurable
    · exact (hg_int.norm.const_mul M).congr (Filter.Eventually.of_forall fun u => by simp [Real.norm_eq_abs])
    · intro n
      refine Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hh_bd _ (by positivity) u) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hcont_ae] with u hu hcu
      exact (hh_tendsto u hu.out hcu).const_mul (g u)
  exact le_of_tendsto hdct_u (Filter.Eventually.of_forall fun n => hstep1 _ (by positivity))

/-- Cramér tail bound under RH: `∫_{Ioi A} (ψ(e^t) - e^t)^2 / (t^2 * e^t) dt ≤ C / A` for all `A ≥ 1`. -/
theorem cramer_tail_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A →
      IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t)) (Set.Ioi A) ∧
      ∫ t in Set.Ioi A, (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t) ≤ C / A := by
  obtain ⟨C', hC'0, hparseval⟩ := gaussian_parseval_cramer hRH
  set C₁ : ℝ := 4 * Real.exp (1 / 2) * C'
  have hC₁0 : 0 < C₁ := by positivity
  -- Step 1: For every T ≥ 1, ∫_{Ioc 0 T} (ψ(e^t) - e^t)^2 / e^t ≤ C₁ * T
  have hstepT : ∀ T : ℝ, 1 ≤ T →
      IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t) (Set.Ioc 0 T) ∧
      ∫ t in Set.Ioc 0 T, (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t ≤ C₁ * T := by
    intro T hT1
    set δ : ℝ := 1 / (4 * T)
    have hδ0 : 0 < δ := by positivity
    have hδ4 : δ ≤ 1 / 4 := by dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    obtain ⟨hint_δ, hle_δ⟩ := hparseval δ hδ0 hδ4
    have hmeas_f : Measurable (fun t : ℝ => (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t) :=
      ((measurable_psi_exp.sub Real.continuous_exp.measurable).pow_const 2).div Real.continuous_exp.measurable
    have hdom_on : IntegrableOn (fun t : ℝ => Real.exp (1 / 2) *
        (Real.exp (-(1 + 2 * δ) * t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2)) (Set.Ioc 0 T) :=
      (hint_δ.mono_set Set.Ioc_subset_Ioi_self).const_mul (Real.exp (1 / 2))
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) T,
        (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t ≤
        Real.exp (1 / 2) * (Real.exp (-(1 + 2 * δ) * t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2) := by
      intro t ht
      have h2δt : 2 * δ * t ≤ 1 / 2 := by
        dsimp only [δ]
        have : 2 * (1 / (4 * T)) * t = t / (2 * T) := by field_simp [(by linarith : (0 : ℝ) < T).ne']; ring
        rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [ht.2]
      have hexp_le : Real.exp (-t) ≤ Real.exp (1 / 2) * Real.exp (-(1 + 2 * δ) * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
      calc Real.exp (-t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2
          ≤ (Real.exp (1 / 2) * Real.exp (-(1 + 2 * δ) * t)) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 :=
            mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ = Real.exp (1 / 2) * (Real.exp (-(1 + 2 * δ) * t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2) := by ring
    have hint_T : IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t) (Set.Ioc 0 T) := by
      refine hdom_on.mono' hmeas_f.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt t ht
    refine ⟨hint_T, ?_⟩
    calc ∫ t in Set.Ioc 0 T, (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t
        ≤ ∫ t in Set.Ioc 0 T, Real.exp (1 / 2) *
            (Real.exp (-(1 + 2 * δ) * t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2) :=
          MeasureTheory.setIntegral_mono_on hint_T hdom_on measurableSet_Ioc hpt
      _ = Real.exp (1 / 2) * ∫ t in Set.Ioc 0 T,
            Real.exp (-(1 + 2 * δ) * t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp (1 / 2) * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-(1 + 2 * δ) * t) * (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_mono_set hint_δ
              (Filter.Eventually.of_forall fun t => by positivity)
              Set.Ioc_subset_Ioi_self.eventuallyLE) (Real.exp_pos _).le
      _ ≤ Real.exp (1 / 2) * (C' / δ) := mul_le_mul_of_nonneg_left hle_δ (Real.exp_pos _).le
      _ = C₁ * T := by dsimp only [C₁, δ]; field_simp [(by linarith : (0 : ℝ) < T).ne']
  -- Step 2: Dyadic decomposition of Ioi A = ⋃_{k : ℕ} Ioc (2^k * A) (2^(k+1) * A)
  refine ⟨4 * C₁, by positivity, fun A hA1 => ?_⟩
  have hA0 : 0 < A := by linarith
  let f : ℝ → ℝ := fun t => (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t)
  have hf_meas : Measurable f :=
    ((measurable_psi_exp.sub Real.continuous_exp.measurable).pow_const 2).div
      ((measurable_id.pow_const 2).mul Real.continuous_exp.measurable)
  let I : ℕ → Set ℝ := fun k => Set.Ioc ((2 : ℝ) ^ k * A) ((2 : ℝ) ^ (k + 1) * A)
  have hI_meas : ∀ k, MeasurableSet (I k) := fun _ => measurableSet_Ioc
  have hI_disj : Pairwise (Function.onFun Disjoint I) := by
    intro j k hne
    rw [Function.onFun, Set.disjoint_left]
    intro t htj htk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      have : (2 : ℝ) ^ (j + 1) * A ≤ (2 : ℝ) ^ k * A := mul_le_mul_of_nonneg_right h1 hA0.le
      linarith [htj.2, htk.1]
    · have h1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      have : (2 : ℝ) ^ (k + 1) * A ≤ (2 : ℝ) ^ j * A := mul_le_mul_of_nonneg_right h1 hA0.le
      linarith [htk.2, htj.1]
  have hI_union : Set.Ioi A = ⋃ k : ℕ, I k := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, I, Set.mem_Ioc]
    constructor
    · intro ht
      have hpos : 0 < t / A := div_pos (lt_trans hA0 ht) hA0
      have hgt1 : 1 < t / A := (one_lt_div hA0).mpr ht
      -- Pick k = Nat.clog 2 ... or simply find least k with t ≤ 2^(k+1) * A!
      have hex : ∃ n : ℕ, t ≤ (2 : ℝ) ^ n * A := by
        obtain ⟨n, hn⟩ := exists_nat_gt (t / A)
        refine ⟨n, ?_⟩
        have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          have := Nat.lt_two_pow_self (n := n)
          exact_mod_cast this.le
        have : t / A ≤ (2 : ℝ) ^ n := le_trans hn.le h2n
        exact (div_le_iff₀ hA0).mp this
      classical
      let m := Nat.find hex
      have hm_le : t ≤ (2 : ℝ) ^ m * A := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, pow_zero, one_mul] at hm_le; linarith
      refine ⟨m - 1, ?_, ?_⟩
      · have hlt := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
        push Not at hlt; exact hlt
      · rwa [Nat.sub_add_cancel hm_pos]
    · rintro ⟨k, h1, _⟩
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
  have hshell_le : ∀ k : ℕ, ∫⁻ t in I k, ENNReal.ofReal (f t) ≤
      ENNReal.ofReal ((2 * C₁ / A) * (1 / 2 : ℝ) ^ k) := by
    intro k
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hT1 : 1 ≤ (2 : ℝ) ^ (k + 1) * A := by rw [pow_succ]; nlinarith
    obtain ⟨hint_T, hle_T⟩ := hstepT ((2 : ℝ) ^ (k + 1) * A) hT1
    have hsub : I k ⊆ Set.Ioc 0 ((2 : ℝ) ^ (k + 1) * A) := fun t ht => ⟨by nlinarith [ht.1], ht.2⟩
    have hdom_k : IntegrableOn (fun t : ℝ => (1 / ((2 : ℝ) ^ k * A) ^ 2) *
        ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t)) (I k) :=
      (hint_T.mono_set hsub).const_mul _
    have hpt_k : ∀ t ∈ I k, f t ≤ (1 / ((2 : ℝ) ^ k * A) ^ 2) *
        ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t) := by
      intro t ht
      dsimp only [f]
      have htsq : ((2 : ℝ) ^ k * A) ^ 2 ≤ t ^ 2 :=
        sq_le_sq' (by nlinarith [ht.1]) ht.1.le
      have hinv : 1 / t ^ 2 ≤ 1 / ((2 : ℝ) ^ k * A) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) htsq
      rw [show (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t) =
        (1 / t ^ 2) * ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t) by ring]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have hint_fk : IntegrableOn f (I k) := by
      refine hdom_k.mono' hf_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hI_meas k)] with t ht
      rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]
      exact hpt_k t ht
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_fk
      (Filter.Eventually.of_forall fun t => by dsimp only [f]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ t in I k, f t
        ≤ ∫ t in I k, (1 / ((2 : ℝ) ^ k * A) ^ 2) *
            ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t) :=
          MeasureTheory.setIntegral_mono_on hint_fk hdom_k (hI_meas k) hpt_k
      _ = (1 / ((2 : ℝ) ^ k * A) ^ 2) * ∫ t in I k,
            (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (1 / ((2 : ℝ) ^ k * A) ^ 2) * ∫ t in Set.Ioc 0 ((2 : ℝ) ^ (k + 1) * A),
            (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / Real.exp t :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_mono_set hint_T (Filter.Eventually.of_forall fun _ => by positivity) hsub.eventuallyLE)
            (by positivity)
      _ ≤ (1 / ((2 : ℝ) ^ k * A) ^ 2) * (C₁ * ((2 : ℝ) ^ (k + 1) * A)) :=
          mul_le_mul_of_nonneg_left hle_T (by positivity)
      _ = (2 * C₁ / A) * (1 / 2 : ℝ) ^ k := by
          rw [pow_succ (a := (2 : ℝ)), div_pow, one_pow]
          have h2kp : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2kp, hA0.ne']
  have hlint_tot : ∫⁻ t in Set.Ioi A, ENNReal.ofReal (f t) ≤ ENNReal.ofReal (4 * C₁ / A) := by
    rw [hI_union, MeasureTheory.lintegral_iUnion hI_meas hI_disj]
    calc ∑' k : ℕ, ∫⁻ t in I k, ENNReal.ofReal (f t)
        ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * C₁ / A) * (1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hshell_le
      _ = ENNReal.ofReal (∑' k : ℕ, (2 * C₁ / A) * (1 / 2 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).symm
      _ = ENNReal.ofReal (4 * C₁ / A) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          congr 1; ring
  have hint_tot : IntegrableOn f (Set.Ioi A) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t : ℝ => ‖f t‖ₑ) = fun t => ENNReal.ofReal (f t) := by
      ext t; rw [← ofReal_norm, Real.norm_of_nonneg (by dsimp only [f]; positivity)]
    rw [heq]
    exact lt_of_le_of_lt hlint_tot ENNReal.ofReal_lt_top
  refine ⟨hint_tot, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => by dsimp only [f]; positivity)
    hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_tot

end OMA.Cramer506313


namespace OMA.MO506313Proof
open Real MeasureTheory Filter Topology Finset

noncomputable def laguerreTwo (n : ℕ) (t : ℝ) : ℝ :=
  OMA.Laguerre506313.L2 n t

noncomputable def integrand (n : ℕ) (x : ℝ) : ℝ :=
  (Chebyshev.psi x - x) / x ^ 2 * laguerreTwo n (Real.log x)

noncomputable def expIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp t) - Real.exp t) / Real.exp t * OMA.Laguerre506313.L2 n t

private lemma abs_L2_le (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → |OMA.Laguerre506313.L2 n t| ≤ B * (t ^ n + 1) := by
  let B : ℝ := (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 2) (k + 2) : ℝ) / (k.factorial : ℝ)) + 1
  refine ⟨B, by
    have : 0 ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 2) (k + 2) : ℝ) / (k.factorial : ℝ) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith, fun t ht => ?_⟩
  have hpow : ∀ k ∈ Finset.range (n + 1), t ^ k ≤ t ^ n + 1 := fun k hk => by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases le_or_gt t 1 with h1 | h1
    · have : t ^ k ≤ 1 := pow_le_one₀ ht h1
      linarith [pow_nonneg ht n]
    · have : t ^ k ≤ t ^ n := pow_le_pow_right₀ h1.le hkn
      linarith
  have h1 : |OMA.Laguerre506313.L2 n t| ≤
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (n + 2) (k + 2) : ℝ) / (k.factorial : ℝ)) * (t ^ n + 1) := by
    dsimp only [OMA.Laguerre506313.L2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg ht k),
      abs_of_nonneg (Nat.cast_nonneg _), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hpow k hk) (by positivity)
  rw [← Finset.sum_mul] at h1
  have hnn : 0 ≤ t ^ n + 1 := by positivity
  exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hnn)

private lemma continuous_L2 (n : ℕ) : Continuous (OMA.Laguerre506313.L2 n) := by
  change Continuous (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ k * (Nat.choose (n + 2) (k + 2) : ℝ) * t ^ k / (k.factorial : ℝ))
  exact continuous_finsetSum (Finset.range (n + 1)) fun k _ =>
    (continuous_const.mul (continuous_id.pow k)).div_const _

private lemma integrableOn_expIntegrand (hRH : RiemannHypothesis) (n : ℕ) :
    IntegrableOn (expIntegrand n) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hpsi⟩ := OMA.Cramer506313.psi_exp_sub_bound hRH
  obtain ⟨B, hB0, hL2⟩ := abs_L2_le n
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hdom : IntegrableOn (fun t : ℝ => C * B *
      (t ^ (n + 2) * Real.exp (-(1 / 2 : ℝ) * t) + t ^ n * Real.exp (-(1 / 2 : ℝ) * t) +
       t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t) + Real.exp (-(1 / 2 : ℝ) * t))) (Set.Ioi 0) := by
    have h1 := OMA.Cramer506313.integrableOn_pow_mul_exp_neg hhalf (n + 2)
    have h2 := OMA.Cramer506313.integrableOn_pow_mul_exp_neg hhalf n
    have h3 := OMA.Cramer506313.integrableOn_pow_mul_exp_neg hhalf 2
    have h4 : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi 0) := by
      simpa using OMA.Cramer506313.integrableOn_pow_mul_exp_neg hhalf 0
    exact (((h1.add h2).add h3).add h4).const_mul (C * B)
  have hmeas : Measurable (expIntegrand n) :=
    ((OMA.Cramer506313.measurable_psi_exp.sub Real.continuous_exp.measurable).div
      Real.continuous_exp.measurable).mul (continuous_L2 n).measurable
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := ht.out.le
  dsimp only [expIntegrand]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos t)]
  have hexp_id : Real.exp (t / 2) / Real.exp t = Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hmul_le : |Chebyshev.psi (Real.exp t) - Real.exp t| / Real.exp t * |OMA.Laguerre506313.L2 n t| ≤
      (C * Real.exp (t / 2) * (t ^ 2 + 1) / Real.exp t) * (B * (t ^ n + 1)) :=
    mul_le_mul (div_le_div_of_nonneg_right (hpsi t ht0) (Real.exp_pos t).le)
      (hL2 t ht0) (abs_nonneg _) (by positivity)
  refine hmul_le.trans_eq ?_
  have h1 : C * Real.exp (t / 2) * (t ^ 2 + 1) / Real.exp t * (B * (t ^ n + 1)) =
      C * B * (t ^ 2 + 1) * (t ^ n + 1) * (Real.exp (t / 2) / Real.exp t) := by ring
  rw [h1, hexp_id, pow_add]; ring

private lemma integrableOn_t2_exp_L2_sq (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2) (Set.Ioi 0) := by
  obtain ⟨B, hB0, hL2⟩ := abs_L2_le n
  have h1 : IntegrableOn (fun t : ℝ => t ^ (2 * n + 2) * Real.exp (-t)) (Set.Ioi 0) := by
    simpa using OMA.Cramer506313.integrableOn_pow_mul_exp_neg (by norm_num : (0 : ℝ) < 1) (2 * n + 2)
  have h2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi 0) := by
    simpa using OMA.Cramer506313.integrableOn_pow_mul_exp_neg (by norm_num : (0 : ℝ) < 1) 2
  have hdom : IntegrableOn (fun t : ℝ => (2 * B ^ 2) *
      (t ^ (2 * n + 2) * Real.exp (-t) + t ^ 2 * Real.exp (-t))) (Set.Ioi 0) :=
    (h1.add h2).const_mul (2 * B ^ 2)
  have hcont : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2) :=
    ((continuous_id.pow 2).mul (Real.continuous_exp.comp continuous_neg)).mul ((continuous_L2 n).pow 2)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : (OMA.Laguerre506313.L2 n t) ^ 2 ≤ 2 * B ^ 2 * (t ^ (2 * n) + 1) := by
    have hle := hL2 t ht.out.le
    have hab : (t ^ n + 1) ^ 2 ≤ 2 * (t ^ (2 * n) + 1) := by
      have : (t ^ n) ^ 2 = t ^ (2 * n) := by rw [← pow_mul]; congr 1; ring
      nlinarith [sq_nonneg (t ^ n - 1)]
    have h3 : (OMA.Laguerre506313.L2 n t) ^ 2 ≤ (B * (t ^ n + 1)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [mul_pow] at h3
    nlinarith [sq_nonneg B]
  calc t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2
      ≤ t ^ 2 * Real.exp (-t) * (2 * B ^ 2 * (t ^ (2 * n) + 1)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * B ^ 2 * (t ^ (2 * n + 2) * Real.exp (-t) + t ^ 2 * Real.exp (-t)) := by
        rw [pow_add]; ring

private lemma intervalIntegral_eq_expIntegrand (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in (1 : ℝ)..R, integrand n x = ∫ t in (0 : ℝ)..(Real.log R), expIntegrand n t := by
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hlog_nn]
  have himg : Real.exp '' Set.Ioc (0 : ℝ) (Real.log R) = Set.Ioc (1 : ℝ) R := by
    ext x; constructor
    · rintro ⟨t, ⟨ht0, htR⟩, rfl⟩
      exact ⟨by simpa using Real.exp_lt_exp.mpr ht0, by simpa [Real.exp_log (by linarith : (0 : ℝ) < R)] using Real.exp_le_exp.mpr htR⟩
    · rintro ⟨hx1, hxR⟩
      have hx0 : 0 < x := by linarith
      refine ⟨Real.log x, ⟨Real.log_pos hx1, Real.log_le_log hx0 hxR⟩, Real.exp_log hx0⟩
  rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  dsimp only [integrand, expIntegrand, laguerreTwo]
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, Real.log_exp]
  have he0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [he0]

/-- Head integral on `[0, log N]` evaluated explicitly via FTC on each `[log k, log (k+1)]`. -/
private lemma head_integral_tendsto (N : ℕ) (hN : 2 ≤ N) :
    Tendsto (fun n : ℕ => (∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1))
      atTop (𝓝 (-1 : ℝ)) := by
  -- Step 1: On (log k, log(k+1)) for k ≥ 1, ψ(e^t) is constant = ψ(k).
  have hcell : ∀ (n k : ℕ), 1 ≤ k →
      ∫ t in (Real.log (k : ℝ))..(Real.log ((k + 1 : ℕ) : ℝ)), expIntegrand n t =
        Chebyshev.psi (k : ℝ) * (Real.exp (-Real.log (k : ℝ)) * OMA.Laguerre506313.L1 n (Real.log (k : ℝ)) -
          Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)) * OMA.Laguerre506313.L1 n (Real.log ((k + 1 : ℕ) : ℝ))) +
        (OMA.Laguerre506313.L1 (n + 1) (Real.log ((k + 1 : ℕ) : ℝ)) -
          OMA.Laguerre506313.L1 (n + 1) (Real.log (k : ℝ))) := by
    intro n k hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    let g_cell : ℝ → ℝ := fun t =>
      Chebyshev.psi (k : ℝ) * (Real.exp (-t) * OMA.Laguerre506313.L2 n t) - OMA.Laguerre506313.L2 n t
    have hcont_cell : Continuous g_cell :=
      (continuous_const.mul ((Real.continuous_exp.comp continuous_neg).mul (continuous_L2 n))).sub (continuous_L2 n)
    have hae_eq : ∫ t in (Real.log (k : ℝ))..(Real.log ((k + 1 : ℕ) : ℝ)), expIntegrand n t =
        ∫ t in (Real.log (k : ℝ))..(Real.log ((k + 1 : ℕ) : ℝ)), g_cell t := by
      rw [intervalIntegral.integral_of_le hlog_le, intervalIntegral.integral_of_le hlog_le]
      have hdiff_null : volume (Set.Ioc (Real.log (k : ℝ)) (Real.log ((k + 1 : ℕ) : ℝ)) \
          Set.Ioo (Real.log (k : ℝ)) (Real.log ((k + 1 : ℕ) : ℝ))) = 0 := by
        refine measure_mono_null (fun t ⟨⟨ht1, ht2⟩, hnot⟩ => ?_) (measure_singleton (Real.log ((k + 1 : ℕ) : ℝ)))
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with h | h
        · linarith
        · exact le_antisymm ht2 h
      have hset_eq : Set.Ioc (Real.log (k : ℝ)) (Real.log ((k + 1 : ℕ) : ℝ)) =ᵐ[volume]
          Set.Ioo (Real.log (k : ℝ)) (Real.log ((k + 1 : ℕ) : ℝ)) :=
        MeasureTheory.ae_eq_set.mpr ⟨hdiff_null, by
          rw [Set.sdiff_eq_empty.mpr Set.Ioo_subset_Ioc_self]; exact measure_empty⟩
      rw [Measure.restrict_congr_set hset_eq]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht1, ht2⟩ => ?_
      have h1 : (k : ℝ) < Real.exp t := by
        have := Real.exp_lt_exp.mpr ht1; rwa [Real.exp_log hk_pos] at this
      have h2 : Real.exp t < ((k + 1 : ℕ) : ℝ) := by
        have := Real.exp_lt_exp.mpr ht2
        rwa [Real.exp_log (Nat.cast_pos.mpr (Nat.succ_pos k))] at this
      have hfl : ⌊Real.exp t⌋₊ = k := (Nat.floor_eq_iff (Real.exp_pos t).le).mpr ⟨h1.le, by exact_mod_cast h2⟩
      have hpsi_eq : Chebyshev.psi (Real.exp t) = Chebyshev.psi (k : ℝ) := by
        rw [OMA.Cramer506313.chebyshev_psi_eq_Qb (Real.exp_pos t).le,
          OMA.Cramer506313.chebyshev_psi_eq_Qb hk_pos.le, OMA.Qb, OMA.Qb, hfl, Nat.floor_natCast]
      dsimp only [expIntegrand, g_cell]
      rw [hpsi_eq, Real.exp_neg]
      have he0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      field_simp [he0]
    rw [hae_eq]
    have hd : ∀ t ∈ Set.uIcc (Real.log (k : ℝ)) (Real.log ((k + 1 : ℕ) : ℝ)),
        HasDerivAt (fun x => -Chebyshev.psi (k : ℝ) * (Real.exp (-x) * OMA.Laguerre506313.L1 n x) +
          OMA.Laguerre506313.L1 (n + 1) x) (g_cell t) t := by
      intro t _
      have h1 := (OMA.Laguerre506313.hasDerivAt_exp_neg_mul_L1 n t).const_mul (-Chebyshev.psi (k : ℝ))
      have h2 := OMA.Laguerre506313.hasDerivAt_L1_succ n t
      refine (h1.add h2).congr_deriv ?_
      dsimp only [g_cell]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_cell.continuousOn.intervalIntegrable]
    ring
  -- Step 2: Sum hcell over k = 1 .. N - 1!
  have hsum_int : ∀ n : ℕ,
      ∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t =
        (∑ k ∈ Finset.Ico 2 N,
          Chebyshev.psi (k : ℝ) * (Real.exp (-Real.log (k : ℝ)) * OMA.Laguerre506313.L1 n (Real.log (k : ℝ)) -
            Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)) * OMA.Laguerre506313.L1 n (Real.log ((k + 1 : ℕ) : ℝ)))) +
        (OMA.Laguerre506313.L1 (n + 1) (Real.log (N : ℝ)) - ((n : ℝ) + 2)) := by
    intro n
    have hsplit : ∀ m : ℕ, 1 ≤ m →
        ∫ t in (0 : ℝ)..(Real.log (m : ℝ)), expIntegrand n t =
          ∑ k ∈ Finset.Ico 1 m, ∫ t in (Real.log (k : ℝ))..(Real.log ((k + 1 : ℕ) : ℝ)), expIntegrand n t := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ q ih =>
        intro _
        cases q with
        | zero => simp
        | succ r =>
          have hr1 : 1 ≤ r + 1 := by omega
          have hIco : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : r + 1 ∉ Finset.Ico 1 (r + 1) := by simp
          rw [show r + 1 + 1 = r + 2 by omega, hIco, Finset.sum_insert hnot, ← ih hr1]
          have hint1 : IntervalIntegrable (expIntegrand n) volume 0 (Real.log ((r + 1 : ℕ) : ℝ)) := by
            have hle : (0 : ℝ) ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
            have hmeas : Measurable (expIntegrand n) :=
              ((OMA.Cramer506313.measurable_psi_exp.sub Real.continuous_exp.measurable).div
                Real.continuous_exp.measurable).mul (continuous_L2 n).measurable
            obtain ⟨B, hB0, hL2⟩ := abs_L2_le n
            refine (intervalIntegrable_const (c := (OMA.Qb ((r + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) * (B * (Real.log ((r + 1 : ℕ) : ℝ) ^ n + 1)))).mono_fun'
              hmeas.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [Set.uIoc_of_le hle] at ht
            dsimp only [expIntegrand]
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos t)]
            have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht.1.le
            have hexp_le : Real.exp t ≤ ((r + 1 : ℕ) : ℝ) := by
              have := Real.exp_le_exp.mpr ht.2
              rwa [Real.exp_log (Nat.cast_pos.mpr hr1)] at this
            have hpsi_le : |Chebyshev.psi (Real.exp t) - Real.exp t| ≤ OMA.Qb ((r + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) := by
              rw [OMA.Cramer506313.chebyshev_psi_eq_Qb (Real.exp_pos t).le, abs_le]
              have h1 := OMA.RobinHadamard.Qam (Real.exp t)
              have h2 := OMA.RobinHadamard.Qz hexp_le
              constructor <;> linarith [Real.exp_pos t]
            have hdiv_le : |Chebyshev.psi (Real.exp t) - Real.exp t| / Real.exp t ≤ OMA.Qb ((r + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) :=
              (div_le_self (abs_nonneg _) hexp_ge1).trans hpsi_le
            have hL2_le : |OMA.Laguerre506313.L2 n t| ≤ B * (Real.log ((r + 1 : ℕ) : ℝ) ^ n + 1) :=
              (hL2 t ht.1.le).trans (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ ht.1.le ht.2 n) le_rfl) hB0.le)
            exact mul_le_mul hdiv_le hL2_le (abs_nonneg _) (by
              have := OMA.RobinHadamard.Qam ((r + 1 : ℕ) : ℝ); positivity)
          have hint2 : IntervalIntegrable (expIntegrand n) volume (Real.log ((r + 1 : ℕ) : ℝ)) (Real.log ((r + 2 : ℕ) : ℝ)) := by
            have hle : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log ((r + 2 : ℕ) : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr hr1) (by exact_mod_cast Nat.le_succ (r + 1))
            have hmeas : Measurable (expIntegrand n) :=
              ((OMA.Cramer506313.measurable_psi_exp.sub Real.continuous_exp.measurable).div
                Real.continuous_exp.measurable).mul (continuous_L2 n).measurable
            obtain ⟨B, hB0, hL2⟩ := abs_L2_le n
            refine (intervalIntegrable_const (c := (OMA.Qb ((r + 2 : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ)) * (B * (Real.log ((r + 2 : ℕ) : ℝ) ^ n + 1)))).mono_fun'
              hmeas.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [Set.uIoc_of_le hle] at ht
            have ht0 : 0 ≤ t := (Real.log_nonneg (by exact_mod_cast hr1)).trans ht.1.le
            dsimp only [expIntegrand]
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos t)]
            have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
            have hexp_le : Real.exp t ≤ ((r + 2 : ℕ) : ℝ) := by
              have := Real.exp_le_exp.mpr ht.2
              rwa [Real.exp_log (Nat.cast_pos.mpr (Nat.succ_pos _))] at this
            have hpsi_le : |Chebyshev.psi (Real.exp t) - Real.exp t| ≤ OMA.Qb ((r + 2 : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ) := by
              rw [OMA.Cramer506313.chebyshev_psi_eq_Qb (Real.exp_pos t).le, abs_le]
              have h1 := OMA.RobinHadamard.Qam (Real.exp t)
              have h2 := OMA.RobinHadamard.Qz hexp_le
              constructor <;> linarith [Real.exp_pos t]
            have hdiv_le : |Chebyshev.psi (Real.exp t) - Real.exp t| / Real.exp t ≤ OMA.Qb ((r + 2 : ℕ) : ℝ) + ((r + 2 : ℕ) : ℝ) :=
              (div_le_self (abs_nonneg _) hexp_ge1).trans hpsi_le
            have hL2_le : |OMA.Laguerre506313.L2 n t| ≤ B * (Real.log ((r + 2 : ℕ) : ℝ) ^ n + 1) :=
              (hL2 t ht0).trans (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ ht0 ht.2 n) le_rfl) hB0.le)
            exact mul_le_mul hdiv_le hL2_le (abs_nonneg _) (by
              have := OMA.RobinHadamard.Qam ((r + 2 : ℕ) : ℝ); positivity)
          exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm.trans (add_comm _ _)
    rw [hsplit N (by omega)]
    rw [Finset.sum_congr rfl fun k hk => hcell n k (Finset.mem_Ico.mp hk).1]
    rw [Finset.sum_add_distrib]
    congr 1
    · have hIco1 : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot1 : (1 : ℕ) ∉ Finset.Ico 2 N := by simp
      rw [hIco1, Finset.sum_insert hnot1]
      have hpsi1 : Chebyshev.psi (1 : ℝ) = 0 := by
        rw [OMA.Cramer506313.chebyshev_psi_eq_Qb (by norm_num), OMA.Qb]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      simp [hpsi1]
    · -- Telescoping sum of L1 (n+1) (log (k+1)) - L1 (n+1) (log k) over k ∈ Ico 1 N!
      have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Ico 1 m,
            (OMA.Laguerre506313.L1 (n + 1) (Real.log ((k + 1 : ℕ) : ℝ)) -
              OMA.Laguerre506313.L1 (n + 1) (Real.log (k : ℝ))) =
          OMA.Laguerre506313.L1 (n + 1) (Real.log (m : ℝ)) - OMA.Laguerre506313.L1 (n + 1) 0 := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ q ih =>
          intro _
          cases q with
          | zero => simp
          | succ r =>
            have hIco : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), ih (by omega)]
            ring
      rw [htele N (by omega), OMA.Laguerre506313.L1_zero_val (n + 1)]
      push_cast; ring
  -- Step 3: Divide by (n + 1) and take n → ∞ using tendsto_L1_div_succ!
  simp_rw [hsum_int, add_div, Finset.sum_div]
  have hterm0 : ∀ k ∈ Finset.Ico 2 N,
      Tendsto (fun n : ℕ =>
        Chebyshev.psi (k : ℝ) * (Real.exp (-Real.log (k : ℝ)) * OMA.Laguerre506313.L1 n (Real.log (k : ℝ)) -
          Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)) * OMA.Laguerre506313.L1 n (Real.log ((k + 1 : ℕ) : ℝ))) / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlog1 : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlog2 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have ht1 := (OMA.Laguerre506313.tendsto_L1_div_succ hlog1).const_mul (Real.exp (-Real.log (k : ℝ)))
    have ht2 := (OMA.Laguerre506313.tendsto_L1_div_succ hlog2).const_mul (Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)))
    have hcomb := (ht1.sub ht2).const_mul (Chebyshev.psi (k : ℝ))
    simp only [mul_zero, sub_self] at hcomb
    exact hcomb.congr fun n => by ring
  have hsum0 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ico 2 N,
      Chebyshev.psi (k : ℝ) * (Real.exp (-Real.log (k : ℝ)) * OMA.Laguerre506313.L1 n (Real.log (k : ℝ)) -
        Real.exp (-Real.log ((k + 1 : ℕ) : ℝ)) * OMA.Laguerre506313.L1 n (Real.log ((k + 1 : ℕ) : ℝ))) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Ico 2 N) hterm0
  have hL1_succ_0 : Tendsto (fun n : ℕ => OMA.Laguerre506313.L1 (n + 1) (Real.log (N : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have ht := (OMA.Laguerre506313.tendsto_L1_div_succ hlogN).comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      exact h1.congr fun n => by
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
    have hmul := ht.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have hne : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring]
    field_simp [hne]
  have hneg1 : Tendsto (fun n : ℕ => -(((n : ℝ) + 2) / ((n : ℝ) + 1))) atTop (𝓝 (-1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    exact h1.neg.congr fun n => by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
  have hlast : Tendsto (fun n : ℕ => (OMA.Laguerre506313.L1 (n + 1) (Real.log (N : ℝ)) - ((n : ℝ) + 2)) / ((n : ℝ) + 1))
      atTop (𝓝 (-1 : ℝ)) := by
    have h := hL1_succ_0.add hneg1
    rw [zero_add] at h
    exact h.congr fun n => by ring
  simpa using hsum0.add hlast

/-- Tail bound by elementary Cauchy-Schwarz + Cramér bound + Laguerre L^2 norm. -/
private lemma tail_integral_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 1 ≤ A → ∀ n : ℕ,
      |∫ t in Set.Ioi A, expIntegrand n t| ≤ Real.sqrt (C / A) * Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  obtain ⟨C, hC0, hcramer⟩ := OMA.Cramer506313.cramer_tail_bound hRH
  refine ⟨C, hC0, fun A hA1 n => ?_⟩
  have hA0 : 0 < A := by linarith
  obtain ⟨hint_u2, hle_u2⟩ := hcramer A hA1
  have hint_v2_all := integrableOn_t2_exp_L2_sq n
  have hint_v2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2) (Set.Ioi A) :=
    hint_v2_all.mono_set (Set.Ioi_subset_Ioi hA0.le)
  have hle_v2 : ∫ t in Set.Ioi A, t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2 ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    rw [← OMA.Laguerre506313.integral_L2_sq n]
    exact MeasureTheory.setIntegral_mono_set hint_v2_all
      (Filter.Eventually.of_forall fun t => by positivity)
      (Set.Ioi_subset_Ioi hA0.le).eventuallyLE
  have hint_F : IntegrableOn (expIntegrand n) (Set.Ioi A) :=
    (integrableOn_expIntegrand hRH n).mono_set (Set.Ioi_subset_Ioi hA0.le)
  set α : ℝ := Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) / Real.sqrt (C / A)
  have hα0 : 0 < α := by positivity
  have hpt : ∀ t ∈ Set.Ioi A,
      |expIntegrand n t| ≤
        (α / 2) * ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t)) +
        (1 / (2 * α)) * (t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hA0 ht.out
    set u : ℝ := |Chebyshev.psi (Real.exp t) - Real.exp t| / (t * Real.exp (t / 2))
    set v : ℝ := t * Real.exp (-t / 2) * |OMA.Laguerre506313.L2 n t|
    have huv : |expIntegrand n t| = u * v := by
      dsimp only [expIntegrand, u, v]
      rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos t)]
      have he1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by rw [← Real.exp_add]; ring_nf
      have he2 : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [he2]
      have hne : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [ht0.ne', hne]; rw [← he1]; ring
    have hu2 : u ^ 2 = (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t) := by
      dsimp only [u]; rw [div_pow, sq_abs, mul_pow, ← Real.exp_nat_mul]; congr 3; ring
    have hv2 : v ^ 2 = t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2 := by
      dsimp only [v]; rw [mul_pow, mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 3; ring
    rw [huv, ← hu2, ← hv2]
    have hsq : 0 ≤ (α * u - v) ^ 2 := sq_nonneg _
    have h2α : 0 < 2 * α := by positivity
    have hrew : (α / 2) * u ^ 2 + (1 / (2 * α)) * v ^ 2 - u * v = (α * u - v) ^ 2 / (2 * α) := by
      field_simp [hα0.ne']; ring
    have hge : 0 ≤ (α * u - v) ^ 2 / (2 * α) := div_nonneg hsq h2α.le
    linarith
  have hnorm_le : |∫ t in Set.Ioi A, expIntegrand n t| ≤ ∫ t in Set.Ioi A, |expIntegrand n t| := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun t => expIntegrand n t)
  have hdom_int : IntegrableOn (fun t : ℝ =>
      (α / 2) * ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t)) +
      (1 / (2 * α)) * (t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2)) (Set.Ioi A) :=
    (hint_u2.const_mul _).add (hint_v2.const_mul _)
  calc |∫ t in Set.Ioi A, expIntegrand n t|
      ≤ ∫ t in Set.Ioi A, |expIntegrand n t| := hnorm_le
    _ ≤ ∫ t in Set.Ioi A, ((α / 2) * ((Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t)) +
          (1 / (2 * α)) * (t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2)) :=
        MeasureTheory.setIntegral_mono_on hint_F.abs hdom_int measurableSet_Ioi hpt
    _ = (α / 2) * (∫ t in Set.Ioi A, (Chebyshev.psi (Real.exp t) - Real.exp t) ^ 2 / (t ^ 2 * Real.exp t)) +
        (1 / (2 * α)) * (∫ t in Set.Ioi A, t ^ 2 * Real.exp (-t) * (OMA.Laguerre506313.L2 n t) ^ 2) := by
        rw [MeasureTheory.integral_add (hint_u2.const_mul _) (hint_v2.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ (α / 2) * (C / A) + (1 / (2 * α)) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hle_u2 (by positivity))
          (mul_le_mul_of_nonneg_left hle_v2 (by positivity))
    _ = Real.sqrt (C / A) * Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        dsimp only [α]
        have hfinal : ∀ a b : ℝ, 0 < a → 0 < b →
            (b / a / 2) * a ^ 2 + (1 / (2 * (b / a))) * b ^ 2 = a * b := fun a b ha hb => by
          field_simp [ha.ne', hb.ne']; ring
        have h := hfinal (Real.sqrt (C / A)) (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
        exact h

/-- Full proof of MO-506313 under the Riemann Hypothesis. -/
theorem mo_506313_of_rh (hRH : RiemannHypothesis) :
    ∃ I : ℕ → ℝ,
      (∀ n : ℕ, Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, integrand n x)
        atTop (𝓝 (I n))) ∧
      Tendsto (fun n : ℕ => I n / ((n : ℝ) + 1)) atTop (𝓝 (-1 : ℝ)) := by
  let I : ℕ → ℝ := fun n => ∫ t in Set.Ioi (0 : ℝ), expIntegrand n t
  refine ⟨I, ?_, ?_⟩
  · intro n
    have ht := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) (μ := volume)
      (integrableOn_expIntegrand hRH n) Real.tendsto_log_atTop
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (intervalIntegral_eq_expIntegrand n hR).symm
  · obtain ⟨C, hC0, htail⟩ := tail_integral_bound hRH
    rw [Metric.tendsto_atTop]
    intro ε hε0
    -- Choose integer N ≥ 3 such that log N ≥ 1 and 2 * √(C / log N) < ε / 2
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 3 (Real.exp (16 * C / ε ^ 2 + 1)))
    have hN3 : 3 ≤ N := by
      have : (3 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
      exact_mod_cast this.le
    have hN2 : 2 ≤ N := by omega
    have hlogN_gt : 16 * C / ε ^ 2 + 1 < Real.log (N : ℝ) := by
      have hexp_lt : Real.exp (16 * C / ε ^ 2 + 1) < (N : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hN_gt
      have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rwa [Real.log_exp] at h1
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
      have : 0 < 16 * C / ε ^ 2 := by positivity
      linarith
    have htail_eps : 2 * Real.sqrt (C / Real.log (N : ℝ)) < ε / 2 := by
      have hlt : C / Real.log (N : ℝ) < (ε / 4) ^ 2 := by
        rw [div_lt_iff₀ (by linarith)]
        have : 16 * C / ε ^ 2 < Real.log (N : ℝ) := by linarith
        have h1 : 16 * C < Real.log (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε0)).mp this
        linarith
      have hsq : Real.sqrt (C / Real.log (N : ℝ)) < ε / 4 := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ε / 4)]
        exact Real.sqrt_lt_sqrt (by positivity) hlt
      linarith
    have hhead := Metric.tendsto_atTop.mp (head_integral_tendsto N hN2) (ε / 2) (by linarith)
    obtain ⟨M, hM⟩ := hhead
    refine ⟨M, fun n hn => ?_⟩
    -- Split I n = head + tail
    have hI_split : I n = (∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) +
        (∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t) := by
      dsimp only [I]
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := by linarith
      rw [intervalIntegral.integral_of_le hlogN0]
      have hunion : Set.Ioc (0 : ℝ) (Real.log (N : ℝ)) ∪ Set.Ioi (Real.log (N : ℝ)) = Set.Ioi (0 : ℝ) :=
        Set.Ioc_union_Ioi_eq_Ioi hlogN0
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (Real.log (N : ℝ))) (Set.Ioi (Real.log (N : ℝ))) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, ht2.out]
      have hint_all := integrableOn_expIntegrand hRH n
      rw [← hunion]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_all.mono_set (by rw [← hunion]; exact Set.subset_union_left))
        (hint_all.mono_set (by rw [← hunion]; exact Set.subset_union_right))
    have hhead_n : |(∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1) - (-1 : ℝ)| < ε / 2 := by
      simpa [Real.dist_eq] using hM n hn
    have htail_n : |(∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1)| < ε / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 := htail (Real.log (N : ℝ)) hlogN1 n
      have h2 : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 2 * ((n : ℝ) + 1) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))]
        exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have h3 : |∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t| ≤
          Real.sqrt (C / Real.log (N : ℝ)) * (2 * ((n : ℝ) + 1)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      have h4 : |∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t| / ((n : ℝ) + 1) ≤
          2 * Real.sqrt (C / Real.log (N : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    rw [Real.dist_eq, hI_split, add_div]
    have htri : |((∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1) +
        (∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1)) - (-1 : ℝ)| ≤
        |(∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1) - (-1 : ℝ)| +
        |(∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1)| := by
      have heq : ((∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1) +
          (∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1)) - (-1 : ℝ) =
          ((∫ t in (0 : ℝ)..(Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1) - (-1 : ℝ)) +
          ((∫ t in Set.Ioi (Real.log (N : ℝ)), expIntegrand n t) / ((n : ℝ) + 1)) := by ring
      rw [heq]; exact abs_add_le _ _
    linarith

end OMA.MO506313Proof

theorem OMA.solution : OMA.R_mo_506313_R2.H2 :=
  OMA.MO506313Proof.mo_506313_of_rh
