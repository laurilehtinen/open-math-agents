import OMAReductions.R_mo_515310_R1
import Mathlib

/-!
# Proof of `mo-515310.R1.H2` (Full critical-line zero proportion for `xi` under RH)

The completed zeta growth bound, divisor finiteness, and Hadamard zero-sum identity `QbV`
(`∑' ρ, Qa ρ / ‖ρ‖² = 2 + γ - log(4π)`) in `OMA.RobinHadamard` are adapted under Apache
License 2.0 from `lefttosolve2/open-math-agents` (`proofs/RiemannHypothesis.robin_criterion.lean`,
Credit: `@GusEllerm`, PR #371220).
The lower bound `γ > 57/100`, positivity `2 + γ - log(4π) > 0`, nonvanishing `xi(1/2) ≠ 0`,
existence of an upper-half-plane zero, and full critical-line zero proportion deduction are original.
-/

-- Credit: @GusEllerm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/368289
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/143191
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/31972
-- Robin's criterion, both directions: RH holds iff σ(n) < exp(γ) n log log n for all n > 5040.
-- The `open .. renaming` lines below only give short local names to library lemmas used many times.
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
private lemma QaM:De ℂ xi:=by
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
private lemma QaK {s:ℂ} (hs0:s≠0) (hs1:s≠1):
 xi s=s*(s-1)*completedRiemannZeta s:=by
 rw [xi,completedRiemannZeta_eq]
 have h1s:(1:ℂ)-s≠0:=sb.mpr hs1.symm
 field_simp [hs0,h1s]
 ring
private lemma Qu {s:ℂ} (hs0:s≠0) (hs1:s≠1)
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
private lemma QR {s:ℂ} (hs:s.re≤0):xi s≠0:=by
 rcases eq_or_ne s 0 with rfl | hs0
 ·rw [QaN]; exact one_ne_zero
 have hs1:s≠1:=by intro h; rw [h] at hs; norm_num at hs
 rw [QaK hs0 hs1,←completedRiemannZeta_one_sub]
 refine mn (mn hs0 (sb.mpr hs1)) ?_
 exact QaO (by simp; linarith)
private lemma Qbd {s:ℂ} (hs:1≤ s.re):xi s≠0:=by
 rw [←Qa7]
 exact QR (by simp; linarith)
private lemma Qaq {s:ℂ} (h0:0<s.re) (h1:s.re<1):
 xi s=0↔ri s=0:=by
 have hs0:s≠0:=by intro h; rw [h] at h0; norm_num at h0
 have hs1:s≠1:=by intro h; rw [h] at h1; norm_num at h1
 have hG:Ga s≠0:=Gn h0
 rw [Qu hs0 hs1 hG]
 simp [hs0,sb.mpr hs1,hG]
private lemma Qo (hRH:Ri) {ρ:ℂ} (hρ:xi ρ=0):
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
private noncomputable def Qa (ρ:ℂ):ℕ:=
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
private lemma Qk (ρ:ℂ):0<Qa ρ↔xi ρ=0:=by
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
private lemma Qbj (U:Set ℂ) {z:ℂ} (hz:z∈U):
 d4 xi U z=(Qa z:ℤ):=by
 rw [MeromorphicOn.divisor_apply (QaA U).meromorphicOn hz,
  (QaA U z hz).meromorphicOrderAt_eq]
 have hne:an xi z≠⊤:=Qag z
 rw [Qa,←ENat.natCast_toNat hne]
 rfl
private lemma Qc (c:ℂ) (R:ℝ):
 {ρ∈cd c R | 0<Qa ρ}.Finite:=by
 have hbM:=(d4 xi (cd c R)).finiteSupport (isCompact_closedBall c R)
 refine hbM.subset fun ρ hρ=>?_
 simp only [Function.mem_support,Qbj (cd c R) hρ.1,ne_eq,
  Nat.cast_eq_zero]
 exact hρ.2.ne'
private lemma QbD {R:ℝ} (hR:1≤R):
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
private lemma Qy:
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
private lemma Qao (z:ℂ):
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
private lemma QaW {z:ℂ} (hz:xi z≠0):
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
private lemma QbV (hRH:Ri):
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
private lemma Qav (hRH:Ri):
 ∑' ρ:ℂ,(Qa ρ:ℝ)/‖ρ‖^2<49/1000:=by
 rw [QbV hRH]
 exact Qbm

private lemma Ze_le_half_inv_sq (k : ℕ) (hk : 1 ≤ k) :
    Ze k 1 ≤ (1 : ℝ) / (2 * (k : ℝ) ^ 2) := by
  have hJ : (0 : ℝ) < k := cp.mpr hk
  rw [Ze, i2 (by linarith : (k : ℝ) ≤ k + 1)]
  have hco : (1 : ℝ) / (2 * (k : ℝ) ^ 2) =
      ∫ x : ℝ in ic (k : ℝ) (k + 1), (x - k) / (k : ℝ) ^ 2 := by
    rw [← i2 (by linarith : (k : ℝ) ≤ k + 1),
      intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) (k : ℝ)]
    simp only [sub_self, add_sub_cancel_left]
    rw [integral_id]
    norm_num
    ring
  rw [hco]
  refine sI ?_ ?_ ma fun x hx => ?_
  · exact (ZetaAsymptotics.term_welldef hk zero_lt_one).1
  · exact ((c1.sub ct).div_const _).continuousOn.integrableOn_Icc.mono_set Il
  · have hxk : 0 ≤ x - k := sub_nonneg.mpr hx.1.le
    have hsq : x ^ ((1 : ℝ) + 1) = x ^ 2 := by
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, rt]
    rw [hsq]
    exact d1 hxk (sq_pos_of_pos hJ) (sq_le_sq' (by linarith) hx.1.le)

private lemma eu_gt_57 : (57 / 100 : ℝ) < eu := by
  have hvO : ∑' n : ℕ, Ze (n + 1) 1 = 1 - eu := ZetaAsymptotics.term_tsum_one.tsum_eq
  have hfF := ZetaAsymptotics.term_tsum_one.summable
  have had : ∑ n ∈ ra 15, Ze (n + 1) 1 + ∑' n : ℕ, Ze (n + 15 + 1) 1 =
      ∑' n : ℕ, Ze (n + 1) 1 := hfF.sum_add_tsum_nat_add 15
  have hrR : ∑ n ∈ ra 15, Ze (n + 1) 1 = lg 16 - (ag 16 : ℝ) + 1 := by
    have := ZetaAsymptotics.termSum_one 15
    unfold ZetaAsymptotics.termSum at this
    simpa [show (15 : ℝ) + 1 = 16 by norm_num] using this
  have htail : ∑' n : ℕ, Ze (n + 15 + 1) 1 ≤ (1 / 30 : ℝ) := by
    have hau : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 15) - 1 / ((n : ℝ) + 16))) (1 / 30) := by
      rw [aq]
      · have haV : ∀ N : ℕ, ∑ n ∈ ra N, (1 / 2 : ℝ) * (1 / ((n : ℝ) + 15) - 1 / ((n : ℝ) + 16)) =
            1 / 30 - (1 / 2) * (1 / ((N : ℝ) + 15)) := by
          intro N
          induction N with
          | zero => norm_num
          | succ N ih =>
            rw [sn, ih]; push_cast; ring
        simp_rw [haV]
        have hay : Te (fun N : ℕ => (1 / 2 : ℝ) * (1 / ((N : ℝ) + 15))) aT (𝓝 (0 : ℝ)) := by
          have h1 : Te (fun N : ℕ => (N : ℝ) + 15) aT aT := tn.atTop_add te
          have h2 : Te (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 15)) aT (𝓝 0) := te.div_atTop h1
          simpa using te.mul h2
        simpa using te.sub hay
      · intro n
        have h1 : (0 : ℝ) < (n : ℝ) + 15 := by positivity
        have h2 : (n : ℝ) + 15 ≤ (n : ℝ) + 16 := by linarith
        linarith [od h1 h2]
    rw [← hau.tsum_eq]
    refine ts (fun n => ?_) ((si 15).mpr hfF) hau.summable
    have hle := Ze_le_half_inv_sq (n + 15 + 1) (by omega)
    refine hle.trans ?_
    have h1 : (0 : ℝ) < (n : ℝ) + 15 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 16 := by positivity
    have heq : (1 / 2 : ℝ) * (1 / ((n : ℝ) + 15) - 1 / ((n : ℝ) + 16)) =
        1 / (2 * ((n : ℝ) + 15) * ((n : ℝ) + 16)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [heq]
    push_cast
    rw [show (n : ℝ) + 15 + 1 = (n : ℝ) + 16 by ring]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hpK : lg 16 = 4 * lg 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, l4]; norm_num
  have hlg2 : lg 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  rw [Qc3, hpK] at hrR
  linarith

private lemma two_add_eu_sub_log_4pi_pos : (0 : ℝ) < 2 + eu - lg (4 * p0) := by
  have hpi : p0 < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h4pi3 : (4 * p0) ^ (3 : ℕ) < (2 : ℝ) ^ (11 : ℕ) := by
    have h4 : 4 * p0 < 125664 / 10000 := by linarith
    have hnn : 0 < 4 * p0 := by positivity
    nlinarith [sq_nonneg (4 * p0)]
  have hlog : lg ((4 * p0) ^ (3 : ℕ)) < lg ((2 : ℝ) ^ (11 : ℕ)) :=
    Real.log_lt_log (by positivity) h4pi3
  rw [l4, l4] at hlog
  push_cast at hlog
  have hlg2 : lg 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  linarith [eu_gt_57]

private lemma xi_half_ne_zero : xi ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hqz : cm ((1 / 2 : ℝ) : ℂ) = mellin P.f_modif ((1 / 4 : ℝ) : ℂ) / 2 := by
    have h0 : cm ((1 / 2 : ℝ) : ℂ) = mellin P.f_modif (((1 / 2 : ℝ) : ℂ) / 2) / 2 := rfl
    rw [h0]
    congr 2; push_cast; ring
  have hct : MellinConvergent P.f_modif ((1 / 4 : ℝ) : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((1 / 4 : ℝ) : ℂ)).1
  have had : mellin P.f_modif ((1 / 4 : ℝ) : ℂ) =
      (∫ x in I2 (0 : ℝ) 1, (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x) +
      (∫ x in Io (1 : ℝ), (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x) := by
    have haG : Io (0 : ℝ) = I2 0 1 ∪ {1} ∪ Io 1 := by
      ext x; simp only [mo, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · intro hx; rcases lt_trichotomy x 1 with h | rfl | h <;> tauto
      · rintro ((⟨h, _⟩ | rfl) | h) <;> linarith
    have hint : In (fun x : ℝ => (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x) (Io 0) := by
      simpa only [MellinConvergent, sm] using hct
    have hoT : Disjoint (I2 (0 : ℝ) 1) {1} := by rw [Set.disjoint_singleton_right]; simp
    have hnY : Disjoint (I2 (0 : ℝ) 1 ∪ {1}) (Io 1) := by
      rw [Set.disjoint_union_left]
      exact ⟨Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2.le hx2,
        Set.disjoint_singleton_left.mpr (by simp)⟩
    rw [mellin]; simp_rw [sm]
    rw [haG, setIntegral_union hnY me (hint.mono_set (Set.union_subset (fun x hx => hx.1) (Set.singleton_subset_iff.mpr (mo.mpr zero_lt_one)))) (hint.mono_set (Ii zr)),
      setIntegral_union hoT (measurableSet_singleton 1) (hint.mono_set (fun x hx => hx.1)) (hint.mono_set (Set.singleton_subset_iff.mpr (mo.mpr zero_lt_one))),
      setIntegral_measure_zero _ (measure_singleton (1 : ℝ)), add_zero]
  have heB : ∫ x in I2 (0 : ℝ) 1, (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x =
      ∫ y in Io (1 : ℝ), (y : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif y := by
    have hQ : ∀ y ∈ Io (1 : ℝ), HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(y ^ 2)⁻¹) (Io 1) y :=
      fun y hy => (hasDerivAt_inv (by linarith [hy.out] : y ≠ 0)).hasDerivWithinAt
    have hinj : Set.InjOn (fun y : ℝ => y⁻¹) (Io (1 : ℝ)) := fun x _ y _ h => inv_injective h
    have htC : (fun y : ℝ => y⁻¹) '' Io (1 : ℝ) = I2 (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_image, mo, Set.mem_Ioo]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨inv_pos.mpr (by linarith), iv hy⟩
      · rintro ⟨hx0, hx1⟩; exact ⟨x⁻¹, one_lt_inv₀ hx0 |>.mpr hx1, inv_inv x⟩
    rw [← htC, integral_image_eq_integral_abs_deriv_smul me hQ hinj]
    refine se me fun y hy => ?_
    have hy0 : 0 < y := by linarith [hy.out]
    have hnH : P.g_modif y = P.f_modif y := by
      simp only [WeakFEPair.g_modif, WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair,
        HurwitzZeta.evenKernel_eq_cosKernel_of_zero, inv_one, if_true]
    have hfe : P.f_modif (y⁻¹) = ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) * P.f_modif y := by
      have h := P.hf_modif_FE y hy0
      rw [oe, hnH] at h
      simpa [P, HurwitzZeta.hurwitzEvenFEPair] using h
    rw [hfe, abs_neg, ab (inv_pos.mpr (sq_pos_of_pos hy0)), Complex.real_smul]
    have hi4 : ((y : ℂ)⁻¹) ^ (((1 / 4 : ℝ) : ℂ) - 1) = (y : ℂ) ^ (-(((1 / 4 : ℝ) : ℂ) - 1)) := by
      have hyc : (y : ℂ) ≠ 0 := oR.mpr hy0.ne'
      rw [c2 (inv_ne_zero hyc), c2 hyc]
      congr 1
      rw [← Complex.ofReal_inv, ← oo (inv_pos.mpr hy0).le, ← oo hy0.le, Real.log_inv, og]; ring
    have hpow : (((y ^ 2)⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        (y : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_inv, oc hy0.le,
        show ((y : ℂ) ^ 2)⁻¹ = (y : ℂ) ^ (-2 : ℂ) by rw [Complex.cpow_neg, Complex.cpow_two],
        hi4, ← Complex.cpow_add _ _ (oR.mpr hy0.ne'), ← Complex.cpow_add _ _ (oR.mpr hy0.ne')]
      congr 1; push_cast; ring
    calc (((y ^ 2)⁻¹ : ℝ) : ℂ) * (((y⁻¹ : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * (((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) * P.f_modif y))
        = ((((y ^ 2)⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ)) * P.f_modif y := by ring
      _ = (y : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif y := by rw [hpow]
  have hcm_eq : cm ((1 / 2 : ℝ) : ℂ) = ∫ x in Io (1 : ℝ), (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x := by
    rw [hqz, had, heB]; ring
  have hcm_bd : ‖cm ((1 / 2 : ℝ) : ℂ)‖ ≤ 2 := by
    rw [hcm_eq]
    have hcu0 : In (fun x : ℝ => ep (-x)) (Io 1) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 1
    have hcu : In (fun x : ℝ => 4 * ep (-x)) (Io 1) := hcu0.const_mul 4
    have hq1 : In (fun x : ℝ => (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x) (Io 1) :=
      (by simpa only [MellinConvergent, sm] using hct :
        IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x) (Io (0 : ℝ))).mono_set (Ii zr)
    have hpt : ∀ x ∈ Io (1 : ℝ), ‖(x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x‖ ≤ 4 * ep (-x) := by
      intro x hx
      have hx1 : 1 < x := hx.out
      have hx0 : 0 < x := by linarith
      have hf : P.f_modif x = ((Hu 0 x - 1 : ℝ) : ℂ) := by
        simp [WeakFEPair.f_modif, P, HurwitzZeta.hurwitzEvenFEPair, mo.mpr hx1, Set.notMem_Ioo_of_ge hx1.le]
      rw [hf, n0, nc hx0, na, nr, s4, o1, Complex.ofReal_re]
      have hk := QbA hx1.le
      rw [af hk.1]
      have hpow1 : x ^ ((1 / 4 : ℝ) - 1) ≤ 1 := r9 hx1.le (by norm_num)
      calc x ^ ((1 / 4 : ℝ) - 1) * (Hu 0 x - 1) ≤ 1 * (4 * ep (-x)) :=
            mul_le_mul hpow1 hk.2 hk.1 (by norm_num)
        _ = 4 * ep (-x) := one_mul _
    calc ‖∫ x in Io (1 : ℝ), (x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x‖
        ≤ ∫ x in Io (1 : ℝ), ‖(x : ℂ) ^ (((1 / 4 : ℝ) : ℂ) - 1) * P.f_modif x‖ := ni _
      _ ≤ ∫ x in Io (1 : ℝ), 4 * ep (-x) := sI hq1.norm hcu me hpt
      _ = 4 * ep (-1) := by
            rw [ig]; congr 1
            simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) (1 : ℝ)
      _ ≤ 2 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (eo 1)]
            linarith [en]
  intro hzero
  have h1 : (((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1) * cm ((1 / 2 : ℝ) : ℂ)) = -1 := by
    unfold xi at hzero; linear_combination hzero
  have hn1 : ‖(((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1) * cm ((1 / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [h1, norm_neg, norm_one]
  have hhalf_norm : ‖(((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1))‖ = 1 / 4 := by
    rw [show (((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1)) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real]
    norm_num
  rw [n0, hhalf_norm] at hn1
  linarith

private lemma exists_pos_im_zero (hRH : Ri) : ∃ ρ : ℂ, xi ρ = 0 ∧ 0 < ρ.im := by
  have hex : ∃ ρ : ℂ, xi ρ = 0 := by
    by_contra hall
    push Not at hall
    have hzero_sum : ∑' ρ : ℂ, (Qa ρ : ℝ) / ‖ρ‖ ^ 2 = 0 := by
      have hterm : ∀ ρ : ℂ, (Qa ρ : ℝ) / ‖ρ‖ ^ 2 = 0 := fun ρ => by
        have hq0 : Qa ρ = 0 := by
          by_contra hne
          exact hall ρ ((Qk ρ).mp (po hne))
        simp [hq0]
      simp [hterm]
    rw [QbV hRH] at hzero_sum
    linarith [two_add_eu_sub_log_4pi_pos]
  obtain ⟨ρ, hρ⟩ := hex
  have hre : ρ.re = 1 / 2 := Qo hRH hρ
  have him : ρ.im ≠ 0 := by
    intro h0
    have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) := Complex.ext (by simp [hre]) (by simp [h0])
    rw [hρ_eq] at hρ
    exact xi_half_ne_zero hρ
  rcases lt_or_gt_of_ne him with hlt | hgt
  · refine ⟨sa ℂ ρ, ?_, by simp; linarith⟩
    rw [QdP, hρ, _root_.map_zero]
  · exact ⟨ρ, hρ, hgt⟩

theorem mo_515310_of_rh (hRH : Ri) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in aT,
      let Z : Set ℂ := {z | (z * (z - 1) * cm z + 1) / 2 = 0 ∧ 0 < z.im ∧ z.im < T}
      Z.Finite ∧ Z.Nonempty ∧
        (1 - ε) * (Z.ncard : ℝ) ≤ ({z ∈ Z | z.re = (1 / 2 : ℝ)}.ncard : ℝ) := by
  obtain ⟨ρ₀, hρ₀, hρ₀_im⟩ := exists_pos_im_zero hRH
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (ρ₀.im + 1)] with T hT
  have hxi_iff : ∀ z : ℂ, (z * (z - 1) * cm z + 1) / 2 = 0 ↔ xi z = 0 := fun z => by
    unfold xi; simp
  set Z : Set ℂ := {z | (z * (z - 1) * cm z + 1) / 2 = 0 ∧ 0 < z.im ∧ z.im < T}
  have hall_re : ∀ z ∈ Z, z.re = (1 / 2 : ℝ) := fun z hz => Qo hRH ((hxi_iff z).mp hz.1)
  have hZ_fin : Z.Finite := by
    refine (Qc 0 (T + 1)).subset fun z hz => ?_
    have hz_xi : xi z = 0 := (hxi_iff z).mp hz.1
    have hz_re : z.re = 1 / 2 := hall_re z hz
    have hnorm : ‖z‖ ≤ T + 1 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      rw [hz_re, ab (by norm_num : (0 : ℝ) < 1 / 2), ab hz.2.1] at h1
      linarith [hz.2.2]
    exact ⟨by simpa [md, ds] using hnorm, (Qk z).mpr hz_xi⟩
  have hZ_ne : Z.Nonempty := ⟨ρ₀, (hxi_iff ρ₀).mpr hρ₀, hρ₀_im, by linarith⟩
  have hsub_eq : {z ∈ Z | z.re = (1 / 2 : ℝ)} = Z := by
    ext z; exact ⟨fun h => h.1, fun h => ⟨h, hall_re z h⟩⟩
  refine ⟨hZ_fin, hZ_ne, ?_⟩
  rw [hsub_eq]
  have hnn : (0 : ℝ) ≤ (Z.ncard : ℝ) := Nat.cast_nonneg _
  nlinarith

end OMA.RobinHadamard

theorem OMA.solution : OMA.R_mo_515310_R1.H2 :=
  OMA.RobinHadamard.mo_515310_of_rh
