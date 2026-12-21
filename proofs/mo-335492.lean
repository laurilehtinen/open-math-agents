import OMAStatements.S_mo_335492
open MeasureTheory Set Filter Real IsometryEquiv Metric
open scoped Topology Real Classical
namespace MO335492
abbrev J:=ℝ
abbrev O:=ℂ
abbrev X:=ℤ
abbrev qre:=UpperHalfPlane.re
abbrev qim:=UpperHalfPlane.im
abbrev qcc:=UpperHalfPlane.continuous_coe
abbrev qcr0:=Complex.continuous_re
abbrev qci0:=Complex.continuous_im
abbrev qcr:=qcr0.comp qcc
abbrev qci:=qci0.comp qcc
abbrev qI:=Complex.I
abbrev qir:=IsometryEquiv.refl
noncomputable abbrev qbi:=Complex.basisOneI
abbrev qcs:=@Real.continuous_sqrt
abbrev qsp:=@Real.sin_pos_of_pos_of_lt_pi
abbrev qel:=@Real.exp_log
abbrev qps:=@Real.sin_pi_div_two_sub
abbrev qor0:=@Complex.ofReal_re
abbrev qoi0:=@Complex.ofReal_im
abbrev qmr0:=@Complex.mul_re
abbrev qmi0:=@Complex.mul_im
abbrev qar0:=@Complex.add_re
abbrev qai0:=@Complex.add_im
abbrev qna:=@Complex.normSq_apply
abbrev qui:=@UpperHalfPlane.coe_im
abbrev qur:=@UpperHalfPlane.coe_re
abbrev qkc:=@continuous_const
abbrev qml:=@min_le_left
abbrev qmr:=@min_le_right
abbrev qca:=@congrArg
abbrev qfe:=@Fin.ext
abbrev H:=UpperHalfPlane
def bj (x y:H):Set H:=
 {z | dist x z+dist z y=dist x y}
noncomputable def b8 (a b c:H):J:=
 arccos
  ((cosh (dist b a)*cosh (dist b c)-cosh (dist a c))/
   (sinh (dist b a)*sinh (dist b c)))
def mkH (x y:J) (hy:0 < y):H:=
 ⟨⟨x,y⟩,hy⟩
@[simp] lemma mkH_re (x y:J) (hy:0 < y):(mkH x y hy).re=x:=rfl
@[simp] lemma mkH_im (x y:J) (hy:0 < y):(mkH x y hy).im=y:=rfl
@[simp] lemma coe_mkH (x y:J) (hy:0 < y):((mkH x y hy:H):O)=⟨x,y⟩:=rfl
lemma am {z w:H} (hre:z.re=w.re) (him:z.im=w.im):z=w:=
 UpperHalfPlane.ext (Complex.ext hre him)
lemma f3 {a b:J} (ha:0<=a) (hb:0<=b) (h:cosh a<=cosh b):a<=b:=by
 have:=Real.cosh_le_cosh.mp h;rwa[abs_of_nonneg ha,abs_of_nonneg hb] at this
lemma gh {a b:J} (ha:0<=a) (hb:0<=b) (h:cosh a=cosh b):a=b:=
 le_antisymm (f3 ha hb h.le) (f3 hb ha h.ge)
lemma an (z w:H):cosh (dist z w)= 1+((z.re-w.re)^2+(z.im-w.im)^2)/(2*z.im*w.im):=by
 rw[UpperHalfPlane.cosh_dist];congr 1;congr 1;rw[Complex.dist_eq,Complex.sq_norm,qna];simp[qur,qui,sq]
lemma lm {z w u v:H} (h:cosh (dist z w)=cosh (dist u v)):dist z w=dist u v:=
 gh dist_nonneg dist_nonneg h
lemma g4 (f:H->H) (hf:∀ z w:H,cosh (dist (f z) (f w))=cosh (dist z w)):Isometry f:=by
 rw[isometry_iff_dist_eq];intro z w;exact lm (hf z w)
lemma ax (g:H ≃ᵢ H) (a b c:H):b8 (g a) (g b) (g c)=b8 a b c:=by
 simp[b8,g.dist_eq]
lemma dq (g:H ≃ᵢ H) (x y:H):g '' bj x y=bj (g x) (g y):=by
 ext z;constructor
 ·rintro ⟨w,hw,rfl⟩
  simp only [bj,mem_ofPred_eq,g.dist_eq] at hw ⊢;exact hw
 ·intro hz
  refine ⟨g.symm z,?_,g.apply_symm_apply z⟩
  simp only [bj,mem_ofPred_eq] at hz ⊢
  rw[<- g.dist_eq x (g.symm z),<- g.dist_eq (g.symm z) y,<- g.dist_eq x y,
   g.apply_symm_apply]
  exact hz
def ft (z:H):H:=mkH (-z.re) z.im z.im_pos
def ad:H ≃ᵢ H where
 toFun:=ft
 invFun:=ft
 left_inv z:=am (by simp[ft]) (by simp[ft]);right_inv z:=am (by simp[ft]) (by simp[ft])
 isometry_toFun:=g4 ft fun z w => by
  simp only [an,ft,mkH_re,mkH_im];ring
@[simp] lemma reflIso_re (z:H):(ad z).re=-z.re:=rfl
@[simp] lemma reflIso_im (z:H):(ad z).im=z.im:=rfl
lemma cm {a b c d:J} (hdet:0 < a*d-b*c) (z:H):0 < (c*z.re+d)^2+(c*z.im)^2:=by
 by_contra hle
 push Not at hle
 have h1:c*z.re+d=0:=(by nlinarith[sq_nonneg (c*z.re+d),sq_nonneg (c*z.im)]);have h2:c*z.im=0:=(by nlinarith[sq_nonneg (c*z.re+d),sq_nonneg (c*z.im)]);have hc:c=0:=(mul_eq_zero.mp h2).resolve_right z.im_pos.ne';have hd:d=0:=(by rw[hc] at h1;linarith);rw[hc,hd] at hdet;norm_num at hdet
lemma dl {a b c d:J} (hdet:0 < a*d-b*c) (z:H):(c:O)*z+d≠0:=by
 intro h0
 have h1:c*z.re+d=0:=by
  have:=qca Complex.re h0
  simp[qar0,qmr0,qor0,qoi0,
   qur] at this
  exact this
 have h2:c*z.im=0:=by
  have:=qca Complex.im h0
  simp[qai0,qmi0,qor0,qoi0,
   qui] at this
  exact mul_eq_zero.mpr this
 have hp:=cm hdet z;rw[h1,h2] at hp;norm_num at hp
noncomputable def cp (a b c d:J) (hdet:0 < a*d-b*c) (z:H):H:=
 let den:=(c*z.re+d)^2+(c*z.im)^2;have h0:0 < den:=cm hdet z
 mkH (((a*z.re+b)*(c*z.re+d)+a*c*z.im^2)/den)
  ((a*d-b*c)*z.im/den) (div_pos (mul_pos hdet z.im_pos) h0)
lemma eu (a b c d:J) (hdet:0 < a*d-b*c) (z:H):((cp a b c d hdet z:H):O)=((a:O)*z+b)/((c:O)*z+d):=by
 have h0:(c*z.re+d)^2+(c*z.im)^2≠0:=(cm hdet z).ne';rw[eq_div_iff (dl hdet z)];apply Complex.ext
 ·
  simp[cp,coe_mkH,qmr0,qar0,qor0,
   qoi0,qur,qui]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,<- sub_div,div_eq_iff h0];ring
 ·
  simp[cp,coe_mkH,qmi0,qai0,qor0,
   qoi0,qur,qui]
  rw[div_mul_eq_mul_div,div_mul_eq_mul_div,<- add_div,div_eq_iff h0];ring
lemma ln (a b c d:J) (hdet:0 < a*d-b*c):Isometry (cp a b c d hdet):=by
 refine g4 _ fun z w => ?_
 rw[UpperHalfPlane.cosh_dist,UpperHalfPlane.cosh_dist];congr 1;have h0:=dl hdet z;have h1:=dl hdet w
 have h2:((cp a b c d hdet z:H):O)-((cp a b c d hdet w:H):O)=
   ((a*d-b*c:J):O)*((z:O)-(w:O))/(((c:O)*z+d)*((c:O)*w+d)):=by
  rw[eu,eu];rw[div_sub_div _ _ h0 h1];congr 1;push_cast;ring
 have h3:0 < Complex.normSq ((c:O)*z+d):=Complex.normSq_pos.mpr h0;have h4:0 < Complex.normSq ((c:O)*w+d):=Complex.normSq_pos.mpr h1
 have h5:(c*z.re+d)^2+(c*z.im)^2=Complex.normSq ((c:O)*z+d):=by
  rw[qna]
  simp[qar0,qai0,qmr0,qmi0,
   qor0,qoi0,qur,qui,sq]
 have h6:(c*w.re+d)^2+(c*w.im)^2=Complex.normSq ((c:O)*w+d):=by
  rw[qna]
  simp[qar0,qai0,qmr0,qmi0,
   qor0,qoi0,qur,qui,sq]
 have h7:dist ((cp a b c d hdet z:H):O) ((cp a b c d hdet w:H):O)^2=
   (a*d-b*c)^2*dist (z:O) (w:O)^2/
    (Complex.normSq ((c:O)*z+d)*Complex.normSq ((c:O)*w+d)):=by
  rw[Complex.dist_eq,Complex.dist_eq,h2,Complex.sq_norm,Complex.sq_norm,
   Complex.normSq_div,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal]
  ring
 rw[h7];simp only [cp,mkH_im];rw[h5,h6];field_simp [hdet.ne',z.im_pos.ne',w.im_pos.ne',h3.ne',h4.ne']
noncomputable def ct (a b c d:J) (hdet:0 < a*d-b*c):H ≃ᵢ H where
 toFun:=cp a b c d hdet
 invFun:=cp d (-b) (-c) a (by linarith)
 left_inv z:=by
  apply UpperHalfPlane.ext;rw[eu,eu];have h0:=dl hdet z;have h1:((a*d-b*c:J):O)≠0:=(by exact_mod_cast hdet.ne')
  have h2:((d:O)*(((a:O)*z+b)/((c:O)*z+d))+((-b:J):O))=
    ((a*d-b*c:J):O)*z/((c:O)*z+d):=by
   rw[mul_div_assoc',eq_div_iff h0,add_mul,div_mul_cancel₀ _ h0];push_cast;ring
  have h3:(((-c:J):O)*(((a:O)*z+b)/((c:O)*z+d))+(a:O))=
    ((a*d-b*c:J):O)/((c:O)*z+d):=by
   rw[mul_div_assoc',eq_div_iff h0,add_mul,div_mul_cancel₀ _ h0];push_cast;ring
  have h4:(z:O)*c+d≠0:=(by rwa[mul_comm]);rw[h2,h3];field_simp [h0,h4,h1]
 right_inv z:=by
  apply UpperHalfPlane.ext;rw[eu,eu];have h5:0 < d*a-(-b)*(-c):=(by linarith);have h0:=dl h5 z;have h1:((a*d-b*c:J):O)≠0:=(by exact_mod_cast hdet.ne')
  have h2:((a:O)*(((d:O)*z+((-b:J):O))/(((-c:J):O)*z+a))+(b:O))=
    ((a*d-b*c:J):O)*z/(((-c:J):O)*z+a):=by
   rw[mul_div_assoc',eq_div_iff h0,add_mul,div_mul_cancel₀ _ h0];push_cast;ring
  have h3:((c:O)*(((d:O)*z+((-b:J):O))/(((-c:J):O)*z+a))+(d:O))=
    ((a*d-b*c:J):O)/(((-c:J):O)*z+a):=by
   rw[mul_div_assoc',eq_div_iff h0,add_mul,div_mul_cancel₀ _ h0];push_cast;ring
  have h4:(z:O)*((-c:J):O)+a≠0:=(by rwa[mul_comm]);rw[h2,h3];field_simp [h0,h4,h1]
 isometry_toFun:=ln a b c d hdet
lemma cy (a b c d:J) (hdet:0 < a*d-b*c) (z:H):((ct a b c d hdet z:H):O)=((a:O)*z+b)/((c:O)*z+d):=
 eu a b c d hdet z
noncomputable def ak (a:J) (ha:0 < a) (b:J):H ≃ᵢ H:=
 ct a b 0 1 (by linarith)
lemma a4 (a:J) (ha:0 < a) (b:J) (z:H):(ak a ha b z).re=a*z.re+b:=by
 have h:=qca Complex.re (cy a b 0 1 (by linarith) z)
 simpa[ak,qmr0,qar0,qor0,qoi0,
  qur] using h
lemma ac (a:J) (ha:0 < a) (b:J) (z:H):(ak a ha b z).im=a*z.im:=by
 have h:=qca Complex.im (cy a b 0 1 (by linarith) z)
 simpa[ak,qmi0,qai0,qor0,qoi0,
  qui] using h
def ptI:H:=mkH 0 1 one_pos
noncomputable def b0 (c s:J) (hcs:c^2+s^2=1):H ≃ᵢ H:=
 ct c s (-s) c (by nlinarith)
lemma de (c s:J) (hcs:c^2+s^2=1):b0 c s hcs ptI=ptI:=by
 apply UpperHalfPlane.ext;have h0:0 < c*c-s*(-s):=(by nlinarith);have hc:=cy c s (-s) c h0 ptI;have h1:=dl h0 ptI;rw[show ((ptI:H):O)=qI from Complex.ext rfl rfl] at hc h1;change ((ct c s (-s) c h0 ptI:H):O)=qI;rw[hc,div_eq_iff h1];apply Complex.ext
 ·simp[qmr0,qar0,qor0,qoi0]
 ·simp[qmi0,qai0,qor0,qoi0]
lemma di (c s:J) (hcs:c^2+s^2=1) (z:H):(b0 c s hcs z).re= ((c^2-s^2)*z.re-c*s*(z.re^2+z.im^2-1))/ ((-s*z.re+c)^2+(-s*z.im)^2):=by
 change (cp c s (-s) c (by nlinarith) z).re=_;simp only [cp,mkH_re];congr 1;ring
lemma f7 (c s:J) (hcs:c^2+s^2=1) (z:H):(b0 c s hcs z).im= z.im/((-s*z.re+c)^2+(-s*z.im)^2):=by
 change (cp c s (-s) c (by nlinarith) z).im=_;simp only [cp,mkH_im];congr 1;have h1:c*c-s*(-s)=1:=(by linear_combination hcs);rw[h1,one_mul]
lemma jh (p q:H) (hpq:p≠q):∃ g:H ≃ᵢ H,g p=ptI/\(g q).re=0/\1 < (g q).im:=by
 let g1:H ≃ᵢ H:=ak (1/p.im) (one_div_pos.mpr p.im_pos) (-p.re/p.im)
 have h0:g1 p=ptI:=am
  (by rw[a4];dsimp[ptI];field_simp [p.im_pos.ne'];ring)
  (by rw[ac];dsimp[ptI];field_simp [p.im_pos.ne'])
 set w:H:=g1 q
 have h1:w≠ptI:=fun h => hpq (g1.injective (h0.trans h.symm))
 by_cases hx : w.re=0
 ·by_cases hy : 1 < w.im
  ·exact ⟨g1,h0,hx,hy⟩
  ·have h2:w.im < 1:=lt_of_le_of_ne (not_lt.mp hy) (fun he => h1 (am hx he))
   let g2:H ≃ᵢ H:=b0 0 1 (by norm_num);have h3:(g2 w).re=0:=(by rw[di,hx];simp)
   have h4:(g2 w).im=1/w.im:=by
    rw[f7];rw[hx]
    rw[show (-(1:J)*0+0)^2+(-(1:J)*w.im)^2=w.im^2 by ring]
    field_simp [w.im_pos.ne']
   refine ⟨g1.trans g2,?_,h3,?_⟩
   ·change g2 (g1 p)=ptI;rw[h0];exact de 0 1 (by norm_num)
   ·change 1 < (g2 w).im;rw[h4];exact (one_lt_one_div w.im_pos h2)
 ·set A:J:=w.re^2+w.im^2-1
  set B:J:=2*w.re
  have h5:0 < A^2+B^2:=by
   have:0 < B^2:=sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hx);nlinarith[sq_nonneg A]
  set R:J:=sqrt (A^2+B^2);have h6:0 < R:=sqrt_pos.mpr h5;have h7:R^2=A^2+B^2:=sq_sqrt h5.le;set u:J:=A/R;set v:J:=B/R
  have h8:u^2+v^2=1:=by
   dsimp[u,v];field_simp [h6.ne'];linarith[h7]
  have h9:-1<=u/\u<=1:=by constructor <;> nlinarith[sq_nonneg v]
  set c:J:=sqrt ((1+u)/2);set s:J:=if 0<=v then sqrt ((1-u)/2) else -sqrt ((1-u)/2);have hf:c^2=(1+u)/2:=sq_sqrt (by linarith[h9.1])
  have hg:s^2=(1-u)/2:=by
   dsimp[s];split_ifs
   ·exact sq_sqrt (by linarith[h9.2])
   ·rw[neg_sq];exact sq_sqrt (by linarith[h9.2])
  have hh:c^2+s^2=1:=by linarith
  have hj:2*c*s=v:=by
   have hk:(2*c*s)^2=v^2:=by
    calc (2*c*s)^2=4*c^2*s^2:=by ring
         _=4*((1+u)/2)*((1-u)/2):=by rw[hf,hg]
         _=1-u^2:=by ring
         _=v^2:=by linarith
   rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with h | h
   ·exact h
   ·by_cases hv : 0<=v
    ·have hl:0<=2*c*s:=by dsimp[s];rw[if_pos hv];positivity
     linarith
    ·push Not at hv
     have hm:2*c*s<=0:=by
      dsimp[s];rw[if_neg (not_le.mpr hv)];have:0<=c*sqrt ((1-u)/2):=(by positivity);linarith
     linarith
  let g2:H ≃ᵢ H:=b0 c s hh
  have hn:(g2 w).re=0:=by
   rw[di]
   have ho:(c^2-s^2)*w.re-c*s*A=0:=by
    rw[show c^2-s^2=u by linarith,show c*s=v/2 by linarith]
    dsimp[u,v,B];field_simp [h6.ne'];ring
   change ((c^2-s^2)*w.re-c*s*A)/_=0;rw[ho,zero_div]
  have j5:1 < (g2 w).im:=by
   rw[f7];set den:J:=(-s*w.re+c)^2+(-s*w.im)^2
   have u0:0 < den:=cm (show 0 < c*c-s*(-s) by nlinarith) w
   have u1:den=(w.re^2+w.im^2+1-R)/2:=by
    have u2:den=s^2*(w.re^2+w.im^2)+c^2-(2*c*s)*w.re:=by
     dsimp[den];ring
    rw[u2,hg,hf,hj]
    have u3:u*A+v*B=R:=by
     dsimp[u,v];field_simp [h6.ne'];linarith[h7]
    have u4:(1-u)/2*(w.re^2+w.im^2)+(1+u)/2-v*w.re=
      (w.re^2+w.im^2+1-(u*A+v*B))/2:=by dsimp[A,B];ring
    rw[u4,u3]
   have u5:w.re^2+w.im^2+1-R < 2*w.im:=by
    have u6:0 < w.re^2+(w.im-1)^2:=
     add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    have u7:(w.re^2+(w.im-1)^2)^2 < R^2:=by
     rw[h7];dsimp[A,B]
     have u8:(w.re^2+w.im^2-1)^2+(2*w.re)^2 -
       (w.re^2+(w.im-1)^2)^2=
       4*w.im*(w.re^2+(w.im-1)^2):=by ring
     have u9:0 < 4*w.im*(w.re^2+(w.im-1)^2):=
      mul_pos (mul_pos (by norm_num) w.im_pos) u6
     linarith
    have:w.re^2+(w.im-1)^2 < R:=
     (sq_lt_sq₀ u6.le h6.le).mp u7
    linarith
   rw[one_lt_div u0,u1];linarith
  exact ⟨g1.trans g2,by change g2 (g1 p)=ptI;rw[h0,de],hn,j5⟩
lemma d8 (h:H ≃ᵢ H) (y:J) (hy:1 < y) (h1:h ptI=ptI) (h2:h (mkH 0 y (by linarith))=mkH 0 y (by linarith)):h=qir H\/h=ad:=by
 have h0:∀ z:H,(h z).im=z.im/\((h z).re=z.re\/(h z).re=-z.re):=by
  intro z
  have e1:cosh (dist (h z) ptI)=cosh (dist z ptI):=by
   have:=h.dist_eq z ptI;rw[h1] at this;rw[this]
  have e2:cosh (dist (h z) (mkH 0 y (by linarith)))=
    cosh (dist z (mkH 0 y (by linarith))):=by
   have:=h.dist_eq z (mkH 0 y (by linarith));rw[h2] at this;rw[this]
  rw[an,an] at e1 e2;simp only [ptI,mkH_re,mkH_im,sub_zero] at e1 e2
  have h3:((h z).re^2+(h z).im^2+1)/(h z).im=
    (z.re^2+z.im^2+1)/z.im:=by
   have f1:((h z).re^2+((h z).im-1)^2)/(2*(h z).im*1)=
     ((h z).re^2+(h z).im^2+1)/(2*(h z).im)-1:=by
    field_simp [(h z).im_pos.ne'];ring
   have f2:(z.re^2+(z.im-1)^2)/(2*z.im*1)=
     (z.re^2+z.im^2+1)/(2*z.im)-1:=by
    field_simp [z.im_pos.ne'];ring
   have:((h z).re^2+(h z).im^2+1)/(2*(h z).im)=
     (z.re^2+z.im^2+1)/(2*z.im):=by linarith
   field_simp [(h z).im_pos.ne',z.im_pos.ne'] at this ⊢;linarith
  have h4:((h z).re^2+(h z).im^2+y^2)/(h z).im=
    (z.re^2+z.im^2+y^2)/z.im:=by
   have h5:y≠0:=by linarith
   have f1:((h z).re^2+((h z).im-y)^2)/(2*(h z).im*y)=
     ((h z).re^2+(h z).im^2+y^2)/(2*y*(h z).im)-1:=by
    field_simp [(h z).im_pos.ne',h5];ring
   have f2:(z.re^2+(z.im-y)^2)/(2*z.im*y)=
     (z.re^2+z.im^2+y^2)/(2*y*z.im)-1:=by
    field_simp [z.im_pos.ne',h5];ring
   have:((h z).re^2+(h z).im^2+y^2)/(2*y*(h z).im)=
     (z.re^2+z.im^2+y^2)/(2*y*z.im):=by linarith
   field_simp [(h z).im_pos.ne',z.im_pos.ne',h5] at this ⊢;linarith
  have h6:(y^2-1)/(h z).im=(y^2-1)/z.im:=by
   have s1:((h z).re^2+(h z).im^2+y^2)/(h z).im -
     ((h z).re^2+(h z).im^2+1)/(h z).im=(y^2-1)/(h z).im:=by
    field_simp [(h z).im_pos.ne'];ring
   have s2:(z.re^2+z.im^2+y^2)/z.im -
     (z.re^2+z.im^2+1)/z.im=(y^2-1)/z.im:=by
    field_simp [z.im_pos.ne'];ring
   linarith
  have h7:y^2-1≠0:=by nlinarith
  have h8:(h z).im=z.im:=by
   field_simp [(h z).im_pos.ne',z.im_pos.ne'] at h6;exact h6.symm
  have h9:(h z).re^2=z.re^2:=by
   rw[h8] at h3;field_simp [z.im_pos.ne'] at h3;linarith
  exact ⟨h8,sq_eq_sq_iff_eq_or_eq_neg.mp h9⟩
 let p1:H:=mkH 1 1 one_pos
 rcases (h0 p1).2 with hp1 | hp1
 ·left
  refine IsometryEquiv.ext fun z => am ?_ (h0 z).1
  rcases (h0 z).2 with hz | hz
  ·exact hz
  ·have ed:=qca cosh (h.dist_eq z p1)
   rw[an,an,(h0 z).1,(h0 p1).1,hz,hp1] at ed;simp only [p1,mkH_re,mkH_im] at ed;field_simp [z.im_pos.ne'] at ed;have:z.re=0:=(by linarith);rw[hz,this,neg_zero];exact this.symm
 ·right
  refine IsometryEquiv.ext fun z => am ?_ (h0 z).1
  rcases (h0 z).2 with hz | hz
  ·have ed:=qca cosh (h.dist_eq z p1)
   rw[an,an,(h0 z).1,(h0 p1).1,hz,hp1] at ed;simp only [p1,mkH_re,mkH_im] at ed;field_simp [z.im_pos.ne'] at ed;have:z.re=0:=(by linarith);simp[ad,hz,this,ft]
  ·exact hz
lemma ce {y₁ y₂:J} (h₁:0 < y₁) (h₂:0 < y₂):dist (mkH 0 y₁ h₁) (mkH 0 y₂ h₂)=|log (y₂/y₁)|:=by
 refine gh dist_nonneg (abs_nonneg _) ?_
 rw[an,Real.cosh_abs,cosh_eq,
  qel (div_pos h₂ h₁),Real.exp_neg,qel (div_pos h₂ h₁)]
 simp only [mkH_re,mkH_im];field_simp [h₁.ne',h₂.ne'];ring
lemma dm {y₁ y₂:J} (h₁:0 < y₁) (h₂:0 < y₂) (hle:y₁<=y₂) (z:H):z ∈ bj (mkH 0 y₁ h₁) (mkH 0 y₂ h₂)↔z.re=0/\y₁<=z.im/\z.im<=y₂:=by
 have h0:∀ (a b:H),|log (b.im/a.im)|<=dist a b:=fun a b => by
  refine f3 (abs_nonneg _) dist_nonneg ?_
  rw[an,Real.cosh_abs,cosh_eq,
   qel (div_pos b.im_pos a.im_pos),Real.exp_neg,
   qel (div_pos b.im_pos a.im_pos)]
  have h1:0<=(a.re-b.re)^2/(2*a.im*b.im):=by positivity
  have h2:(b.im/a.im+(b.im/a.im)⁻¹)/2=
    1+(a.im-b.im)^2/(2*a.im*b.im):=by
   field_simp [a.im_pos.ne',b.im_pos.ne'];ring
  have h3:((a.re-b.re)^2+(a.im-b.im)^2)/(2*a.im*b.im)=
    (a.re-b.re)^2/(2*a.im*b.im)+(a.im-b.im)^2/(2*a.im*b.im):=by ring
  linarith
 constructor
 ·intro hz
  simp only [bj,mem_ofPred_eq] at hz;have d1:=h0 (mkH 0 y₁ h₁) z;have d2:=h0 z (mkH 0 y₂ h₂)
  have h4:dist (mkH 0 y₁ h₁) (mkH 0 y₂ h₂)=log (y₂/y₁):=by
   rw[ce h₁ h₂,abs_of_nonneg (Real.log_nonneg ((one_le_div h₁).mpr hle))]
  have h5:log (z.im/y₁)+log (y₂/z.im)=log (y₂/y₁):=by
   rw[<- Real.log_mul (div_pos z.im_pos h₁).ne' (div_pos h₂ z.im_pos).ne'];congr 1;field_simp [h₁.ne',z.im_pos.ne']
  simp only [mkH_im] at d1 d2
  have h6:|log (z.im/y₁)|=log (z.im/y₁):=by
   linarith[le_abs_self (log (z.im/y₁)),le_abs_self (log (y₂/z.im))]
  have h7:|log (y₂/z.im)|=log (y₂/z.im):=by
   linarith[le_abs_self (log (z.im/y₁)),le_abs_self (log (y₂/z.im))]
  have h8:dist (mkH 0 y₁ h₁) z=|log (z.im/y₁)|:=by linarith
  have h9:cosh (dist (mkH 0 y₁ h₁) z)=cosh |log (z.im/y₁)|:=
   qca cosh h8
  rw[an,Real.cosh_abs,cosh_eq,
   qel (div_pos z.im_pos h₁),Real.exp_neg,
   qel (div_pos z.im_pos h₁)] at h9
  simp only [mkH_re,mkH_im,zero_sub,neg_sq] at h9
  have hf:z.re^2/(2*y₁*z.im)=0:=by
   have:(z.im/y₁+(z.im/y₁)⁻¹)/2=1+(y₁ - z.im)^2/(2*y₁*z.im):=by
    field_simp [h₁.ne',z.im_pos.ne'];ring
   have:(z.re^2+(y₁ - z.im)^2)/(2*y₁*z.im)=
     z.re^2/(2*y₁*z.im)+(y₁ - z.im)^2/(2*y₁*z.im):=by ring
   linarith
  have hg:z.re=0:=sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hf).resolve_right (by positivity));have hh:0<=log (z.im/y₁):=(by linarith[abs_nonneg (log (z.im/y₁))]);have hj:0<=log (y₂/z.im):=(by linarith[abs_nonneg (log (y₂/z.im))])
  exact ⟨hg,
   (one_le_div h₁).mp ((Real.log_nonneg_iff (div_pos z.im_pos h₁)).mp hh),
   (one_le_div z.im_pos).mp ((Real.log_nonneg_iff (div_pos h₂ z.im_pos)).mp hj)⟩
 ·rintro ⟨hre,hy1,hy2⟩
  simp only [bj,mem_ofPred_eq];have hk:z=mkH 0 z.im z.im_pos:=am hre rfl
  rw[hk,ce h₁ z.im_pos,ce z.im_pos h₂,ce h₁ h₂,
   abs_of_nonneg (Real.log_nonneg ((one_le_div h₁).mpr hy1)),
   abs_of_nonneg (Real.log_nonneg ((one_le_div z.im_pos).mpr hy2)),
   abs_of_nonneg (Real.log_nonneg ((one_le_div h₁).mpr hle)),
   <- Real.log_mul (div_pos z.im_pos h₁).ne' (div_pos h₂ z.im_pos).ne']
  congr 1;field_simp [h₁.ne',z.im_pos.ne']
lemma b9 {y:J} (hy:1 < y) (r:H) (hr:r≠ptI):b8 (mkH 0 y (by linarith)) ptI r= arccos ((r.re^2+r.im^2-1)/ sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2)):=by
 unfold b8;congr 1
 have hL:dist ptI (mkH 0 y (by linarith))=log y:=by
  have:=ce one_pos (show 0 < y by linarith)
  rw[div_one,abs_of_pos (Real.log_pos hy)] at this;exact this
 have h0:cosh (dist ptI (mkH 0 y (by linarith)))=(y+y⁻¹)/2:=by
  rw[hL,cosh_eq,qel (by linarith),Real.exp_neg,qel (by linarith)]
 have h4:sinh (dist ptI (mkH 0 y (by linarith)))=(y-y⁻¹)/2:=by
  rw[hL,Real.sinh_eq,qel (by linarith),Real.exp_neg,qel (by linarith)]
 have h5:0 < (y-y⁻¹)/2:=by
  have:y⁻¹ < 1:=inv_lt_one_of_one_lt₀ hy;linarith
 have h6:cosh (dist ptI r)=(r.re^2+r.im^2+1)/(2*r.im):=by
  rw[an];simp only [ptI,mkH_re,mkH_im,zero_sub,neg_sq];field_simp [r.im_pos.ne'];ring
 have h7:cosh (dist (mkH 0 y (by linarith)) r)=
   (r.re^2+r.im^2+y^2)/(2*y*r.im):=by
  rw[an];simp only [mkH_re,mkH_im,zero_sub,neg_sq]
  field_simp [r.im_pos.ne',(show y≠0 by linarith)];ring
 have h8:sinh (dist ptI r)=
   sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2)/(2*r.im):=by
  have h9:sinh (dist ptI r)^2=
    ((r.re^2+r.im^2-1)^2+4*r.re^2)/(2*r.im)^2:=by
   have hf:sinh (dist ptI r)^2=cosh (dist ptI r)^2-1:=by
    linarith[Real.cosh_sq_sub_sinh_sq (dist ptI r)]
   rw[hf,h6];field_simp [r.im_pos.ne'];ring
  have hg:0<=sinh (dist ptI r):=Real.sinh_nonneg_iff.mpr dist_nonneg;rw[<- Real.sqrt_sq hg,h9,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
 rw[h0,h4,h6,h7,h8]
 have hh:(y+y⁻¹)/2*((r.re^2+r.im^2+1)/(2*r.im)) -
   (r.re^2+r.im^2+y^2)/(2*y*r.im)=
   (y-y⁻¹)/2*((r.re^2+r.im^2-1)/(2*r.im)):=by
  field_simp [r.im_pos.ne',(show y≠0 by linarith)];ring
 rw[hh]
 have hj:0 < sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2):=by
  refine sqrt_pos.mpr ?_
  by_contra hle;push Not at hle
  have h1:r.re=0:=(by nlinarith[sq_nonneg (r.re^2+r.im^2-1),sq_nonneg r.re]);have h2:r.im^2=1:=(by nlinarith[sq_nonneg (r.re^2+r.im^2-1),sq_nonneg r.re]);have h3:r.im=1:=(by nlinarith[r.im_pos]);exact hr (am h1 h3)
 have hk:y^2-1≠0:=(by nlinarith);field_simp [h5.ne',r.im_pos.ne',hj.ne',hk]
lemma dv (S:Set H) (hS:MeasurableSet S):volume S=∫⁻ z in ((UpperHalfPlane.coe:H->O) '' S),ENNReal.ofReal (1/z.im^2):=by
 rw[UpperHalfPlane.volume_def,withDensity_apply _ hS]
 have h0:MeasurableEmbedding (UpperHalfPlane.coe:H->O):=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
 have h1:Measure.map (UpperHalfPlane.coe:H->O)
   (Measure.comap UpperHalfPlane.coe (volume:Measure O))=
   volume.restrict (Set.range (UpperHalfPlane.coe:H->O)):=
  h0.map_comap _
 have h2:(UpperHalfPlane.coe:H->O) '' S ⊆ Set.range (UpperHalfPlane.coe:H->O):=
  Set.image_subset_range _ _
 have h3:Measurable (fun w:O => ENNReal.ofReal (1/w.im^2)):=
  (measurable_const.div (qci0.measurable.pow_const 2)).ennreal_ofReal
 calc ∫⁻ z in S,((1/NNReal.mk z.im z.im_pos.le:NNReal):ENNReal)^2
       ∂(Measure.comap UpperHalfPlane.coe volume)
      =∫⁻ z in S,ENNReal.ofReal (1/(z:O).im^2)
       ∂(Measure.comap UpperHalfPlane.coe volume):=by
        refine setLIntegral_congr_fun hS fun z _ => ?_
        rw[<- ENNReal.coe_pow,qui,<- ENNReal.ofReal_coe_nnreal];congr 1;simp[NNReal.coe_mk]
     _=∫⁻ w in (UpperHalfPlane.coe:H->O) '' S,ENNReal.ofReal (1/w.im^2)
       ∂(Measure.map UpperHalfPlane.coe (Measure.comap UpperHalfPlane.coe volume)):=by
        rw[setLIntegral_map (h0.measurableSet_image.mpr hS) h3 h0.measurable,
         Set.preimage_image_eq S h0.injective]
     _=∫⁻ w in (UpperHalfPlane.coe:H->O) '' S,ENNReal.ofReal (1/w.im^2):=by
       rw[h1,Measure.restrict_restrict (h0.measurableSet_image.mpr hS),
        Set.inter_eq_self_of_subset_left h2]
lemma m9 (w:O):((ContinuousLinearMap.toSpanSingleton O w).restrictScalars J).det=Complex.normSq w:=by
 change LinearMap.det (((ContinuousLinearMap.toSpanSingleton O w).restrictScalars J).toLinearMap)=_;rw[<- LinearMap.det_toMatrix qbi,Matrix.det_fin_two]
 have h0:LinearMap.toMatrix qbi qbi
   (((ContinuousLinearMap.toSpanSingleton O w).restrictScalars J).toLinearMap) 0 0=w.re:=by
  simp[LinearMap.toMatrix_apply,qbi]
 have h1:LinearMap.toMatrix qbi qbi
   (((ContinuousLinearMap.toSpanSingleton O w).restrictScalars J).toLinearMap) 1 0=w.im:=by
  simp[LinearMap.toMatrix_apply,qbi]
 have h2:LinearMap.toMatrix qbi qbi
   (((ContinuousLinearMap.toSpanSingleton O w).restrictScalars J).toLinearMap) 0 1=-w.im:=by
  simp[LinearMap.toMatrix_apply,qbi]
 have h3:LinearMap.toMatrix qbi qbi
   (((ContinuousLinearMap.toSpanSingleton O w).restrictScalars J).toLinearMap) 1 1=w.re:=by
  simp[LinearMap.toMatrix_apply,qbi]
 rw[h0,h1,h2,h3,qna];ring
lemma m3:LinearMap.det (Complex.conjCLE.toContinuousLinearMap.toLinearMap)=-1:=by
 rw[<- LinearMap.det_toMatrix qbi,Matrix.det_fin_two]
 have h0:LinearMap.toMatrix qbi qbi
   (Complex.conjCLE.toContinuousLinearMap.toLinearMap) 0 0=1:=by
  simp[LinearMap.toMatrix_apply,qbi]
 have h1:LinearMap.toMatrix qbi qbi
   (Complex.conjCLE.toContinuousLinearMap.toLinearMap) 1 0=0:=by
  simp[LinearMap.toMatrix_apply,qbi]
 have h2:LinearMap.toMatrix qbi qbi
   (Complex.conjCLE.toContinuousLinearMap.toLinearMap) 0 1=0:=by
  simp[LinearMap.toMatrix_apply,qbi]
 have h3:LinearMap.toMatrix qbi qbi
   (Complex.conjCLE.toContinuousLinearMap.toLinearMap) 1 1=-1:=by
  simp[LinearMap.toMatrix_apply,qbi]
 rw[h0,h1,h2,h3];norm_num
lemma gl (a b c d:J) (hdet:0 < a*d-b*c) (S:Set H) (hS:MeasurableSet S):volume (ct a b c d hdet '' S)=volume S:=by
 let g:=ct a b c d hdet
 let f:O->O:=fun z => ((a:O)*z+b)/((c:O)*z+d)
 let T:Set O:=(UpperHalfPlane.coe:H->O) '' S
 have h0:MeasurableEmbedding (UpperHalfPlane.coe:H->O):=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
 have h3:MeasurableSet T:=h0.measurableSet_image.mpr hS
 have h4:MeasurableSet (g '' S):=
  g.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hS
 have h5:(UpperHalfPlane.coe:H->O) '' (g '' S)=f '' T:=by
  ext w;constructor
  ·rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
   exact ⟨(z:O),⟨z,hz,rfl⟩,(cy a b c d hdet z).symm⟩
  ·rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
   exact ⟨g z,⟨z,hz,rfl⟩,cy a b c d hdet z⟩
 have h6:∀ w ∈ T,HasFDerivWithinAt f
   ((ContinuousLinearMap.toSpanSingleton O (((a*d-b*c:J):O)/((c:O)*w+d)^2)).restrictScalars J)
   T w:=by
  rintro _ ⟨z,_,rfl⟩;have h7:(c:O)*(z:O)+d≠0:=dl hdet z
  have h1:HasDerivAt (fun u:O => (a:O)*u+b) (a:O) (z:O):=by
   simpa using ((hasDerivAt_id (z:O)).const_mul (a:O)).add_const (b:O)
  have h2:HasDerivAt (fun u:O => (c:O)*u+d) (c:O) (z:O):=by
   simpa using ((hasDerivAt_id (z:O)).const_mul (c:O)).add_const (d:O)
  have hd:HasDerivAt f (((a*d-b*c:J):O)/((c:O)*(z:O)+d)^2) (z:O):=by
   refine (h1.div h2 h7).congr_deriv ?_
   congr 1;push_cast;ring
  exact (hd.hasFDerivAt.restrictScalars J).hasFDerivWithinAt
 have h8:Set.InjOn f T:=by
  rintro _ ⟨z1,_,rfl⟩ _ ⟨z2,_,rfl⟩ heq;change ((a:O)*z1+b)/((c:O)*z1+d)=((a:O)*z2+b)/((c:O)*z2+d) at heq;rw[<- cy a b c d hdet z1,<- cy a b c d hdet z2] at heq;exact qca UpperHalfPlane.coe (g.injective (UpperHalfPlane.ext heq))
 rw[dv (g '' S) h4,h5,dv S hS,
  MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h3 h6 h8]
 refine setLIntegral_congr_fun h3 ?_
 rintro _ ⟨z,_,rfl⟩;dsimp only
 rw[m9,abs_of_nonneg (Complex.normSq_nonneg _),
  Complex.normSq_div,Complex.normSq_ofReal,sq ((c:O)*(z:O)+d),map_mul]
 have h9:f (z:O)=((g z:H):O):=(cy a b c d hdet z).symm;rw[h9,qui,qui]
 have hf:(g z).im=(a*d-b*c)*z.im/Complex.normSq ((c:O)*(z:O)+d):=by
  have hg:Complex.normSq ((c:O)*(z:O)+d)=(c*z.re+d)^2+(c*z.im)^2:=by
   rw[qna]
   simp[qar0,qai0,qmr0,qmi0,
    qor0,qoi0,qur,qui,sq]
  change (cp a b c d hdet z).im=_;simp only [cp,mkH_im,hg]
 have hh:0 < Complex.normSq ((c:O)*(z:O)+d):=
  Complex.normSq_pos.mpr (dl hdet z)
 rw[hf,<- ENNReal.ofReal_mul (by positivity)];congr 1;field_simp [hdet.ne',z.im_pos.ne',hh.ne']
lemma km (S:Set H) (hS:MeasurableSet S):volume (ad '' S)=volume S:=by
 let f:O->O:=fun w => -starRingEnd O w
 let T:Set O:=(UpperHalfPlane.coe:H->O) '' S
 have h0:MeasurableEmbedding (UpperHalfPlane.coe:H->O):=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
 have h1:MeasurableSet T:=h0.measurableSet_image.mpr hS
 have h2:MeasurableSet (ad '' S):=
  ad.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hS
 have h3:(UpperHalfPlane.coe:H->O) '' (ad '' S)=f '' T:=by
  ext w;constructor
  ·rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
   refine ⟨(z:O),⟨z,hz,rfl⟩,Complex.ext ?_ ?_⟩ <;> simp[f,ad,ft]
  ·rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
   refine ⟨ad z,⟨z,hz,rfl⟩,Complex.ext ?_ ?_⟩ <;> simp[f,ad,ft]
 let L:O→L[J] O:=-Complex.conjCLE.toContinuousLinearMap
 have h4:∀ w ∈ T,HasFDerivWithinAt f L T w:=fun w _ =>
  L.hasFDerivAt.hasFDerivWithinAt
 have h5:Set.InjOn f T:=fun w1 _ w2 _ h => by
  have:=neg_injective h;exact (starRingEnd O).injective this
 have h6:|L.det|=1:=by
  have h7:L.toLinearMap=
    (-1:J) • Complex.conjCLE.toContinuousLinearMap.toLinearMap:=by
   ext u;simp[L]
  change |LinearMap.det L.toLinearMap|=1
  rw[h7,LinearMap.det_smul,Complex.finrank_real_complex,m3];norm_num
 rw[dv (ad '' S) h2,h3,dv S hS,
  MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h1 h4 h5]
 refine setLIntegral_congr_fun h1 ?_
 rintro w _;dsimp only;rw[h6,ENNReal.ofReal_one,one_mul];congr 1;simp[f]
lemma bf (g:H ≃ᵢ H) (S:Set H) (hS:MeasurableSet S):volume (g '' S)=volume S:=by
 have h0:∃ (a b c d:J) (hdet:0 < a*d-b*c),
   g=ct a b c d hdet\/g=ad.trans (ct a b c d hdet):=by
  let p:H:=g ptI;let q:H:=g (mkH 0 2 (by norm_num))
  have h4:p≠q:=fun he => by
   have:=g.injective he;have:=qca UpperHalfPlane.im this;simp[ptI] at this
  let a1:=1/p.im;let b1:=-p.re/p.im;have h5:0 < a1:=one_div_pos.mpr p.im_pos;let g1:=ct a1 b1 0 1 (by linarith)
  have h6:g1 p=ptI:=am
   (by
     have h:=a4 a1 h5 b1 p;change (g1 p).re=_ at h
     rw[h];dsimp[ptI,a1,b1];field_simp [p.im_pos.ne'];ring)
   (by
     have h:=ac a1 h5 b1 p;change (g1 p).im=_ at h
     rw[h];dsimp[ptI,a1];field_simp [p.im_pos.ne'])
  set w:=g1 q
  have h7:w≠ptI:=fun h => h4 (g1.injective (h6.trans h.symm))
  have h8:∀ (a b c d e f k l:J) (h1:0 < a*d-b*c) (h2:0 < e*l-f*k),
    ∃ (A B C D:J) (h3:0 < A*D-B*C),
     (ct a b c d h1).trans (ct e f k l h2)=ct A B C D h3:=by
   intro a b c d e f k l h1 h2
   refine ⟨e*a+f*c,e*b+f*d,k*a+l*c,k*b+l*d,
    by
     nlinarith[show (e*a+f*c)*(k*b+l*d)-(e*b+f*d)*(k*a+l*c)=
     (e*l-f*k)*(a*d-b*c) by ring],?_⟩
   refine IsometryEquiv.ext fun z => UpperHalfPlane.ext ?_
   change ((ct e f k l h2 (ct a b c d h1 z):H):O)=_;rw[cy,cy,cy];have h9:=dl h1 z
   have hf:(e:O)*(((a:O)*z+b)/((c:O)*z+d))+f=
     (((e*a+f*c:J):O)*z+((e*b+f*d:J):O))/((c:O)*z+d):=by
    rw[mul_div_assoc',eq_div_iff h9,add_mul,div_mul_cancel₀ _ h9];push_cast;ring
   have hh:(k:O)*(((a:O)*z+b)/((c:O)*z+d))+l=
     (((k*a+l*c:J):O)*z+((k*b+l*d:J):O))/((c:O)*z+d):=by
    rw[mul_div_assoc',eq_div_iff h9,add_mul,div_mul_cancel₀ _ h9];push_cast;ring
   rw[hf,hh,div_div_div_cancel_right₀ h9]
  have hj:∀ (A B C D:J) (h3:0 < A*D-B*C),
    let M:=ct A B C D h3
    M p=ptI->(M q).re=0->1 < (M q).im->
    ∃ (a b c d:J) (hdet:0 < a*d-b*c),
     g=ct a b c d hdet\/g=ad.trans (ct a b c d hdet):=by
   intro A B C D h3 M hMp hMq_re hMq_im
   have hk:dist ptI (M q)=dist ptI (mkH 0 2 (by norm_num)):=by
    rw[show dist ptI (M q)=dist (M p) (M q) by rw[hMp],M.dist_eq,g.dist_eq]
   have hl:M q=mkH 0 2 (by norm_num):=by
    have h1:M q=mkH 0 (M q).im (by linarith):=am hMq_re rfl
    rw[h1,show ptI=mkH 0 1 one_pos from rfl,
     ce one_pos (show 0 < (M q).im by linarith),
     ce one_pos (by norm_num:(0:J) < 2),div_one,div_one,
     abs_of_pos (Real.log_pos hMq_im),
     abs_of_pos (Real.log_pos (by norm_num:(1:J) < 2))] at hk
    have hm:(M q).im=2:=by
     have:=qca Real.exp hk;rwa[qel (by linarith),qel (by norm_num)] at this
    exact am hMq_re hm
   let h:=g.trans M;have hn:h ptI=ptI:=hMp;have ho:h (mkH 0 2 (by norm_num))=mkH 0 2 (by norm_num):=hl
   refine ⟨D,-B,-C,A,by linarith,?_⟩
   rcases d8 h 2 (by norm_num) hn ho with hid | hrefl
   ·left;refine IsometryEquiv.ext fun z => ?_
    have:=congrFun (qca DFunLike.coe hid) z;change M (g z)=z at this;have:=qca M.symm this;rw[M.symm_apply_apply] at this;exact this
   ·right;refine IsometryEquiv.ext fun z => ?_
    have:=congrFun (qca DFunLike.coe hrefl) z;change M (g z)=ad z at this;have:=qca M.symm this;rw[M.symm_apply_apply] at this;exact this
  by_cases hx : w.re=0
  ·by_cases hy : 1 < w.im
   ·exact hj a1 b1 0 1 (by linarith) h6 hx hy
   ·have j5:w.im < 1:=lt_of_le_of_ne (not_lt.mp hy) (fun he => h7 (am hx he))
    obtain ⟨A,B,C,D,h3,hMeq⟩:=h8 a1 b1 0 1 0 1 (-1) 0 (by linarith) (by norm_num)
    refine hj A B C D h3 ?_ ?_ ?_
    ·rw[<- hMeq]
     change b0 0 1 (by norm_num) (g1 p)=ptI;rw[h6];exact de 0 1 (by norm_num)
    ·rw[<- hMeq]
     change (b0 0 1 (by norm_num) w).re=0;rw[di,hx];simp
    ·rw[<- hMeq]
     change 1 < (b0 0 1 (by norm_num) w).im;rw[f7,hx]
     rw[show (-(1:J)*0+0)^2+(-(1:J)*w.im)^2=w.im^2 by ring]
     have:w.im/w.im^2=1/w.im:=(by field_simp [w.im_pos.ne']);rw[this];exact one_lt_one_div w.im_pos j5
  ·set A0:=w.re^2+w.im^2-1
   set B0:=2*w.re
   have u0:0 < A0^2+B0^2:=
    add_pos_of_nonneg_of_pos (sq_nonneg A0) (sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hx))
   set R:=sqrt (A0^2+B0^2);have u1:0 < R:=sqrt_pos.mpr u0;have u2:R^2=A0^2+B0^2:=sq_sqrt u0.le;set u:=A0/R;set v:=B0/R;have u3:u^2+v^2=1:=(by dsimp[u,v];field_simp [u1.ne'];linarith[u2])
   have u4:-1<=u/\u<=1:=by constructor <;> nlinarith[sq_nonneg v]
   set c:=sqrt ((1+u)/2);set s:=if 0<=v then sqrt ((1-u)/2) else -sqrt ((1-u)/2);have u5:c^2=(1+u)/2:=sq_sqrt (by linarith[u4.1])
   have u6:s^2=(1-u)/2:=by
    dsimp[s];split_ifs
    ·exact sq_sqrt (by linarith[u4.2])
    ·rw[neg_sq];exact sq_sqrt (by linarith[u4.2])
   have u7:c^2+s^2=1:=by linarith
   have u8:2*c*s=v:=by
    have u9:(2*c*s)^2=v^2:=by
     calc (2*c*s)^2=4*c^2*s^2:=by ring
          _=4*((1+u)/2)*((1-u)/2):=by rw[u5,u6]
          _=1-u^2:=by ring
          _=v^2:=by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp u9 with h | h
    ·exact h
    ·by_cases hv : 0<=v
     ·have:0<=2*c*s:=by dsimp[s];rw[if_pos hv];positivity
      linarith
     ·push Not at hv
      have:2*c*s<=0:=by
       dsimp[s];rw[if_neg (not_le.mpr hv)];have:0<=c*sqrt ((1-u)/2):=(by positivity);linarith
      linarith
   obtain ⟨A,B,C,D,h3,hMeq⟩:=
    h8 a1 b1 0 1 c s (-s) c (by linarith) (by nlinarith)
   refine hj A B C D h3 ?_ ?_ ?_
   ·rw[<- hMeq]
    change b0 c s u7 (g1 p)=ptI;rw[h6];exact de c s u7
   ·rw[<- hMeq]
    change (b0 c s u7 w).re=0;rw[di]
    have hf:(c^2-s^2)*w.re-c*s*A0=0:=by
     rw[show c^2-s^2=u by linarith,show c*s=v/2 by linarith]
     dsimp[u,v,B0];field_simp [u1.ne'];ring
    change ((c^2-s^2)*w.re-c*s*A0)/_=0;rw[hf,zero_div]
   ·rw[<- hMeq]
    change 1 < (b0 c s u7 w).im;rw[f7];set den:=(-s*w.re+c)^2+(-s*w.im)^2
    have ua:0 < den:=cm (show 0 < c*c-s*(-s) by nlinarith) w
    have ub:den=(w.re^2+w.im^2+1-R)/2:=by
     have h9:den=s^2*(w.re^2+w.im^2)+c^2-(2*c*s)*w.re:=by
      dsimp[den];ring
     rw[h9,u6,u5,u8]
     have uc:u*A0+v*B0=R:=by
      dsimp[u,v];field_simp [u1.ne'];linarith[u2]
     have hk:(1-u)/2*(w.re^2+w.im^2)+(1+u)/2-v*w.re=
       (w.re^2+w.im^2+1-(u*A0+v*B0))/2:=by dsimp[A0,B0];ring
     rw[hk,uc]
    have ud:0 < w.re^2+(w.im-1)^2:=
     add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    have ue:(w.re^2+(w.im-1)^2)^2 < R^2:=by
     rw[u2];dsimp[A0,B0]
     have uf:(w.re^2+w.im^2-1)^2+(2*w.re)^2 -
       (w.re^2+(w.im-1)^2)^2=4*w.im*(w.re^2+(w.im-1)^2):=by ring
     linarith[mul_pos (mul_pos (by norm_num:(0:J) < 4) w.im_pos) ud]
    have:=(sq_lt_sq₀ ud.le u1.le).mp ue;rw[one_lt_div ua,ub];linarith
 obtain ⟨a,b,c,d,hdet,hg | hg⟩:=h0
 ·rw[hg];exact gl a b c d hdet S hS
 ·rw[hg]
  have ug:(ad.trans (ct a b c d hdet)) '' S=
    ct a b c d hdet '' (ad '' S):=by
   ext w;simp[mem_image]
  have uh:MeasurableSet (ad '' S):=
   ad.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hS
  rw[ug,gl a b c d hdet _ uh,km S hS]
lemma fp (S:Set H) (hS:MeasurableSet S):volume S=∫⁻ x:J,∫⁻ y:J,if hy:0 < y then if mkH x y hy ∈ S then ENNReal.ofReal (1/y^2) else 0 else 0:=by
 rw[dv S hS];let e:=Complex.measurableEquivRealProd;let T:Set O:=(UpperHalfPlane.coe:H->O) '' S;let R:Set (J × J):=e '' T
 have h0:MeasurableEmbedding (UpperHalfPlane.coe:H->O):=
  UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
 have h2:MeasurableSet T:=h0.measurableSet_image.mpr hS;have h3:MeasurableSet R:=e.measurableEmbedding.measurableSet_image.mpr h2
 let F:J × J->ENNReal:=R.indicator fun p => ENNReal.ofReal (1/p.2^2)
 have h4:Measurable F:=
  ((measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal).indicator h3
 have h1:∫⁻ w in T,ENNReal.ofReal (1/w.im^2)=
   ∫⁻ p in R,ENNReal.ofReal (1/p.2^2) ∂(volume.prod volume):=by
  have h5:=Complex.volume_preserving_equiv_real_prod;have h6:Measure.map e volume=(volume.prod volume:Measure (J × J)):=h5.map_eq
  have h7:Measurable (fun p:J × J => ENNReal.ofReal (1/p.2^2)):=
   (measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal
  rw[<- h6,setLIntegral_map h3 h7 e.measurable,Set.preimage_image_eq T e.injective];rfl
 rw[h1,<- lintegral_indicator h3,lintegral_prod F h4.aemeasurable]
 refine lintegral_congr fun x => lintegral_congr fun y => ?_
 by_cases hmem : (x,y) ∈ R
 ·rcases hmem with ⟨_,⟨z,hz,rfl⟩,h6⟩
  have h8:x=z.re/\y=z.im:=by
   have:=Prod.mk.inj h6;exact ⟨this.1.symm,this.2.symm⟩
  have hy:0 < y:=h8.2 ▸ z.im_pos;have h9:mkH x y hy=z:=am h8.1 h8.2
  rw[show F (x,y)=ENNReal.ofReal (1/y^2) from
   indicator_of_mem (show (x,y) ∈ R from ⟨(z:O),⟨z,hz,rfl⟩,h6⟩) _,
   dif_pos hy,if_pos (h9.symm ▸ hz)]
 ·rw[show F (x,y)=0 from indicator_of_notMem hmem _]
  by_cases hy : 0 < y
  ·simp only [dif_pos hy]
   by_cases hs : mkH x y hy ∈ S
   ·exfalso;apply hmem
    exact ⟨(mkH x y hy:O),⟨mkH x y hy,hs,rfl⟩,rfl⟩
   ·rw[if_neg hs]
  ·simp[hy]
lemma ch (x₀:J):volume {z:H | z.re=x₀}=0:=by
 have h0:MeasurableSet {z:H | z.re=x₀}:=
  isClosed_eq (qcr) qkc
   |>.measurableSet
 rw[fp _ h0]
 have h1:∀ x y:J,
   (if hy:0 < y then if mkH x y hy ∈ {z:H | z.re=x₀}
    then ENNReal.ofReal (1/y^2) else 0 else 0)=
   ({p:J × J | 0 < p.2/\p.1=x₀}).indicator (fun p => ENNReal.ofReal (1/p.2^2)) (x,y):=by
  intro x y
  by_cases hy : 0 < y <;> by_cases hx : x=x₀ <;> simp[hy,hx]
 simp_rw [h1]
 refine (lintegral_eq_zero_iff ?_).mpr ?_
 ·
  exact ((measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal
   |>.indicator ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_eq_fun measurable_fst measurable_const))).lintegral_prod_right'
 ·
  have h2:{x:J | x≠x₀} ∈ ae volume:=by
   rw[mem_ae_iff];simp[Set.compl_ofPred]
  filter_upwards [h2] with x hx
  have:∀ y:J,
    ({p:J × J | 0 < p.2/\p.1=x₀}).indicator (fun p => ENNReal.ofReal (1/p.2^2)) (x,y)=0:=
   fun y => indicator_of_notMem (by simp[hx]) _
  simp_rw [this];exact lintegral_zero
lemma fu (p q:H):volume (bj p q)=0:=by
 by_cases hpq : p=q
 ·subst hpq
  have:bj p p={p}:=by
   ext z;constructor
   ·intro hz;simp only [bj,mem_ofPred_eq,dist_self] at hz
    exact (dist_eq_zero.mp (le_antisymm (by linarith[dist_nonneg (x:=z) (y:=p)]) dist_nonneg)).symm
   ·rintro rfl;simp[bj]
  rw[this]
  have h0:({p}:Set H) ⊆ {z:H | z.re=p.re}:=by intro z hz;simp_all
  exact measure_mono_null h0 (ch p.re)
 ·obtain ⟨M,hMp,hMq_re,hMq_im⟩:=jh p q hpq
  have h1:MeasurableSet (bj p q):=
   (isClosed_eq ((qkc.dist continuous_id).add (continuous_id.dist qkc))
    qkc).measurableSet
  rw[<- bf M (bj p q) h1,dq]
  have h0:bj (M p) (M q) ⊆ {z:H | z.re=0}:=by
   intro z hz;have h2:M p=mkH 0 1 one_pos:=hMp;have h3:M q=mkH 0 (M q).im (by linarith):=am hMq_re rfl;rw[h2,h3,dm one_pos (by linarith) hMq_im.le] at hz;exact hz.1
  exact measure_mono_null h0 (ch 0)
lemma fq {a b xc_b R_b xc_t R_t:J}
  (hab:a<=b) (hRb:0 < R_b) (hRt:0 < R_t)
  (hba_l:-R_b < a-xc_b) (hbb_r:b-xc_b < R_b)
  (hta_l:-R_t < a-xc_t) (htb_r:b-xc_t < R_t)
  (horder:∀ x ∈ Icc a b,
   sqrt (R_b^2-(x-xc_b)^2)<=sqrt (R_t^2-(x-xc_t)^2)):
  let S:Set H:={z | z.re ∈ Icc a b/\
   sqrt (R_b^2-(z.re-xc_b)^2)<=z.im/\
   z.im<=sqrt (R_t^2-(z.re-xc_t)^2)}
  volume S=ENNReal.ofReal
   ((Real.arcsin ((b-xc_b)/R_b)-Real.arcsin ((a-xc_b)/R_b)) -
    (Real.arcsin ((b-xc_t)/R_t)-Real.arcsin ((a-xc_t)/R_t))):=by
 intro S
 have h0:IsClosed S:=by
  have h1:Continuous (fun z:H => z.re):=qcr
  have h2:Continuous (fun z:H => z.im):=qci
  exact (isClosed_Icc.preimage h1).inter
   ((isClosed_le (qcs.comp (qkc.sub ((h1.sub qkc).pow 2))) h2).inter
     (isClosed_le h2 (qcs.comp (qkc.sub ((h1.sub qkc).pow 2)))))
 rw[fp S h0.measurableSet]
 have h3:∀ x ∈ Icc a b,0 < sqrt (R_b^2-(x-xc_b)^2):=fun x hx =>
  sqrt_pos.mpr (by nlinarith[hx.1,hx.2,hba_l,hbb_r])
 have h4:∀ x ∈ Icc a b,0 < sqrt (R_t^2-(x-xc_t)^2):=fun x hx =>
  sqrt_pos.mpr (by nlinarith[hx.1,hx.2,hta_l,htb_r])
 have h5:∀ c d:J,0 < c->c<=d->
   ∫⁻ y:J,(if c<=y/\y<=d then ENNReal.ofReal (1/y^2) else 0)=
     ENNReal.ofReal (1/c-1/d):=fun c d hc hh => by
  have h6:(fun y:J => if c<=y/\y<=d then ENNReal.ofReal (1/y^2) else 0)=
     (Icc c d).indicator (fun y => ENNReal.ofReal (1/y^2)):=by
   ext y;by_cases h : c<=y/\y<=d <;> simp[h,Set.mem_Icc]
  rw[h6,lintegral_indicator measurableSet_Icc]
  have h7:ContinuousOn (fun y:J => 1/y^2) (Icc c d):=
   continuousOn_const.div (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (by linarith[hy.1])
  have h8:IntegrableOn (fun y:J => 1/y^2) (Icc c d):=
   h7.integrableOn_compact isCompact_Icc
  rw[<- MeasureTheory.ofReal_integral_eq_lintegral_ofReal h8
     (ae_of_all _ fun y => by positivity)]
  congr 1;rw[MeasureTheory.integral_Icc_eq_integral_Ioc,<- intervalIntegral.integral_of_le hh]
  have hd:∀ y ∈ Set.uIcc c d,HasDerivAt (fun t:J => -1/t) (1/y^2) y:=fun y hy => by
   rw[Set.uIcc_of_le hh] at hy;have h9:y≠0:=(by linarith[hy.1])
   refine ((hasDerivAt_const y (-1:J)).div (hasDerivAt_id y) h9).congr_deriv ?_
   change _=1/y^2;field_simp [h9];simp[id]
  have hf:IntervalIntegrable (fun y:J => 1/y^2) volume c d:=
   (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr h8
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf];ring
 have hg:∀ x:J,(∫⁻ y:J,
   if hy:0 < y then if mkH x y hy ∈ S then ENNReal.ofReal (1/y^2) else 0 else 0)=
   (Icc a b).indicator (fun x => ENNReal.ofReal
     (1/sqrt (R_b^2-(x-xc_b)^2)-1/sqrt (R_t^2-(x-xc_t)^2))) x:=by
  intro x
  by_cases hx : x ∈ Icc a b
  ·rw[indicator_of_mem hx]
   have hc:=h3 x hx;have hh:=horder x hx
   convert h5 _ _ hc hh using 1
   refine lintegral_congr fun y => ?_
   by_cases hy : sqrt (R_b^2-(x-xc_b)^2)<=y/\
      y<=sqrt (R_t^2-(x-xc_t)^2)
   ·
     have h9:0 < y:=lt_of_lt_of_le hc hy.1
     rw[dif_pos h9,if_pos (show mkH x y h9 ∈ S from ⟨hx,hy.1,hy.2⟩),if_pos hy]
   ·
     by_cases h9 : 0 < y
     ·rw[dif_pos h9,if_neg (fun hm:mkH x y h9 ∈ S => hy ⟨hm.2.1,hm.2.2⟩),if_neg hy]
     ·rw[dif_neg h9,if_neg hy]
  ·rw[indicator_of_notMem hx]
   refine (lintegral_congr fun y => ?_).trans lintegral_zero
   by_cases h9 : 0 < y
   ·rw[dif_pos h9,if_neg (fun hm:mkH x y h9 ∈ S => hx hm.1)]
   ·rw[dif_neg h9]
 refine (lintegral_congr fun x => by convert hg x).trans ?_
 rw[lintegral_indicator measurableSet_Icc]
 have hj:ContinuousOn (fun x => 1/sqrt (R_b^2-(x-xc_b)^2)) (Icc a b):=
  continuousOn_const.div
   (qcs.comp (qkc.sub ((continuous_id.sub qkc).pow 2))).continuousOn
   fun x hx => (h3 x hx).ne'
 have hk:ContinuousOn (fun x => 1/sqrt (R_t^2-(x-xc_t)^2)) (Icc a b):=
  continuousOn_const.div
   (qcs.comp (qkc.sub ((continuous_id.sub qkc).pow 2))).continuousOn
   fun x hx => (h4 x hx).ne'
 have hl:IntegrableOn (fun x => 1/sqrt (R_b^2-(x-xc_b)^2)) (Icc a b):=
  hj.integrableOn_compact isCompact_Icc
 have hn:IntegrableOn (fun x => 1/sqrt (R_t^2-(x-xc_t)^2)) (Icc a b):=
  hk.integrableOn_compact isCompact_Icc
 have ho:0≤ᵐ[volume.restrict (Icc a b)]
   fun x => 1/sqrt (R_b^2-(x-xc_b)^2)-1/sqrt (R_t^2-(x-xc_t)^2):=by
  rw[EventuallyLE,ae_restrict_iff' measurableSet_Icc]
  exact ae_of_all _ fun x hx => sub_nonneg.mpr (one_div_le_one_div_of_le (h3 x hx) (horder x hx))
 have j5:IntegrableOn
   (fun x => 1/sqrt (R_b^2-(x-xc_b)^2)-1/sqrt (R_t^2-(x-xc_t)^2)) (Icc a b):=
  hl.sub hn
 rw[<- MeasureTheory.ofReal_integral_eq_lintegral_ofReal j5 ho];congr 1;rw[MeasureTheory.integral_Icc_eq_integral_Ioc,<- intervalIntegral.integral_of_le hab]
 have u0:∀ (xc R:J),0 < R->-R < a-xc->b-xc < R->
   ∀ x ∈ Set.uIcc a b,
     HasDerivAt (fun t => Real.arcsin ((t-xc)/R)) (1/sqrt (R^2-(x-xc)^2)) x:=by
  intro xc R hR hal hbr x hx;rw[Set.uIcc_of_le hab] at hx;have u1:-1 < (x-xc)/R:=(by rw[lt_div_iff₀ hR];linarith[hx.1]);have u2:(x-xc)/R < 1:=(by rw[div_lt_iff₀ hR];linarith[hx.2])
  have u3:HasDerivAt (fun t => (t-xc)/R) (1/R) x:=by
   simpa using ((hasDerivAt_id x).sub_const xc).div_const R
  have hd:=(Real.hasDerivAt_arcsin u1.ne' u2.ne).comp x u3
  refine hd.congr_deriv ?_
  have u4:sqrt (1-((x-xc)/R)^2)*R=sqrt (R^2-(x-xc)^2):=by
   have ho:0<=1-((x-xc)/R)^2:=by nlinarith
   calc sqrt (1-((x-xc)/R)^2)*R
        =sqrt (1-((x-xc)/R)^2)*sqrt (R^2):=by rw[Real.sqrt_sq hR.le]
       _=sqrt ((1-((x-xc)/R)^2)*R^2):=(Real.sqrt_mul ho _).symm
       _=sqrt (R^2-(x-xc)^2):=by congr 1;field_simp [hR.ne']
  rw[<- u4];field_simp [hR.ne']
 have u5:∀ x ∈ Set.uIcc a b,
   HasDerivAt (fun t => Real.arcsin ((t-xc_b)/R_b)-Real.arcsin ((t-xc_t)/R_t))
     (1/sqrt (R_b^2-(x-xc_b)^2)-1/sqrt (R_t^2-(x-xc_t)^2)) x:=
  fun x hx => (u0 xc_b R_b hRb hba_l hbb_r x hx).sub (u0 xc_t R_t hRt hta_l htb_r x hx)
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt u5
   ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hl.sub hn))]
 ring
noncomputable def az (xc R:J) (hR:0 < R):H ≃ᵢ H:=
 (ct 1 (-1) 1 1 (by norm_num)).trans (ak R hR xc)
lemma ci (xc R:J) (hR:0 < R) (z:H):(az xc R hR z).re= xc+R*(z.re^2+z.im^2-1)/((z.re+1)^2+z.im^2):=by
 change (ak R hR xc (cp 1 (-1) 1 1 (by norm_num) z)).re=_;rw[a4];simp only [cp,mkH_re];rw[add_comm xc];congr 1
 rw[mul_div_assoc'];congr 1 <;> ring
lemma iz (xc R:J) (hR:0 < R) (z:H):(az xc R hR z).im= R*(2*z.im)/((z.re+1)^2+z.im^2):=by
 change (ak R hR xc (cp 1 (-1) 1 1 (by norm_num) z)).im=_;rw[ac];simp only [cp,mkH_im]
 rw[mul_div_assoc'];congr 1 <;> ring
lemma g0 (xc R:J) (hR:0 < R) (z:H):((az xc R hR z).re-xc)^2+(az xc R hR z).im^2-R^2= -4*R^2*z.re/((z.re+1)^2+z.im^2):=by
 rw[ci,iz];have h0:0 < (z.re+1)^2+z.im^2:=(by positivity);field_simp [h0.ne'];ring
lemma ag (xc R:J) (hR:0 < R) (w:H):((az xc R hR).symm w).re < 0↔R^2 < (w.re-xc)^2+w.im^2:=by
 set z:=(az xc R hR).symm w;have hw:az xc R hR z=w:=(az xc R hR).apply_symm_apply w;have h:=g0 xc R hR z;rw[hw] at h;have h0:0 < (z.re+1)^2+z.im^2:=(by positivity);have h1:0 < 4*R^2:=(by positivity);constructor
 ·
  intro hz;have:0 < -4*R^2*z.re/((z.re+1)^2+z.im^2):=
   div_pos (by nlinarith) h0;linarith
 ·intro hgt;have:0 < -4*R^2*z.re/((z.re+1)^2+z.im^2):=by linarith
  have:0 < -4*R^2*z.re:=(div_pos_iff_of_pos_right h0).mp this;nlinarith
lemma a2 (xc R:J) (hR:0 < R) (w:H):((az xc R hR).symm w).re=0↔(w.re-xc)^2+w.im^2=R^2:=by
 set z:=(az xc R hR).symm w;have hw:az xc R hR z=w:=(az xc R hR).apply_symm_apply w;have h:=g0 xc R hR z;rw[hw] at h;have h0:0 < (z.re+1)^2+z.im^2:=(by positivity);have h1:0 < 4*R^2:=(by positivity);constructor
 ·intro hz;rw[hz] at h;norm_num at h;linarith
 ·intro heq;rw[heq,sub_self] at h
  have:=(div_eq_zero_iff.mp h.symm).resolve_right h0.ne';nlinarith
lemma ah (xc R:J) (hR:0 < R) (w:H):0 < ((az xc R hR).symm w).re↔(w.re-xc)^2+w.im^2 < R^2:=by
 set z:=(az xc R hR).symm w;have hw:az xc R hR z=w:=(az xc R hR).apply_symm_apply w;have h:=g0 xc R hR z;rw[hw] at h;have h0:0 < (z.re+1)^2+z.im^2:=(by positivity);have h1:0 < 4*R^2:=(by positivity);constructor
 ·
  intro hz;have:-4*R^2*z.re/((z.re+1)^2+z.im^2) < 0:=
   div_neg_of_neg_of_pos (by nlinarith) h0;linarith
 ·intro hlt;have:-4*R^2*z.re/((z.re+1)^2+z.im^2) < 0:=by linarith
  have:-4*R^2*z.re < 0:=(div_neg_iff.mp this).resolve_left (fun hc => by linarith) |>.1
  nlinarith
lemma ig (xc R:J) (hR:0 < R) {y₁ y₂:J} (h₁:0 < y₁) (h₂:0 < y₂) (hle:y₁<=y₂) (w:H):w ∈ bj (az xc R hR (mkH 0 y₁ h₁)) (az xc R hR (mkH 0 y₂ h₂))↔ (w.re-xc)^2+w.im^2=R^2/\(az xc R hR (mkH 0 y₁ h₁)).re<=w.re/\w.re<=(az xc R hR (mkH 0 y₂ h₂)).re:=by
 have h2:∀ (a b:J) (ha:0 < a) (hb:0 < b),
   ((az xc R hR (mkH 0 a ha)).re<=(az xc R hR (mkH 0 b hb)).re↔a<=b):=by
  intro a b ha hb;rw[ci,ci];simp only [mkH_re,mkH_im,zero_add,one_pow,zero_pow two_ne_zero];have da:0 < 1+a^2:=(by positivity);have db:0 < 1+b^2:=(by positivity)
  have h3:R*(b^2-1)/(1+b^2)-R*(a^2-1)/(1+a^2)=
    2*R*(b-a)*(b+a)/((1+b^2)*(1+a^2)):=by
   field_simp [da.ne',db.ne'];ring
  constructor
  ·intro h
   have h0:0<=2*R*(b-a)*(b+a)/((1+b^2)*(1+a^2)):=by linarith
   have h1:0<=2*R*(b-a)*(b+a):=by
    have h4:0 < (1+b^2)*(1+a^2):=mul_pos db da
    exact (div_nonneg_iff.mp h0).resolve_right (fun hc => by linarith) |>.1
   by_contra hlt;push Not at hlt
   have h5:2*R*(b-a)*(b+a) < 0:=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
   linarith
  ·intro h
   have h0:0<=2*R*(b-a)*(b+a)/((1+b^2)*(1+a^2)):=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
   linarith
 let g:=az xc R hR
 have h6:w ∈ bj (g (mkH 0 y₁ h₁)) (g (mkH 0 y₂ h₂))↔
   g.symm w ∈ bj (mkH 0 y₁ h₁) (mkH 0 y₂ h₂):=by
  rw[<- dq g];constructor
  ·rintro ⟨z,hz,rfl⟩;simpa using hz
  ·intro hz;exact ⟨g.symm w,hz,g.apply_symm_apply w⟩
 rw[h6,dm h₁ h₂ hle];constructor
 ·rintro ⟨h8,hy1,hy2⟩
  have h7:g.symm w=mkH 0 (g.symm w).im (g.symm w).im_pos:=am h8 rfl
  refine ⟨(a2 xc R hR w).mp h8,?_,?_⟩
  ·have:=(h2 y₁ (g.symm w).im h₁ (g.symm w).im_pos).mpr hy1
   rwa[<- h7,g.apply_symm_apply] at this
  ·have:=(h2 (g.symm w).im y₂ (g.symm w).im_pos h₂).mpr hy2
   rwa[<- h7,g.apply_symm_apply] at this
 ·rintro ⟨hcirc,hle1,hle2⟩
  have h8:(g.symm w).re=0:=(a2 xc R hR w).mpr hcirc;have h7:g.symm w=mkH 0 (g.symm w).im (g.symm w).im_pos:=am h8 rfl
  refine ⟨h8,?_,?_⟩
  ·rw[<- h2 y₁ (g.symm w).im h₁ (g.symm w).im_pos,<- h7,g.apply_symm_apply];exact hle1
  ·rw[<- h2 (g.symm w).im y₂ (g.symm w).im_pos h₂,<- h7,g.apply_symm_apply];exact hle2
noncomputable def av (z:H):O:=
 ((z:O)-qI)/((z:O)+qI)
noncomputable def l5 (w:O) (hw:‖w‖ < 1):H:=
 have h0:(1:O)-w≠0:=by
  intro h;rw[<- sub_eq_zero.mp h,norm_one] at hw;exact lt_irrefl 1 hw
 have h1:0 < (qI*(1+w)/(1-w)).im:=by
  have h2:0 < Complex.normSq (1-w):=Complex.normSq_pos.mpr h0
  have h3:(qI*(1+w)/(1-w)).im=
    (1-Complex.normSq w)/Complex.normSq (1-w):=by
   rw[Complex.div_im];simp[qmr0,qmi0,qna];ring
  rw[h3]
  have h4:Complex.normSq w < 1:=by
   rw[<- Complex.sq_norm];nlinarith[norm_nonneg w]
  exact div_pos (by linarith) h2
 ⟨qI*(1+w)/(1-w),h1⟩
lemma gb (z:H):(z:O)+qI≠0:=by
 intro h;have:=qca Complex.im h;simp[qui] at this;linarith[z.im_pos]
lemma gf (z:H):‖av z‖ < 1:=by
 have h0:=gb z
 have h1:Complex.normSq ((z:O)-qI) < Complex.normSq ((z:O)+qI):=by
  simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
   qai0,Complex.I_re,Complex.I_im,qur,qui]
  nlinarith[z.im_pos]
 have h2:0 < Complex.normSq ((z:O)+qI):=Complex.normSq_pos.mpr h0
 have h3:‖av z‖^2 < 1:=by
  rw[av,Complex.sq_norm,Complex.normSq_div];exact (div_lt_one h2).mpr h1
 nlinarith[norm_nonneg (av z)]
lemma mr:av ptI=0:=by
 have h:((ptI:H):O)=qI:=Complex.ext rfl rfl;simp[av,h]
lemma ny (z:H):l5 (av z) (gf z)=z:=by
 apply UpperHalfPlane.ext;change qI*(1+av z)/(1-av z)=(z:O);have h0:=gb z
 have h1:1+av z=2*(z:O)/((z:O)+qI):=by
  rw[av,eq_div_iff h0,add_mul,one_mul,div_mul_cancel₀ _ h0];ring
 have h2:1-av z=2*qI/((z:O)+qI):=by
  rw[av,eq_div_iff h0,sub_mul,one_mul,div_mul_cancel₀ _ h0];ring
 rw[h1,h2,mul_div_assoc',div_div_div_cancel_right₀ h0];have h3:(2:O)*qI≠0:=mul_ne_zero two_ne_zero Complex.I_ne_zero;rw[div_eq_iff h3];ring
lemma m4 (w:O) (hw:‖w‖ < 1):av (l5 w hw)=w:=by
 have h0:(1:O)-w≠0:=by
  intro h;rw[<- sub_eq_zero.mp h,norm_one] at hw;exact lt_irrefl 1 hw
 change (qI*(1+w)/(1-w)-qI)/
   (qI*(1+w)/(1-w)+qI)=w
 have h1:qI*(1+w)/(1-w)-qI=2*qI*w/(1-w):=by
  rw[eq_div_iff h0,sub_mul,div_mul_cancel₀ _ h0];ring
 have h2:qI*(1+w)/(1-w)+qI=2*qI/(1-w):=by
  rw[eq_div_iff h0,add_mul,div_mul_cancel₀ _ h0];ring
 rw[h1,h2,div_div_div_cancel_right₀ h0];have h3:(2:O)*qI≠0:=mul_ne_zero two_ne_zero Complex.I_ne_zero;rw[div_eq_iff h3];ring
lemma l6 (z:H):(av z).re=(z.re^2+z.im^2-1)/(z.re^2+(z.im+1)^2):=by
 rw[av,Complex.div_re]
 simp only [Complex.sub_re,Complex.sub_im,qar0,qai0,
  Complex.I_re,Complex.I_im,qna,qur,qui]
 ring
lemma ee (z:H):(av z).im=-2*z.re/(z.re^2+(z.im+1)^2):=by
 rw[av,Complex.div_im]
 simp only [Complex.sub_re,Complex.sub_im,qar0,qai0,
  Complex.I_re,Complex.I_im,qna,qur,qui]
 ring
lemma ms (z:H):av (ad z)=starRingEnd O (av z):=by
 apply Complex.ext
 ·simp[l6,ad,ft]
 ·simp[ee,ad,ft];ring
lemma c6 (φ:J) (z:H):av (b0 (cos (φ/2)) (sin (φ/2)) (by linarith[sin_sq_add_cos_sq (φ/2)]) z)= Complex.exp ((φ:O)*qI)*av z:=by
 set c:=cos (φ/2);set s:=sin (φ/2);have h0:c^2+s^2=1:=(by linarith[sin_sq_add_cos_sq (φ/2)]);have h1:0 < c*c-s*(-s):=(by nlinarith)
 have h2:((b0 c s h0 z:H):O)=
   ((c:O)*z+s)/(((-s:J):O)*z+c):=cy c s (-s) c h1 z
 have h3:=dl h1 z;have h4:=gb z
 have h5:((c:O)*z+s)/(((-s:J):O)*z+c)-qI=
   ((c:O)+(s:O)*qI)*((z:O)-qI)/(((-s:J):O)*z+c):=by
  rw[eq_div_iff h3,sub_mul,div_mul_cancel₀ _ h3];push_cast;ring_nf;rw[Complex.I_sq];ring
 have h6:((c:O)*z+s)/(((-s:J):O)*z+c)+qI=
   ((c:O)-(s:O)*qI)*((z:O)+qI)/(((-s:J):O)*z+c):=by
  rw[eq_div_iff h3,add_mul,div_mul_cancel₀ _ h3];push_cast;ring_nf;rw[Complex.I_sq];ring
 have h7:((c:O)+(s:O)*qI)/((c:O)-(s:O)*qI)=
   Complex.exp ((φ:O)*qI):=by
  have hp:(c:O)+(s:O)*qI=Complex.exp (((φ/2:J):O)*qI):=by
   rw[Complex.exp_mul_I];simp[c,s]
  have hm:(c:O)-(s:O)*qI=Complex.exp (((-(φ/2):J):O)*qI):=by
   rw[Complex.exp_mul_I];simp[c,s,sub_eq_add_neg]
  rw[hp,hm,<- Complex.exp_sub];congr 1;push_cast;ring
 rw[av,h2,h5,h6,div_div_div_cancel_right₀ h3,mul_div_mul_comm,h7,av]
lemma cc {y:J} (hy:1 < y):av (mkH 0 y (by linarith))=(((y-1)/(y+1):J):O):=by
 apply Complex.ext
 ·rw[l6];simp only [mkH_re,mkH_im,qor0]
  field_simp [(show y+1≠0 by linarith)];ring
 ·rw[ee];simp only [mkH_re,mkH_im,mul_zero,zero_div,qoi0]
noncomputable def a7 (ρ θ:J):H:=
 if h:0 < ρ/\ρ < 1 then
  l5 ((ρ:O)*Complex.exp ((θ:O)*qI)) (by
   rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg h.1.le,
    Complex.norm_exp_ofReal_mul_I,mul_one]
   exact h.2)
 else ptI
lemma bl {ρ θ:J} (h0:0 < ρ) (h1:ρ < 1):av (a7 ρ θ)=(ρ:O)*Complex.exp ((θ:O)*qI):=by
 have h:0 < ρ/\ρ < 1:=⟨h0,h1⟩;simp only [a7,dif_pos h];exact m4 _ _
lemma f9 (ρ θ:J):a7 ρ (θ+2*π)=a7 ρ θ:=by
 unfold a7;split_ifs with h
 ·congr 1
  rw[show ((θ+2*π:J):O)*qI=(θ:O)*qI+2*π*qI
   by push_cast;ring,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
 ·rfl
lemma ev {z₁ z₂:H} (h:av z₁=av z₂):z₁=z₂:=by
 have:=qca (fun u:O => if hu:‖u‖ < 1 then l5 u hu else ptI) h
 simpa[gf,ny] using this
lemma al (g:H ≃ᵢ H) (S:Set H):interior (g '' S)=g '' interior S:=
 (g.toHomeomorph.image_interior S).symm
lemma bt (φ ρ θ:J):b0 (cos (φ/2)) (sin (φ/2)) (by linarith[sin_sq_add_cos_sq (φ/2)]) (a7 ρ θ)=a7 ρ (θ+φ):=by
 by_cases h : 0 < ρ/\ρ < 1
 ·have h1:=c6 φ (a7 ρ θ)
  rw[bl h.1 h.2] at h1
  have h2:av (a7 ρ (θ+φ))=((ρ:O)*Complex.exp (((θ+φ:J):O)*qI)):=
   bl h.1 h.2
  have h0:av (b0 (cos (φ/2)) (sin (φ/2))
    (by linarith[sin_sq_add_cos_sq (φ/2)]) (a7 ρ θ))=
    av (a7 ρ (θ+φ)):=by
   rw[h1,h2,show ((θ+φ:J):O)*qI=(φ:O)*qI+(θ:O)*qI
    by push_cast;ring,Complex.exp_add];ring
  exact ev h0
 ·
  have hr:=de (cos (φ/2)) (sin (φ/2))
   (by linarith[sin_sq_add_cos_sq (φ/2)])
  simp[a7,h,hr]
lemma gc (ρ θ:J):ad (a7 ρ θ)=a7 ρ (-θ):=by
 by_cases h : 0 < ρ/\ρ < 1
 ·
  have h1:av (ad (a7 ρ θ))=starRingEnd O (av (a7 ρ θ)):=
   ms _
  rw[bl h.1 h.2] at h1;have h2:=bl h.1 h.2 (θ:=-θ)
  have h0:starRingEnd O ((ρ:O)*Complex.exp ((θ:O)*qI))=
    (ρ:O)*Complex.exp (((-θ:J):O)*qI):=by
   rw[map_mul,Complex.conj_ofReal,<- Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I]
   congr 1;push_cast;ring
  exact ev (by rw[h1,h0,h2])
 ·have:ad ptI=ptI:=am (by simp[ptI]) (by simp[ptI])
  simp[a7,h,this]
lemma bq {ρ θ ε:J} (h0:0 < ρ) (h1:ρ < 1) (hε:0 < ε) (hρ:ρ < tanh (ε/2)):dist ptI (a7 ρ θ) < ε:=by
 have hc:cosh (dist ptI (a7 ρ θ))=(1+ρ^2)/(1 - ρ^2):=by
  have h2:cosh (dist ptI (a7 ρ θ))=
    ((a7 ρ θ).re^2+(a7 ρ θ).im^2+1)/(2*(a7 ρ θ).im):=by
   rw[an];simp only [ptI,mkH_re,mkH_im,zero_sub,neg_sq];field_simp [(a7 ρ θ).im_pos.ne'];ring
  set z:=a7 ρ θ;set w:=av z
  have h3:Complex.normSq w=ρ^2:=by
   rw[show w=av (a7 ρ θ) from rfl,bl h0 h1,<- Complex.sq_norm,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg h0.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  have h4:Complex.normSq w=(z.re^2+(z.im-1)^2)/(z.re^2+(z.im+1)^2):=by
   rw[show w=av z from rfl];unfold av;rw[Complex.normSq_div]
   simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
    qai0,Complex.I_re,Complex.I_im,qur,qui]
   ring
  have h5:0 < z.re^2+(z.im+1)^2:=by positivity
  have h6:1 - ρ^2=4*z.im/(z.re^2+(z.im+1)^2):=by
   rw[<- h3,h4];field_simp [h5.ne'];ring
  have h7:1+ρ^2=2*(z.re^2+z.im^2+1)/(z.re^2+(z.im+1)^2):=by
   rw[<- h3,h4];field_simp [h5.ne'];ring
  rw[h2,h7,h6,div_div_div_cancel_right₀ h5.ne'];field_simp [z.im_pos.ne'];norm_num
 have h8:cosh ε=(1+tanh (ε/2)^2)/(1-tanh (ε/2)^2):=by
  have h9:0 < cosh (ε/2):=cosh_pos _;rw[tanh_eq_sinh_div_cosh]
  have hf:cosh ε=cosh (ε/2)^2+sinh (ε/2)^2:=by
   have:=Real.cosh_add (ε/2) (ε/2);ring_nf at this ⊢;linarith
  have h1:cosh (ε/2)^2-sinh (ε/2)^2=1:=
   Real.cosh_sq_sub_sinh_sq (ε/2)
  rw[hf];field_simp [h9.ne'];linarith
 have hg:cosh (dist ptI (a7 ρ θ)) < cosh ε:=by
  rw[hc,h8]
  have hh:tanh (ε/2) < 1:=by
   rw[tanh_eq_sinh_div_cosh,div_lt_one (cosh_pos _)];exact Real.sinh_lt_cosh _
  have hj:ρ^2 < tanh (ε/2)^2:=sq_lt_sq' (by linarith) hρ;have hk:0 < 1 - ρ^2:=(by nlinarith);have hl:0 < 1-tanh (ε/2)^2:=(by nlinarith);rw[div_lt_div_iff₀ hk hl];nlinarith
 by_contra hge;push Not at hge
 have hm:|ε|<=|dist ptI (a7 ρ θ)|:=by
  rwa[abs_of_nonneg hε.le,abs_of_nonneg dist_nonneg]
 linarith[Real.cosh_le_cosh.mpr hm]
def ba (S:Set H) (θ₁ θ₂:J):Prop:=
 ∃ r:J,0 < r/\r < 1/\
  ∀ ρ ∈ Ioo 0 r,∀ θ ∈ Ioo θ₁ θ₂,a7 ρ θ ∈ interior S
def bd (S:Set H) (θ₁ θ₂:J):Prop:=
 ∃ r:J,0 < r/\r < 1/\
  ∀ ρ ∈ Ioo 0 r,∀ θ ∈ Ioo θ₁ θ₂,a7 ρ θ ∉ S
lemma dc {ρ θ₁ θ₂:J} (h0:0 < ρ) (h1:ρ < 1):a7 ρ θ₁=a7 ρ θ₂↔∃ k:ℤ,θ₁=θ₂+2*π*k:=by
 constructor
 ·intro h2
  have hc:=qca av h2;rw[bl h0 h1,bl h0 h1] at hc;have h3:(ρ:O)≠0:=(by exact_mod_cast h0.ne');have h4:=mul_left_cancel₀ h3 hc;rw[Complex.exp_eq_exp_iff_exists_int] at h4;obtain ⟨k,hk⟩:=h4
  refine ⟨k,?_⟩
  have:=qca Complex.im hk;simp[mul_assoc,qmi0,qor0,qoi0] at this;linarith
 ·rintro ⟨k,rfl⟩
  unfold a7;split_ifs
  ·congr 1
   rw[show ((θ₂+2*π*k:J):O)*qI=
    (θ₂:O)*qI+k*(2*π*qI) by push_cast;ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  ·rfl
lemma df {S₁ S₂:Set H} {a b c d:J} (h1:ba S₁ a b) (h2:ba S₂ c d) (hd:Disjoint (interior S₁) (interior S₂)):∀ θ ∈ Ioo a b,∀ φ ∈ Ioo c d,∀ k:ℤ,θ≠φ+2*π*k:=by
 intro θ hθ φ hφ k heq;obtain ⟨r1,hr1,hr1_lt,hs1⟩:=h1;obtain ⟨r2,hr2,_,hs2⟩:=h2;set ρ:=min r1 r2/2;have h0:0 < ρ:=(by positivity);have h3:ρ < r1:=(by dsimp[ρ];linarith[qml r1 r2]);have h4:ρ < r2:=(by dsimp[ρ];linarith[qmr r1 r2]);have h5:ρ < 1:=lt_trans h3 hr1_lt;have h6:a7 ρ θ ∈ interior S₁:=hs1 ρ ⟨h0,h3⟩ θ hθ;have h7:a7 ρ φ ∈ interior S₂:=hs2 ρ ⟨h0,h4⟩ φ hφ;have h8:a7 ρ θ=a7 ρ φ:=(dc h0 h5).mpr ⟨k,heq⟩;exact disjoint_left.mp hd h6 (h8.symm ▸ h7)
lemma ji {ι:Type*} (s:Finset ι) (θ α:ι->J) (γ γ_min:J) (hγ_pos:0 < γ) (hγ_min_pos:0 < γ_min) (h2min:γ < 2*γ_min) (hα_ge:∀ i ∈ s,γ_min<=α i) (hsub:∀ i ∈ s,Ioo (θ i) (θ i+α i) ⊆ Ioo 0 γ) (hcover:∀ t ∈ Ioo 0 γ,∃ i ∈ s,t ∈ Icc (θ i) (θ i+α i)) (hdisj:∀ i ∈ s,∀ j ∈ s,i≠j->Disjoint (Ioo (θ i) (θ i+α i)) (Ioo (θ j) (θ j+α j))):∃ i ∈ s,θ i=0/\α i=γ:=by
 have h0:∀ i ∈ s,0<=θ i/\θ i+α i<=γ:=fun i hi => by
  have hl:0<=θ i:=by
   by_contra hj;push Not at hj
   have h3:θ i < min 0 (θ i+α i):=lt_min hj (by linarith[hα_ge i hi]);set t:=(θ i+min 0 (θ i+α i))/2;have h4:θ i < t:=(by dsimp[t];linarith[h3]);have h5:t < θ i+α i:=(by dsimp[t];linarith[h3,qmr 0 (θ i+α i)]);have h6:t < 0:=(by dsimp[t];linarith[h3,qml 0 (θ i+α i)]);exact absurd (hsub i hi ⟨h4,h5⟩).1 (not_lt.mpr h6.le)
  have hr:θ i+α i<=γ:=by
   by_contra hgt;push Not at hgt
   have h7:max γ (θ i) < θ i+α i:=max_lt hgt (by linarith[hα_ge i hi]);set t:=(max γ (θ i)+(θ i+α i))/2;have h4:θ i < t:=(by dsimp[t];linarith[le_max_right γ (θ i),h7]);have h5:t < θ i+α i:=(by dsimp[t];linarith[h7]);have h8:γ < t:=(by dsimp[t];linarith[le_max_left γ (θ i),h7]);exact absurd (hsub i hi ⟨h4,h5⟩).2 (not_lt.mpr h8.le)
  exact ⟨hl,hr⟩
 have h9:∀ x ∈ Ico 0 γ,∃ i ∈ s,θ i<=x/\x < θ i+α i:=by
  intro x hx
  have hf:∀ n:ℕ,∃ i ∈ s,x+(γ - x)/(n+2:J) ∈ Icc (θ i) (θ i+α i):=fun n =>
   hcover _ ⟨by linarith[hx.1,div_pos (sub_pos.mpr hx.2) (by positivity:(0:J) < n+2)],
    by
     have h1:(γ - x)/(n+2:J) < γ - x:=
      div_lt_self (sub_pos.mpr hx.2) (by linarith[Nat.cast_nonneg (α:=J) n])
     linarith⟩
  choose f hf_mem hf_in using hf
  let fSub:ℕ->{i // i ∈ s}:=fun n => ⟨f n,hf_mem n⟩
  obtain ⟨⟨i,hi_s⟩,hi_inf⟩:=Finite.exists_infinite_fiber fSub;have hg:(fSub ⁻¹' {⟨i,hi_s⟩}).Infinite:=Set.infinite_coe_iff.mp hi_inf
  refine ⟨i,hi_s,?_,?_⟩
  ·by_contra hgt;push Not at hgt
   obtain ⟨N,hN⟩:=exists_nat_gt ((γ - x)/(θ i-x));obtain ⟨n,hn_mem,hn_gt⟩:=hg.exists_gt N;have hh:0 < θ i-x:=(by linarith)
   have hj:(γ - x)/(n+2:J) < θ i-x:=by
    rw[div_lt_iff₀ (by positivity:(0:J) < n+2)];have h1:=(div_lt_iff₀ hh).mp hN;have h2:(N:J) < (n:J):=(by exact_mod_cast hn_gt);nlinarith
   have hk:f n=i:=by
    have:fSub n=⟨i,hi_s⟩:=Set.mem_preimage.mp hn_mem;exact qca Subtype.val this
   have hn:=hf_in n;rw[hk] at hn;linarith[hn.1]
  ·obtain ⟨n,hn_mem⟩:=hg.nonempty
   have hk:f n=i:=by
    have:fSub n=⟨i,hi_s⟩:=Set.mem_preimage.mp hn_mem;exact qca Subtype.val this
   have hn:=hf_in n;rw[hk] at hn
   have hh:0 < (γ - x)/(n+2:J):=
    div_pos (sub_pos.mpr hx.2) (by positivity)
   linarith[hn.2]
 obtain ⟨i₁,hi₁,hθ₁_le,hθ₁_gt⟩:=h9 0 ⟨le_rfl,hγ_pos⟩;have hθ₁:θ i₁=0:=le_antisymm hθ₁_le (h0 i₁ hi₁).1;have hα₁_le:α i₁<=γ:=(by linarith[(h0 i₁ hi₁).2])
 by_cases hfull : α i₁=γ
 ·exact ⟨i₁,hi₁,hθ₁,hfull⟩
 ·exfalso
  have ho:α i₁ < γ:=lt_of_le_of_ne hα₁_le hfull;obtain ⟨i₂,hi₂,hθ₂_le,hθ₂_gt⟩:=h9 (α i₁) ⟨by linarith[hα_ge i₁ hi₁],ho⟩
  have j5:i₁≠i₂:=fun he => by subst he;linarith
  have hθ₂_ge:α i₁<=θ i₂:=by
   by_contra hj;push Not at hj
   have hm:max 0 (θ i₂) < α i₁:=max_lt (by linarith[hα_ge i₁ hi₁]) hj;set t:=(max 0 (θ i₂)+α i₁)/2;have u0:max 0 (θ i₂) < t:=(by dsimp[t];linarith[hm]);have u1:t < α i₁:=(by dsimp[t];linarith[hm])
   have h4:t ∈ Ioo (θ i₁) (θ i₁+α i₁):=
    ⟨by linarith[hθ₁,le_max_left 0 (θ i₂),u0],by linarith[hθ₁,u1]⟩
   have h5:t ∈ Ioo (θ i₂) (θ i₂+α i₂):=
    ⟨by linarith[le_max_right 0 (θ i₂),u0],by linarith[hα_ge i₂ hi₂,u1]⟩
   exact disjoint_left.mp (hdisj i₁ hi₁ i₂ hi₂ j5) h4 h5
  linarith[hα_ge i₁ hi₁,hα_ge i₂ hi₂,(h0 i₂ hi₂).2]
def ao (S:Set H) (p:H) (α:J):Prop:=
 ∃ M:H ≃ᵢ H,M p=ptI/\
  ba (M '' S) 0 α/\bd (M '' S) α (2*π)
lemma f0 {S:Set H} {p:H} {α:J} (hc:ao S p α) (M':H ≃ᵢ H) (hM':M' p=ptI):∃ θ₀:J,ba (M' '' S) θ₀ (θ₀+α)/\bd (M' '' S) (θ₀+α) (θ₀+2*π):=by
 obtain ⟨M,hMp,⟨r1,hr1,hr1_lt,hcov⟩,⟨r2,hr2,hr2_lt,hav⟩⟩:=hc;let h:H ≃ᵢ H:=M.symm.trans M'
 have h0:h ptI=ptI:=by
  change M' (M.symm ptI)=ptI;have:M.symm ptI=p:=M.symm_apply_eq.mpr hMp.symm;rw[this,hM']
 have h3:∃ φ:J,
   (∀ z,h z=b0 (cos (φ/2)) (sin (φ/2))
    (by linarith[sin_sq_add_cos_sq (φ/2)]) z)\/
   (∀ z,h z=b0 (cos (φ/2)) (sin (φ/2))
    (by linarith[sin_sq_add_cos_sq (φ/2)]) (ad z)):=by
  set q:H:=h (mkH 0 2 (by norm_num))
  have hd:dist ptI q=log 2:=by
   have:=h.dist_eq ptI (mkH 0 2 (by norm_num))
   rw[h0,show ptI=mkH 0 1 one_pos from rfl,
    ce one_pos (by norm_num:(0:J) < 2),div_one,
    abs_of_pos (Real.log_pos (by norm_num:(1:J) < 2))] at this
   exact this
  have h4:‖av q‖=1/3:=by
   have h5:cosh (dist ptI q)=5/4:=by
    rw[hd,cosh_eq,qel (by norm_num),Real.exp_neg,qel (by norm_num)];norm_num
   have h6:(q.re^2+q.im^2+1)/(2*q.im)=5/4:=by
    rw[<- h5,an];simp only [ptI,mkH_re,mkH_im,zero_sub,neg_sq];field_simp [q.im_pos.ne'];ring
   have h7:‖av q‖^2=(1/3:J)^2:=by
    rw[av,Complex.sq_norm,Complex.normSq_div]
    simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
     qai0,Complex.I_re,Complex.I_im,qur,qui]
    have h8:0 < q.re^2+(q.im+1)^2:=(by positivity);field_simp [q.im_pos.ne'] at h6;field_simp [h8.ne'];nlinarith
   nlinarith[norm_nonneg (av q)]
  set φ:=Complex.arg (av q)
  have h9:av q=(((1/3:J):O))*Complex.exp ((φ:O)*qI):=by
   have:=Complex.norm_mul_exp_arg_mul_I (av q);rw[h4] at this;exact this.symm
  let R:=b0 (cos (φ/2)) (sin (φ/2))
   (by linarith[sin_sq_add_cos_sq (φ/2)])
  have hf:R ptI=ptI:=de _ _ _
  have hg:R (mkH 0 2 (by norm_num))=q:=by
   have h1:=c6 φ (mkH 0 2 (by norm_num));rw[cc (by norm_num:(1:J) < 2)] at h1;have h2:(((2-1:J)/(2+1):J):O)=((1/3:J):O):=(by norm_num)
   have hh:av (R (mkH 0 2 (by norm_num)))=
     ((1/3:J):O)*Complex.exp ((φ:O)*qI):=by
    rw[show R (mkH 0 2 (by norm_num))=_ from rfl,h1,h2,mul_comm]
   exact ev (hh.trans h9.symm)
  let k:H ≃ᵢ H:=h.trans R.symm
  have hj:k ptI=ptI:=by
   change R.symm (h ptI)=ptI;rw[h0];exact R.symm_apply_eq.mpr hf.symm
  have hk:k (mkH 0 2 (by norm_num))=mkH 0 2 (by norm_num):=by
   change R.symm q=_;rw[<- hg,R.symm_apply_apply]
  rcases d8 k 2 (by norm_num) hj hk with hid | hrefl
  ·refine ⟨φ,Or.inl fun z => ?_⟩
   have:=congrFun (qca DFunLike.coe hid) z;change R.symm (h z)=z at this;have:=qca R this;rw[R.apply_symm_apply] at this;exact this
  ·refine ⟨φ,Or.inr fun z => ?_⟩
   have:=congrFun (qca DFunLike.coe hrefl) z;change R.symm (h z)=ad z at this;have:=qca R this;rw[R.apply_symm_apply] at this;exact this
 have hl:∀ z,z ∈ M' '' S↔h.symm z ∈ M '' S:=fun z => by
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact ⟨x,hx,by change M x=M (M'.symm (M' x));rw[M'.symm_apply_apply]⟩
  ·rintro ⟨x,hx,hxe⟩
   refine ⟨x,hx,?_⟩
   have:=qca h hxe;change M' (M.symm (M x))=h (h.symm z) at this;rwa[M.symm_apply_apply,h.apply_symm_apply] at this
 have hm:∀ z,z ∈ interior (M' '' S)↔h.symm z ∈ interior (M '' S):=fun z => by
  have hn:M' '' S=h '' (M '' S):=by
   ext w;rw[hl];constructor
   ·intro hw;exact ⟨h.symm w,hw,h.apply_symm_apply w⟩
   ·rintro ⟨u,hu,rfl⟩;simpa using hu
  rw[hn,al];constructor
  ·rintro ⟨u,hu,rfl⟩;simpa using hu
  ·intro hz;exact ⟨h.symm z,hz,h.apply_symm_apply z⟩
 obtain ⟨φ,hcase | hcase⟩:=h3
 ·refine ⟨φ,⟨r1,hr1,hr1_lt,fun ρ hρ θ hθ => ?_⟩,⟨r2,hr2,hr2_lt,fun ρ hρ θ hθ => ?_⟩⟩
  ·rw[hm]
   have ho:h.symm (a7 ρ θ)=a7 ρ (θ - φ):=by
    apply h.injective;rw[h.apply_symm_apply,hcase,bt];congr 1;ring
   rw[ho];exact hcov ρ hρ (θ - φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩
  ·rw[hl]
   have ho:h.symm (a7 ρ θ)=a7 ρ (θ - φ):=by
    apply h.injective;rw[h.apply_symm_apply,hcase,bt];congr 1;ring
   rw[ho];exact hav ρ hρ (θ - φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩
 ·refine ⟨φ - α,⟨r1,hr1,hr1_lt,fun ρ hρ θ hθ => ?_⟩,⟨r2,hr2,hr2_lt,fun ρ hρ θ hθ => ?_⟩⟩
  ·rw[hm]
   have ho:h.symm (a7 ρ θ)=a7 ρ (φ - θ):=by
    apply h.injective;rw[h.apply_symm_apply,hcase,gc,bt];congr 1;ring
   rw[ho];exact hcov ρ hρ (φ - θ) ⟨by linarith[hθ.2],by linarith[hθ.1]⟩
  ·rw[hl]
   have ho:h.symm (a7 ρ θ)=a7 ρ (φ - θ+2*π):=by
    rw[f9];apply h.injective;rw[h.apply_symm_apply,hcase,gc,bt];congr 1;ring
   rw[ho];exact hav ρ hρ (φ - θ+2*π) ⟨by linarith[hθ.2],by linarith[hθ.1]⟩
theorem kn {n:ℕ} {v:Fin n->H} {P:Set H} {T:Set (Set H)} {p:H} {M:H ≃ᵢ H} {γ γ_min:J} {α:Fin n->J} (hP_closed:IsClosed P) (hP_cover:⋃₀ T=Set.univ) (hT_tiles:∀ Q ∈ T,∃ g:H ≃ᵢ H,Q=g '' P) (hT_disj:∀ A ∈ T,∀ B ∈ T,A≠B->Disjoint (interior A) (interior B)) (hT_lf:∀ K:Set H,IsCompact K->{Q ∈ T | (Q∩K).Nonempty}.Finite) (hP_mem:P ∈ T) (hM_p:M p=ptI) (hP_cov:ba (M '' P) γ (2*π)) (hP_av:bd (M '' P) 0 γ) (hγ_pos:0 < γ) (hγ_min_pos:0 < γ_min) (h2min:γ < 2*γ_min) (hγ_lt_pi:γ < π) (hα_ge:∀ i:Fin n,γ_min<=α i) (pd:∀ i:Fin n,α i < 2*π) (hP_bdy:∀ q ∈ P,q ∈ interior P\/ao P q π\/∃ i:Fin n,q=v i/\ao P q (α i)):∃ (Q:Set H) (g:H ≃ᵢ H) (i:Fin n),Q ∈ T/\Q≠P/\Q=g '' P/\g (v i)=p/\α i=γ/\ba (M '' Q) 0 γ/\bd (M '' Q) γ (2*π):=by
 let K:Set H:=Metric.closedBall p 1
 have h0:{Q ∈ T | (Q∩K).Nonempty}.Finite:=hT_lf K (isCompact_closedBall p 1)
 let Fset:Set (Set H):={Q ∈ T | Q≠P/\p ∈ Q}
 have h3:Fset ⊆ {Q ∈ T | (Q∩K).Nonempty}:=fun Q ⟨hQT,_,v8⟩ =>
  ⟨hQT,p,v8,Metric.mem_closedBall_self zero_le_one⟩
 have h4:Fset.Finite:=h0.subset h3;let F:Finset (Set H):=h4.toFinset
 have h5:{Q ∈ T | (Q∩K).Nonempty/\Q≠P/\p ∉ Q}.Finite:=
  h0.subset fun Q h => ⟨h.1,h.2.1⟩
 let Afin:Finset (Set H):=h5.toFinset
 have h6:∀ Q ∈ T,IsClosed Q:=fun Q hQ => by
  obtain ⟨g,rfl⟩:=hT_tiles Q hQ;exact g.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp hP_closed
 have h7:∃ ε:J,0 < ε/\ε<=1/\∀ Q ∈ Afin,Disjoint (ball p ε) Q:=by
  have h1:∀ Q ∈ Afin,∃ ε > 0,Disjoint (ball p ε) Q:=fun Q hQ => by
   have hm:Q ∈ {Q ∈ T | (Q∩K).Nonempty/\Q≠P/\p ∉ Q}:=h5.mem_toFinset.mp hQ
   have h8:IsOpen Qᶜ:=(h6 Q hm.1).isOpen_compl;obtain ⟨ε,hε,um⟩:=isOpen_iff.mp h8 p hm.2.2.2
   exact ⟨ε,hε,disjoint_left.mpr fun x hx hxQ => um hx hxQ⟩
  choose f hf_pos hf_disj using h1
  by_cases hne : Afin.Nonempty
  ·let ε:=min 1 (Afin.inf' hne fun Q => if h:Q ∈ Afin then f Q h else 1)
   refine ⟨ε,lt_min one_pos ((Finset.lt_inf'_iff hne).mpr fun Q hQ => by
    rw[dif_pos hQ];exact hf_pos Q hQ),qml _ _,fun Q hQ => ?_⟩
   have h9:ε<=f Q hQ:=by
    calc ε<=Afin.inf' hne (fun Q => if h:Q ∈ Afin then f Q h else 1):=qmr _ _
         _<=(if h:Q ∈ Afin then f Q h else 1):=Finset.inf'_le _ hQ
         _=f Q hQ:=dif_pos hQ
   exact (hf_disj Q hQ).mono_left (ball_subset_ball h9)
  ·exact ⟨1,one_pos,le_rfl,fun Q hQ => absurd ⟨Q,hQ⟩ hne⟩
 obtain ⟨ε,hε_pos,hε_le,hε_disj⟩:=h7
 have hf:∀ Q ∈ F,∃ (g:H ≃ᵢ H) (i:Fin n) (θ:J),
   Q=g '' P/\g (v i)=p/\
   ba (M '' Q) θ (θ+α i)/\
   bd (M '' Q) (θ+α i) (θ+2*π)/\
   Ioo θ (θ+α i) ⊆ Ioo 0 γ:=by
  intro Q hQ;have hh:Q ∈ Fset:=h4.mem_toFinset.mp hQ;obtain ⟨g,hg⟩:=hT_tiles Q hh.1;have hj:p ∈ g '' P:=hg ▸ hh.2.2;obtain ⟨q,hqP,hgq⟩:=hj
  have hk:Disjoint (interior (M '' P)) (interior (M '' Q)):=by
   have hd:=hT_disj P hP_mem Q hh.1 hh.2.1.symm;rw[al,al];exact Set.disjoint_image_of_injective M.injective hd
  have hl:∀ {α':J},ao Q p α'->π<=α'->False:=fun {α'} hc hpi => by
   obtain ⟨θ₀,hcov,_⟩:=f0 hc M hM_p;have hn:=df hP_cov hcov hk;let k:ℤ:=-⌊θ₀/(2*π)⌋;set φ:=θ₀+2*π*k
   have ho:0<=φ:=by
    have:=Int.floor_le (θ₀/(2*π));have j5:(0:J) < 2*π:=(by positivity);dsimp[φ,k];have:=(le_div_iff₀ j5).mp this;push_cast;linarith
   have u0:φ < 2*π:=by
    have:=Int.lt_floor_add_one (θ₀/(2*π));have j5:(0:J) < 2*π:=(by positivity);dsimp[φ,k];have:=(div_lt_iff₀ j5).mp this;push_cast;linarith
   by_cases hcase : φ+α'<=γ
   ·exfalso;linarith
   ·have u1:γ < φ+α':=lt_of_not_ge hcase
    have hm:max γ φ < min (2*π) (φ+α'):=
     lt_min (max_lt (by linarith) u0) (max_lt u1 (by linarith[pi_pos]))
    set t:=(max γ φ+min (2*π) (φ+α'))/2;have u2:max γ φ < t:=(by dsimp[t];linarith[hm]);have u3:t < min (2*π) (φ+α'):=(by dsimp[t];linarith[hm])
    have u4:t ∈ Ioo γ (2*π):=
     ⟨lt_of_le_of_lt (le_max_left γ φ) u2,lt_of_lt_of_le u3 (qml _ _)⟩
    have u5:t-2*π*k ∈ Ioo θ₀ (θ₀+α'):=
     ⟨by
     have:=lt_of_le_of_lt (le_max_right γ φ) u2;dsimp[φ] at this;linarith,
      by have:=lt_of_lt_of_le u3 (qmr _ _);dsimp[φ] at this;linarith⟩
    exact hn t u4 (t-2*π*k) u5 k (by ring)
  have u6:∀ {q:H} {α':J},g q=p->ao P q α'->ao Q p α':=by
   intro q α' hgq ⟨N,hNq,hcov,hav⟩
   refine ⟨g.symm.trans N,by change N (g.symm p)=ptI;rw[<- hgq,g.symm_apply_apply,hNq],?_,?_⟩
   ·
    have u7:(g.symm.trans N) '' Q=N '' P:=by
     rw[hg];ext z;simp[mem_image]
    rwa[u7]
   ·
    have u7:(g.symm.trans N) '' Q=N '' P:=by
     rw[hg];ext z;simp[mem_image]
    rwa[u7]
  rcases hP_bdy q hqP with hint | hside | ⟨i,hqv,hvc⟩
  ·exfalso
   have u8:p ∈ interior Q:=by
    rw[hg,al];exact ⟨q,hint,hgq⟩
   have h8:IsOpen (M '' interior Q):=M.toHomeomorph.isOpenMap _ isOpen_interior;obtain ⟨r,hr,um⟩:=isOpen_iff.mp h8 ptI (by exact ⟨p,u8,hM_p⟩);obtain ⟨rp,hrp,hrp_lt,hcovP⟩:=hP_cov;set ρ:=min (min r rp) (tanh (r/2))/2
   have u9:0 < tanh (r/2):=by
    rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
   have ua:0 < ρ:=(by positivity);have ub:ρ < rp:=(by dsimp[ρ];linarith[qml (min r rp) (tanh (r/2)),qmr r rp]);have uc:ρ < 1:=lt_trans ub hrp_lt;have ud:ρ < tanh (r/2):=(by dsimp[ρ];linarith[qmr (min r rp) (tanh (r/2))])
   have ue:a7 ρ ((γ+2*π)/2) ∈ interior (M '' P):=
    hcovP ρ ⟨ua,ub⟩ _ ⟨by linarith,by linarith⟩
   have uf:a7 ρ ((γ+2*π)/2) ∈ interior (M '' Q):=by
    have hd:dist (a7 ρ ((γ+2*π)/2)) ptI < r:=by
     rw[dist_comm];exact bq ua uc hr ud
    have ug:=um hd;rw[al];exact ug
   exact disjoint_left.mp hk ue uf
  ·exfalso;exact hl (u6 hgq hside) le_rfl
  ·subst hqv
   have uh:=u6 hgq hvc;obtain ⟨θ₀,hcov,hav⟩:=f0 uh M hM_p;have hn:=df hP_cov hcov hk;let k:ℤ:=-⌊θ₀/(2*π)⌋;set θ:=θ₀+2*π*k
   have ui:0<=θ:=by
    have j5:(0:J) < 2*π:=(by positivity);have:=(le_div_iff₀ j5).mp (Int.floor_le (θ₀/(2*π)));dsimp[θ,k];push_cast;linarith
   have uj:θ < 2*π:=by
    have j5:(0:J) < 2*π:=(by positivity);have:=(div_lt_iff₀ j5).mp (Int.lt_floor_add_one (θ₀/(2*π)));dsimp[θ,k];push_cast;linarith
   have uk:ba (M '' Q) θ (θ+α i):=by
    obtain ⟨r,hr,hr_lt,hs⟩:=hcov
    refine ⟨r,hr,hr_lt,fun ρ hρ t ht => ?_⟩
    have u7:=(dc hρ.1 (lt_trans hρ.2 hr_lt)).mpr ⟨k,show t=(t-2*π*k)+2*π*k by ring⟩
    rw[u7];exact hs ρ hρ (t-2*π*k) ⟨by dsimp[θ] at ht;linarith[ht.1],by dsimp[θ] at ht;linarith[ht.2]⟩
   have ul:bd (M '' Q) (θ+α i) (θ+2*π):=by
    obtain ⟨r,hr,hr_lt,hs⟩:=hav
    refine ⟨r,hr,hr_lt,fun ρ hρ t ht => ?_⟩
    have u7:=(dc hρ.1 (lt_trans hρ.2 hr_lt)).mpr ⟨k,show t=(t-2*π*k)+2*π*k by ring⟩
    rw[u7];exact hs ρ hρ (t-2*π*k) ⟨by dsimp[θ] at ht;linarith[ht.1],by dsimp[θ] at ht;linarith[ht.2]⟩
   have um:Ioo θ (θ+α i) ⊆ Ioo 0 γ:=by
    intro t ht
    refine ⟨by linarith[ui,ht.1],?_⟩
    by_contra hge;push Not at hge
    by_cases hlt2p : t < 2*π
    ·by_cases heqg : t=γ
     ·
       set t':=(t+min (2*π) (θ+α i))/2
       have hm:t < min (2*π) (θ+α i):=lt_min hlt2p ht.2;have un:t < t':=(by dsimp[t'];linarith[hm]);have uo:t' < min (2*π) (θ+α i):=(by dsimp[t'];linarith[hm])
       exact hn t'
         ⟨by linarith[heqg,un],lt_of_lt_of_le uo (qml _ _)⟩
         (t'-2*π*k)
         ⟨by
         have:=lt_trans ht.1 un;dsimp[θ] at this;linarith,
          by have:=lt_of_lt_of_le uo (qmr _ _);dsimp[θ] at this;linarith⟩
         k (by ring)
     ·
      exact hn t ⟨lt_of_le_of_ne hge (Ne.symm heqg),hlt2p⟩
         (t-2*π*k)
         ⟨by
         have:=ht.1;dsimp[θ] at this;linarith,
          by have:=ht.2;dsimp[θ] at this;linarith⟩
         k (by ring)
    ·push Not at hlt2p
     have up:2*π < θ+α i:=lt_of_le_of_lt hlt2p ht.2;have h2:max γ θ < 2*π:=max_lt (by linarith[hγ_lt_pi]) uj;set s':=(max γ θ+2*π)/2;have uq:max γ θ < s':=(by dsimp[s'];linarith[h2]);have ur:s' < 2*π:=(by dsimp[s'];linarith[h2])
     exact hn s'
       ⟨lt_of_le_of_lt (le_max_left γ θ) uq,ur⟩
       (s'-2*π*k)
       ⟨by
       have:=lt_of_le_of_lt (le_max_right γ θ) uq;dsimp[θ] at this;linarith,
        by have:=lt_trans ur up;dsimp[θ] at this;linarith⟩
       k (by ring)
   exact ⟨g,i,θ,hg,hgq,uk,ul,um⟩
 choose gQ iQ θQ hQ_eq hgQ_p hQ_cov hQ_av hQ_sub using hf
 let radQ:(Q:Set H)->Q ∈ F->J:=fun Q hQ =>
  min (Classical.choose (hQ_cov Q hQ)) (Classical.choose (hQ_av Q hQ))
 have us:∀ Q (hQ:Q ∈ F),0 < radQ Q hQ:=fun Q hQ =>
  lt_min (Classical.choose_spec (hQ_cov Q hQ)).1 (Classical.choose_spec (hQ_av Q hQ)).1
 have ut:∃ r:J,0 < r/\r < 1/\r < tanh (ε/2)/\
   r<=Classical.choose hP_av/\
   (∀ Q (hQ:Q ∈ F),r<=radQ Q hQ):=by
  have uu:0 < tanh (ε/2):=by
   rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
  set r0:=min (min (1:J) (tanh (ε/2))) (Classical.choose hP_av);have uv:0 < r0:=lt_min (lt_min one_pos uu) (Classical.choose_spec hP_av).1
  by_cases hne : F.Nonempty
  ·let r:=min r0 (F.inf' hne fun Q => if h:Q ∈ F then radQ Q h else 1)/2
   have uw:0 < r:=div_pos (lt_min uv ((Finset.lt_inf'_iff hne).mpr fun Q hQ => by
    rw[dif_pos hQ];exact us Q hQ)) two_pos
   have ux:r < r0:=by
    have h9:=qml r0 (F.inf' hne fun Q => if h:Q ∈ F then radQ Q h else 1)
    dsimp[r];linarith
   refine ⟨r,uw,?_,?_,?_,fun Q hQ => ?_⟩
   ·exact lt_of_lt_of_le ux ((qml _ _).trans (qml _ _))
   ·exact lt_of_lt_of_le ux ((qml _ _).trans (qmr _ _))
   ·exact le_of_lt (lt_of_lt_of_le ux (qmr _ _))
   ·have h9:=qmr r0 (F.inf' hne fun Q => if h:Q ∈ F then radQ Q h else 1)
    have uy:=Finset.inf'_le (f:=fun Q => if h:Q ∈ F then radQ Q h else 1) hQ
    rw[dif_pos hQ] at uy
    have uz:0 < F.inf' hne (fun Q => if h:Q ∈ F then radQ Q h else 1):=
     (Finset.lt_inf'_iff hne).mpr fun Q' hQ' => by rw[dif_pos hQ'];exact us Q' hQ'
    dsimp[r];linarith
  ·refine ⟨r0/2,div_pos uv two_pos,?_,?_,?_,fun Q hQ => absurd ⟨Q,hQ⟩ hne⟩
   ·have v0:r0/2 < r0:=by linarith
    exact lt_of_lt_of_le v0 ((qml _ _).trans (qml _ _))
   ·have v0:r0/2 < r0:=by linarith
    exact lt_of_lt_of_le v0 ((qml _ _).trans (qmr _ _))
   ·have v0:r0/2 < r0:=by linarith
    exact le_of_lt (lt_of_lt_of_le v0 (qmr _ _))
 obtain ⟨r,uv,hr1,hr_th,hr_P,hr_Q⟩:=ut
 have v1:∀ t ∈ Ioo 0 γ,∃ q:{Q // Q ∈ F},
   t ∈ Icc (θQ q.1 q.2) (θQ q.1 q.2+α (iQ q.1 q.2)):=by
  intro t ht;set ρ:=r/2;have ua:0 < ρ:=div_pos uv two_pos;have uc:ρ < 1:=(by dsimp[ρ];linarith[hr1]);set x:=M.symm (a7 ρ t)
  have v2:x ∈ ball p ε:=by
   rw[mem_ball,<- M.dist_eq,M.apply_symm_apply,hM_p,dist_comm];exact bq ua uc hε_pos (by dsimp[ρ];linarith[hr_th])
  have v3:x ∉ P:=by
   intro v4;exact (Classical.choose_spec hP_av).2.2 ρ ⟨ua,by dsimp[ρ];linarith[hr_P]⟩ t ht ⟨x,v4,M.apply_symm_apply _⟩
  have v5:x ∈ ⋃₀ T:=hP_cover.symm ▸ mem_univ x;obtain ⟨Q,hQT,hxQ⟩:=v5
  have v6:Q≠P:=fun he => v3 (he ▸ hxQ)
  have v7:(Q∩K).Nonempty:=⟨x,hxQ,Metric.ball_subset_closedBall (ball_subset_ball hε_le v2)⟩
  have v8:p ∈ Q:=by
   by_contra hnp
   have v9:Q ∈ Afin:=h5.mem_toFinset.mpr ⟨hQT,v7,v6,hnp⟩;exact disjoint_left.mp (hε_disj Q v9) v2 hxQ
  have va:Q ∈ F:=h4.mem_toFinset.mpr ⟨hQT,v6,v8⟩
  refine ⟨⟨Q,va⟩,?_⟩
  by_contra hnot
  have vb:=hQ_sub Q va
  have vc:θQ Q va+α (iQ Q va)<=γ:=by
   by_contra u1;push Not at u1
   have vd:max γ (θQ Q va) < θQ Q va+α (iQ Q va):=
    max_lt u1 (by linarith[hα_ge (iQ Q va)])
   set s:=(max γ (θQ Q va)+(θQ Q va+α (iQ Q va)))/2;have uq:max γ (θQ Q va) < s:=(by dsimp[s];linarith[vd]);have ur:s < θQ Q va+α (iQ Q va):=(by dsimp[s];linarith[vd]);have:=vb ⟨lt_of_le_of_lt (le_max_right _ _) uq,ur⟩;linarith[this.2,le_max_left γ (θQ Q va),uq]
  have ve:=(Classical.choose_spec (hQ_av Q va)).2.2
  have vf:ρ < Classical.choose (hQ_av Q va):=by
   have vg:=hr_Q Q va;have vh:radQ Q va<=Classical.choose (hQ_av Q va):=qmr _ _;dsimp[ρ];linarith
  have vi:¬ (θQ Q va<=t/\t<=θQ Q va+α (iQ Q va)):=hnot
  rcases not_and_or.mp vi with hlt | u1
  ·have vj:t < θQ Q va:=lt_of_not_ge hlt
   have vk:t+2*π ∈ Ioo (θQ Q va+α (iQ Q va)) (θQ Q va+2*π):=
    ⟨by linarith[vc,hγ_lt_pi,ht.1],by linarith[vj]⟩
   have:=ve ρ ⟨ua,vf⟩ (t+2*π) vk;rw[f9] at this;exact this ⟨x,hxQ,M.apply_symm_apply _⟩
  ·have vl:θQ Q va+α (iQ Q va) < t:=lt_of_not_ge u1
   have ui:0<=θQ Q va:=by
    by_contra hlt0;push Not at hlt0
    have vm:θQ Q va < min 0 (θQ Q va+α (iQ Q va)):=
     lt_min hlt0 (by linarith[hα_ge (iQ Q va)])
    set s:=(θQ Q va+min 0 (θQ Q va+α (iQ Q va)))/2;have uq:θQ Q va < s:=(by dsimp[s];linarith[vm]);have ur:s < min 0 (θQ Q va+α (iQ Q va)):=(by dsimp[s];linarith[vm]);have:=vb ⟨uq,lt_of_lt_of_le ur (qmr _ _)⟩;linarith[this.1,lt_of_lt_of_le ur (qml _ _)]
   have vk:t ∈ Ioo (θQ Q va+α (iQ Q va)) (θQ Q va+2*π):=
    ⟨vl,by linarith[ht.2,hγ_lt_pi,ui]⟩
   exact ve ρ ⟨ua,vf⟩ t vk ⟨x,hxQ,M.apply_symm_apply _⟩
 have vn:∀ q₁ ∈ F.attach,∀ q₂ ∈ F.attach,q₁≠q₂->
   Disjoint (Ioo (θQ q₁.1 q₁.2) (θQ q₁.1 q₁.2+α (iQ q₁.1 q₁.2)))
          (Ioo (θQ q₂.1 q₂.2) (θQ q₂.1 q₂.2+α (iQ q₂.1 q₂.2))):=by
  intro q₁ _ q₂ _ hne
  have vo:q₁.1≠q₂.1:=fun h => hne (Subtype.ext h)
  have hd:=hT_disj q₁.1 (h4.mem_toFinset.mp q₁.2).1 q₂.1 (h4.mem_toFinset.mp q₂.2).1 vo
  have vp:Disjoint (interior (M '' q₁.1)) (interior (M '' q₂.1)):=by
   rw[al,al];exact Set.disjoint_image_of_injective M.injective hd
  refine disjoint_left.mpr fun t ht1 ht2 => ?_
  exact df (hQ_cov q₁.1 q₁.2) (hQ_cov q₂.1 q₂.2) vp t ht1 t ht2 0 (by ring)
 obtain ⟨⟨Q,va⟩,_,hθ0,hα_eq⟩:=ji F.attach
  (fun q => θQ q.1 q.2) (fun q => α (iQ q.1 q.2)) γ γ_min
  hγ_pos hγ_min_pos h2min
  (fun q _ => hα_ge (iQ q.1 q.2))
  (fun q _ => hQ_sub q.1 q.2)
  (fun t ht => by obtain ⟨q,hq⟩:=v1 t ht;exact ⟨q,Finset.mem_attach _ _,hq⟩)
  vn
 have hh:=h4.mem_toFinset.mp va
 refine ⟨Q,gQ Q va,iQ Q va,hh.1,hh.2.1,hQ_eq Q va,hgQ_p Q va,hα_eq,?_,?_⟩
 ·simpa[hθ0,hα_eq] using hQ_cov Q va
 ·simpa[hθ0,hα_eq] using hQ_av Q va
structure a3 where
 α:J
 γ:J
 hα:0 < α
 hγ:0 < γ
 hsum:α+γ < π/2
namespace a3
variable (t:a3)
lemma pd:t.α < π/2:=by linarith[t.hγ,t.hsum]
lemma pe:t.γ < π/2:=by linarith[t.hα,t.hsum]
lemma pt:0 < sin t.α:=qsp t.hα (by linarith[t.pd,pi_pos])
lemma oy:0 < cos t.α:=Real.cos_pos_of_mem_Ioo ⟨by linarith[t.hα,pi_pos],t.pd⟩
lemma pv:0 < sin t.γ:=qsp t.hγ (by linarith[t.pe,pi_pos])
lemma oz:0 < cos t.γ:=Real.cos_pos_of_mem_Ioo ⟨by linarith[t.hγ,pi_pos],t.pe⟩
lemma pu:sin t.γ < cos t.α:=by
 rw[<- qps t.α];exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith[t.hγ,pi_pos]) (by linarith[t.hα]) (by linarith[t.hsum])
lemma ps:sin t.α < cos t.γ:=by
 rw[<- qps t.γ];exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith[t.hα,pi_pos]) (by linarith[t.hγ]) (by linarith[t.hsum])
noncomputable def cA:J:=cos t.α/sin t.γ
noncomputable def sA:J:=sqrt (t.cA^2-1)
noncomputable def thA:J:=t.sA/t.cA
noncomputable def pf:J:=1/t.cA
noncomputable def cB:J:=cos t.γ/sin t.α
noncomputable def sB:J:=sqrt (t.cB^2-1)
noncomputable def eB:J:=t.cB+t.sB
noncomputable def ph:J:=t.cB-t.sB
noncomputable def xc:J:=t.eB*cos t.α/sin t.α
noncomputable def Rt:J:=t.eB/sin t.α
lemma pk:1 < t.cA:=(one_lt_div t.pv).mpr t.pu
lemma ov:0 < t.cA:=lt_trans one_pos t.pk
lemma pn:0 < t.sA:=sqrt_pos.mpr (by nlinarith[t.pk])
lemma po:t.sA^2=t.cA^2-1:=sq_sqrt (by nlinarith[t.pk])
lemma q0:0 < t.thA:=div_pos t.pn t.ov
lemma pz:t.thA < 1:=(div_lt_one t.ov).mpr (by nlinarith[t.po,t.pn,t.ov])
lemma pg:0 < t.pf:=one_div_pos.mpr t.ov
lemma q1:t.thA^2+t.pf^2=1:=by
 dsimp[thA,pf];field_simp [t.ov.ne'];linarith[t.po]
lemma pl:1 < t.cB:=(one_lt_div t.pt).mpr t.ps
lemma ow:0 < t.cB:=lt_trans one_pos t.pl
lemma pq:0 < t.sB:=sqrt_pos.mpr (by nlinarith[t.pl])
lemma pr:t.sB^2=t.cB^2-1:=sq_sqrt (by nlinarith[t.pl])
lemma pm:1 < t.eB:=by dsimp[eB];linarith[t.pl,t.pq]
lemma p8:0 < t.eB:=lt_trans one_pos t.pm
lemma p7:t.eB*t.ph=1:=by dsimp[eB,ph];linarith[t.pr]
lemma p6:t.eB⁻¹=t.ph:=(eq_inv_of_mul_eq_one_right t.p7).symm
lemma p5:(t.eB+t.eB⁻¹)/2=t.cB:=by rw[t.p6];dsimp[eB,ph];ring
lemma p9:(t.eB-t.eB⁻¹)/2=t.sB:=by rw[t.p6];dsimp[eB,ph];ring
lemma q8:0 < t.xc:=div_pos (mul_pos t.p8 t.oy) t.pt
lemma ot:0 < t.Rt:=div_pos t.p8 t.pt
lemma ou:t.Rt^2-t.xc^2=t.eB^2:=by
 dsimp[Rt,xc];field_simp [t.pt.ne'];nlinarith[sin_sq_add_cos_sq t.α]
lemma pp:t.sB=(cos t.α/sin t.α)*t.thA:=by
 have h0:t.sB^2=((cos t.α/sin t.α)*t.thA)^2:=by
  rw[t.pr,mul_pow];dsimp[cB,thA];rw[div_pow,div_pow,div_pow,t.po];dsimp[cA];have h1:=sin_sq_add_cos_sq t.α;have h2:=sin_sq_add_cos_sq t.γ;field_simp [t.pt.ne',t.oy.ne',t.pv.ne'];nlinarith
 have h3:0<=(cos t.α/sin t.α)*t.thA:=by
  exact mul_nonneg (div_nonneg t.oy.le t.pt.le) t.q0.le
 nlinarith[t.pq]
lemma q4:(-t.thA-t.xc)^2+t.pf^2=t.Rt^2:=by
 have h1:t.eB^2-2*t.xc*t.thA=1:=by
  have h2:t.eB^2-1=2*t.eB*t.sB:=by
   have:t.eB-t.eB⁻¹=2*t.sB:=by linarith[t.p9]
   have:=qca (fun u => t.eB*u) this
   rw[mul_sub,mul_inv_cancel₀ t.p8.ne'] at this;linarith
  have h3:2*t.xc*t.thA=2*t.eB*t.sB:=by
   rw[t.pp];dsimp[xc];field_simp [t.pt.ne']
  linarith
 linarith[t.q1,t.ou]
lemma ox {x:J} (hx1:-t.thA<=x) (hx2:x<=0):sqrt (1-x^2)<=sqrt (t.Rt^2-(x-t.xc)^2):=by
 apply Real.sqrt_le_sqrt
 have h1:t.eB^2-2*t.xc*t.thA=1:=by
  linarith[t.q4,t.q1,t.ou]
 have h0:-t.thA*t.xc<=x*t.xc:=mul_le_mul_of_nonneg_right hx1 t.q8.le;linarith[t.ou]
lemma py:t.thA+t.xc < t.Rt:=by
 have:=t.q4;have h0:0 < t.pf^2:=sq_pos_of_pos t.pg;nlinarith[t.q0,t.q8,t.ot]
lemma q7:t.xc < t.Rt:=by linarith[t.q0,t.py]
def q5 (_:a3):H:=mkH 0 1 one_pos
noncomputable def q2:H:=mkH 0 t.eB t.p8
noncomputable def q3:H:=mkH (-t.thA) t.pf t.pg
def pw:Set H:=
 {z | z.re ∈ Icc (-t.thA) 0/\
  sqrt (1-z.re^2)<=z.im/\
  z.im<=sqrt (t.Rt^2-(z.re-t.xc)^2)}
lemma px {z:H} (hz:z ∈ t.pw):-t.thA<=z.re/\z.re<=0/\t.pf<=z.im/\z.im<=t.eB:=by
 refine ⟨hz.1.1,hz.1.2,?_,?_⟩
 ·
  have h1:t.pf=sqrt (1-t.thA^2):=by
   rw[show 1-t.thA^2=t.pf^2 by linarith[t.q1],
    Real.sqrt_sq t.pg.le]
  have h2:z.re^2<=t.thA^2:=(by nlinarith[hz.1.1,hz.1.2,t.q0]);exact le_trans (by rw[h1];exact Real.sqrt_le_sqrt (by linarith)) hz.2.1
 ·have h1:t.xc^2<=(z.re-t.xc)^2:=by nlinarith[hz.1.2,t.q8]
  have h2:sqrt (t.Rt^2-(z.re-t.xc)^2)<=t.eB:=by
   calc sqrt (t.Rt^2-(z.re-t.xc)^2)
        <=sqrt (t.Rt^2-t.xc^2):=Real.sqrt_le_sqrt (by linarith)
       _=sqrt (t.eB^2):=by rw[t.ou]
       _=t.eB:=Real.sqrt_sq t.p8.le
  exact le_trans hz.2.2 h2
theorem q6:volume t.pw=ENNReal.ofReal (π/2-t.α - t.γ):=by
 have h:=fq (a:=-t.thA) (b:=0) (xc_b:=0) (R_b:=1)
  (xc_t:=t.xc) (R_t:=t.Rt)
  (by linarith[t.q0]) one_pos t.ot
  (by linarith[t.pz]) (by norm_num)
  (by linarith[t.py]) (by linarith[t.q8,t.q7])
  (fun x hx => by simpa only [one_pow,sub_zero] using t.ox hx.1 hx.2)
 have hS:t.pw={z:H | z.re ∈ Icc (-t.thA) 0/\
   sqrt (1^2-(z.re-0)^2)<=z.im/\
   z.im<=sqrt (t.Rt^2-(z.re-t.xc)^2)}:=by
  ext z;simp[pw]
 rw[hS,h];congr 1;simp only [sub_zero,div_one,zero_sub,Real.arcsin_zero,Real.arcsin_neg]
 have h1:Real.arcsin (t.xc/t.Rt)=π/2-t.α:=by
  have h0:t.xc/t.Rt=sin (π/2-t.α):=by
   rw[qps];dsimp[xc,Rt];field_simp [t.pt.ne',t.p8.ne']
  rw[h0,Real.arcsin_sin (by linarith[t.pd,pi_pos]) (by linarith[t.hα])]
 set φ:=Real.arcsin t.thA;have h3:0 < φ:=Real.arcsin_pos.mpr t.q0
 have h4:φ+t.γ < π/2:=by
  have h5:φ < π/2-t.γ:=by
   have:t.thA < sin (π/2-t.γ):=by
    rw[qps]
    have h6:t.thA^2 < cos t.γ^2:=by
     have:t.pf^2 > sin t.γ^2:=by
      dsimp[pf,cA]
      have h7:cos t.α^2 < 1:=by
       nlinarith[t.pt,sin_sq_add_cos_sq t.α]
      rw[show 1/(cos t.α/sin t.γ)=sin t.γ/cos t.α
       by field_simp [t.oy.ne',t.pv.ne'],div_pow]
      exact (lt_div_iff₀ (sq_pos_of_pos t.oy)).mpr (by nlinarith[sq_pos_of_pos t.pv])
     linarith[t.q1,sin_sq_add_cos_sq t.γ]
    nlinarith[t.q0,t.oz]
   have h8:=Real.arcsin_lt_arcsin (by linarith[t.q0]) this (by
    rw[qps];linarith[t.oz,cos_le_one t.γ])
   rwa[Real.arcsin_sin (by linarith[t.pe,pi_pos]) (by linarith[t.hγ])] at h8
  linarith
 have h9:sin φ=t.thA:=Real.sin_arcsin (by linarith[t.q0]) t.pz.le
 have hf:cos φ=t.pf:=by
  have hg:0<=cos φ:=Real.cos_nonneg_of_mem_Icc ⟨by linarith[pi_pos],by linarith[t.hγ]⟩
  have h6:cos φ^2=t.pf^2:=by
   have hh:sin φ^2=t.thA^2:=(by rw[h9]);linarith[sin_sq_add_cos_sq φ,t.q1]
  nlinarith[t.pg]
 have h2:Real.arcsin ((t.thA+t.xc)/t.Rt)=φ+t.γ:=by
  have h0:(t.thA+t.xc)/t.Rt=sin (φ+t.γ):=by
   rw[sin_add,h9,hf]
   have hj:t.thA=(sin t.α/cos t.α)*t.sB:=by
    rw[t.pp];field_simp [t.pt.ne',t.oy.ne']
   have hk:cos t.γ=sin t.α*t.cB:=by
    dsimp[cB];field_simp [t.pt.ne']
   dsimp[Rt,xc,pf,cA];rw[hj];field_simp [t.pt.ne',t.oy.ne',t.p8.ne'];have hl:sin t.γ^2=1-cos t.γ^2:=(by linarith[sin_sq_add_cos_sq t.γ]);have hm:cos t.α^2=1-sin t.α^2:=(by linarith[sin_sq_add_cos_sq t.α]);have hn:t.sB^2=t.cB^2-1:=t.pr;have ho:t.eB=t.cB+t.sB:=rfl;rw[hl,hk,hm,ho];have j5:(t.cB+t.sB)*(t.cB-t.sB)=1:=(by linarith[hn]);linear_combination (sin t.α^2*t.cB)*j5
  rw[h0,Real.arcsin_sin (by linarith[t.hγ,pi_pos]) h4.le]
 rw[show -t.xc/t.Rt=-(t.xc/t.Rt) by ring,Real.arcsin_neg,
  show (-t.thA-t.xc)/t.Rt=-((t.thA+t.xc)/t.Rt) by ring,Real.arcsin_neg,h1,h2]
 ring
lemma p3:cosh (dist t.q5 t.q3)=t.cA:=by
 rw[an];simp only [q5,q3,mkH_re,mkH_im,zero_sub,neg_sq]
 have h1:t.thA^2+(1-t.pf)^2=2-2*t.pf:=by
  linarith[t.q1]
 rw[h1];dsimp[pf];field_simp [t.ov.ne'];ring
lemma p2:cosh (dist t.q5 t.q2)=t.cB:=by
 have hd:dist t.q5 t.q2=log t.eB:=by
  rw[show t.q5=mkH 0 1 one_pos from rfl,show t.q2=mkH 0 t.eB t.p8 from rfl,
   ce one_pos t.p8,div_one,abs_of_pos (Real.log_pos t.pm)]
 rw[hd,cosh_eq,qel t.p8,Real.exp_neg,qel t.p8,t.p5]
lemma p0:cosh (dist t.q2 t.q3)=t.cA*t.cB:=by
 rw[an];simp only [q2,q3,mkH_re,mkH_im,zero_sub,neg_sq]
 have h1:t.thA^2+(t.eB-t.pf)^2=t.eB^2+1-2*t.eB*t.pf:=by
  linarith[t.q1]
 rw[h1];dsimp[pf];field_simp [t.p8.ne',t.ov.ne'];have:=t.p5
 have h0:(t.eB^2+1)=2*t.eB*t.cB:=by
  have:=qca (fun u => 2*t.eB*u) this
  rw[show 2*t.eB*((t.eB+t.eB⁻¹)/2)=t.eB*(t.eB+t.eB⁻¹) by ring,
   mul_add,mul_inv_cancel₀ t.p8.ne'] at this
  linarith
 rw[h0];ring
lemma p4:dist t.q3 t.q5 < dist t.q3 t.q2:=by
 have h0:cosh (dist t.q3 t.q5) < cosh (dist t.q3 t.q2):=by
  rw[dist_comm t.q3 t.q5,dist_comm t.q3 t.q2,t.p3,t.p0];nlinarith[t.ov,t.pl]
 by_contra hge;push Not at hge
 have h1:|dist t.q3 t.q2|<=|dist t.q3 t.q5|:=by
  rwa[abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg]
 linarith[Real.cosh_le_cosh.mpr h1]
lemma pc:b8 t.q3 t.q5 t.q2=π/2:=by
 rw[b8,dist_comm t.q3 t.q2,
  t.p3,t.p2,t.p0,sub_self,zero_div,Real.arccos_zero]
lemma pa:b8 t.q5 t.q2 t.q3=t.α:=by
 have h0:sinh (dist t.q2 t.q5)=t.sB:=by
  have h3:0<=sinh (dist t.q2 t.q5):=Real.sinh_nonneg_iff.mpr dist_nonneg
  have h4:sinh (dist t.q2 t.q5)^2=t.sB^2:=by
   have h5:=Real.cosh_sq_sub_sinh_sq (dist t.q5 t.q2);rw[t.p2] at h5;rw[dist_comm];linarith[t.pr]
  nlinarith[t.pq]
 have h6:sinh (dist t.q2 t.q3)=sqrt (t.cA^2*t.cB^2-1):=by
  have h3:0<=sinh (dist t.q2 t.q3):=Real.sinh_nonneg_iff.mpr dist_nonneg
  have h4:sinh (dist t.q2 t.q3)^2=t.cA^2*t.cB^2-1:=by
   have h5:=Real.cosh_sq_sub_sinh_sq (dist t.q2 t.q3);rw[t.p0] at h5;linarith
  rw[<- Real.sqrt_sq h3,h4]
 have h7:sqrt (t.cA^2*t.cB^2-1)=t.sB*t.cA/cos t.α:=by
  have h8:0 < t.sB*t.cA/cos t.α:=div_pos (mul_pos t.pq t.ov) t.oy
  have h4:(t.sB*t.cA/cos t.α)^2=t.cA^2*t.cB^2-1:=by
   rw[div_pow,mul_pow,t.pr];dsimp[cB,cA];field_simp [t.oy.ne',t.pt.ne',t.pv.ne'];have h1:=sin_sq_add_cos_sq t.α;have h2:=sin_sq_add_cos_sq t.γ;nlinarith
  rw[<- h4,Real.sqrt_sq h8.le]
 rw[b8,dist_comm t.q2 t.q5,t.p2,t.p3,t.p0,
  dist_comm t.q5 t.q2,h0,h6,h7]
 have h9:(t.cB*(t.cA*t.cB)-t.cA)/(t.sB*(t.sB*t.cA/cos t.α))=cos t.α:=by
  have h1:t.cB*(t.cA*t.cB)-t.cA=t.cA*t.sB^2:=by
   rw[t.pr];ring
  rw[h1];field_simp [t.pq.ne',t.ov.ne',t.oy.ne']
 rw[h9,Real.arccos_cos t.hα.le (by linarith[t.pd,pi_pos])]
lemma pb:b8 t.q2 t.q3 t.q5=t.γ:=by
 have h0:sinh (dist t.q3 t.q5)=t.sA:=by
  have h3:0<=sinh (dist t.q3 t.q5):=Real.sinh_nonneg_iff.mpr dist_nonneg
  have h4:sinh (dist t.q3 t.q5)^2=t.sA^2:=by
   have h5:=Real.cosh_sq_sub_sinh_sq (dist t.q5 t.q3);rw[t.p3] at h5;rw[dist_comm];linarith[t.po]
  nlinarith[t.pn]
 have h6:sinh (dist t.q3 t.q2)=sqrt (t.cA^2*t.cB^2-1):=by
  have h3:0<=sinh (dist t.q3 t.q2):=Real.sinh_nonneg_iff.mpr dist_nonneg
  have h4:sinh (dist t.q3 t.q2)^2=t.cA^2*t.cB^2-1:=by
   have h5:=Real.cosh_sq_sub_sinh_sq (dist t.q2 t.q3);rw[t.p0] at h5;rw[dist_comm];linarith
  rw[<- Real.sqrt_sq h3,h4]
 have h7:sqrt (t.cA^2*t.cB^2-1)=t.sA*t.cB/cos t.γ:=by
  have h8:0 < t.sA*t.cB/cos t.γ:=div_pos (mul_pos t.pn t.ow) t.oz
  have h4:(t.sA*t.cB/cos t.γ)^2=t.cA^2*t.cB^2-1:=by
   rw[div_pow,mul_pow,t.po];dsimp[cB,cA];field_simp [t.oz.ne',t.pt.ne',t.pv.ne'];have h1:=sin_sq_add_cos_sq t.α;have h2:=sin_sq_add_cos_sq t.γ;nlinarith
  rw[<- h4,Real.sqrt_sq h8.le]
 rw[b8,dist_comm t.q3 t.q2,t.p0,dist_comm t.q3 t.q5,t.p3,
  dist_comm t.q2 t.q5,t.p2,dist_comm t.q2 t.q3,dist_comm t.q5 t.q3,
  h6,h0,h7]
 have h9:(t.cA*t.cB*t.cA-t.cB)/(t.sA*t.cB/cos t.γ*t.sA)=cos t.γ:=by
  have h1:t.cA*t.cB*t.cA-t.cB=t.cB*t.sA^2:=(by rw[t.po];ring);rw[h1];field_simp [t.pn.ne',t.ow.ne',t.oz.ne']
 rw[h9,Real.arccos_cos t.hγ.le (by linarith[t.pe,pi_pos])]
noncomputable def os:H ≃ᵢ H:=az t.xc t.Rt t.ot
noncomputable def oq (_:a3):H ≃ᵢ H:=az 0 1 one_pos
lemma pj (z:H):z ∈ t.pw↔ z.re<=0/\(t.oq.symm z).re<=0/\0<=(t.os.symm z).re:=by
 have h3:(t.oq.symm z).re<=0↔1<=z.re^2+z.im^2:=by
  constructor
  ·intro h
   rcases h.eq_or_lt with h0 | hlt
   ·have:=(a2 0 1 one_pos z).mp h0;linarith
   ·have:=(ag 0 1 one_pos z).mp hlt;linarith
  ·intro h
   rcases h.eq_or_lt with h0 | hgt
   ·exact ((a2 0 1 one_pos z).mpr (by linarith)).le
   ·exact ((ag 0 1 one_pos z).mpr (by linarith)).le
 have h4:0<=(t.os.symm z).re↔(z.re-t.xc)^2+z.im^2<=t.Rt^2:=by
  constructor
  ·intro h
   rcases h.eq_or_lt with h0 | hgt
   ·exact ((a2 t.xc t.Rt t.ot z).mp h0.symm).le
   ·exact ((ah t.xc t.Rt t.ot z).mp hgt).le
  ·intro h
   rcases h.eq_or_lt with h0 | hlt
   ·exact ((a2 t.xc t.Rt t.ot z).mpr h0).symm.le
   ·exact ((ah t.xc t.Rt t.ot z).mpr hlt).le
 rw[h3,h4];constructor
 ·rintro ⟨⟨h7,hx2⟩,hy1,hy2⟩
  have h1:1-z.re^2<=z.im^2:=by
   have h5:0<=1-z.re^2:=by nlinarith[t.pz]
   have h6:sqrt (1-z.re^2)^2<=z.im^2:=
    sq_le_sq' (by linarith[sqrt_nonneg (1-z.re^2),z.im_pos]) hy1
   rwa[sq_sqrt h5] at h6
  have h2:z.im^2<=t.Rt^2-(z.re-t.xc)^2:=by
   have h5:0<=t.Rt^2-(z.re-t.xc)^2:=by
    nlinarith[t.py,t.q7,t.q8]
   have h6:z.im^2<=sqrt (t.Rt^2-(z.re-t.xc)^2)^2:=
    sq_le_sq' (by linarith[z.im_pos,sqrt_nonneg (t.Rt^2-(z.re-t.xc)^2)]) hy2
   rwa[sq_sqrt h5] at h6
  exact ⟨hx2,by linarith,by linarith⟩
 ·rintro ⟨hx2,hbot,hhyp⟩
  have h7:-t.thA<=z.re:=by
   have h1:t.eB^2-2*t.xc*t.thA=1:=by
    linarith[t.q4,t.q1,t.ou]
   nlinarith[t.ou,t.q8]
  have h1:0<=1-z.re^2:=by nlinarith[t.pz]
  have h2:0<=t.Rt^2-(z.re-t.xc)^2:=by
   nlinarith[t.py,t.q7,t.q8]
  exact ⟨⟨h7,hx2⟩,
   (sqrt_le_iff.mpr ⟨z.im_pos.le,by linarith⟩),
   (le_sqrt z.im_pos.le h2).mpr (by linarith)⟩
end a3
lemma cn {ρ θ:J} (h0:0 < ρ) (h1:ρ < 1):(0 < sin θ->(a7 ρ θ).re < 0)/\(sin θ < 0->0 < (a7 ρ θ).re):=by
 have h:=ee (a7 ρ θ);rw[bl h0 h1] at h
 have h2:(↑ρ*Complex.exp (↑θ*qI)).im=ρ*sin θ:=by
  rw[Complex.exp_mul_I,qmi0];simp[Complex.sin_ofReal_re,Complex.cos_ofReal_im]
 rw[h2] at h;have h3:0 < (a7 ρ θ).re^2+((a7 ρ θ).im+1)^2:=(by positivity);constructor
 ·intro hs
  have h4:0 < ρ*sin θ:=mul_pos h0 hs
  have:0 < -2*(a7 ρ θ).re:=
   (div_pos_iff_of_pos_right h3).mp (by linarith)
  linarith
 ·intro hs
  have h5:ρ*sin θ < 0:=mul_neg_of_pos_of_neg h0 hs
  have:-2*(a7 ρ θ).re < 0:=
   (div_neg_iff.mp (by linarith)).resolve_left (fun hc => by linarith) |>.1
  linarith
lemma f4:ba {z:H | z.re<=0} 0 π:=by
 refine ⟨1/2,by norm_num,by norm_num,fun ρ hρ θ hθ => ?_⟩
 have h0:IsOpen {z:H | z.re < 0}:=
  isOpen_lt (qcr) qkc
 have h1:({z:H | z.re < 0}:Set H) ⊆ {z:H | z.re<=0}:=fun z hz => le_of_lt (show z.re < 0 from hz)
 exact interior_maximal h1 h0
  ((cn hρ.1 (by linarith[hρ.2])).1 (qsp hθ.1 hθ.2))
lemma gm:bd {z:H | z.re<=0} π (2*π):=by
 refine ⟨1/2,by norm_num,by norm_num,fun ρ hρ θ hθ hmem => ?_⟩
 have hs:sin θ < 0:=by
  have:=qsp (show 0 < θ - π by linarith[hθ.1])
   (show θ - π < π by linarith[hθ.2])
  rw[Real.sin_sub_pi] at this;linarith
 have h0:=(cn hρ.1 (by linarith[hρ.2])).2 hs;exact not_lt.mpr hmem h0
lemma ma:ba {z:H | 0<=z.re} π (2*π):=by
 refine ⟨1/2,by norm_num,by norm_num,fun ρ hρ θ hθ => ?_⟩
 have h0:IsOpen {z:H | 0 < z.re}:=
  isOpen_lt qkc (qcr)
 have hs:sin θ < 0:=by
  have:=qsp (show 0 < θ - π by linarith[hθ.1])
   (show θ - π < π by linarith[hθ.2])
  rw[Real.sin_sub_pi] at this;linarith
 have h1:({z:H | 0 < z.re}:Set H) ⊆ {z:H | 0<=z.re}:=fun z hz => le_of_lt (show 0 < z.re from hz)
 exact interior_maximal h1 h0
  ((cn hρ.1 (by linarith[hρ.2])).2 hs)
lemma mb:bd {z:H | 0<=z.re} 0 π:=by
 refine ⟨1/2,by norm_num,by norm_num,fun ρ hρ θ hθ hmem => ?_⟩
 have h0:=(cn hρ.1 (by linarith[hρ.2])).1 (qsp hθ.1 hθ.2);exact not_lt.mpr hmem h0
def c8 (φ:J):Set H:=
 {z:H | (b0 (cos (-φ/2)) (sin (-φ/2))
  (by linarith[sin_sq_add_cos_sq (-φ/2)]) z).re<=0}
lemma eo (φ:J):ba (c8 φ) φ (φ+π):=by
 obtain ⟨r,hr0,hr1,hs⟩:=f4
 refine ⟨r,hr0,hr1,fun ρ hρ θ hθ => ?_⟩
 let R:=b0 (cos (-φ/2)) (sin (-φ/2))
  (by linarith[sin_sq_add_cos_sq (-φ/2)])
 have h0:c8 φ=R.toHomeomorph ⁻¹' {z:H | z.re<=0}:=rfl
 rw[h0,<- R.toHomeomorph.preimage_interior]
 change R (a7 ρ θ) ∈ interior {z:H | z.re<=0}
 rw[bt];exact hs ρ hρ (θ+-φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩
lemma fm (φ:J):bd (c8 φ) (φ+π) (φ+2*π):=by
 obtain ⟨r,hr0,hr1,hs⟩:=gm
 refine ⟨r,hr0,hr1,fun ρ hρ θ hθ hmem => ?_⟩
 change (b0 (cos (-φ/2)) (sin (-φ/2)) _ (a7 ρ θ)).re<=0 at hmem;rw[bt] at hmem;exact hs ρ hρ (θ+-φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩ hmem
lemma cu {S:Set H} {a b c d:J} (h:ba S a b) (hac:a<=c) (hbd:d<=b):ba S c d:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h
 exact ⟨r,hr0,hr1,fun ρ hρ θ hθ => hs ρ hρ θ ⟨lt_of_le_of_lt hac hθ.1,lt_of_lt_of_le hθ.2 hbd⟩⟩
lemma cv {S:Set H} {a b c d:J} (h:bd S a b) (hac:a<=c) (hbd:d<=b):bd S c d:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h
 exact ⟨r,hr0,hr1,fun ρ hρ θ hθ => hs ρ hρ θ ⟨lt_of_le_of_lt hac hθ.1,lt_of_lt_of_le hθ.2 hbd⟩⟩
lemma mc {S:Set H} {a b:J} (k:ℤ) (h:ba S a b):ba S (a+2*π*k) (b+2*π*k):=by
 obtain ⟨r,hr0,hr1,hs⟩:=h
 refine ⟨r,hr0,hr1,fun ρ hρ θ hθ => ?_⟩
 have h0:=(dc hρ.1 (lt_trans hρ.2 hr1)).mpr
  ⟨k,show θ=(θ - 2*π*k)+2*π*k by ring⟩
 rw[h0];exact hs ρ hρ (θ - 2*π*k) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩
lemma iq {S:Set H} {a b:J} (k:ℤ) (h:bd S a b):bd S (a+2*π*k) (b+2*π*k):=by
 obtain ⟨r,hr0,hr1,hs⟩:=h
 refine ⟨r,hr0,hr1,fun ρ hρ θ hθ => ?_⟩
 have h0:=(dc hρ.1 (lt_trans hρ.2 hr1)).mpr
  ⟨k,show θ=(θ - 2*π*k)+2*π*k by ring⟩
 rw[h0];exact hs ρ hρ (θ - 2*π*k) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩
lemma ir {S₁ S₂:Set H} {a b:J} (h1:ba S₁ a b) (h2:ba S₂ a b):ba (S₁∩S₂) a b:=by
 obtain ⟨r1,hr1,hr1_lt,hs1⟩:=h1;obtain ⟨r2,hr2,_,hs2⟩:=h2
 refine ⟨min r1 r2,lt_min hr1 hr2,lt_of_le_of_lt (qml _ _) hr1_lt,fun ρ hρ θ hθ => ?_⟩
 rw[interior_inter]
 exact ⟨hs1 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qml _ _)⟩ θ hθ,
   hs2 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qmr _ _)⟩ θ hθ⟩
lemma ko {S₁ S₂:Set H} {a b:J} (h1:bd S₁ a b):bd (S₁∩S₂) a b:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h1
 exact ⟨r,hr0,hr1,fun ρ hρ θ hθ hm => hs ρ hρ θ hθ hm.1⟩
lemma gz {S₁ S₂:Set H} {a b:J} (h2:bd S₂ a b):bd (S₁∩S₂) a b:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h2
 exact ⟨r,hr0,hr1,fun ρ hρ θ hθ hm => hs ρ hρ θ hθ hm.2⟩
lemma kp {S₁ S₂:Set H} {a b:J} (h1:ba S₁ a b):ba (S₁∪S₂) a b:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h1
 exact ⟨r,hr0,hr1,fun ρ hρ θ hθ => interior_mono subset_union_left (hs ρ hρ θ hθ)⟩
lemma kg {S₁ S₂:Set H} {a b:J} (h2:ba S₂ a b):ba (S₁∪S₂) a b:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h2
 exact ⟨r,hr0,hr1,fun ρ hρ θ hθ => interior_mono subset_union_right (hs ρ hρ θ hθ)⟩
lemma md {S₁ S₂:Set H} {a b:J} (h1:bd S₁ a b) (h2:bd S₂ a b):bd (S₁∪S₂) a b:=by
 obtain ⟨r1,hr1,hr1_lt,hs1⟩:=h1;obtain ⟨r2,hr2,_,hs2⟩:=h2
 refine ⟨min r1 r2,lt_min hr1 hr2,lt_of_le_of_lt (qml _ _) hr1_lt,fun ρ hρ θ hθ hm => ?_⟩
 rcases hm with hm1 | hm2
 ·exact hs1 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qml _ _)⟩ θ hθ hm1
 ·exact hs2 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qmr _ _)⟩ θ hθ hm2
lemma bg {S S':Set H} {a b ε:J} (hε:0 < ε) (heq:S∩ball ptI ε=S'∩ball ptI ε) (h:ba S a b):ba S' a b:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h
 have h0:0 < tanh (ε/2):=by
  rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
 refine ⟨min r (tanh (ε/2)),lt_min hr0 h0,lt_of_le_of_lt (qml _ _) hr1,
  fun ρ hρ θ hθ => ?_⟩
 have h1:ρ < r:=lt_of_lt_of_le hρ.2 (qml _ _);have h2:ρ < 1:=lt_trans h1 hr1;have h3:ρ < tanh (ε/2):=lt_of_lt_of_le hρ.2 (qmr _ _)
 have h4:a7 ρ θ ∈ ball ptI ε:=by
  rw[mem_ball,dist_comm];exact bq hρ.1 h2 hε h3
 have h5:a7 ρ θ ∈ interior (S∩ball ptI ε):=by
  rw[interior_inter];exact ⟨hs ρ ⟨hρ.1,h1⟩ θ hθ,(Metric.isOpen_ball (x:=ptI) (ε:=ε)).interior_eq.symm ▸ h4⟩
 rw[heq,interior_inter] at h5;exact h5.1
lemma bo {S S':Set H} {a b ε:J} (hε:0 < ε) (heq:S∩ball ptI ε=S'∩ball ptI ε) (h:bd S a b):bd S' a b:=by
 obtain ⟨r,hr0,hr1,hs⟩:=h
 have h0:0 < tanh (ε/2):=by
  rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
 refine ⟨min r (tanh (ε/2)),lt_min hr0 h0,lt_of_le_of_lt (qml _ _) hr1,
  fun ρ hρ θ hθ hm => ?_⟩
 have h1:ρ < r:=lt_of_lt_of_le hρ.2 (qml _ _);have h2:ρ < 1:=lt_trans h1 hr1;have h3:ρ < tanh (ε/2):=lt_of_lt_of_le hρ.2 (qmr _ _)
 have h4:a7 ρ θ ∈ ball ptI ε:=by
  rw[mem_ball,dist_comm];exact bq hρ.1 h2 hε h3
 have h5:a7 ρ θ ∈ S∩ball ptI ε:=heq.symm ▸ ⟨hm,h4⟩;exact hs ρ ⟨hρ.1,h1⟩ θ hθ h5.1
lemma cj {α:J} (h0:0 < α) (hpi:α < π):ba ({z:H | z.re<=0}∩c8 (α - π)) 0 α:=
 ir (cu f4 le_rfl hpi.le)
  (cu (eo (α - π)) (by linarith) (by linarith))
lemma dn {α:J} (h0:0 < α) (hpi:α < π):bd ({z:H | z.re<=0}∩c8 (α - π)) α (2*π):=by
 obtain ⟨r1,hr1,hr1_lt,hs1⟩:=cv (fm (α - π))
  (c:=α) (d:=π+α) (by linarith) (by linarith)
 obtain ⟨r2,hr2,_,hs2⟩:=cv gm
  (c:=π) (d:=2*π) le_rfl le_rfl
 refine ⟨min r1 r2,lt_min hr1 hr2,lt_of_le_of_lt (qml _ _) hr1_lt,fun ρ hρ θ hθ hm => ?_⟩
 by_cases hlt : θ < π+α
 ·exact hs1 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qml _ _)⟩ θ ⟨hθ.1,hlt⟩ hm.2
 ·exact hs2 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qmr _ _)⟩ θ ⟨by linarith[hpi],hθ.2⟩ hm.1
noncomputable def bc:J:=π/10000
lemma ck:0 < bc:=by unfold bc;positivity
noncomputable def cs:a3 where
 α:=5*π/12-bc
 γ:=π/12
 hα:=by unfold bc;linarith[pi_pos]
 hγ:=by linarith[pi_pos]
 hsum:=by unfold bc;linarith[pi_pos]
noncomputable def co:a3 where
 α:=2*π/5-bc
 γ:=π/10
 hα:=by unfold bc;linarith[pi_pos]
 hγ:=by linarith[pi_pos]
 hsum:=by unfold bc;linarith[pi_pos]
noncomputable def bm:a3 where
 α:=3*π/8-bc
 γ:=π/8
 hα:=by unfold bc;linarith[pi_pos]
 hγ:=by linarith[pi_pos]
 hsum:=by unfold bc;linarith[pi_pos]
noncomputable def bp:a3 where
 α:=5*π/14-bc
 γ:=π/7
 hα:=by unfold bc;linarith[pi_pos]
 hγ:=by linarith[pi_pos]
 hsum:=by unfold bc;linarith[pi_pos]
lemma np:volume cs.pw=ENNReal.ofReal bc:=by
 rw[cs.q6];congr 1;simp[cs];ring
lemma nq:volume co.pw=ENNReal.ofReal bc:=by
 rw[co.q6];congr 1;simp[co];ring
lemma nr:volume bm.pw=ENNReal.ofReal bc:=by
 rw[bm.q6];congr 1;simp[bm];ring
lemma ns:volume bp.pw=ENNReal.ofReal bc:=by
 rw[bp.q6];congr 1;simp[bp];ring
lemma fa (t:a3) (hγ_lo:π/12<=t.γ) (hγ_hi:t.γ<=π/7) (hdef:t.α=π/2-t.γ - bc):t.thA < 6/100/\99/100 < t.pf/\t.eB < 104/100:=by
 have h0:π < 3.15:=pi_lt_d2;have h3:3.14 < π:=pi_gt_d2;have h4:bc < 32/100000:=(by unfold bc;linarith);have h5:0 < bc:=ck;have h6:sin bc<=bc:=sin_le h5.le;have h7:cos bc<=1:=cos_le_one _;have h8:1-bc^2/2<=cos bc:=one_sub_sq_div_two_le_cos
 have h9:1/4<=sin t.γ:=by
  have h1:sin (π/12)<=sin t.γ:=
   sin_le_sin_of_le_of_le_pi_div_two (by linarith[pi_pos]) (by linarith[t.pe]) hγ_lo
  have h2:π/12-(π/12)^3/4<=sin (π/12):=by
   have hf:0<=π/12:=(by linarith[pi_pos]);have hg:π/12<=1:=(by linarith);exact le_trans (by nlinarith[pow_nonneg hf 3]) (sin_ge_sub_cube hf)
  have hh:(π/12)^3<=(3.15/12:J)^3:=
   pow_le_pow_left₀ (by linarith[pi_pos]) (by linarith) 3
  linarith[h1,h2,hh,show (3.14/12:J)-(3.15/12)^3/4>=1/4 by norm_num]
 have hj:1/2<=cos t.γ:=by
  have h1:cos (π/3)<=cos t.γ:=
   cos_le_cos_of_nonneg_of_le_pi (by linarith[pi_pos]) (by linarith[pi_pos]) (by linarith)
  rwa[cos_pi_div_three] at h1
 have hk:sin t.γ < cos t.γ:=by
  have h1:sin t.γ < sin (π/4):=
   sin_lt_sin_of_lt_of_le_pi_div_two (by linarith[pi_pos]) (by linarith[pi_pos]) (by linarith)
  have h2:cos (π/4) < cos t.γ:=
   cos_lt_cos_of_nonneg_of_le_pi (by linarith[pi_pos]) (by linarith[pi_pos]) (by linarith)
  rw[sin_pi_div_four] at h1;rw[cos_pi_div_four] at h2;linarith
 have hl:t.cA < 10015/10000:=by
  have hm:t.cA=cos bc+(cos t.γ/sin t.γ)*sin bc:=by
   dsimp[a3.cA];rw[hdef,show π/2-t.γ - bc=π/2-(t.γ+bc) by ring,
    cos_pi_div_two_sub,sin_add]
   field_simp [t.pv.ne']
  rw[hm]
  have hn:cos t.γ/sin t.γ<=4:=by
   rw[div_le_iff₀ t.pv];linarith[cos_le_one t.γ]
  have ho:0<=sin bc:=Real.sin_nonneg_of_nonneg_of_le_pi h5.le (by linarith);have j5:99999/100000<=cos bc:=(by nlinarith[h8,h4,h5])
  have h1:sin t.γ*sin bc<=cos t.γ*bc:=
   le_trans (mul_le_mul_of_nonneg_left h6 t.pv.le)
    (mul_le_mul_of_nonneg_right hk.le h5.le)
  have h2:cos t.γ*(99999/100000)<=cos t.γ*cos bc:=
   mul_le_mul_of_nonneg_left j5 t.oz.le
  nlinarith[t.oz,h4]
 have u0:t.sA < 6/100:=by
  have u1:t.sA^2 < (6/100:J)^2:=(by rw[t.po];nlinarith[t.pk]);nlinarith[t.pn]
 have u2:t.thA < 6/100:=by
  dsimp[a3.thA];rw[div_lt_iff₀ t.ov];nlinarith[t.pk]
 have u3:99/100 < t.pf:=by
  dsimp[a3.pf];rw[lt_div_iff₀ t.ov];linarith
 have u4:t.cB < 10005/10000:=by
  have u5:sin t.α=cos t.γ*cos bc-sin t.γ*sin bc:=by
   rw[hdef,show π/2-t.γ - bc=π/2-(t.γ+bc) by ring,
    qps,cos_add]
  dsimp[a3.cB];rw[div_lt_iff₀ t.pt,u5];have ho:0<=sin bc:=Real.sin_nonneg_of_nonneg_of_le_pi h5.le (by linarith);have j5:99999/100000<=cos bc:=(by nlinarith[h8,h4,h5])
  have h1:sin t.γ*sin bc<=cos t.γ*bc:=
   le_trans (mul_le_mul_of_nonneg_left h6 t.pv.le)
    (mul_le_mul_of_nonneg_right hk.le h5.le)
  have h2:cos t.γ*(99999/100000)<=cos t.γ*cos bc:=
   mul_le_mul_of_nonneg_left j5 t.oz.le
  nlinarith[t.oz,h4]
 have u6:t.sB < 35/1000:=by
  have u1:t.sB^2 < (35/1000:J)^2:=(by rw[t.pr];nlinarith[t.pl]);nlinarith[t.pq]
 exact ⟨u2,u3,by dsimp[a3.eB];linarith⟩
lemma eh:cs.thA < 6/100/\99/100 < cs.pf/\cs.eB < 104/100:=
 fa cs (by simp[cs]) (by simp[cs];linarith[pi_pos]) (by simp[cs];ring)
lemma e8:co.thA < 6/100/\99/100 < co.pf/\co.eB < 104/100:=
 fa co (by simp[co];linarith[pi_pos]) (by simp[co];linarith[pi_pos]) (by simp[co];ring)
lemma d6:bm.thA < 6/100/\99/100 < bm.pf/\bm.eB < 104/100:=
 fa bm (by simp[bm];linarith[pi_pos]) (by simp[bm];linarith[pi_pos]) (by simp[bm];ring)
lemma cw:bp.thA < 6/100/\99/100 < bp.pf/\bp.eB < 104/100:=
 fa bp (by simp[bp];linarith[pi_pos]) (by simp[bp]) (by simp[bp];ring)
noncomputable def aw:H ≃ᵢ H:=ak 1 one_pos 1
noncomputable def gL:H ≃ᵢ H:=ak (1/2) (by norm_num) 0
noncomputable def gR:H ≃ᵢ H:=ak (1/2) (by norm_num) (1/2)
noncomputable def ay:H ≃ᵢ H:=az (1/2) (sqrt 2/2) (by positivity)
noncomputable def be:H ≃ᵢ H:=ay.trans gL
noncomputable def c2:H ≃ᵢ H:=ay.trans gR
lemma dw (z:H):(aw z).re=z.re+1:=by simp[aw,a4]
lemma em (z:H):(aw z).im=z.im:=by simp[aw,ac]
lemma g5 (z:H):(gL z).re=z.re/2:=by simp[gL,a4];ring
lemma gn (z:H):(gL z).im=z.im/2:=by simp[gL,ac];ring
lemma j0 (z:H):(gR z).re=z.re/2+1/2:=by simp[gR,a4];ring
lemma j1 (z:H):(gR z).im=z.im/2:=by simp[gR,ac];ring
def a8:Set H:=
 {z | 0<=z.re/\z.re<=1/\
  z.im^2<=1/2-(z.re-1/2)^2/\
  (z.re<=1/2->1/8-(z.re-1/4)^2<=z.im^2)/\
  (1/2<=z.re->1/8-(z.re-3/4)^2<=z.im^2)}
lemma kh:IsClosed a8:=by
 have h2:Continuous (fun z:H => z.re):=qcr
 have h3:Continuous (fun z:H => z.im):=qci
 let SL:Set H:={z | z.re ∈ Icc 0 (1/2)/\
  1/8-(z.re-1/4)^2<=z.im^2/\z.im^2<=1/2-(z.re-1/2)^2}
 let SR:Set H:={z | z.re ∈ Icc (1/2) 1/\
  1/8-(z.re-3/4)^2<=z.im^2/\z.im^2<=1/2-(z.re-1/2)^2}
 have h4:a8=SL∪SR:=by
  ext z;simp only [a8,SL,SR,mem_ofPred_eq,mem_union,mem_Icc];constructor
  ·rintro ⟨h0,h1,htop,hbl,hbr⟩
   by_cases hx : z.re<=1/2
   ·exact Or.inl ⟨⟨h0,hx⟩,hbl hx,htop⟩
   ·exact Or.inr ⟨⟨le_of_not_ge hx,h1⟩,hbr (le_of_not_ge hx),htop⟩
  ·rintro (⟨⟨h0,hx⟩,hb,ht⟩ | ⟨⟨hx,h1⟩,hb,ht⟩)
   ·exact ⟨h0,by linarith,ht,fun _ => hb,fun hx2 => by
    have he:z.re=1/2:=le_antisymm hx hx2;rw[he] at hb ⊢;linarith⟩
   ·exact ⟨by linarith,h1,ht,fun hx2 => by
    have he:z.re=1/2:=le_antisymm hx2 hx;rw[he] at hb ⊢;linarith,fun _ => hb⟩
 rw[h4]
 exact ((isClosed_Icc.preimage h2).inter
  ((isClosed_le (qkc.sub ((h2.sub qkc).pow 2)) (h3.pow 2)).inter
   (isClosed_le (h3.pow 2) (qkc.sub ((h2.sub qkc).pow 2))))).union
  ((isClosed_Icc.preimage h2).inter
  ((isClosed_le (qkc.sub ((h2.sub qkc).pow 2)) (h3.pow 2)).inter
   (isClosed_le (h3.pow 2) (qkc.sub ((h2.sub qkc).pow 2)))))
theorem lc:volume a8=ENNReal.ofReal (π/2):=by
 have h4:0 < sqrt 2:=sqrt_pos.mpr two_pos;have h5:(sqrt 2/4)^2=1/8:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num);have h6:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num)
 let SL:Set H:={z | z.re ∈ Icc 0 (1/2)/\
  sqrt ((sqrt 2/4)^2-(z.re-1/4)^2)<=z.im/\
  z.im<=sqrt ((sqrt 2/2)^2-(z.re-1/2)^2)}
 let SR:Set H:={z | z.re ∈ Icc (1/2) 1/\
  sqrt ((sqrt 2/4)^2-(z.re-3/4)^2)<=z.im/\
  z.im<=sqrt ((sqrt 2/2)^2-(z.re-1/2)^2)}
 have h7:volume SL=ENNReal.ofReal (π/4):=by
  have h8:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h9:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2])
  have h:=fq (a:=0) (b:=1/2)
   (xc_b:=1/4) (R_b:=sqrt 2/4)
   (xc_t:=1/2) (R_t:=sqrt 2/2)
   (by norm_num) (by positivity) (by positivity)
   (by linarith) (by linarith) (by linarith) (by linarith)
   (fun x hx => Real.sqrt_le_sqrt (by rw[h5,h6];nlinarith[hx.1,hx.2]))
  rw[show SL=_ from rfl,h];congr 1
  have h1:(1/2-1/4)/(sqrt 2/4)=sin (π/4):=by
   rw[sin_pi_div_four];field_simp [h4.ne'];linarith[sq_sqrt two_pos.le]
  have h2:(0-1/4)/(sqrt 2/4)=-sin (π/4):=by
   rw[<- h1];ring
  have h3:(0-1/2)/(sqrt 2/2)=-sin (π/4):=by
   rw[sin_pi_div_four];field_simp [h4.ne'];linarith[sq_sqrt two_pos.le]
  rw[h1,h2,h3,show (1/2-1/2:J)/(sqrt 2/2)=0 by ring,
   Real.arcsin_zero,Real.arcsin_neg,Real.arcsin_sin (by linarith[pi_pos]) (by linarith[pi_pos])]
  ring
 have hf:volume SR=ENNReal.ofReal (π/4):=by
  have h8:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h9:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2])
  have h:=fq (a:=1/2) (b:=1)
   (xc_b:=3/4) (R_b:=sqrt 2/4)
   (xc_t:=1/2) (R_t:=sqrt 2/2)
   (by norm_num) (by positivity) (by positivity)
   (by linarith) (by linarith) (by linarith) (by linarith)
   (fun x hx => Real.sqrt_le_sqrt (by rw[h5,h6];nlinarith[hx.1,hx.2]))
  rw[show SR=_ from rfl,h];congr 1
  have h1:(1-3/4)/(sqrt 2/4)=sin (π/4):=by
   rw[sin_pi_div_four];field_simp [h4.ne'];linarith[sq_sqrt two_pos.le]
  have h2:(1/2-3/4)/(sqrt 2/4)=-sin (π/4):=by
   rw[<- h1];ring
  have h3:(1-1/2)/(sqrt 2/2)=sin (π/4):=by
   rw[sin_pi_div_four];field_simp [h4.ne'];linarith[sq_sqrt two_pos.le]
  rw[h1,h2,h3,show (1/2-1/2:J)/(sqrt 2/2)=0 by ring,
   Real.arcsin_zero,Real.arcsin_neg,Real.arcsin_sin (by linarith[pi_pos]) (by linarith[pi_pos])]
  ring
 have hg:a8=SL∪SR:=by
  ext z;simp only [a8,SL,SR,mem_ofPred_eq,mem_union,mem_Icc,h5,h6];constructor
  ·rintro ⟨h0,h1,htop,hbl,hbr⟩
   by_cases hx : z.re<=1/2
   ·left
    have hh:0<=1/8-(z.re-1/4)^2:=(by nlinarith);have hj:0<=1/2-(z.re-1/2)^2:=(by nlinarith);exact ⟨⟨h0,hx⟩,sqrt_le_iff.mpr ⟨z.im_pos.le,hbl hx⟩,(le_sqrt z.im_pos.le hj).mpr htop⟩
   ·right
    have hk:1/2<=z.re:=le_of_not_ge hx;have hh:0<=1/8-(z.re-3/4)^2:=(by nlinarith);have hj:0<=1/2-(z.re-1/2)^2:=(by nlinarith);exact ⟨⟨hk,h1⟩,sqrt_le_iff.mpr ⟨z.im_pos.le,hbr hk⟩,(le_sqrt z.im_pos.le hj).mpr htop⟩
  ·rintro (⟨⟨h0,hx⟩,hbot,htop⟩ | ⟨⟨hx,h1⟩,hbot,htop⟩)
   ·have hh:0<=1/8-(z.re-1/4)^2:=by nlinarith
    have hj:0<=1/2-(z.re-1/2)^2:=by nlinarith
    have hl:1/8-(z.re-1/4)^2<=z.im^2:=by
     have:=sq_le_sq' (by linarith[sqrt_nonneg (1/8-(z.re-1/4)^2),z.im_pos]) hbot;rwa[sq_sqrt hh] at this
    have hm:z.im^2<=1/2-(z.re-1/2)^2:=by
     have:=sq_le_sq' (by linarith[z.im_pos,sqrt_nonneg (1/2-(z.re-1/2)^2)]) htop;rwa[sq_sqrt hj] at this
    refine ⟨h0,by linarith,hm,fun _ => hl,fun hx2 => by
     have he:z.re=1/2:=le_antisymm hx hx2;rw[he] at hl ⊢;linarith⟩
   ·have hh:0<=1/8-(z.re-3/4)^2:=by nlinarith
    have hj:0<=1/2-(z.re-1/2)^2:=by nlinarith
    have hl:1/8-(z.re-3/4)^2<=z.im^2:=by
     have:=sq_le_sq' (by linarith[sqrt_nonneg (1/8-(z.re-3/4)^2),z.im_pos]) hbot;rwa[sq_sqrt hh] at this
    have hm:z.im^2<=1/2-(z.re-1/2)^2:=by
     have:=sq_le_sq' (by linarith[z.im_pos,sqrt_nonneg (1/2-(z.re-1/2)^2)]) htop;rwa[sq_sqrt hj] at this
    refine ⟨by linarith,h1,hm,fun hx2 => by
     have he:z.re=1/2:=le_antisymm hx2 hx;rw[he] at hl ⊢;linarith,fun _ => hl⟩
 have hn:MeasurableSet SR:=by
  have ho:Continuous (fun z:H => z.re):=qcr
  have j5:Continuous (fun z:H => z.im):=qci
  exact ((isClosed_Icc.preimage ho).inter
   ((isClosed_le (qcs.comp (qkc.sub ((ho.sub qkc).pow 2))) j5).inter
    (isClosed_le j5 (qcs.comp (qkc.sub ((ho.sub qkc).pow 2)))))).measurableSet
 have u0:volume (SL∩SR)=0:=
  measure_mono_null (fun z hz => le_antisymm hz.1.1.2 hz.2.1.1) (ch (1/2))
 have u1:volume (SL∪SR)=volume SL+volume SR:=by
  have h:=measure_union_add_inter (μ:=volume) SL hn;rw[u0,add_zero] at h;exact h
 rw[hg,u1,h7,hf,<- ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring
noncomputable def ez:H ≃ᵢ H:=ak (5/16) (by norm_num) 0
noncomputable def e9:H ≃ᵢ H:=(ak (3/8) (by norm_num) 0).trans ad
noncomputable def ec:H ≃ᵢ H:=ez.trans aw
noncomputable def fe:H ≃ᵢ H:=e9.trans aw
noncomputable def dk:H ≃ᵢ H:=(ak (2/3) (by norm_num) 0).trans ay
noncomputable def dj:H ≃ᵢ H:=((ak (3/2) (by norm_num) 0).trans ad).trans ay
noncomputable def ca:H ≃ᵢ H:=dk.trans gL
noncomputable def dr:H ≃ᵢ H:=dj.trans gL
noncomputable def cb:H ≃ᵢ H:=dk.trans gR
noncomputable def dt:H ≃ᵢ H:=dj.trans gR
noncomputable def ib:Set H:=ez '' cs.pw
noncomputable def jj:Set H:=e9 '' co.pw
noncomputable def jn:Set H:=ec '' cs.pw
noncomputable def it:Set H:=fe '' co.pw
noncomputable def g6:Set H:=dk '' bm.pw
noncomputable def iv:Set H:=dj '' bp.pw
noncomputable def fw:Set H:=ca '' bm.pw
noncomputable def f8:Set H:=dr '' bp.pw
noncomputable def g7:Set H:=cb '' bm.pw
noncomputable def ff:Set H:=dt '' bp.pw
lemma jk:aw '' ib=jn:=by ext z;simp[ib,jn,ec,mem_image]
lemma jl:aw '' jj=it:=by ext z;simp[jj,it,fe,mem_image]
lemma k3:gL '' g6=fw:=by ext z;simp[g6,fw,ca,mem_image]
lemma l7:gL '' iv=f8:=by ext z;simp[iv,f8,dr,mem_image]
lemma k4:gR '' g6=g7:=by ext z;simp[g6,g7,cb,mem_image]
lemma l8:gR '' iv=ff:=by ext z;simp[iv,ff,dt,mem_image]
def ar (t:a3) (g:H ≃ᵢ H):Set H:=
 g '' (t.pw \ (bj t.q3 t.q5∪bj t.q3 t.q2))
noncomputable def tileP:Set H:=
 (a8 \ (ar co e9∪ar cs ec∪ar bp dj∪
  ar bm ca∪ar bm cb))∪
 (ib∪it∪g6∪f8∪ff)
lemma a9 {z:H} (hz:z ∈ g6):15/100 < z.re/\z.re < 30/100/\56/100 < z.im/\z.im < 78/100:=by
 obtain ⟨u,hu,rfl⟩:=hz;obtain ⟨hx1,hx2,hy1,hy2⟩:=bm.px hu;obtain ⟨hb1,hb2,hb3⟩:=d6
 have h0:((ak (2/3) (by norm_num) 0) u).re ∈ Icc (-4/100:J) 0:=by
  rw[a4];constructor <;> linarith[hx1,hx2,hb1]
 have h1:((ak (2/3) (by norm_num) 0) u).im ∈ Icc (66/100:J) (70/100):=by
  rw[ac];constructor <;> linarith[hy1,hy2,hb2,hb3]
 set w:=(ak (2/3) (by norm_num) 0) u;have h2:13/10 < (w.re+1)^2+w.im^2:=(by nlinarith[h0.1,h0.2,h1.1,h1.2]);have h3:(w.re+1)^2+w.im^2 < 155/100:=(by nlinarith[h0.1,h0.2,h1.1,h1.2]);have h4:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h5:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);change 15/100 < (ay w).re/\(ay w).re < 30/100/\56/100 < (ay w).im/\(ay w).im < 78/100;rw[ay,ci,iz];have h6:-6/10 < w.re^2+w.im^2-1:=(by nlinarith[h0.1,h0.2,h1.1,h1.2]);have h7:w.re^2+w.im^2-1 < -5/10:=(by nlinarith[h0.1,h0.2,h1.1,h1.2])
 refine ⟨?_,?_,?_,?_⟩
 ·
  have h8:(-35/100:J) < sqrt 2/2*(w.re^2+w.im^2-1)/((w.re+1)^2+w.im^2):=by
   rw[lt_div_iff₀ (by linarith)];nlinarith
  linarith
 ·
  have h8:sqrt 2/2*(w.re^2+w.im^2-1)/((w.re+1)^2+w.im^2) < -20/100:=by
   rw[div_lt_iff₀ (by linarith)];nlinarith
  linarith
 ·rw[lt_div_iff₀ (by linarith)];nlinarith[h1.1]
 ·rw[div_lt_iff₀ (by linarith)];nlinarith[h1.2]
lemma ab {z:H} (hz:z ∈ iv):70/100 < z.re/\z.re < 85/100/\56/100 < z.im/\z.im < 78/100:=by
 obtain ⟨u,hu,rfl⟩:=hz;obtain ⟨hx1,hx2,hy1,hy2⟩:=bp.px hu;obtain ⟨hb1,hb2,hb3⟩:=cw
 have h0:(ad (ak (3/2) (by norm_num) 0 u)).re ∈ Icc 0 (9/100:J):=by
  rw[reflIso_re,a4];constructor <;> linarith
 have h1:(ad (ak (3/2) (by norm_num) 0 u)).im ∈ Icc (148/100:J) (156/100):=by
  rw[reflIso_im,ac];constructor <;> linarith
 set w:=ad (ak (3/2) (by norm_num) 0 u);have h2:319/100 < (w.re+1)^2+w.im^2:=(by nlinarith[h0.1,h0.2,h1.1,h1.2]);have h3:(w.re+1)^2+w.im^2 < 363/100:=(by nlinarith[h0.1,h0.2,h1.1,h1.2]);have h4:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h5:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);change 70/100 < (ay w).re/\(ay w).re < 85/100/\56/100 < (ay w).im/\(ay w).im < 78/100;rw[ay,ci,iz];have h6:119/100 < w.re^2+w.im^2-1:=(by nlinarith[h0.1,h0.2,h1.1,h1.2]);have h7:w.re^2+w.im^2-1 < 145/100:=(by nlinarith[h0.1,h0.2,h1.1,h1.2])
 refine ⟨?_,?_,?_,?_⟩
 ·
  have h8:(20/100:J) < sqrt 2/2*(w.re^2+w.im^2-1)/((w.re+1)^2+w.im^2):=by
   rw[lt_div_iff₀ (by linarith)];nlinarith
  linarith
 ·
  have h8:sqrt 2/2*(w.re^2+w.im^2-1)/((w.re+1)^2+w.im^2) < 35/100:=by
   rw[div_lt_iff₀ (by linarith)];nlinarith
  linarith
 ·rw[lt_div_iff₀ (by linarith)];nlinarith[h1.1]
 ·rw[div_lt_iff₀ (by linarith)];nlinarith[h1.2]
lemma bx {z:H} (hz:z ∈ ib):-2/100 < z.re/\z.re<=0/\30/100 < z.im/\z.im < 33/100:=by
 obtain ⟨u,hu,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=cs.px hu;obtain ⟨b1,b2,b3⟩:=eh
 simp only [ez,a4,ac];constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]
lemma cd {z:H} (hz:z ∈ jj):0<=z.re/\z.re < 3/100/\37/100 < z.im/\z.im < 40/100:=by
 obtain ⟨u,hu,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=co.px hu;obtain ⟨b1,b2,b3⟩:=e8;simp only [e9,trans_apply,reflIso_re,reflIso_im,a4,ac]
 constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]
lemma cf {z:H} (hz:z ∈ jn):98/100 < z.re/\z.re<=1/\30/100 < z.im/\z.im < 33/100:=by
 rw[<- jk] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=bx hw;rw[dw,em];exact ⟨by linarith,by linarith,h3,h4⟩
lemma c4 {z:H} (hz:z ∈ it):1<=z.re/\z.re < 103/100/\37/100 < z.im/\z.im < 40/100:=by
 rw[<- jl] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=cd hw;rw[dw,em];exact ⟨by linarith,by linarith,h3,h4⟩
lemma bu {z:H} (hz:z ∈ fw):7/100 < z.re/\z.re < 15/100/\27/100 < z.im/\z.im < 40/100:=by
 rw[<- k3] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=a9 hw;rw[g5,gn];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma bn {z:H} (hz:z ∈ f8):35/100 < z.re/\z.re < 43/100/\27/100 < z.im/\z.im < 40/100:=by
 rw[<- l7] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=ab hw;rw[g5,gn];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma c3 {z:H} (hz:z ∈ g7):57/100 < z.re/\z.re < 65/100/\27/100 < z.im/\z.im < 40/100:=by
 rw[<- k4] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=a9 hw;rw[j0,j1];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma br {z:H} (hz:z ∈ ff):85/100 < z.re/\z.re < 93/100/\27/100 < z.im/\z.im < 40/100:=by
 rw[<- l8] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=ab hw;rw[j0,j1];exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma lf:jj ⊆ a8:=fun z hz => by
 obtain ⟨h1,h2,h3,h4⟩:=cd hz
 exact ⟨h1,by linarith,by nlinarith,fun _ => by nlinarith,fun hx => by linarith⟩
lemma lg:jn ⊆ a8:=fun z hz => by
 obtain ⟨h1,h2,h3,h4⟩:=cf hz
 exact ⟨by linarith,h2,by nlinarith,fun hx => by linarith,fun _ => by nlinarith⟩
lemma jo:iv ⊆ a8:=fun z hz => by
 obtain ⟨u,hu,rfl⟩:=hz;obtain ⟨h1,h2,h3,h4⟩:=ab ⟨u,hu,rfl⟩
 have h5:0<=(ad (ak (3/2) (by norm_num) 0 u)).re:=by
  rw[reflIso_re,a4];linarith[hu.1.2]
 have h6:(dj u).im^2<=1/2-((dj u).re-1/2)^2:=by
  have h7:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
  have h8:0<=(ay.symm (dj u)).re:=by
   change 0<=(ay.symm (ay (ad (ak (3/2) (by norm_num) 0 u)))).re;rw[ay.symm_apply_apply];exact h5
  rcases h8.eq_or_lt with h0 | hgt
  ·have:=(a2 (1/2) (sqrt 2/2) (by positivity) (dj u)).mp h0.symm
   rw[h7] at this;linarith
  ·have:=(ah (1/2) (sqrt 2/2) (by positivity) (dj u)).mp hgt
   rw[h7] at this;linarith
 exact ⟨by linarith,by linarith,h6,fun hx => by linarith,fun _ => by nlinarith⟩
lemma go:fw ⊆ a8:=fun z hz => by
 obtain ⟨h1,h2,h3,h4⟩:=bu hz;rw[<- k3] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨u,hu,rfl⟩:=hw
 have h5:(ak (2/3) (by norm_num) 0 u).re<=0:=by
  rw[a4];linarith[hu.1.2]
 have h6:1/2<=((dk u).re-1/2)^2+(dk u).im^2:=by
  have h7:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
  have h8:(ay.symm (dk u)).re<=0:=by
   change (ay.symm (ay (ak (2/3) (by norm_num) 0 u))).re<=0;rw[ay.symm_apply_apply];exact h5
  rcases h8.eq_or_lt with h0 | hlt
  ·have:=(a2 (1/2) (sqrt 2/2) (by positivity) (dk u)).mp h0
   rw[h7] at this;linarith
  ·have:=(ag (1/2) (sqrt 2/2) (by positivity) (dk u)).mp hlt
   rw[h7] at this;linarith
 have h9:1/8-((gL (dk u)).re-1/4)^2<=(gL (dk u)).im^2:=by
  rw[g5,gn];linarith
 exact ⟨by linarith,by linarith,by nlinarith,fun _ => h9,fun hx => by linarith⟩
lemma j2:g7 ⊆ a8:=fun z hz => by
 obtain ⟨h1,h2,h3,h4⟩:=c3 hz;rw[<- k4] at hz;obtain ⟨w,hw,rfl⟩:=hz;obtain ⟨u,hu,rfl⟩:=hw
 have h5:(ak (2/3) (by norm_num) 0 u).re<=0:=by
  rw[a4];linarith[hu.1.2]
 have h6:1/2<=((dk u).re-1/2)^2+(dk u).im^2:=by
  have h7:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
  have h8:(ay.symm (dk u)).re<=0:=by
   change (ay.symm (ay (ak (2/3) (by norm_num) 0 u))).re<=0;rw[ay.symm_apply_apply];exact h5
  rcases h8.eq_or_lt with h0 | hlt
  ·have:=(a2 (1/2) (sqrt 2/2) (by positivity) (dk u)).mp h0
   rw[h7] at this;linarith
  ·have:=(ag (1/2) (sqrt 2/2) (by positivity) (dk u)).mp hlt
   rw[h7] at this;linarith
 have h9:1/8-((gR (dk u)).re-3/4)^2<=(gR (dk u)).im^2:=by
  rw[j0,j1];linarith
 exact ⟨by linarith,by linarith,by nlinarith,fun hx => by linarith,fun _ => h9⟩
lemma kq:volume (ib∩a8)=0:=
 measure_mono_null (fun z hz => le_antisymm (bx hz.1).2.1 hz.2.1) (ch 0)
lemma kr:volume (it∩a8)=0:=
 measure_mono_null (fun z hz => le_antisymm hz.2.2.1 (c4 hz.1).1) (ch 1)
lemma fb (xc R:J) (hR:0 < R):volume {z:H | (z.re-xc)^2+z.im^2=R^2}=0:=by
 have h0:MeasurableSet {z:H | (z.re-xc)^2+z.im^2=R^2}:=
  (isClosed_eq (((qcr).sub qkc).pow 2 |>.add
   ((qci).pow 2)) qkc).measurableSet
 rw[<- bf (az xc R hR).symm _ h0]
 exact measure_mono_null (fun w hw => by
  obtain ⟨z,hz,rfl⟩:=hw;exact (a2 xc R hR z).mpr hz)
  (ch 0)
lemma ks:volume (g6∩a8)=0:=by
 refine measure_mono_null (fun z hz => ?_) (fb (1/2) (sqrt 2/2) (by positivity))
 have h1:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num);rw[h1];obtain ⟨u,hu,rfl⟩:=hz.1
 have h2:(ay.symm (dk u)).re<=0:=by
  change (ay.symm (ay (ak (2/3) (by norm_num) 0 u))).re<=0;rw[ay.symm_apply_apply,a4];linarith[hu.1.2]
 have h3:1/2<=((dk u).re-1/2)^2+(dk u).im^2:=by
  rcases h2.eq_or_lt with h0 | hlt
  ·have:=(a2 (1/2) (sqrt 2/2) (by positivity) (dk u)).mp h0
   rw[h1] at this;linarith
  ·have:=(ag (1/2) (sqrt 2/2) (by positivity) (dk u)).mp hlt
   rw[h1] at this;linarith
 change ((dk u).re-1/2)^2+(dk u).im^2=1/2;linarith[hz.2.2.2.1]
lemma ki:volume (f8∩a8)=0:=by
 refine measure_mono_null (fun z hz => ?_) (fb (1/4) (sqrt 2/4) (by positivity))
 have h1:(sqrt 2/4)^2=1/8:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num);rw[h1];have hb:=bn hz.1;rw[<- l7] at hz;obtain ⟨w,hw,rfl⟩:=hz.1
 have h2:(w.re-1/2)^2+w.im^2<=1/2:=by
  obtain ⟨u,hu,rfl⟩:=hw
  have h3:0<=(ay.symm (dj u)).re:=by
   change 0<=(ay.symm (ay (ad (ak (3/2) (by norm_num) 0 u)))).re;rw[ay.symm_apply_apply,reflIso_re,a4];linarith[hu.1.2]
  have h4:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
  rcases h3.eq_or_lt with h0 | hgt
  ·have:=(a2 (1/2) (sqrt 2/2) (by positivity) (dj u)).mp h0.symm
   rw[h4] at this;linarith
  ·have:=(ah (1/2) (sqrt 2/2) (by positivity) (dj u)).mp hgt
   rw[h4] at this;linarith
 have h5:=hz.2.2.2.2.1 (by linarith[hb.2.1]);change ((gL w).re-1/4)^2+(gL w).im^2=1/8;rw[g5,gn] at h5 ⊢;linarith
lemma kj:volume (ff∩a8)=0:=by
 refine measure_mono_null (fun z hz => ?_) (fb (3/4) (sqrt 2/4) (by positivity))
 have h1:(sqrt 2/4)^2=1/8:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num);rw[h1];have hb:=br hz.1;rw[<- l8] at hz;obtain ⟨w,hw,rfl⟩:=hz.1
 have h2:(w.re-1/2)^2+w.im^2<=1/2:=by
  obtain ⟨u,hu,rfl⟩:=hw
  have h3:0<=(ay.symm (dj u)).re:=by
   change 0<=(ay.symm (ay (ad (ak (3/2) (by norm_num) 0 u)))).re;rw[ay.symm_apply_apply,reflIso_re,a4];linarith[hu.1.2]
  have h4:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
  rcases h3.eq_or_lt with h0 | hgt
  ·have:=(a2 (1/2) (sqrt 2/2) (by positivity) (dj u)).mp h0.symm
   rw[h4] at this;linarith
  ·have:=(ah (1/2) (sqrt 2/2) (by positivity) (dj u)).mp hgt
   rw[h4] at this;linarith
 have h5:=hz.2.2.2.2.2 (by linarith[hb.1]);change ((gR w).re-3/4)^2+(gR w).im^2=1/8;rw[j0,j1] at h5 ⊢;linarith
theorem volume_tileP:volume tileP=ENNReal.ofReal (π/2):=by
 have h0:∀ (t:a3) (g:H ≃ᵢ H),MeasurableSet (g '' t.pw):=fun t g => by
  have h3:Continuous (fun z:H => z.re):=qcr
  have h4:Continuous (fun z:H => z.im):=qci
  have hc:IsClosed t.pw:=
   (isClosed_Icc.preimage h3).inter
    ((isClosed_le (qcs.comp (qkc.sub (h3.pow 2))) h4).inter
     (isClosed_le h4 (qcs.comp (qkc.sub ((h3.sub qkc).pow 2)))))
  exact g.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr hc.measurableSet
 have h5:∀ (t:a3) (g:H ≃ᵢ H),volume (ar t g)=volume (g '' t.pw):=fun t g => by
  have h6:ar t g ⊆ g '' t.pw:=image_mono Set.diff_subset
  have h7:(g '' t.pw) \ ar t g ⊆ g '' bj t.q3 t.q5∪g '' bj t.q3 t.q2:=by
   rintro z ⟨⟨u,hu,rfl⟩,hnot⟩
   by_cases h1 : u ∈ bj t.q3 t.q5∪bj t.q3 t.q2
   ·rcases h1 with h1 | h1;exact Or.inl ⟨u,h1,rfl⟩;exact Or.inr ⟨u,h1,rfl⟩
   ·exact absurd ⟨u,⟨hu,h1⟩,rfl⟩ hnot
  have h8:volume ((g '' t.pw) \ ar t g)=0:=by
   refine measure_mono_null h7 (measure_union_null ?_ ?_)
   ·rw[dq];exact fu _ _
   ·rw[dq];exact fu _ _
  have h9:MeasurableSet (ar t g):=by
   have h3:Continuous (fun z:H => z.re):=qcr
   have h4:Continuous (fun z:H => z.im):=qci
   have hc:IsClosed t.pw:=
    (isClosed_Icc.preimage h3).inter
     ((isClosed_le (qcs.comp (qkc.sub (h3.pow 2))) h4).inter
      (isClosed_le h4 (qcs.comp (qkc.sub ((h3.sub qkc).pow 2)))))
   have hf:IsClosed (bj t.q3 t.q5):=
    isClosed_eq ((qkc.dist continuous_id).add (continuous_id.dist qkc)) qkc
   have hg:IsClosed (bj t.q3 t.q2):=
    isClosed_eq ((qkc.dist continuous_id).add (continuous_id.dist qkc)) qkc
   exact g.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr
    (hc.measurableSet.diff (hf.union hg).measurableSet)
  have hh:volume (ar t g)<=volume (g '' t.pw):=measure_mono h6
  have hj:volume (g '' t.pw)<=volume (ar t g):=by
   calc volume (g '' t.pw)
        <=volume (ar t g∪((g '' t.pw) \ ar t g)):=
         measure_mono (fun z hz => by by_cases hm : z ∈ ar t g;exact Or.inl hm;exact Or.inr ⟨hz,hm⟩)
       _<=volume (ar t g)+volume ((g '' t.pw) \ ar t g):=measure_union_le _ _
       _=volume (ar t g):=by rw[h8,add_zero]
  exact le_antisymm hh hj
 let Dset:=jj∪jn∪iv∪fw∪g7;let Dcut:=ar co e9∪ar cs ec∪ar bp dj∪ar bm ca∪ar bm cb;let Bset:=ib∪it∪g6∪f8∪ff
 have hk:Dset ⊆ a8:=by
  intro z hz;rcases hz with ((((h | h) | h) | h) | h)
  ·exact lf h
  ·exact lg h
  ·exact jo h
  ·exact go h
  ·exact j2 h
 have hl:volume (Bset∩a8)=0:=by
  have h6:Bset∩a8 ⊆
    (ib∩a8)∪(it∩a8)∪(g6∩a8)∪
    (f8∩a8)∪(ff∩a8):=by
   intro z ⟨hb,hbp⟩;rcases hb with ((((h | h) | h) | h) | h)
   ·exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h,hbp⟩)))
   ·exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h,hbp⟩)))
   ·exact Or.inl (Or.inl (Or.inr ⟨h,hbp⟩))
   ·exact Or.inl (Or.inr ⟨h,hbp⟩)
   ·exact Or.inr ⟨h,hbp⟩
  exact measure_mono_null h6 (measure_union_null (measure_union_null
   (measure_union_null (measure_union_null kq kr)
    ks) ki) kj)
 have hn:volume Dset=ENNReal.ofReal (5*bc):=by
  have ho:Disjoint jj jn:=disjoint_left.mpr fun z h1 h2 => by linarith[(cd h1).2.1,(cf h2).1]
  have j5:Disjoint (jj∪jn) iv:=disjoint_left.mpr fun z h1 h2 => by
   have ht:=(ab h2).2.2.1
   rcases h1 with h1 | h1
   ·linarith[(cd h1).2.2.2]
   ·linarith[(cf h1).2.2.2]
  have u0:Disjoint (jj∪jn∪iv) fw:=disjoint_left.mpr fun z h1 h2 => by
   have hb:=bu h2
   rcases h1 with ((h1 | h1) | h1)
   ·linarith[(cd h1).2.1,hb.1]
   ·linarith[(cf h1).1,hb.2.1]
   ·linarith[(ab h1).2.2.1,hb.2.2.2]
  have u1:Disjoint (jj∪jn∪iv∪fw) g7:=disjoint_left.mpr fun z h1 h2 => by
   have hb:=c3 h2
   rcases h1 with (((h1 | h1) | h1) | h1)
   ·linarith[(cd h1).2.1,hb.1]
   ·linarith[(cf h1).1,hb.2.1]
   ·linarith[(ab h1).2.2.1,hb.2.2.2]
   ·linarith[(bu h1).2.1,hb.1]
  rw[measure_union u1 (h0 _ _),measure_union u0 (h0 _ _),
   measure_union j5 (h0 _ _),measure_union ho (h0 _ _),
   jj,jn,iv,fw,g7,
   bf e9 _ (by exact isClosed_Icc.preimage (qcr) |>.inter (isClosed_le (qcs.comp (qkc.sub ((qcr).pow 2))) (qci) |>.inter (isClosed_le (qci) (qcs.comp (qkc.sub (((qcr).sub qkc).pow 2))))) |>.measurableSet),
   bf ec _ (by exact isClosed_Icc.preimage (qcr) |>.inter (isClosed_le (qcs.comp (qkc.sub ((qcr).pow 2))) (qci) |>.inter (isClosed_le (qci) (qcs.comp (qkc.sub (((qcr).sub qkc).pow 2))))) |>.measurableSet),
   bf dj _ (by exact isClosed_Icc.preimage (qcr) |>.inter (isClosed_le (qcs.comp (qkc.sub ((qcr).pow 2))) (qci) |>.inter (isClosed_le (qci) (qcs.comp (qkc.sub (((qcr).sub qkc).pow 2))))) |>.measurableSet),
   bf ca _ (by exact isClosed_Icc.preimage (qcr) |>.inter (isClosed_le (qcs.comp (qkc.sub ((qcr).pow 2))) (qci) |>.inter (isClosed_le (qci) (qcs.comp (qkc.sub (((qcr).sub qkc).pow 2))))) |>.measurableSet),
   bf cb _ (by exact isClosed_Icc.preimage (qcr) |>.inter (isClosed_le (qcs.comp (qkc.sub ((qcr).pow 2))) (qci) |>.inter (isClosed_le (qci) (qcs.comp (qkc.sub (((qcr).sub qkc).pow 2))))) |>.measurableSet),
   nq,np,ns,nr,
   <- ENNReal.ofReal_add ck.le ck.le,
   <- ENNReal.ofReal_add (by linarith[ck]) ck.le,
   <- ENNReal.ofReal_add (by linarith[ck]) ck.le,
   <- ENNReal.ofReal_add (by linarith[ck]) ck.le]
  congr 1;ring
 have u2:volume Bset=ENNReal.ofReal (5*bc):=by
  have ho:Disjoint ib it:=disjoint_left.mpr fun z h1 h2 => by linarith[(bx h1).2.1,(c4 h2).1]
  have j5:Disjoint (ib∪it) g6:=disjoint_left.mpr fun z h1 h2 => by
   have ht:=(a9 h2).2.2.1
   rcases h1 with h1 | h1
   ·linarith[(bx h1).2.2.2]
   ·linarith[(c4 h1).2.2.2]
  have u0:Disjoint (ib∪it∪g6) f8:=disjoint_left.mpr fun z h1 h2 => by
   have hb:=bn h2
   rcases h1 with ((h1 | h1) | h1)
   ·linarith[(bx h1).2.1,hb.1]
   ·linarith[(c4 h1).1,hb.2.1]
   ·linarith[(a9 h1).2.2.1,hb.2.2.2]
  have u1:Disjoint (ib∪it∪g6∪f8) ff:=disjoint_left.mpr fun z h1 h2 => by
   have hb:=br h2
   rcases h1 with (((h1 | h1) | h1) | h1)
   ·linarith[(bx h1).2.1,hb.1]
   ·linarith[(c4 h1).1,hb.2.1]
   ·linarith[(a9 h1).2.2.1,hb.2.2.2]
   ·linarith[(bn h1).2.1,hb.1]
  have hm:∀ t:a3,MeasurableSet t.pw:=fun t => by
   have h3:Continuous (fun z:H => z.re):=qcr
   have h4:Continuous (fun z:H => z.im):=qci
   exact (isClosed_Icc.preimage h3).inter
    ((isClosed_le (qcs.comp (qkc.sub (h3.pow 2))) h4).inter
     (isClosed_le h4 (qcs.comp (qkc.sub ((h3.sub qkc).pow 2)))))
    |>.measurableSet
  rw[measure_union u1 (h0 _ _),measure_union u0 (h0 _ _),
   measure_union j5 (h0 _ _),measure_union ho (h0 _ _),
   ib,it,g6,f8,ff,
   bf ez _ (hm cs),bf fe _ (hm co),
   bf dk _ (hm bm),bf dr _ (hm bp),
   bf dt _ (hm bp),
   np,nq,nr,ns,
   <- ENNReal.ofReal_add ck.le ck.le,
   <- ENNReal.ofReal_add (by linarith[ck]) ck.le,
   <- ENNReal.ofReal_add (by linarith[ck]) ck.le,
   <- ENNReal.ofReal_add (by linarith[ck]) ck.le]
  congr 1;ring
 have u3:volume Dcut=volume Dset:=by
  have h6:Dcut ⊆ Dset:=by
   intro z hz;rcases hz with ((((h | h) | h) | h) | h)
   ·exact Or.inl (Or.inl (Or.inl (Or.inl (image_mono Set.diff_subset h))))
   ·exact Or.inl (Or.inl (Or.inl (Or.inr (image_mono Set.diff_subset h))))
   ·exact Or.inl (Or.inl (Or.inr (image_mono Set.diff_subset h)))
   ·exact Or.inl (Or.inr (image_mono Set.diff_subset h))
   ·exact Or.inr (image_mono Set.diff_subset h)
  have h7:Dset \ Dcut ⊆
    (jj \ ar co e9)∪(jn \ ar cs ec)∪(iv \ ar bp dj)∪
    (fw \ ar bm ca)∪(g7 \ ar bm cb):=by
   intro z ⟨hd,hnot⟩
   rcases hd with ((((h | h) | h) | h) | h)
   ·exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h,fun hc => hnot (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩)))
   ·exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h,fun hc => hnot (Or.inl (Or.inl (Or.inl (Or.inr hc))))⟩)))
   ·exact Or.inl (Or.inl (Or.inr ⟨h,fun hc => hnot (Or.inl (Or.inl (Or.inr hc)))⟩))
   ·exact Or.inl (Or.inr ⟨h,fun hc => hnot (Or.inl (Or.inr hc))⟩)
   ·exact Or.inr ⟨h,fun hc => hnot (Or.inr hc)⟩
  have u4:∀ (t:a3) (g:H ≃ᵢ H),volume ((g '' t.pw) \ ar t g)=0:=fun t g => by
   have hd:(g '' t.pw) \ ar t g ⊆ g '' bj t.q3 t.q5∪g '' bj t.q3 t.q2:=by
    rintro z ⟨⟨u,hu,rfl⟩,hnot⟩
    by_cases h1 : u ∈ bj t.q3 t.q5∪bj t.q3 t.q2
    ·rcases h1 with h1 | h1;exact Or.inl ⟨u,h1,rfl⟩;exact Or.inr ⟨u,h1,rfl⟩
    ·exact absurd ⟨u,⟨hu,h1⟩,rfl⟩ hnot
   refine measure_mono_null hd (measure_union_null ?_ ?_)
   ·rw[dq];exact fu _ _
   ·rw[dq];exact fu _ _
  have h8:volume (Dset \ Dcut)=0:=
   measure_mono_null h7 (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (u4 co e9) (u4 cs ec)) (u4 bp dj))
    (u4 bm ca)) (u4 bm cb))
  refine le_antisymm (measure_mono h6) ?_
  calc volume Dset
       <=volume (Dcut∪(Dset \ Dcut)):=measure_mono fun z hz => by
        by_cases hm : z ∈ Dcut;exact Or.inl hm;exact Or.inr ⟨hz,hm⟩
      _<=volume Dcut+volume (Dset \ Dcut):=measure_union_le _ _
      _=volume Dcut:=by rw[h8,add_zero]
 have u5:Dcut ⊆ a8:=fun z hz => hk (by
  rcases hz with ((((h | h) | h) | h) | h)
  ·exact Or.inl (Or.inl (Or.inl (Or.inl (image_mono Set.diff_subset h))))
  ·exact Or.inl (Or.inl (Or.inl (Or.inr (image_mono Set.diff_subset h))))
  ·exact Or.inl (Or.inl (Or.inr (image_mono Set.diff_subset h)))
  ·exact Or.inl (Or.inr (image_mono Set.diff_subset h))
  ·exact Or.inr (image_mono Set.diff_subset h))
 have u6:MeasurableSet Dcut:=by
  have u7:∀ (t:a3) (g:H ≃ᵢ H),MeasurableSet (ar t g):=fun t g => by
   have h3:Continuous (fun z:H => z.re):=qcr
   have h4:Continuous (fun z:H => z.im):=qci
   have hc:IsClosed t.pw:=
    (isClosed_Icc.preimage h3).inter
     ((isClosed_le (qcs.comp (qkc.sub (h3.pow 2))) h4).inter
      (isClosed_le h4 (qcs.comp (qkc.sub ((h3.sub qkc).pow 2)))))
   have hf:IsClosed (bj t.q3 t.q5):=
    isClosed_eq ((qkc.dist continuous_id).add (continuous_id.dist qkc)) qkc
   have hg:IsClosed (bj t.q3 t.q2):=
    isClosed_eq ((qkc.dist continuous_id).add (continuous_id.dist qkc)) qkc
   exact g.toHomeomorph.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr
    (hc.measurableSet.diff (hf.union hg).measurableSet)
  exact ((((u7 co e9).union (u7 cs ec)).union (u7 bp dj)).union (u7 bm ca)).union (u7 bm cb)
 have u8:MeasurableSet Bset:=
  ((((h0 cs ez).union (h0 co fe)).union (h0 bm dk)).union
   (h0 bp dr)).union (h0 bp dt)
 have u9:volume (a8 \ Dcut)=ENNReal.ofReal (π/2-5*bc):=by
  have ua:volume Dcut≠⊤:=by rw[u3,hn];exact ENNReal.ofReal_ne_top
  rw[measure_diff u5 u6.nullMeasurableSet ua,
   lc,u3,hn,
   <- ENNReal.ofReal_sub _ (by linarith[ck])]
 have ub:volume ((a8 \ Dcut)∩Bset)=0:=by
  have h6:(a8 \ Dcut)∩Bset ⊆ Bset∩a8:=fun z hz => ⟨hz.2,hz.1.1⟩
  exact measure_mono_null h6 hl
 have uc:volume tileP=volume (a8 \ Dcut)+volume Bset:=by
  change volume ((a8 \ Dcut)∪Bset)=_;have h:=measure_union_add_inter (μ:=volume) (a8 \ Dcut) u8;rw[ub,add_zero] at h;exact h
 rw[uc,u9,u2,<- ENNReal.ofReal_add (by unfold bc;linarith[pi_pos]) (by linarith[ck])];congr 1;ring
lemma b6 (a b c:H):b8 a b c=b8 c b a:=by
 simp only [b8,dist_comm a c,mul_comm]
lemma fg {y:J} (hy:0 < y) (hy1:y < 1) (r:H) (hr:r≠ptI):b8 (mkH 0 y hy) ptI r=π - b8 (mkH 0 2 (by norm_num)) ptI r:=by
 let R:=b0 0 1 (by norm_num);have h0:R ptI=ptI:=de 0 1 (by norm_num)
 have h1:R (mkH 0 y hy)=mkH 0 (1/y) (one_div_pos.mpr hy):=am
  (by rw[di];simp)
  (by
    rw[f7];simp only [mkH_re,mkH_im]
    rw[show (-(1:J)*0+0)^2+(-(1:J)*y)^2=y^2 by ring]
    field_simp [hy.ne'])
 have h2:R r≠ptI:=fun h => hr (R.injective (h.trans h0.symm))
 have h3:1 < 1/y:=one_lt_one_div hy hy1
 rw[<- ax R,h0,h1,b9 h3 (R r) h2,
  b9 (by norm_num:(1:J) < 2) r hr]
 have h4:(R r).re=-r.re/(r.re^2+r.im^2):=by
  rw[di];simp only [neg_mul,one_mul,zero_add,neg_sq,zero_pow two_ne_zero,zero_sub,
   one_pow,sub_zero,zero_mul]
  congr 1;ring
 have h5:(R r).im=r.im/(r.re^2+r.im^2):=by
  rw[f7];simp only [neg_mul,one_mul,zero_add,neg_sq];congr 1;ring
 have h6:0 < r.re^2+r.im^2:=by positivity [r.im_pos]
 have h7:((R r).re^2+(R r).im^2-1)/
   sqrt (((R r).re^2+(R r).im^2-1)^2+4*(R r).re^2)=
   -((r.re^2+r.im^2-1)/
    sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2)):=by
  rw[h4,h5]
  have h8:(-r.re/(r.re^2+r.im^2))^2+(r.im/(r.re^2+r.im^2))^2=
    1/(r.re^2+r.im^2):=by field_simp [h6.ne']
  have h9:1/(r.re^2+r.im^2)-1=-(r.re^2+r.im^2-1)/(r.re^2+r.im^2):=by
   field_simp [h6.ne'];ring
  have hf:(-(r.re^2+r.im^2-1)/(r.re^2+r.im^2))^2+
    4*(-r.re/(r.re^2+r.im^2))^2=
    ((r.re^2+r.im^2-1)^2+4*r.re^2)/(r.re^2+r.im^2)^2:=by
   field_simp [h6.ne']
  rw[h8,h9,hf,Real.sqrt_div (by positivity),Real.sqrt_sq h6.le];field_simp [h6.ne']
 rw[h7,Real.arccos_neg]
lemma cl (t:a3) (z:H):z ∈ t.pw \ (bj t.q3 t.q5∪bj t.q3 t.q2)↔ z.re<=0/\(t.oq.symm z).re < 0/\0 < (t.os.symm z).re:=by
 rw[mem_diff,t.pj]
 have h0:z ∈ t.pw->(z ∈ bj t.q3 t.q5↔(t.oq.symm z).re=0):=fun hz => by
  have hB:t.q3=t.oq (mkH 0 ((t.oq.symm t.q3).im) (t.oq.symm t.q3).im_pos):=by
   have h4:(t.oq.symm t.q3).re=0:=
    (a2 0 1 one_pos t.q3).mpr (by
     simp[a3.q3];linarith[t.q1])
   calc t.q3=t.oq (t.oq.symm t.q3):=(t.oq.apply_symm_apply _).symm
        _=t.oq (mkH 0 ((t.oq.symm t.q3).im) (t.oq.symm t.q3).im_pos):=
          qca t.oq (am (by simpa[mkH_re] using h4) rfl)
  have hC:t.q5=t.oq (mkH 0 ((t.oq.symm t.q5).im) (t.oq.symm t.q5).im_pos):=by
   have h4:(t.oq.symm t.q5).re=0:=
    (a2 0 1 one_pos t.q5).mpr (by simp[a3.q5])
   calc t.q5=t.oq (t.oq.symm t.q5):=(t.oq.apply_symm_apply _).symm
        _=t.oq (mkH 0 ((t.oq.symm t.q5).im) (t.oq.symm t.q5).im_pos):=
          qca t.oq (am (by simpa[mkH_re] using h4) rfl)
  have h5:(t.oq.symm t.q3).im<=(t.oq.symm t.q5).im:=by
   have h6:(t.oq.symm t.q3).re=0:=
    (a2 0 1 one_pos t.q3).mpr (by
     simp[a3.q3];linarith[t.q1])
   have h7:(t.oq.symm t.q5).re=0:=
    (a2 0 1 one_pos t.q5).mpr (by simp[a3.q5])
   have h8:(t.oq (mkH 0 (t.oq.symm t.q3).im (t.oq.symm t.q3).im_pos)).re=-t.thA:=by
    rw[<- hB];rfl
   have h9:(t.oq (mkH 0 (t.oq.symm t.q5).im (t.oq.symm t.q5).im_pos)).re=0:=by
    rw[<- hC];rfl
   change (az 0 1 one_pos _).re=-t.thA at h8;change (az 0 1 one_pos _).re=0 at h9;rw[ci] at h8 h9;simp only [mkH_re,mkH_im,zero_add,one_mul,one_pow,zero_pow two_ne_zero] at h8 h9;set yb:=(t.oq.symm t.q3).im;set yc:=(t.oq.symm t.q5).im;have hf:0 < yb:=(t.oq.symm t.q3).im_pos;have hg:0 < yc:=(t.oq.symm t.q5).im_pos
   have h1:yb^2 < 1:=by
    have:(yb^2-1)/(1+yb^2) < 0:=by linarith[t.q0]
    have:=(div_neg_iff.mp this).resolve_left (fun c => by linarith) |>.1;linarith
   have h2:yc^2=1:=by
    have:=(div_eq_zero_iff.mp (by linarith:(yc^2-1)/(1+yc^2)=0)).resolve_right (by positivity);linarith
   nlinarith
  rw[hB,hC];change z ∈ bj (az 0 1 one_pos _) (az 0 1 one_pos _)↔_;rw[ig 0 1 one_pos _ _ h5];constructor
  ·rintro ⟨hc,_,_⟩;exact (a2 0 1 one_pos z).mpr hc
  ·intro h4
   have hh:(t.oq (mkH 0 _ _)).re=t.q3.re:=qca UpperHalfPlane.re hB.symm;have hj:(t.oq (mkH 0 _ _)).re=t.q5.re:=qca UpperHalfPlane.re hC.symm
   exact ⟨(a2 0 1 one_pos z).mp h4,
    by change (t.oq _).re<=z.re;rw[<- hB];exact hz.1.1,
    by change z.re<=(t.oq _).re;rw[<- hC];exact hz.1.2⟩
 have hk:z ∈ t.pw->(z ∈ bj t.q3 t.q2↔(t.os.symm z).re=0):=fun hz => by
  have h6:(t.os.symm t.q3).re=0:=
   (a2 t.xc t.Rt t.ot t.q3).mpr (by
    simp[a3.q3];linarith[t.q4])
  have hl:(t.os.symm t.q2).re=0:=
   (a2 t.xc t.Rt t.ot t.q2).mpr (by
    simp[a3.q2];linarith[t.ou])
  have hB:t.q3=t.os (mkH 0 (t.os.symm t.q3).im (t.os.symm t.q3).im_pos):=by
   calc t.q3=t.os (t.os.symm t.q3):=(t.os.apply_symm_apply _).symm
        _=t.os (mkH 0 (t.os.symm t.q3).im (t.os.symm t.q3).im_pos):=
          qca t.os (am (by simpa[mkH_re] using h6) rfl)
  have hA:t.q2=t.os (mkH 0 (t.os.symm t.q2).im (t.os.symm t.q2).im_pos):=by
   calc t.q2=t.os (t.os.symm t.q2):=(t.os.apply_symm_apply _).symm
        _=t.os (mkH 0 (t.os.symm t.q2).im (t.os.symm t.q2).im_pos):=
          qca t.os (am (by simpa[mkH_re] using hl) rfl)
  have h5:(t.os.symm t.q3).im<=(t.os.symm t.q2).im:=by
   have h8:(t.os (mkH 0 (t.os.symm t.q3).im (t.os.symm t.q3).im_pos)).re=-t.thA:=by
    rw[<- hB];rfl
   have hm:(t.os (mkH 0 (t.os.symm t.q2).im (t.os.symm t.q2).im_pos)).re=0:=by
    rw[<- hA];rfl
   change (az t.xc t.Rt t.ot _).re=-t.thA at h8;change (az t.xc t.Rt t.ot _).re=0 at hm;rw[ci] at h8 hm;simp only [mkH_re,mkH_im,zero_add,one_pow,zero_pow two_ne_zero] at h8 hm;set yb:=(t.os.symm t.q3).im;set ya:=(t.os.symm t.q2).im;have hf:0 < yb:=(t.os.symm t.q3).im_pos;have hn:0 < ya:=(t.os.symm t.q2).im_pos
   have ho:t.Rt*(ya^2-1)/(1+ya^2)-t.Rt*(yb^2-1)/(1+yb^2)=
     2*t.Rt*(ya-yb)*(ya+yb)/((1+ya^2)*(1+yb^2)):=by
    field_simp [(show 0 < 1+ya^2 by positivity).ne',(show 0 < 1+yb^2 by positivity).ne'];ring
   have j5:0 < 2*t.Rt*(ya-yb)*(ya+yb)/((1+ya^2)*(1+yb^2)):=by
    linarith[t.q0]
   have u0:0 < 2*t.Rt*(ya-yb)*(ya+yb):=
    (div_pos_iff_of_pos_right (mul_pos (by positivity) (by positivity))).mp j5
   by_contra hlt;push Not at hlt
   have:2*t.Rt*(ya-yb)*(ya+yb) < 0:=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith[t.ot]) (by linarith)) (by linarith)
   linarith
  rw[hB,hA];change z ∈ bj (az t.xc t.Rt t.ot _) (az t.xc t.Rt t.ot _)↔_;rw[ig t.xc t.Rt t.ot _ _ h5];constructor
  ·rintro ⟨hc,_,_⟩;exact (a2 t.xc t.Rt t.ot z).mpr hc
  ·intro h4
   exact ⟨(a2 t.xc t.Rt t.ot z).mp h4,
    by change (t.os _).re<=z.re;rw[<- hB];exact hz.1.1,
    by change z.re<=(t.os _).re;rw[<- hA];exact hz.1.2⟩
 constructor
 ·rintro ⟨⟨h1,h2,h3⟩,hnot⟩
  have hz:z ∈ t.pw:=(t.pj z).mpr ⟨h1,h2,h3⟩
  exact ⟨h1,lt_of_le_of_ne h2 (fun he => hnot (Or.inl ((h0 hz).mpr he))),
   lt_of_le_of_ne h3 (fun he => hnot (Or.inr ((hk hz).mpr he.symm)))⟩
 ·rintro ⟨h1,h2,h3⟩
  have hz:z ∈ t.pw:=(t.pj z).mpr ⟨h1,h2.le,h3.le⟩
  refine ⟨⟨h1,h2.le,h3.le⟩,fun h => ?_⟩
  rcases h with hb | ha
  ·linarith[(h0 hz).mp hb]
  ·linarith[(hk hz).mp ha]
lemma kc (t:a3):IsClosed t.pw:=by
 have h0:Continuous (fun z:H => z.re):=qcr
 have h1:Continuous (fun z:H => z.im):=qci
 exact (isClosed_Icc.preimage h0).inter
  ((isClosed_le (qcs.comp (qkc.sub (h0.pow 2))) h1).inter
   (isClosed_le h1 (qcs.comp (qkc.sub ((h0.sub qkc).pow 2)))))
lemma n7 {z:H} (hz:z ∈ a8):(e9.symm z).re<=0:=by
 change (ak (3/8) (by norm_num) 0 |>.symm (ad.symm z)).re<=0
 have h0:(ak (3/8) (by norm_num) 0 (ak (3/8) (by norm_num) 0 |>.symm (ad.symm z))).re=
   (ad.symm z).re:=qca UpperHalfPlane.re ((ak (3/8) (by norm_num) 0).apply_symm_apply _)
 rw[a4] at h0
 have hr:(ad.symm z).re=-z.re:=by
  have:=qca UpperHalfPlane.re (ad.apply_symm_apply z);rw[reflIso_re] at this;linarith
 linarith[hz.1]
lemma n8 {z:H} (hz:z ∈ a8):(ec.symm z).re<=0:=by
 have hs:=qca UpperHalfPlane.re (aw.apply_symm_apply z);rw[dw] at hs;have h1:=qca UpperHalfPlane.re (ez.apply_symm_apply (aw.symm z));rw[ez,a4] at h1;change 5/16*(ez.symm (aw.symm z)).re+0=(aw.symm z).re at h1;change (ez.symm (aw.symm z)).re<=0;linarith[hz.2.1]
lemma n9 {z:H} (hz:z ∈ a8):(dj.symm z).re<=0:=by
 have h1:=qca UpperHalfPlane.re (ak (3/2) (by norm_num) 0 |>.apply_symm_apply (ad.symm (ay.symm z)))
 rw[a4] at h1
 have hr:(ad.symm (ay.symm z)).re=-(ay.symm z).re:=by
  have:=qca UpperHalfPlane.re (ad.apply_symm_apply (ay.symm z));rw[reflIso_re] at this;linarith
 have h2:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
 have h3:0<=(ay.symm z).re:=by
  rcases (lt_or_eq_of_le (show (z.re-1/2)^2+z.im^2<=(sqrt 2/2)^2 by
   rw[h2];linarith[hz.2.2.1])).symm with h0 | hlt
  ·exact ((a2 (1/2) (sqrt 2/2) (by positivity) z).mpr h0).symm.le
  ·exact ((ah (1/2) (sqrt 2/2) (by positivity) z).mpr hlt).le
 change ((ak (3/2) (by norm_num) 0).symm (ad.symm (ay.symm z))).re<=0;linarith
lemma mt {z:H} (hz:z ∈ a8):z.re<=1/2->(ca.symm z).re<=0:=fun hx => by
 have h1:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm (gL.symm z)));rw[a4] at h1;have h2:=qca UpperHalfPlane.re (gL.apply_symm_apply z);have h3:=qca UpperHalfPlane.im (gL.apply_symm_apply z);rw[g5] at h2;rw[gn] at h3;have h4:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num)
 have h5:(ay.symm (gL.symm z)).re<=0:=by
  have h6:(sqrt 2/2)^2<=((gL.symm z).re-1/2)^2+(gL.symm z).im^2:=by
   have hr:(gL.symm z).re=2*z.re:=(by linarith);have hi:(gL.symm z).im=2*z.im:=(by linarith);rw[h4,hr,hi];nlinarith[hz.2.2.2.1 hx]
  rcases h6.eq_or_lt with h0 | hgt
  ·exact ((a2 (1/2) (sqrt 2/2) (by positivity) _).mpr h0.symm).le
  ·exact ((ag (1/2) (sqrt 2/2) (by positivity) _).mpr hgt).le
 change ((ak (2/3) (by norm_num) 0).symm (ay.symm (gL.symm z))).re<=0;linarith
lemma mu {z:H} (hz:z ∈ a8):1/2<=z.re->(cb.symm z).re<=0:=fun hx => by
 have h1:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm (gR.symm z)));rw[a4] at h1;have h2:=qca UpperHalfPlane.re (gR.apply_symm_apply z);have h3:=qca UpperHalfPlane.im (gR.apply_symm_apply z);rw[j0] at h2;rw[j1] at h3;have h4:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num)
 have h5:(ay.symm (gR.symm z)).re<=0:=by
  have h6:(sqrt 2/2)^2<=((gR.symm z).re-1/2)^2+(gR.symm z).im^2:=by
   have hr:(gR.symm z).re=2*z.re-1:=(by linarith);have hi:(gR.symm z).im=2*z.im:=(by linarith);rw[h4,hr,hi];nlinarith[hz.2.2.2.2 hx]
  rcases h6.eq_or_lt with h0 | hgt
  ·exact ((a2 (1/2) (sqrt 2/2) (by positivity) _).mpr h0.symm).le
  ·exact ((ag (1/2) (sqrt 2/2) (by positivity) _).mpr hgt).le
 change ((ak (2/3) (by norm_num) 0).symm (ay.symm (gR.symm z))).re<=0;linarith
lemma jp:IsClosed (a8 \ (ar co e9∪ar cs ec∪ar bp dj∪ ar bm ca∪ar bm cb)):=by
 let U:(t:a3)->(g:H ≃ᵢ H)->Set H:=fun t g =>
  {z | (t.oq.symm (g.symm z)).re < 0/\0 < (t.os.symm (g.symm z)).re}
 have h6:∀ t g,IsOpen (U t g):=fun t g =>
  (isOpen_lt (qcr0.comp (qcc.comp
    (t.oq.symm.continuous.comp g.symm.continuous))) qkc).inter
   (isOpen_lt qkc (qcr0.comp (qcc.comp
    (t.os.symm.continuous.comp g.symm.continuous))))
 have h7:a8 \ (ar co e9∪ar cs ec∪ar bp dj∪
   ar bm ca∪ar bm cb)=
   a8∩(U co e9)ᶜ∩(U cs ec)ᶜ∩(U bp dj)ᶜ∩
   (U bm ca∩{z | z.re < 1/2})ᶜ∩(U bm cb∩{z | 1/2 < z.re})ᶜ:=by
  ext z
  have h8:∀ t g,z ∈ ar t g↔(g.symm z).re<=0/\z ∈ U t g:=fun t g => by
   simp only [ar,mem_image,cl,U,mem_ofPred_eq];constructor
   ·rintro ⟨u,hu,rfl⟩;simpa using hu
   ·intro h;exact ⟨g.symm z,h,g.apply_symm_apply z⟩
  have h9:z ∈ U bm ca->z ∈ a8->z.re < 1/2:=fun hU hbp => by
   by_contra hge;push Not at hge
   have hf:z ∉ fw:=fun hd => by linarith[(bu hd).2.1]
   have hg:=go
   have hh:ca.symm z ∈ bm.pw:=by
    have hj:(ca.symm z).re<=0:=by
     have:(ay.symm (gL.symm z)).re<=0:=by
      have hk:=qca UpperHalfPlane.re (gL.apply_symm_apply z);have hl:=qca UpperHalfPlane.im (gL.apply_symm_apply z);rw[g5] at hk;rw[gn] at hl;have hm:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num)
      have hn:(sqrt 2/2)^2<=((gL.symm z).re-1/2)^2+(gL.symm z).im^2:=by
       rw[hm];have h1:1/8-(z.re-3/4)^2<=z.im^2:=hbp.2.2.2.2 hge;have hr:(gL.symm z).re=2*z.re:=(by linarith);have hi:(gL.symm z).im=2*z.im:=(by linarith);rw[hr,hi];nlinarith[hbp.2.1,hge]
      rcases hn.eq_or_lt with h0 | hgt
      ·exact ((a2 (1/2) (sqrt 2/2) (by positivity) _).mpr h0.symm).le
      ·exact ((ag (1/2) (sqrt 2/2) (by positivity) _).mpr hgt).le
     have ho:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm (gL.symm z)));rw[a4] at ho;change ((ak (2/3) (by norm_num) 0).symm (ay.symm (gL.symm z))).re<=0;linarith
    exact (bm.pj _).mpr ⟨hj,hU.1.le,hU.2.le⟩
   exact hf ⟨ca.symm z,hh,ca.apply_symm_apply z⟩
  have j5:z ∈ U bm cb->z ∈ a8->1/2 < z.re:=fun hU hbp => by
   by_contra hle;push Not at hle
   have hf:z ∉ g7:=fun hd => by linarith[(c3 hd).1]
   have hh:cb.symm z ∈ bm.pw:=by
    have hj:(cb.symm z).re<=0:=by
     have:(ay.symm (gR.symm z)).re<=0:=by
      have u0:=qca UpperHalfPlane.re (gR.apply_symm_apply z);have u1:=qca UpperHalfPlane.im (gR.apply_symm_apply z);rw[j0] at u0;rw[j1] at u1;have hm:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num)
      have hn:(sqrt 2/2)^2<=((gR.symm z).re-1/2)^2+(gR.symm z).im^2:=by
       rw[hm];have h1:1/8-(z.re-1/4)^2<=z.im^2:=hbp.2.2.2.1 hle;have hr:(gR.symm z).re=2*z.re-1:=(by linarith);have hi:(gR.symm z).im=2*z.im:=(by linarith);rw[hr,hi];nlinarith[hbp.1,hle]
      rcases hn.eq_or_lt with h0 | hgt
      ·exact ((a2 (1/2) (sqrt 2/2) (by positivity) _).mpr h0.symm).le
      ·exact ((ag (1/2) (sqrt 2/2) (by positivity) _).mpr hgt).le
     have ho:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm (gR.symm z)));rw[a4] at ho;change ((ak (2/3) (by norm_num) 0).symm (ay.symm (gR.symm z))).re<=0;linarith
    exact (bm.pj _).mpr ⟨hj,hU.1.le,hU.2.le⟩
   exact hf ⟨cb.symm z,hh,cb.apply_symm_apply z⟩
  simp only [mem_diff,mem_union,h8,mem_inter_iff,mem_compl_iff,mem_ofPred_eq];constructor
  ·rintro ⟨hbp,hf⟩
   refine ⟨⟨⟨⟨⟨hbp,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
   ·intro h;exact hf (Or.inl (Or.inl (Or.inl (Or.inl ⟨n7 hbp,h⟩))))
   ·intro h;exact hf (Or.inl (Or.inl (Or.inl (Or.inr ⟨n8 hbp,h⟩))))
   ·intro h;exact hf (Or.inl (Or.inl (Or.inr ⟨n9 hbp,h⟩)))
   ·rintro ⟨h,hlt⟩;exact hf (Or.inl (Or.inr ⟨mt hbp hlt.le,h⟩))
   ·rintro ⟨h,hgt⟩;exact hf (Or.inr ⟨mu hbp hgt.le,h⟩)
  ·rintro ⟨⟨⟨⟨⟨hbp,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
   refine ⟨hbp,?_⟩
   rintro ((((⟨_,hu⟩ | ⟨_,hu⟩) | ⟨_,hu⟩) | ⟨_,hu⟩) | ⟨_,hu⟩)
   ·exact h1 hu
   ·exact h2 hu
   ·exact h3 hu
   ·exact h4 ⟨hu,h9 hu hbp⟩
   ·exact h5 ⟨hu,j5 hu hbp⟩
 rw[h7]
 have u2:Continuous (fun z:H => z.re):=qcr
 exact ((((kh.inter (h6 co e9).isClosed_compl).inter
  (h6 cs ec).isClosed_compl).inter (h6 bp dj).isClosed_compl).inter
  ((h6 bm ca).inter (isOpen_lt u2 qkc)).isClosed_compl).inter
  ((h6 bm cb).inter (isOpen_lt qkc u2)).isClosed_compl
lemma ei:IsClosed tileP:=by
 have hc:∀ (t:a3) (g:H ≃ᵢ H),IsClosed (g '' t.pw):=fun t g =>
  g.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp (kc t)
 exact jp.union
  (((((hc cs ez).union (hc co fe)).union (hc bm dk)).union (hc bp dr)).union (hc bp dt))
lemma nd {z:H} (hz:z ∈ tileP):-1/10<=z.re/\z.re<=11/10/\1/10<=z.im/\z.im<=1:=by
 rcases hz with ⟨hbp,_⟩ | ((((h | h) | h) | h) | h)
 ·have h0:z.im^2<=1/2:=by linarith[hbp.2.2.1,sq_nonneg (z.re-1/2)]
  have h1:1/10<=z.im:=by
   by_cases hx : z.re<=1/2
   ·have:=hbp.2.2.2.1 hx
    have h2:(z.re-1/4)^2<=1/16:=(by nlinarith[hbp.1]);nlinarith[z.im_pos]
   ·have:=hbp.2.2.2.2 (le_of_not_ge hx)
    have h2:(z.re-3/4)^2<=1/16:=(by nlinarith[hbp.2.1]);nlinarith[z.im_pos]
  exact ⟨by linarith[hbp.1],by linarith[hbp.2.1],h1,by nlinarith[z.im_pos]⟩
 ·obtain ⟨a,b,c,d⟩:=bx h;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 ·obtain ⟨a,b,c,d⟩:=c4 h;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 ·obtain ⟨a,b,c,d⟩:=a9 h;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 ·obtain ⟨a,b,c,d⟩:=bn h;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
 ·obtain ⟨a,b,c,d⟩:=br h;exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma me:IsCompact tileP:=by
 let R:Set O:=(Complex.measurableEquivRealProd.symm) '' (Icc (-1/10:J) (11/10) ×ˢ Icc (1/10:J) 1);let K:Set H:=(UpperHalfPlane.coe:H->O) ⁻¹' R
 have h0:IsCompact K:=by
  have h5:Continuous (fun p:J × J => (⟨p.1,p.2⟩:O)):=
   ((Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul (qkc:Continuous fun _:J × J => qI))).congr fun p =>
     Complex.ext (by simp[qar0,qmr0])
      (by simp[qai0,qmi0])
  have h6:R=(fun p:J × J => (⟨p.1,p.2⟩:O)) ''
    (Icc (-1/10:J) (11/10) ×ˢ Icc (1/10:J) 1):=by
   ext w;simp[R]
  have h7:IsCompact R:=h6 ▸ (isCompact_Icc.prod isCompact_Icc).image h5
  have h8:R ⊆ Set.range (UpperHalfPlane.coe:H->O):=by
   rintro w ⟨p,hp,rfl⟩;exact ⟨mkH p.1 p.2 (by linarith[hp.2.1]),Complex.ext rfl rfl⟩
  exact UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_preimage' h7 h8
 refine h0.of_isClosed_subset ei fun z hz => ?_
 obtain ⟨h1,h2,h3,h4⟩:=nd hz;exact ⟨(z.re,z.im),⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,Complex.ext rfl rfl⟩
lemma gi:(interior tileP).Nonempty:=by
 refine ⟨mkH (1/2) (1/2) (by norm_num),?_⟩
 let U:Set H:={z | 45/100 < z.re/\z.re < 55/100/\45/100 < z.im/\z.im < 55/100}
 have h0:Continuous (fun z:H => z.re):=qcr
 have h5:Continuous (fun z:H => z.im):=qci
 have h6:IsOpen U:=
  (isOpen_lt qkc h0).inter ((isOpen_lt h0 qkc).inter
   ((isOpen_lt qkc h5).inter (isOpen_lt h5 qkc)))
 have h7:U ⊆ tileP:=fun z ⟨h1,h2,h3,h4⟩ => by
  left;refine ⟨⟨by linarith,by linarith,by nlinarith,fun _ => by nlinarith,fun _ => by nlinarith⟩,?_⟩
  rintro ((((h | h) | h) | h) | h)
  ·linarith[(cd (image_mono sdiff_subset h)).2.1]
  ·linarith[(cf (image_mono sdiff_subset h)).1]
  ·linarith[(ab (image_mono sdiff_subset h)).2.2.1]
  ·linarith[(bu (image_mono sdiff_subset h)).2.1]
  ·linarith[(c3 (image_mono sdiff_subset h)).1]
 exact interior_maximal h7 h6 ⟨by norm_num,by norm_num,by norm_num,by norm_num⟩
noncomputable def fc:H:=mkH 0 (1/4) (by norm_num)
noncomputable def fr:H:=mkH (1/2) (1/4) (by norm_num)
noncomputable def fv:H:=mkH 1 (1/4) (by norm_num)
noncomputable def fo:H:=mkH 1 (1/2) (by norm_num)
noncomputable def ex:H:=mkH 0 (1/2) (by norm_num)
noncomputable def a5 (i:Fin 35):H:=
 match i.val with
 | 0 => fc
 | 1 => ca bm.q5
 | 2 => ca bm.q3
 | 3 => ca bm.q2
 | 4 => dr bp.q5
 | 5 => dr bp.q3
 | 6 => dr bp.q2
 | 7 => fr
 | 8 => cb bm.q5
 | 9 => cb bm.q3
 | 10 => cb bm.q2
 | 11 => dt bp.q5
 | 12 => dt bp.q3
 | 13 => dt bp.q2
 | 14 => fv
 | 15 => ec cs.q5
 | 16 => ec cs.q3
 | 17 => ec cs.q2
 | 18 => fe co.q5
 | 19 => fe co.q3
 | 20 => fe co.q2
 | 21 => fo
 | 22 => dj bp.q2
 | 23 => dj bp.q3
 | 24 => dj bp.q5
 | 25 => dk bm.q2
 | 26 => dk bm.q3
 | 27 => dk bm.q5
 | 28 => ex
 | 29 => e9 co.q2
 | 30 => e9 co.q3
 | 31 => e9 co.q5
 | 32 => ez cs.q2
 | 33 => ez cs.q3
 | _ => ez cs.q5
noncomputable def a6 (i:Fin 35):J:=
 match i.val with
 | 0 => π/4
 | 1 => π/2
 | 2 => 2*π - bm.γ
 | 3 => π - bm.α
 | 4 => 3*π/2
 | 5 => bp.γ
 | 6 => π+bp.α
 | 7 => π/2
 | 8 => π/2
 | 9 => 2*π - bm.γ
 | 10 => π - bm.α
 | 11 => 3*π/2
 | 12 => bp.γ
 | 13 => π+bp.α
 | 14 => π/4
 | 15 => π/2
 | 16 => 2*π - cs.γ
 | 17 => π - cs.α
 | 18 => 3*π/2
 | 19 => co.γ
 | 20 => π+co.α
 | 21 => 3*π/4
 | 22 => π - bp.α
 | 23 => 2*π - bp.γ
 | 24 => π/2
 | 25 => π+bm.α
 | 26 => bm.γ
 | 27 => 3*π/2
 | 28 => 3*π/4
 | 29 => π - co.α
 | 30 => 2*π - co.γ
 | 31 => π/2
 | 32 => π+cs.α
 | 33 => cs.γ
 | _ => 3*π/2
lemma ef (i:Fin 35):π/12<=a6 i:=by
 fin_cases i <;> simp[a6,cs,co,bm,bp,bc] <;> linarith[pi_pos]
lemma cr (i:Fin 35):a6 i < 2*π:=by
 fin_cases i <;> simp[a6,cs,co,bm,bp,bc] <;> linarith[pi_pos]
lemma ej (i:Fin 35):a6 i=π/12↔i=33:=by
 constructor
 ·intro h;fin_cases i <;> simp[a6,cs,co,bm,bp,bc] at h ⊢ <;> linarith[pi_pos]
 ·rintro rfl;simp[a6,cs]
lemma ek (i:Fin 35):a6 i=π/10↔i=19:=by
 constructor
 ·intro h;fin_cases i <;> simp[a6,cs,co,bm,bp,bc] at h ⊢ <;> linarith[pi_pos]
 ·rintro rfl;simp[a6,co]
lemma il (i:Fin 35):a6 i=π/8↔i=26:=by
 constructor
 ·intro h;fin_cases i <;> simp[a6,cs,co,bm,bp,bc] at h ⊢ <;> linarith[pi_pos]
 ·rintro rfl;simp[a6,bm]
lemma ep (i:Fin 35):a6 i=π/7↔i=5\/i=12:=by
 constructor
 ·intro h;fin_cases i <;> simp[a6,cs,co,bm,bp,bc] at h ⊢ <;> linarith[pi_pos]
 ·rintro (rfl | rfl) <;> simp[a6,bp]
lemma lo (i:Fin 35):∃ q:ℚ,min (a6 i) (2*π - a6 i)=(q:J)*π:=by
 have h0:∀ (j:Fin 35),∃ q:ℚ,a6 j=(q:J)*π:=fun j => by
  fin_cases j
  ·exact ⟨1/4,by simp[a6];ring⟩
  ·exact ⟨1/2,by simp[a6];ring⟩
  ·exact ⟨15/8,by simp[a6,bm];ring⟩
  ·exact ⟨5/8+1/10000,by simp[a6,bm,bc];ring⟩
  ·exact ⟨3/2,by simp[a6];ring⟩
  ·exact ⟨1/7,by simp[a6,bp];ring⟩
  ·exact ⟨19/14-1/10000,by simp[a6,bp,bc];ring⟩
  ·exact ⟨1/2,by simp[a6];ring⟩
  ·exact ⟨1/2,by simp[a6];ring⟩
  ·exact ⟨15/8,by simp[a6,bm];ring⟩
  ·exact ⟨5/8+1/10000,by simp[a6,bm,bc];ring⟩
  ·exact ⟨3/2,by simp[a6];ring⟩
  ·exact ⟨1/7,by simp[a6,bp];ring⟩
  ·exact ⟨19/14-1/10000,by simp[a6,bp,bc];ring⟩
  ·exact ⟨1/4,by simp[a6];ring⟩
  ·exact ⟨1/2,by simp[a6];ring⟩
  ·exact ⟨23/12,by simp[a6,cs];ring⟩
  ·exact ⟨7/12+1/10000,by simp[a6,cs,bc];ring⟩
  ·exact ⟨3/2,by simp[a6];ring⟩
  ·exact ⟨1/10,by simp[a6,co];ring⟩
  ·exact ⟨7/5-1/10000,by simp[a6,co,bc];ring⟩
  ·exact ⟨3/4,by simp[a6];ring⟩
  ·exact ⟨9/14+1/10000,by simp[a6,bp,bc];ring⟩
  ·exact ⟨13/7,by simp[a6,bp];ring⟩
  ·exact ⟨1/2,by simp[a6];ring⟩
  ·exact ⟨11/8-1/10000,by simp[a6,bm,bc];ring⟩
  ·exact ⟨1/8,by simp[a6,bm];ring⟩
  ·exact ⟨3/2,by simp[a6];ring⟩
  ·exact ⟨3/4,by simp[a6];ring⟩
  ·exact ⟨3/5+1/10000,by simp[a6,co,bc];ring⟩
  ·exact ⟨19/10,by simp[a6,co];ring⟩
  ·exact ⟨1/2,by simp[a6];ring⟩
  ·exact ⟨17/12-1/10000,by simp[a6,cs,bc];ring⟩
  ·exact ⟨1/12,by simp[a6,cs];ring⟩
  ·exact ⟨3/2,by simp[a6];ring⟩
 obtain ⟨q,hq⟩:=h0 i
 by_cases hle : a6 i<=π
 ·exact ⟨q,by rw[min_eq_left (by linarith),hq]⟩
 ·exact ⟨2-q,by rw[min_eq_right (by linarith),hq];push_cast;ring⟩
lemma lp:b8 ex fc fr=π/4:=by
 let S:=ak 4 (by norm_num) 0;have h0:S fc=ptI:=am (by simp[S,fc,a4,ptI]) (by simp[S,fc,ac,ptI])
 have h4:S ex=mkH 0 2 (by norm_num):=am
  (by simp[S,ex,a4]) (by simp[S,ex,ac];norm_num)
 have h1:S fr=mkH 2 1 (by norm_num):=am
  (by simp[S,fr,a4];norm_num) (by simp[S,fr,ac])
 rw[<- ax S,h0,h4,h1,b9 (by norm_num:(1:J) < 2) _
  (fun h => by have:=qca UpperHalfPlane.re h;simp[ptI] at this)]
 simp only [mkH_re,mkH_im]
 have h2:((2:J)^2+1^2-1)/sqrt (((2:J)^2+1^2-1)^2+4*(2:J)^2)=
   cos (π/4):=by
  rw[cos_pi_div_four]
  have h3:sqrt (((2:J)^2+1^2-1)^2+4*(2:J)^2)=4*sqrt 2:=by
   have h1:((2:J)^2+1^2-1)^2+4*(2:J)^2=(4*sqrt 2)^2:=by
    rw[mul_pow,sq_sqrt two_pos.le];norm_num
   rw[h1,Real.sqrt_sq (by positivity)]
  rw[h3];field_simp [(sqrt_pos.mpr two_pos).ne'];linarith[sq_sqrt two_pos.le]
 rw[h2,Real.arccos_cos (by linarith[pi_pos]) (by linarith[pi_pos])]
lemma mv:b8 fc fr fv=π/2:=by
 let S:=ak 4 (by norm_num) (-2)
 have h1:S fr=ptI:=am
  (by simp[S,fr,a4,ptI];norm_num) (by simp[S,fr,ac,ptI])
 have h0:S fc=mkH (-2) 1 (by norm_num):=am
  (by simp[S,fc,a4]) (by simp[S,fc,ac])
 have h2:S fv=mkH 2 1 (by norm_num):=am
  (by simp[S,fv,a4];norm_num) (by simp[S,fv,ac])
 rw[<- ax S,h0,h1,h2,b8,
  show cosh (dist ptI (mkH (-2) 1 (by norm_num)))=3 by rw[an];simp[ptI];norm_num,
  show cosh (dist ptI (mkH 2 1 (by norm_num)))=3 by rw[an];simp[ptI];norm_num,
  show cosh (dist (mkH (-2) 1 (by norm_num)) (mkH 2 1 (by norm_num)))=9 by rw[an];simp;norm_num]
 norm_num
lemma nz:b8 fr fv fo=π/4:=by
 let R:=ad.trans (ak 1 one_pos 1);have h0:R fc=fv:=am (by simp[R,fc,fv,a4]) (by simp[R,fc,fv,ac]);have h1:R fr=fr:=am (by simp[R,fr,a4];norm_num) (by simp[R,fr,ac]);have h4:R ex=fo:=am (by simp[R,ex,fo,a4]) (by simp[R,ex,fo,ac]);rw[b6,<- h4,<- h0,<- h1,ax R,lp]
lemma lq:b8 fo ex fc=3*π/4:=by
 let S:=ak 2 (by norm_num) 0;have h4:S ex=ptI:=am (by simp[S,ex,a4,ptI]) (by simp[S,ex,ac,ptI])
 have h0:S fc=mkH 0 (1/2) (by norm_num):=am
  (by simp[S,fc,a4]) (by simp[S,fc,ac];norm_num)
 have h3:S fo=mkH 2 1 (by norm_num):=am
  (by simp[S,fo,a4]) (by simp[S,fo,ac])
 rw[<- ax S,h3,h4,h0,b6,
  fg (by norm_num:(0:J) < 1/2) (by norm_num:(1/2:J) < 1) _
   (fun h => by have:=qca UpperHalfPlane.re h;simp[ptI] at this),
  show b8 (mkH 0 2 (by norm_num)) ptI (mkH 2 1 (by norm_num))=π/4 by
   rw[b9 (by norm_num:(1:J) < 2) _
    (fun h => by have:=qca UpperHalfPlane.re h;simp[ptI] at this)]
   simp only [mkH_re,mkH_im]
   have h2:((2:J)^2+1^2-1)/sqrt (((2:J)^2+1^2-1)^2+4*(2:J)^2)=
     cos (π/4):=by
    rw[cos_pi_div_four]
    have h5:sqrt (((2:J)^2+1^2-1)^2+4*(2:J)^2)=4*sqrt 2:=by
     have h1:((2:J)^2+1^2-1)^2+4*(2:J)^2=(4*sqrt 2)^2:=by
      rw[mul_pow,sq_sqrt two_pos.le];norm_num
     rw[h1,Real.sqrt_sq (by positivity)]
    rw[h5];field_simp [(sqrt_pos.mpr two_pos).ne'];linarith[sq_sqrt two_pos.le]
   rw[h2,Real.arccos_cos (by linarith[pi_pos]) (by linarith[pi_pos])]]
 ring
lemma o0:b8 fv fo ex=3*π/4:=by
 let R:=ad.trans (ak 1 one_pos 1);have h0:R fc=fv:=am (by simp[R,fc,fv,a4]) (by simp[R,fc,fv,ac]);have h3:R ex=fo:=am (by simp[R,ex,fo,a4]) (by simp[R,ex,fo,ac]);have h4:R fo=ex:=am (by simp[R,fo,ex,a4]) (by simp[R,fo,ex,ac])
 rw[b6,show b8 ex fo fv=b8 (R fo) (R ex) (R fc) by rw[h0,h3,h4],
  ax R,lq]
lemma ic {y₁ y₂:J} (h1:0 < y₁) (h1':y₁ < 1) (h2:0 < y₂) (h2':y₂ < 1) (r:H) (hr:r≠ptI):b8 (mkH 0 y₁ h1) ptI r=b8 (mkH 0 y₂ h2) ptI r:=by
 rw[fg h1 h1' r hr,fg h2 h2' r hr]
lemma kd (t:a3) {y:J} (hy:t.eB < y):b8 (mkH 0 y (lt_trans t.p8 hy)) t.q2 t.q3=π - t.α:=by
 let S:=ak (1/t.eB) (one_div_pos.mpr t.p8) 0
 have hA:S t.q2=ptI:=am (by simp[S,a3.q2,a4,ptI])
  (by simp[S,a3.q2,ac,ptI];field_simp [t.p8.ne'])
 have hC:S t.q5=mkH 0 (1/t.eB) (one_div_pos.mpr t.p8):=am
  (by simp[S,a3.q5,a4]) (by simp[S,a3.q5,ac])
 have hY:S (mkH 0 y (lt_trans t.p8 hy))=mkH 0 (y/t.eB) (div_pos (lt_trans t.p8 hy) t.p8):=am
  (by simp[S,a4]) (by simp[S,ac];ring)
 have h0:S t.q3≠ptI:=fun h => by
  have:=qca UpperHalfPlane.re h;simp[S,a3.q3,a4,ptI,t.p8.ne',t.q0.ne'] at this
 have h1:b8 (S t.q5) ptI (S t.q3)=t.α:=by
  rw[<- hA,ax S,t.pa]
 rw[hC,fg (one_div_pos.mpr t.p8) ((div_lt_one t.p8).mpr t.pm) (S t.q3) h0] at h1
 rw[<- ax S,hA,hY,b9 ((one_lt_div t.p8).mpr hy) (S t.q3) h0,
  <- b9 (by norm_num:(1:J) < 2) (S t.q3) h0]
 linarith
lemma ke (t:a3) {y:J} (hy:0 < y) (hy1:y < 1):b8 (mkH 0 y hy) t.q5 t.q3=π/2:=by
 have h0:t.q3≠ptI:=fun h => by
  have:=qca UpperHalfPlane.re h;simp[a3.q3,ptI] at this;linarith[t.q0]
 change b8 (mkH 0 y hy) ptI t.q3=π/2
 rw[fg hy hy1 t.q3 h0,
  b9 (by norm_num:(1:J) < 2) t.q3 h0,
  <- b9 t.pm t.q3 h0,
  show b8 (mkH 0 t.eB t.p8) ptI t.q3=π/2 by
   rw[b6];exact t.pc]
 ring
lemma js:ay (mkH 0 (sqrt 2-1) (by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]))=ex:=by
 have h0:sqrt 2^2=2:=sq_sqrt two_pos.le;have h1:0 < sqrt 2:=sqrt_pos.mpr two_pos;have h2:(0+1)^2+(sqrt 2-1)^2=4-2*sqrt 2:=(by nlinarith);have h3:0 < 4-2*sqrt 2:=(by nlinarith[sqrt_nonneg 2])
 refine am ?_ ?_
 ·rw[ay,ci];simp only [mkH_re,mkH_im,ex];rw[h2]
  have h4:(0:J)^2+(sqrt 2-1)^2-1=2-2*sqrt 2:=(by nlinarith);rw[h4];field_simp [h3.ne'];nlinarith
 ·rw[ay,iz];simp only [mkH_re,mkH_im,ex];rw[h2]
  field_simp [h3.ne'];rw[div_eq_one_iff_eq (by linarith)];nlinarith[h0]
lemma jt:ay (mkH 0 (sqrt 2+1) (by positivity))=fo:=by
 have h0:sqrt 2^2=2:=sq_sqrt two_pos.le;have h1:(0+1)^2+(sqrt 2+1)^2=4+2*sqrt 2:=(by nlinarith);have h2:0 < 4+2*sqrt 2:=(by positivity)
 refine am ?_ ?_
 ·rw[ay,ci];simp only [mkH_re,mkH_im,fo];rw[h1]
  have h3:(0:J)^2+(sqrt 2+1)^2-1=2+2*sqrt 2:=(by nlinarith);rw[h3];field_simp [h2.ne'];nlinarith
 ·rw[ay,iz];simp only [mkH_re,mkH_im,fo];rw[h1]
  field_simp [h2.ne'];nlinarith
lemma gg (u:H) (hu:u≠ptI):(av u).re/‖av u‖= (u.re^2+u.im^2-1)/ sqrt ((u.re^2+u.im^2-1)^2+4*u.re^2):=by
 have h0:0 < u.re^2+(u.im+1)^2:=by positivity
 have h3:0 < (u.re^2+u.im^2-1)^2+4*u.re^2:=by
  by_contra hle;push Not at hle
  have h1:u.re=0:=(by nlinarith[sq_nonneg (u.re^2+u.im^2-1),sq_nonneg u.re]);have h2:u.im^2=1:=(by nlinarith[sq_nonneg (u.re^2+u.im^2-1),sq_nonneg u.re]);exact hu (am h1 (by change u.im=1;nlinarith[u.im_pos]))
 have h4:‖av u‖=
   sqrt ((u.re^2+u.im^2-1)^2+4*u.re^2)/(u.re^2+(u.im+1)^2):=by
  have h5:‖av u‖^2=
    ((u.re^2+u.im^2-1)^2+4*u.re^2)/(u.re^2+(u.im+1)^2)^2:=by
   rw[av,Complex.sq_norm,Complex.normSq_div]
   simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
    qai0,Complex.I_re,Complex.I_im,qur,qui]
   field_simp [h0.ne'];ring
  rw[<- Real.sqrt_sq (norm_nonneg _),h5,Real.sqrt_div h3.le,Real.sqrt_sq h0.le]
 rw[l6,h4,div_div_div_cancel_right₀ h0.ne']
lemma fx (h:H ≃ᵢ H) (hh:h ptI=ptI):∃ φ:J,(∀ z,h z=b0 (cos (φ/2)) (sin (φ/2)) (by linarith[sin_sq_add_cos_sq (φ/2)]) z)\/(∀ z,h z=b0 (cos (φ/2)) (sin (φ/2)) (by linarith[sin_sq_add_cos_sq (φ/2)]) (ad z)):=by
 set q:H:=h (mkH 0 2 (by norm_num))
 have hd:dist ptI q=log 2:=by
  have:=h.dist_eq ptI (mkH 0 2 (by norm_num))
  rw[hh,show ptI=mkH 0 1 one_pos from rfl,
   ce one_pos (by norm_num:(0:J) < 2),div_one,
   abs_of_pos (Real.log_pos (by norm_num:(1:J) < 2))] at this
  exact this
 have h0:‖av q‖=1/3:=by
  have h3:cosh (dist ptI q)=5/4:=by
   rw[hd,cosh_eq,qel (by norm_num),Real.exp_neg,qel (by norm_num)];norm_num
  have h4:(q.re^2+q.im^2+1)/(2*q.im)=5/4:=by
   rw[<- h3,an];simp only [ptI,mkH_re,mkH_im,zero_sub,neg_sq];field_simp [q.im_pos.ne'];ring
  have h5:‖av q‖^2=(1/3:J)^2:=by
   rw[av,Complex.sq_norm,Complex.normSq_div]
   simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
    qai0,Complex.I_re,Complex.I_im,qur,qui]
   have h6:0 < q.re^2+(q.im+1)^2:=(by positivity);field_simp [q.im_pos.ne'] at h4;field_simp [h6.ne'];nlinarith
  nlinarith[norm_nonneg (av q)]
 set φ:=Complex.arg (av q)
 have h7:av q=((1/3:J):O)*Complex.exp ((φ:O)*qI):=by
  have:=Complex.norm_mul_exp_arg_mul_I (av q);rw[h0] at this;exact this.symm
 let R:=b0 (cos (φ/2)) (sin (φ/2))
  (by linarith[sin_sq_add_cos_sq (φ/2)])
 have h8:R ptI=ptI:=de _ _ _
 have h9:R (mkH 0 2 (by norm_num))=q:=by
  have h1:=c6 φ (mkH 0 2 (by norm_num));rw[cc (by norm_num:(1:J) < 2)] at h1;have h2:(((2-1:J)/(2+1):J):O)=((1/3:J):O):=(by norm_num)
  have hf:av (R (mkH 0 2 (by norm_num)))=
    ((1/3:J):O)*Complex.exp ((φ:O)*qI):=by
   rw[show R (mkH 0 2 (by norm_num))=_ from rfl,h1,h2,mul_comm]
  exact ev (hf.trans h7.symm)
 let k:H ≃ᵢ H:=h.trans R.symm
 have hg:k ptI=ptI:=by
  change R.symm (h ptI)=ptI;rw[hh];exact R.symm_apply_eq.mpr h8.symm
 have hj:k (mkH 0 2 (by norm_num))=mkH 0 2 (by norm_num):=by
  change R.symm (h (mkH 0 2 (by norm_num)))=_;rw[show h (mkH 0 2 (by norm_num))=q from rfl,<- h9,R.symm_apply_apply]
 rcases d8 k 2 (by norm_num) hg hj with hid | hrefl
 ·refine ⟨φ,Or.inl fun z => ?_⟩
  have:=congrFun (qca DFunLike.coe hid) z;change R.symm (h z)=z at this;have:=qca R this;rw[R.apply_symm_apply] at this;exact this
 ·refine ⟨φ,Or.inr fun z => ?_⟩
  have:=congrFun (qca DFunLike.coe hrefl) z;change R.symm (h z)=ad z at this;have:=qca R this;rw[R.apply_symm_apply] at this;exact this
lemma gj (h:H ≃ᵢ H) (hh:h ptI=ptI) (r:H) (hr_im:h (mkH 0 2 (by norm_num))=r) (hr_re:r.re < 0) {θ:J} (hθ0:0 < θ) (hθpi:θ < π) (hang:b8 (mkH 0 2 (by norm_num)) ptI r=θ):(∀ z,h z=b0 (cos (θ/2)) (sin (θ/2)) (by linarith[sin_sq_add_cos_sq (θ/2)]) z)\/(∀ z,h z=b0 (cos (θ/2)) (sin (θ/2)) (by linarith[sin_sq_add_cos_sq (θ/2)]) (ad z)):=by
 have h3:r≠ptI:=fun he => by rw[he] at hr_re;simp[ptI] at hr_re
 have h4:cos θ=(av r).re/‖av r‖:=by
  have h5:0 < (r.re^2+r.im^2-1)^2+4*r.re^2:=by
   nlinarith[sq_pos_of_ne_zero hr_re.ne,sq_nonneg (r.re^2+r.im^2-1)]
  have h6:0 < sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2):=
   sqrt_pos.mpr h5
  have h7:=sq_sqrt h5.le
  have h8:-1<=(r.re^2+r.im^2-1)/
    sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2):=by
   rw[le_div_iff₀ h6];nlinarith[sq_nonneg (r.re^2+r.im^2-1),sq_nonneg r.re]
  have h9:(r.re^2+r.im^2-1)/
    sqrt ((r.re^2+r.im^2-1)^2+4*r.re^2)<=1:=by
   rw[div_le_iff₀ h6];nlinarith[sq_nonneg (r.re^2+r.im^2-1),sq_nonneg r.re]
  rw[<- hang,b9 (by norm_num:(1:J) < 2) r h3,
   Real.cos_arccos h8 h9,gg r h3]
 have hf:0 < (av r).im:=by
  rw[ee];exact div_pos (by linarith) (by positivity)
 have hg:‖av r‖=1/3:=by
  have hd:dist ptI r=log 2:=by
   rw[<- hr_im,<- hh,h.dist_eq,show ptI=mkH 0 1 one_pos from rfl,
    ce one_pos (by norm_num:(0:J) < 2),div_one,
    abs_of_pos (Real.log_pos (by norm_num:(1:J) < 2))]
  have hj:cosh (dist ptI r)=5/4:=by
   rw[hd,cosh_eq,qel (by norm_num),Real.exp_neg,qel (by norm_num)];norm_num
  have hk:(r.re^2+r.im^2+1)/(2*r.im)=5/4:=by
   rw[<- hj,an];simp only [ptI,mkH_re,mkH_im,zero_sub,neg_sq];field_simp [r.im_pos.ne'];ring
  have hl:‖av r‖^2=(1/3:J)^2:=by
   rw[av,Complex.sq_norm,Complex.normSq_div]
   simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
    qai0,Complex.I_re,Complex.I_im,qur,qui]
   have hm:0 < r.re^2+(r.im+1)^2:=(by positivity);field_simp [r.im_pos.ne'] at hk;field_simp [hm.ne'];nlinarith
  nlinarith[norm_nonneg (av r)]
 have hn:Complex.arg (av r)=θ:=by
  have ho:av r≠0:=fun h0 => by rw[h0] at hf;simp at hf
  have j5:0 < Complex.arg (av r):=
   lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hf.le) fun h0 => by
    have:=(Complex.arg_eq_zero_iff.mp h0.symm).2;linarith
  have u0:Complex.arg (av r) < π:=
   lt_of_le_of_ne (Complex.arg_le_pi _) fun he => by
    have:=(Complex.arg_eq_pi_iff.mp he).2;linarith
  exact Real.strictAntiOn_cos.injOn ⟨j5.le,u0.le⟩ ⟨hθ0.le,hθpi.le⟩
   ((Complex.cos_arg ho).trans h4.symm)
 let R:=b0 (cos (θ/2)) (sin (θ/2))
  (by linarith[sin_sq_add_cos_sq (θ/2)])
 have u1:R ptI=ptI:=de _ _ _
 have u2:R (mkH 0 2 (by norm_num))=r:=by
  have h1:=c6 θ (mkH 0 2 (by norm_num));rw[cc (by norm_num:(1:J) < 2)] at h1;have h2:(((2-1:J)/(2+1):J):O)=((1/3:J):O):=(by norm_num);have u3:=(Complex.norm_mul_exp_arg_mul_I (av r)).symm;rw[hg,hn] at u3;exact ev (by rw[show R (mkH 0 2 (by norm_num))=_ from rfl,h1,h2,mul_comm,<- u3])
 let k:H ≃ᵢ H:=h.trans R.symm
 have u4:k ptI=ptI:=by
  change R.symm (h ptI)=ptI;rw[hh];exact R.symm_apply_eq.mpr u1.symm
 have u5:k (mkH 0 2 (by norm_num))=mkH 0 2 (by norm_num):=by
  change R.symm (h (mkH 0 2 (by norm_num)))=_;rw[hr_im,<- u2,R.symm_apply_apply]
 rcases d8 k 2 (by norm_num) u4 u5 with hid | hrefl
 ·left;intro z
  have:=congrFun (qca DFunLike.coe hid) z;change R.symm (h z)=z at this;have:=qca R this;rwa[R.apply_symm_apply] at this
 ·right;intro z
  have:=congrFun (qca DFunLike.coe hrefl) z;change R.symm (h z)=ad z at this;have:=qca R this;rwa[R.apply_symm_apply] at this
lemma i4 (θ:J) (u:H):0<=u.re↔ b0 (cos (θ/2)) (sin (θ/2)) (by linarith[sin_sq_add_cos_sq (θ/2)]) u ∈ c8 (θ - π):=by
 have hc:=c6 (-(θ - π))
  (b0 (cos (θ/2)) (sin (θ/2))
   (by linarith[sin_sq_add_cos_sq (θ/2)]) u)
 have h1:=c6 θ u;rw[h1,<- mul_assoc,<- Complex.exp_add] at hc
 have h0:(((-(θ - π):J):O)*qI+((θ:J):O)*qI)=
   π*qI:=by push_cast;ring
 rw[h0,Complex.exp_pi_mul_I,neg_one_mul] at hc;have h3:=qca Complex.im hc;rw[Complex.neg_im,ee,ee] at h3
 set v:=b0 (cos (-(θ - π)/2)) (sin (-(θ - π)/2))
  (by linarith[sin_sq_add_cos_sq (-(θ - π)/2)])
  (b0 (cos (θ/2)) (sin (θ/2))
   (by linarith[sin_sq_add_cos_sq (θ/2)]) u)
 have h4:0 < u.re^2+(u.im+1)^2:=(by positivity);have h5:0 < v.re^2+(v.im+1)^2:=(by positivity);change 0<=u.re↔v.re<=0;constructor
 ·intro hu;by_contra hgt;push Not at hgt
  have h1:-2*u.re/(u.re^2+(u.im+1)^2)<=0:=div_nonpos_of_nonpos_of_nonneg (by linarith) h4.le;have h2:-2*v.re/(v.re^2+(v.im+1)^2) < 0:=div_neg_of_neg_of_pos (by linarith) h5;linarith
 ·intro hv;by_contra hlt;push Not at hlt
  have h1:0 < -2*u.re/(u.re^2+(u.im+1)^2):=div_pos (by linarith) h4;have h2:0<=-2*v.re/(v.re^2+(v.im+1)^2):=div_nonneg (by linarith) h5.le;linarith
lemma ju {h:H ≃ᵢ H} (hh:h ptI=ptI) {y:J} (hy:1 < y) (r:H) (hr:h (mkH 0 y (by linarith))=r) (hr_re:r.re < 0):(h (mkH 0 2 (by norm_num))).re < 0/\b8 (mkH 0 2 (by norm_num)) ptI (h (mkH 0 2 (by norm_num)))= b8 (mkH 0 2 (by norm_num)) ptI r:=by
 have h0:r≠ptI:=fun he => by rw[he] at hr_re;simp[ptI] at hr_re
 have h1:∀ φ:J,
   av r=Complex.exp ((φ:O)*qI)*av (mkH 0 y (by linarith))->
   av (h (mkH 0 2 (by norm_num)))=Complex.exp ((φ:O)*qI)*av (mkH 0 2 (by norm_num))->
   (h (mkH 0 2 (by norm_num))).re < 0/\
   b8 (mkH 0 2 (by norm_num)) ptI (h (mkH 0 2 (by norm_num)))=
    b8 (mkH 0 2 (by norm_num)) ptI r:=by
  intro φ hcr hc2;rw[cc hy] at hcr;rw[cc (by norm_num:(1:J) < 2)] at hc2;have h2:0 < (y-1)/(y+1):=div_pos (by linarith) (by linarith);have h3:0 < ((2:J)-1)/(2+1):=(by norm_num);have h4:0 < (av r).im:=(by rw[ee];exact div_pos (by linarith) (by positivity));rw[hcr,Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin,qmi0] at h4
  simp only [qai0,qmi0,qor0,qoi0,
   Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add] at h4
  have hs:0 < sin φ:=by nlinarith
  have h5:0 < (av (h (mkH 0 2 (by norm_num)))).im:=by
   rw[hc2,Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin,qmi0]
   simp only [qai0,qmi0,qor0,qoi0,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add];nlinarith
  have h6:(h (mkH 0 2 (by norm_num))).re < 0:=by
   rw[ee] at h5
   have:=(div_pos_iff_of_pos_right (by positivity:0 < (h (mkH 0 2 (by norm_num))).re^2+
    ((h (mkH 0 2 (by norm_num))).im+1)^2)).mp h5
   linarith
  refine ⟨h6,?_⟩
  have h7:h (mkH 0 2 (by norm_num))≠ptI:=fun he => by rw[he] at h6;simp[ptI] at h6
  rw[b9 (by norm_num:(1:J) < 2) _ h7,
   b9 (by norm_num:(1:J) < 2) _ h0,
   <- gg _ h7,<- gg _ h0,hc2,hcr,
   norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,one_mul,
   qmr0,qmr0,qor0,qoi0,
   qor0,qoi0,Complex.norm_real,Complex.norm_real,
   Real.norm_of_nonneg h3.le,Real.norm_of_nonneg h2.le]
  simp only [mul_zero,sub_zero]
  congr 1;field_simp [h3.ne',h2.ne',(show y-1≠0 by linarith)]
 obtain ⟨φ,hc | hc⟩:=fx h hh
 ·exact h1 φ (by rw[<- hr,hc,c6]) (by rw[hc,c6])
 ·have h8:ad (mkH 0 y (by linarith))=mkH 0 y (by linarith):=am (by simp) rfl
  have h9:ad (mkH 0 2 (by norm_num))=mkH 0 2 (by norm_num):=am (by simp) rfl;exact h1 φ (by rw[<- hr,hc,h8,c6]) (by rw[hc,h9,c6])
lemma gp (t:a3):∃ (M_B:H ≃ᵢ H) (ε:J),0 < ε/\M_B t.q3=ptI/\(M_B t.q5).re=0/\1 < (M_B t.q5).im/\(M_B '' t.pw)∩ball ptI ε= ({w:H | w.re<=0}∩c8 (t.γ - π))∩ball ptI ε:=by
 have h7:(t.oq.symm t.q3).re=0:=
  (a2 0 1 one_pos t.q3).mpr (by
   simp[a3.q3];linarith[t.q1])
 have h8:(t.oq.symm t.q5).re=0:=
  (a2 0 1 one_pos t.q5).mpr (by simp[a3.q5])
 set yb:=(t.oq.symm t.q3).im;have h9:0 < yb:=(t.oq.symm t.q3).im_pos
 have hf:yb < 1:=by
  have hB:t.oq (mkH 0 yb h9)=t.q3:=by
   have:mkH 0 yb h9=t.oq.symm t.q3:=am (by simpa[mkH_re] using h7.symm) rfl;rw[this,t.oq.apply_symm_apply]
  have hr:=qca UpperHalfPlane.re hB;change (az 0 1 one_pos _).re=-t.thA at hr;rw[ci] at hr;simp only [mkH_re,mkH_im,zero_add,one_mul,one_pow,zero_pow two_ne_zero] at hr;have hg:(yb^2-1)/(1+yb^2) < 0:=(by linarith[t.q0])
  have:yb^2-1 < 0:=(div_neg_iff.mp hg).resolve_left (fun c => by linarith) |>.1
  nlinarith
 have hh:(t.oq.symm t.q5).im=1:=by
  have hC:t.oq (mkH 0 (t.oq.symm t.q5).im (t.oq.symm t.q5).im_pos)=t.q5:=by
   have:mkH 0 (t.oq.symm t.q5).im (t.oq.symm t.q5).im_pos=t.oq.symm t.q5:=
    am (by simpa[mkH_re] using h8.symm) rfl
   rw[this,t.oq.apply_symm_apply]
  have hr:=qca UpperHalfPlane.re hC;change (az 0 1 one_pos _).re=0 at hr;rw[ci] at hr;simp only [mkH_re,mkH_im,zero_add,one_mul,one_pow,zero_pow two_ne_zero] at hr
  have h0:(t.oq.symm t.q5).im^2-1=0:=
   (div_eq_zero_iff.mp (by linarith)).resolve_right (by positivity)
  nlinarith[(t.oq.symm t.q5).im_pos]
 let scB:=ak (1/yb) (one_div_pos.mpr h9) 0;let M_B:H ≃ᵢ H:=t.oq.symm.trans scB
 have hj:M_B t.q3=ptI:=am
  (by change (scB (t.oq.symm t.q3)).re=0;rw[a4,h7];ring)
  (by change (scB (t.oq.symm t.q3)).im=1;rw[ac];field_simp [h9.ne'];rfl)
 have hk:(M_B t.q5).re=0:=by
  change (scB (t.oq.symm t.q5)).re=0;rw[a4,h8];ring
 have hl:1 < (M_B t.q5).im:=by
  change 1 < (scB (t.oq.symm t.q5)).im;rw[ac,hh,mul_one];exact one_lt_one_div h9 hf
 set yb':=(t.os.symm t.q3).im;have hm:0 < yb':=(t.os.symm t.q3).im_pos;let scH:=ak (1/yb') (one_div_pos.mpr hm) 0;let M_h:H ≃ᵢ H:=t.os.symm.trans scH
 have hn:(t.os.symm t.q3).re=0:=
  (a2 t.xc t.Rt t.ot t.q3).mpr (by
   simp[a3.q3];linarith[t.q4])
 have ho:M_h t.q3=ptI:=am
  (by change (scH (t.os.symm t.q3)).re=0;rw[a4,hn];ring)
  (by change (scH (t.os.symm t.q3)).im=1;rw[ac];field_simp [hm.ne'];rfl)
 have j5:(M_B t.q2).re < 0:=by
  have u0:(1:J)^2 < (t.q2.re-0)^2+t.q2.im^2:=by
   simp[a3.q2];nlinarith[t.pm,abs_of_pos t.p8]
  have u1:(t.oq.symm t.q2).re < 0:=(ag 0 1 one_pos t.q2).mpr u0;change (scB (t.oq.symm t.q2)).re < 0;rw[a4,add_zero];exact mul_neg_of_pos_of_neg (one_div_pos.mpr h9) u1
 let h:H ≃ᵢ H:=M_h.symm.trans M_B
 have u2:h ptI=ptI:=by
  change M_B (M_h.symm ptI)=ptI;rw[M_h.symm_apply_eq.mpr ho.symm,hj]
 have u3:(M_h t.q2).re=0:=by
  change (scH (t.os.symm t.q2)).re=0;rw[a4,add_zero]
  have h0:(t.os.symm t.q2).re=0:=
   (a2 t.xc t.Rt t.ot t.q2).mpr (by
    simp[a3.q2];linarith[t.ou])
  rw[h0];ring
 have u4:1 < (M_h t.q2).im:=by
  have u5:(t.os.symm t.q2).re=0:=
   (a2 t.xc t.Rt t.ot t.q2).mpr (by
    simp[a3.q2];linarith[t.ou])
  have u6:t.os (mkH 0 yb' hm)=t.q3:=by
   have:mkH 0 yb' hm=t.os.symm t.q3:=am (by simpa[mkH_re] using hn.symm) rfl;rw[this,t.os.apply_symm_apply]
  set ya':=(t.os.symm t.q2).im;have u7:0 < ya':=(t.os.symm t.q2).im_pos
  have u8:t.os (mkH 0 ya' u7)=t.q2:=by
   have:mkH 0 ya' u7=t.os.symm t.q2:=am (by simpa[mkH_re] using u5.symm) rfl;rw[this,t.os.apply_symm_apply]
  have u9:=qca UpperHalfPlane.re u6;have ua:=qca UpperHalfPlane.re u8;change (az t.xc t.Rt t.ot _).re=-t.thA at u9;change (az t.xc t.Rt t.ot _).re=0 at ua;rw[ci] at u9 ua;simp only [mkH_re,mkH_im,zero_add,one_pow,zero_pow two_ne_zero] at u9 ua
  have ub:t.Rt*(ya'^2-1)/(1+ya'^2)-t.Rt*(yb'^2-1)/(1+yb'^2)=
    2*t.Rt*(ya'-yb')*(ya'+yb')/((1+ya'^2)*(1+yb'^2)):=by
   field_simp [(show 0 < 1+ya'^2 by linarith[sq_nonneg ya']).ne',
    (show 0 < 1+yb'^2 by linarith[sq_nonneg yb']).ne'];ring
  have uc:0 < 2*t.Rt*(ya'-yb')*(ya'+yb'):=
   (div_pos_iff_of_pos_right (mul_pos (show 0 < 1+ya'^2 by positivity)
    (show 0 < 1+yb'^2 by positivity))).mp (by linarith[t.q0])
  have u1:yb' < ya':=by
   by_contra hge;push Not at hge
   have h1:=mul_nonpos_of_nonneg_of_nonpos (show 0<=2*t.Rt by linarith[t.ot]) (sub_nonpos.mpr hge)
   linarith[mul_nonpos_of_nonpos_of_nonneg h1 (add_nonneg u7.le hm.le)]
  change 1 < (scH (t.os.symm t.q2)).im;rw[ac,one_div_mul_eq_div];exact (one_lt_div hm).mpr u1
 have ud:h (mkH 0 (M_h t.q2).im (by linarith))=M_B t.q2:=by
  have:mkH 0 (M_h t.q2).im (by linarith)=M_h t.q2:=am (by simpa[mkH_re] using u3.symm) rfl;rw[this];change M_B (M_h.symm (M_h t.q2))=M_B t.q2;rw[M_h.symm_apply_apply]
 obtain ⟨hr_re,hr_ang⟩:=ju u2 u4 (M_B t.q2) ud j5
 have ue:b8 (mkH 0 2 (by norm_num)) ptI (M_B t.q2)=t.γ:=by
  have uf:M_B t.q2≠ptI:=fun he => by rw[he] at j5;simp[ptI] at j5
  have h1:b8 (M_B t.q5) ptI (M_B t.q2)=t.γ:=by
   rw[<- hj,ax M_B,b6];exact t.pb
  rw[show M_B t.q5=mkH 0 (M_B t.q5).im (by linarith) from am hk rfl,
   b9 hl (M_B t.q2) uf] at h1
  rw[b9 (by norm_num:(1:J) < 2) (M_B t.q2) uf];exact h1
 have ug:=gj h u2 _ rfl hr_re t.hγ (by linarith[t.pe,pi_pos]) (hr_ang.trans ue)
 have uh:∀ w:H,0<=(t.os.symm (M_B.symm w)).re↔w ∈ c8 (t.γ - π):=fun w => by
  have h1:0<=(t.os.symm (M_B.symm w)).re↔0<=(h.symm w).re:=by
   have ui:(h.symm w).re=(1/yb')*(t.os.symm (M_B.symm w)).re:=by
    change (scH (t.os.symm (M_B.symm w))).re=_;rw[a4,add_zero]
   rw[ui];have hp:0 < 1/yb':=one_div_pos.mpr hm
   exact ⟨fun h0 => mul_nonneg hp.le h0,fun h0 => nonneg_of_mul_nonneg_right h0 hp⟩
  rw[h1]
  rcases ug with hc | hc
  ·
   have:w=b0 (cos (t.γ/2)) (sin (t.γ/2))
     (by linarith[sin_sq_add_cos_sq (t.γ/2)]) (h.symm w):=by
    have:=hc (h.symm w);rwa[h.apply_symm_apply] at this
   conv_rhs => rw[this]
   exact i4 t.γ (h.symm w)
  ·exfalso
   have uj:0 < (M_h t.q5).re:=by
    change 0 < (scH (t.os.symm t.q5)).re;rw[a4,add_zero]
    have u1:(t.q5.re-t.xc)^2+t.q5.im^2 < t.Rt^2:=by
     simp[a3.q5];nlinarith[t.ou,t.pm]
    exact mul_pos (one_div_pos.mpr hm)
     ((ah t.xc t.Rt t.ot t.q5).mpr u1)
   have uk:h (M_h t.q5)=M_B t.q5:=by
    change M_B (M_h.symm (M_h t.q5))=M_B t.q5;rw[M_h.symm_apply_apply]
   have ul:=hc (M_h t.q5);rw[uk] at ul;have um:=c6 t.γ (ad (M_h t.q5));rw[<- ul] at um;have un:(av (M_B t.q5)).im=0:=(by rw[ee,hk];simp)
   have uo:0 < (av (M_B t.q5)).re:=by
    rw[show M_B t.q5=mkH 0 (M_B t.q5).im (by linarith) from am hk rfl,
     cc hl,qor0]
    exact div_pos (by linarith) (by linarith)
   have up:0 < (av (ad (M_h t.q5))).im:=by
    rw[ee,reflIso_re];exact div_pos (by linarith) (by positivity)
   set u:=av (ad (M_h t.q5));rw[um,Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin,qmi0] at un;rw[um,Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin,qmr0] at uo
   simp only [qar0,qai0,qmr0,qmi0,
    qor0,qoi0,Complex.I_re,Complex.I_im,
    mul_one,mul_zero,add_zero,zero_add,sub_zero] at un uo
   nlinarith[t.oz,t.pv,sin_sq_add_cos_sq t.γ]
 have uq:0 < dist t.q3 t.q5:=
  dist_pos.mpr fun he => by
   have:=qca UpperHalfPlane.re he;simp[a3.q3,a3.q5] at this;linarith[t.q0]
 refine ⟨M_B,dist t.q3 t.q5/2,div_pos uq two_pos,hj,hk,hl,?_⟩
 ext w;simp only [mem_inter_iff,mem_image,mem_ofPred_eq];constructor
 ·rintro ⟨⟨z,hz,rfl⟩,hball⟩
  have h1:=(t.pj z).mp hz
  have ur:(M_B z).re<=0:=by
   change (scB (t.oq.symm z)).re<=0;rw[a4,add_zero];exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr h9).le h1.2.1
  exact ⟨⟨ur,(uh (M_B z)).mp (by rw[M_B.symm_apply_apply];exact h1.2.2)⟩,hball⟩
 ·rintro ⟨⟨ur,hrot⟩,hball⟩
  refine ⟨⟨M_B.symm w,(t.pj _).mpr ⟨?_,?_,(uh w).mpr hrot⟩,
   M_B.apply_symm_apply w⟩,hball⟩
  ·by_contra u0;push Not at u0
   set z:=M_B.symm w
   have us:t.cA<=cosh (dist t.q3 z):=by
    rw[an];simp only [a3.q3,mkH_re,mkH_im];have h1:t.thA^2<=(-t.thA-z.re)^2:=(by nlinarith[t.q0])
    have h2:1<=(1+z.im^2)/(2*z.im):=by
     rw[le_div_iff₀ (by linarith[z.im_pos])];nlinarith[sq_nonneg (z.im-1)]
    have h3:(t.thA^2+(t.pf-z.im)^2)/(2*t.pf*z.im)+1=
      (1+z.im^2)/(2*t.pf*z.im):=by
     have:=t.q1;field_simp [t.pg.ne',z.im_pos.ne'];linarith
    have h4:1/t.pf<=(1+z.im^2)/(2*t.pf*z.im):=by
     rw[show (1+z.im^2)/(2*t.pf*z.im)=(1+z.im^2)/(2*z.im)*(1/t.pf) by ring]
     nlinarith[one_div_pos.mpr t.pg]
    have h5:1/t.pf=t.cA:=by dsimp[a3.pf];field_simp [t.ov.ne']
    have h6:(t.thA^2+(t.pf-z.im)^2)/(2*t.pf*z.im)<=
      ((-t.thA-z.re)^2+(t.pf-z.im)^2)/(2*t.pf*z.im):=
     div_le_div_of_nonneg_right (by linarith)
      (mul_nonneg (mul_nonneg (by norm_num) t.pg.le) z.im_pos.le)
    linarith
   have ut:dist t.q3 z < dist t.q3 t.q5:=by
    have:=mem_ball.mp hball;rw[dist_comm,<- hj,<- M_B.apply_symm_apply w,M_B.dist_eq] at this;linarith
   have uu:cosh (dist t.q3 z) < t.cA:=by
    rw[<- t.p3,dist_comm t.q5 t.q3]
    by_contra hge;push Not at hge
    have uv:=Real.cosh_le_cosh.mp hge;rw[abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg] at uv;linarith
   linarith
  ·
   have uw:(scB (t.oq.symm (M_B.symm w))).re=w.re:=
    qca UpperHalfPlane.re (M_B.apply_symm_apply w)
   rw[a4,add_zero] at uw;exact nonpos_of_mul_nonpos_right (by linarith) (one_div_pos.mpr h9)
lemma j3 (t:a3):∃ ε:J,0 < ε/\t.pw∩ball ptI ε= ({w:H | w.re<=0}∩c8 (-π/2))∩ball ptI ε:=by
 have h3:0 < dist t.q5 t.q2:=
  dist_pos.mpr fun he => by
   have:=qca UpperHalfPlane.im he;simp[a3.q5,a3.q2] at this;linarith[t.pm]
 have h4:IsOpen {z:H | 0 < (t.os.symm z).re}:=
  isOpen_lt qkc (qcr0.comp (qcc.comp t.os.symm.continuous))
 have h5:0 < (t.os.symm ptI).re:=
  (ah t.xc t.Rt t.ot ptI).mpr (by
   simp[ptI];nlinarith[t.ou,t.pm])
 obtain ⟨ε,hε,hsub⟩:=isOpen_iff.mp h4 ptI h5
 have h6:∀ w:H,(t.oq.symm w).re<=0↔w ∈ c8 (-π/2):=fun w => by
  have h7:∀ z:H,(b0 (cos (π/4)) (sin (π/4))
    (by linarith[sin_sq_add_cos_sq (π/4)]) z).re=
    -(z.re^2+z.im^2-1)/(2*((-sqrt 2/2*z.re+sqrt 2/2)^2+
     (-sqrt 2/2*z.im)^2)):=fun z => by
   rw[di,cos_pi_div_four,sin_pi_div_four];have h8:sqrt 2^2=2:=sq_sqrt two_pos.le
   have h9:0 < (-(sqrt 2/2)*z.re+sqrt 2/2)^2+(-(sqrt 2/2)*z.im)^2:=
    cm (a:=sqrt 2/2) (b:=sqrt 2/2)
     (c:=-(sqrt 2/2)) (d:=sqrt 2/2) (by nlinarith[h8]) z
   have hf:(-(sqrt 2/2)*z.re+sqrt 2/2)^2+(-(sqrt 2/2)*z.im)^2=
     (-sqrt 2/2*z.re+sqrt 2/2)^2+(-sqrt 2/2*z.im)^2:=by ring
   have hg:0 < (-sqrt 2/2*z.re+sqrt 2/2)^2+(-sqrt 2/2*z.im)^2:=
    hf ▸ h9
   rw[hf];field_simp [hg.ne'];ring_nf;rw[h8];ring
  have h1:w ∈ c8 (-π/2)↔1<=w.re^2+w.im^2:=by
   have ha:-(-π/2)/2=π/4:=(by ring);simp only [c8,mem_ofPred_eq,ha,h7]
   have h9:0 < 2*((-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2):=by
    have:=cm (a:=cos (π/4)) (b:=sin (π/4))
     (c:=-sin (π/4)) (d:=cos (π/4))
     (by nlinarith[sin_sq_add_cos_sq (π/4)]) w
    rw[cos_pi_div_four,sin_pi_div_four] at this
    have hf:2*((-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2)=
      2*((-(sqrt 2/2)*w.re+sqrt 2/2)^2+(-(sqrt 2/2)*w.im)^2):=by ring
    rw[hf];exact mul_pos two_pos this
   constructor
   ·intro h;by_contra hlt;push Not at hlt
    have:0 < -(w.re^2+w.im^2-1)/_:=div_pos (by linarith) h9;linarith
   ·intro h;exact div_nonpos_of_nonpos_of_nonneg (by linarith) h9.le
  rw[h1];constructor
  ·intro h
   rcases h.eq_or_lt with h0 | hlt
   ·have:=(a2 0 1 one_pos w).mp h0;linarith
   ·have:=(ag 0 1 one_pos w).mp hlt;linarith
  ·intro h
   rcases h.eq_or_lt with h0 | hgt
   ·exact ((a2 0 1 one_pos w).mpr (by linarith)).le
   ·exact ((ag 0 1 one_pos w).mpr (by linarith)).le
 refine ⟨ε,hε,?_⟩
 ext w;simp only [mem_inter_iff,mem_ofPred_eq,t.pj,h6];constructor
 ·rintro ⟨⟨h1,h2,_⟩,hb⟩;exact ⟨⟨h1,h2⟩,hb⟩
 ·rintro ⟨⟨h1,h2⟩,hb⟩;exact ⟨⟨h1,h2,(hsub hb).le⟩,hb⟩
lemma kt (t:a3):∃ (M_A:H ≃ᵢ H) (ε:J),0 < ε/\M_A t.q2=ptI/\(M_A t.q5).re=0/\1 < (M_A t.q5).im/\(∀ w:H,0<=(M_A.symm w).re↔0<=w.re)/\(∀ w:H,(M_A.symm w).re<=0↔w.re<=0)/\(∀ w:H,w.re=0->1 < w.im->(M_A.symm w).re=0/\0 < (M_A.symm w).im/\(M_A.symm w).im < t.eB)/\(∀ w:H,0 < (t.os.symm (M_A.symm w)).re↔ (b0 (cos (-(t.α - π)/2)) (sin (-(t.α - π)/2)) (by linarith[sin_sq_add_cos_sq (-(t.α - π)/2)]) w).re < 0)/\(M_A '' t.pw)∩ball ptI ε= ({w:H | w.re<=0}∩c8 (t.α - π))∩ball ptI ε:=by
 have h2:0 < t.eB:=t.p8;let scA:H ≃ᵢ H:=ak (1/t.eB) (one_div_pos.mpr h2) 0;let rotPi:H ≃ᵢ H:=b0 0 1 (by norm_num);let M_A:H ≃ᵢ H:=scA.trans (ad.trans rotPi)
 have h3:∀ u:H,
   (rotPi u).re=-u.re/(u.re^2+u.im^2)/\
   (rotPi u).im=u.im/(u.re^2+u.im^2):=fun u => by
  constructor
  ·rw[di];ring
  ·rw[f7];ring
 have h4:∀ z:H,
   (M_A z).re=t.eB*z.re/(z.re^2+z.im^2)/\
   (M_A z).im=t.eB*z.im/(z.re^2+z.im^2):=fun z => by
  have hd:0 < z.re^2+z.im^2:=(by positivity);have h1:=h3 (ad (scA z));change (rotPi (ad (scA z))).re=_/\(rotPi (ad (scA z))).im=_;rw[h1.1,h1.2,reflIso_re,reflIso_im,a4,ac,add_zero]
  constructor <;> field_simp [h2.ne',hd.ne']
 have h5:∀ w:H,
   (M_A.symm w).re=t.eB*w.re/(w.re^2+w.im^2)/\
   (M_A.symm w).im=t.eB*w.im/(w.re^2+w.im^2):=fun w => by
  have hw:=h4 (M_A.symm w);rw[M_A.apply_symm_apply] at hw;set z:=M_A.symm w;have h6:0 < z.re^2+z.im^2:=(by positivity)
  have h7:w.re^2+w.im^2=t.eB^2/(z.re^2+z.im^2):=by
   rw[hw.1,hw.2];field_simp [h6.ne']
  constructor
  ·rw[h7,hw.1];field_simp [h2.ne',h6.ne']
  ·rw[h7,hw.2];field_simp [h2.ne',h6.ne']
 have h8:M_A t.q2=ptI:=by
  have h:=h4 t.q2
  exact am
   (by rw[h.1];simp[a3.q2,ptI])
   (by rw[h.2];simp[a3.q2,ptI];field_simp [h2.ne'])
 have h9:(M_A t.q5).re=0:=by
  rw[(h4 t.q5).1];simp[a3.q5]
 have hf:1 < (M_A t.q5).im:=by
  rw[(h4 t.q5).2];simp[a3.q5];exact t.pm
 have hh:IsOpen {w:H | (t.oq.symm (M_A.symm w)).re < 0}:=
  isOpen_lt (qcr0.comp (qcc.comp
   (t.oq.symm.continuous.comp M_A.symm.continuous))) qkc
 have hj:(t.oq.symm (M_A.symm ptI)).re < 0:=by
  rw[M_A.symm_apply_eq.mpr h8.symm]
  exact (ag 0 1 one_pos t.q2).mpr (by
   simp[a3.q2];nlinarith[t.pm,abs_of_pos h2])
 obtain ⟨ε,hε,hsub⟩:=isOpen_iff.mp hh ptI hj
 have hk:∀ w:H,0<=(t.os.symm (M_A.symm w)).re↔w ∈ c8 (t.α - π):=fun w => by
  have hl:0 < w.re^2+w.im^2:=(by positivity);have hm:=h5 w
  have hn:0<=(t.os.symm (M_A.symm w)).re↔
    1<=w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re:=by
   have ho:0<=(t.os.symm (M_A.symm w)).re↔
     ((M_A.symm w).re-t.xc)^2+(M_A.symm w).im^2<=t.Rt^2:=by
    constructor
    ·intro h
     rcases h.eq_or_lt with h0 | hlt
     ·exact ((a2 t.xc t.Rt t.ot _).mp h0.symm).le
     ·exact ((ah t.xc t.Rt t.ot _).mp hlt).le
    ·intro h
     rcases h.eq_or_lt with h0 | hlt
     ·exact ((a2 t.xc t.Rt t.ot _).mpr h0).symm.le
     ·exact ((ah t.xc t.Rt t.ot _).mpr hlt).le
   rw[ho,hm.1,hm.2]
   have j5:(t.eB*w.re/(w.re^2+w.im^2)-t.xc)^2+
      (t.eB*w.im/(w.re^2+w.im^2))^2-t.Rt^2=
     t.eB^2/(w.re^2+w.im^2)*
      (1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re)):=by
    dsimp[a3.xc]
    have u0:t.Rt^2-(t.eB*cos t.α/sin t.α)^2=t.eB^2:=by
     simpa[a3.xc] using t.ou
    field_simp [hl.ne',t.pt.ne']
    have u1:t.Rt^2*sin t.α^2-t.eB^2*cos t.α^2=
      t.eB^2*sin t.α^2:=by
     field_simp [t.pt.ne'] at u0;linarith
    linear_combination -(w.re^2+w.im^2)^2*u1
   have u2:0 < t.eB^2/(w.re^2+w.im^2):=div_pos (sq_pos_of_pos h2) hl;constructor
   ·intro h
    have:t.eB^2/(w.re^2+w.im^2)*
      (1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re))<=0:=by linarith
    linarith[nonpos_of_mul_nonpos_right this u2]
   ·intro h
    have:t.eB^2/(w.re^2+w.im^2)*
      (1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re))<=0:=
     mul_nonpos_of_nonneg_of_nonpos u2.le (by linarith)
    linarith
  rw[hn];have ha:-(t.α - π)/2=π/2-t.α/2:=(by ring);simp only [c8,mem_ofPred_eq,ha,cos_pi_div_two_sub,qps,di]
  have u3:0 < (-cos (t.α/2)*w.re+sin (t.α/2))^2+
    (-cos (t.α/2)*w.im)^2:=
   cm (a:=sin (t.α/2)) (b:=cos (t.α/2))
    (c:=-cos (t.α/2)) (d:=sin (t.α/2))
    (by nlinarith[sin_sq_add_cos_sq (t.α/2)]) w
  have u4:(sin (t.α/2)^2-cos (t.α/2)^2)*w.re -
     sin (t.α/2)*cos (t.α/2)*(w.re^2+w.im^2-1)=
    sin t.α/2*(1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re)):=by
   have u5:sin t.α=2*sin (t.α/2)*cos (t.α/2):=by
    simpa[show 2*(t.α/2)=t.α by ring] using Real.sin_two_mul (t.α/2)
   have u6:cos t.α=cos (t.α/2)^2-sin (t.α/2)^2:=by
    simpa[show 2*(t.α/2)=t.α by ring] using Real.cos_two_mul' (t.α/2)
   field_simp [t.pt.ne'];rw[u5,u6];ring
  rw[u4];have u7:0 < sin t.α/2:=div_pos t.pt two_pos;constructor
  ·intro h
   exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos u7.le (by linarith)) u3.le
  ·intro h
   have u8:sin t.α/2*(1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re))<=0:=by
    by_contra hg;push Not at hg;linarith[div_pos hg u3]
   linarith[nonpos_of_mul_nonpos_right u8 u7]
 refine ⟨M_A,ε,hε,h8,h9,hf,?_,?_,?_,?_,?_⟩
 ·intro w;rw[(h5 w).1]
  have hl:0 < w.re^2+w.im^2:=by positivity
  exact ⟨fun h => by by_contra hlt;push Not at hlt;linarith[div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2 hlt) hl],
   fun h => div_nonneg (mul_nonneg h2.le h) hl.le⟩
 ·intro w;rw[(h5 w).1]
  have hl:0 < w.re^2+w.im^2:=by positivity
  exact ⟨fun h => by by_contra hgt;push Not at hgt;linarith[div_pos (mul_pos h2 hgt) hl],
   fun h => div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le h) hl.le⟩
 ·intro w hwr hwi
  have hm:=h5 w;rw[hm.1,hm.2,hwr];simp only [mul_zero,zero_div,zero_pow two_ne_zero,zero_add]
  refine ⟨trivial,div_pos (mul_pos h2 (by linarith)) (sq_pos_of_pos (by linarith)),?_⟩
  rw[div_lt_iff₀ (sq_pos_of_pos (by linarith))]
  linarith[mul_pos (mul_pos h2 (show 0 < w.im by linarith)) (show 0 < w.im-1 by linarith)]
 ·intro w
  have hl:0 < w.re^2+w.im^2:=(by positivity);have hm:=h5 w
  have u9:0 < (t.os.symm (M_A.symm w)).re↔
    1 < w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re:=by
   rw[show (t.os.symm (M_A.symm w)).re=((az t.xc t.Rt t.ot).symm (M_A.symm w)).re from rfl,
    ah t.xc t.Rt t.ot _,hm.1,hm.2]
   have j5:(t.eB*w.re/(w.re^2+w.im^2)-t.xc)^2+
      (t.eB*w.im/(w.re^2+w.im^2))^2-t.Rt^2=
     t.eB^2/(w.re^2+w.im^2)*
      (1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re)):=by
    dsimp[a3.xc]
    have u0:t.Rt^2-(t.eB*cos t.α/sin t.α)^2=t.eB^2:=by
     simpa[a3.xc] using t.ou
    field_simp [hl.ne',t.pt.ne']
    have u1:t.Rt^2*sin t.α^2-t.eB^2*cos t.α^2=
      t.eB^2*sin t.α^2:=by
     field_simp [t.pt.ne'] at u0;linarith
    linear_combination -(w.re^2+w.im^2)^2*u1
   have u2:0 < t.eB^2/(w.re^2+w.im^2):=div_pos (sq_pos_of_pos h2) hl;constructor
   ·intro h
    have:t.eB^2/(w.re^2+w.im^2)*
      (1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re)) < 0:=by linarith
    linarith[(mul_neg_iff.mp this).resolve_right (fun c => by linarith) |>.2]
   ·intro h
    have:=mul_neg_of_pos_of_neg u2 (show 1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re) < 0 by linarith)
    linarith
  rw[u9];have ha:-(t.α - π)/2=π/2-t.α/2:=(by ring);have hc:cos (-(t.α - π)/2)=sin (t.α/2):=(by rw[ha,cos_pi_div_two_sub]);have hs:sin (-(t.α - π)/2)=cos (t.α/2):=(by rw[ha,qps]);rw[di,hc,hs]
  have u3:0 < (-cos (t.α/2)*w.re+sin (t.α/2))^2+
    (-cos (t.α/2)*w.im)^2:=
   cm (a:=sin (t.α/2)) (b:=cos (t.α/2))
    (c:=-cos (t.α/2)) (d:=sin (t.α/2))
    (by nlinarith[sin_sq_add_cos_sq (t.α/2)]) w
  have u4:(sin (t.α/2)^2-cos (t.α/2)^2)*w.re -
     sin (t.α/2)*cos (t.α/2)*(w.re^2+w.im^2-1)=
    sin t.α/2*(1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re)):=by
   have u5:sin t.α=2*sin (t.α/2)*cos (t.α/2):=by
    simpa[show 2*(t.α/2)=t.α by ring] using Real.sin_two_mul (t.α/2)
   have u6:cos t.α=cos (t.α/2)^2-sin (t.α/2)^2:=by
    simpa[show 2*(t.α/2)=t.α by ring] using Real.cos_two_mul' (t.α/2)
   field_simp [t.pt.ne'];rw[u5,u6];ring
  rw[u4];have u7:0 < sin t.α/2:=div_pos t.pt two_pos
  exact ⟨fun h => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg u7 (by linarith)) u3,
   fun h => by
    by_contra hge;push Not at hge
    have ua:0<=sin t.α/2*
      (1-(w.re^2+w.im^2+2*(cos t.α/sin t.α)*w.re)):=
     mul_nonneg u7.le (by linarith)
    linarith[div_nonneg ua u3.le]⟩
 ext w;simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
 have ub:∀ z:H,(M_A z).re<=0↔z.re<=0:=fun z => by
  rw[(h4 z).1];have h6:0 < z.re^2+z.im^2:=(by positivity);constructor
  ·intro h;by_contra hg;push Not at hg
   linarith[div_pos (mul_pos h2 hg) h6]
  ·intro h;exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le h) h6.le
 constructor
 ·rintro ⟨⟨z,hz,rfl⟩,hb⟩
  have h1:=(t.pj z).mp hz;exact ⟨⟨(ub z).mpr h1.1,(hk (M_A z)).mp (by rw[M_A.symm_apply_apply];exact h1.2.2)⟩,hb⟩
 ·rintro ⟨⟨hre_le,hrot⟩,hb⟩
  refine ⟨⟨M_A.symm w,(t.pj _).mpr
   ⟨(ub _).mp (by rwa[M_A.apply_symm_apply]),(hsub hb).le,(hk w).mpr hrot⟩,
   M_A.apply_symm_apply w⟩,hb⟩
def au (i:Fin 35):Fin 35:=⟨(i.val+1) % 35,Nat.mod_lt _ (by norm_num)⟩
def bv (i:Fin 35):Fin 35:=⟨(i.val+34) % 35,Nat.mod_lt _ (by norm_num)⟩
lemma jm {S:Set H} {φ a b c d:J}
  (hcov:ba S a b) (hav:bd S c d):
  let R:=b0 (cos (φ/2)) (sin (φ/2))
   (by linarith[sin_sq_add_cos_sq (φ/2)])
  ba (R '' S) (a+φ) (b+φ)/\bd (R '' S) (c+φ) (d+φ):=by
 intro R;constructor
 ·obtain ⟨r,hr0,hr1,hs⟩:=hcov
  refine ⟨r,hr0,hr1,fun ρ hρ θ hθ => ?_⟩
  rw[al]
  exact ⟨a7 ρ (θ - φ),hs ρ hρ (θ - φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩,
   by rw[bt];congr 1;ring⟩
 ·obtain ⟨r,hr0,hr1,hs⟩:=hav
  refine ⟨r,hr0,hr1,fun ρ hρ θ hθ ⟨u,hu,hue⟩ => ?_⟩
  have h0:u=a7 ρ (θ - φ):=by
   apply R.injective;rw[hue,bt];congr 1;ring
  rw[h0] at hu;exact hs ρ hρ (θ - φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩ hu
lemma fy {S S₀:Set H} {γ ε:J} (hε:0 < ε) (hS₀_closed:IsClosed S₀) (hcov₀:ba S₀ 0 γ) (hav₀:bd S₀ γ (2*π)) (hloc_sub:∀ z ∈ ball ptI ε,z ∉ S₀->z ∈ S) (hloc_disj:∀ z ∈ ball ptI ε,z ∈ interior S₀->z ∉ S):ba S γ (2*π)/\bd S 0 γ:=by
 have h0:0 < tanh (ε/2):=by
  rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
 constructor
 ·obtain ⟨r,hr0,hr1,hs⟩:=hav₀
  refine ⟨min r (tanh (ε/2)),lt_min hr0 h0,lt_of_le_of_lt (qml _ _) hr1,
   fun ρ hρ θ hθ => ?_⟩
  have h1:ρ < r:=lt_of_lt_of_le hρ.2 (qml _ _);have h2:ρ < tanh (ε/2):=lt_of_lt_of_le hρ.2 (qmr _ _)
  have h3:a7 ρ θ ∈ ball ptI ε:=by
   rw[mem_ball,dist_comm];exact bq hρ.1 (lt_trans h1 hr1) hε h2
  exact interior_maximal (fun z hz => hloc_sub z hz.1 hz.2)
   (Metric.isOpen_ball.inter hS₀_closed.isOpen_compl)
   ⟨h3,hs ρ ⟨hρ.1,h1⟩ θ hθ⟩
 ·obtain ⟨r,hr0,hr1,hs⟩:=hcov₀
  refine ⟨min r (tanh (ε/2)),lt_min hr0 h0,lt_of_le_of_lt (qml _ _) hr1,
   fun ρ hρ θ hθ hm => ?_⟩
  have h1:ρ < r:=lt_of_lt_of_le hρ.2 (qml _ _);have h2:ρ < tanh (ε/2):=lt_of_lt_of_le hρ.2 (qmr _ _)
  have h3:a7 ρ θ ∈ ball ptI ε:=by
   rw[mem_ball,dist_comm];exact bq hρ.1 (lt_trans h1 hr1) hε h2
  exact hloc_disj _ h3 (hs ρ ⟨hρ.1,h1⟩ θ hθ) hm
lemma k5 {S:Set H} {p:H} {M:H ≃ᵢ H} {γ:J} (hMp:M p=ptI) (hcov:ba (M '' S) γ (2*π)) (hav:bd (M '' S) 0 γ):ao S p (2*π - γ):=by
 let R:=b0 (cos (-γ/2)) (sin (-γ/2))
  (by linarith[sin_sq_add_cos_sq (-γ/2)])
 have ⟨hc,ha⟩:=jm (φ:=-γ) hcov hav;have h0:(M.trans R) '' S=R '' (M '' S):=(by ext z;simp[mem_image])
 refine ⟨M.trans R,by change R (M p)=ptI;rw[hMp,de],?_,?_⟩
 ·rw[h0];exact cu hc (by linarith) (by linarith)
 ·rw[h0];exact cv (iq 1 ha) (by push_cast;linarith) (by push_cast;linarith)
lemma cx {S:Set H} {p:H} {M:H ≃ᵢ H} {a b:J} (hMp:M p=ptI) (hcov:ba (M '' S) a b) (hav:bd (M '' S) b (a+2*π)):ao S p (b-a):=by
 let R:=b0 (cos (-a/2)) (sin (-a/2))
  (by linarith[sin_sq_add_cos_sq (-a/2)])
 have ⟨hc,ha⟩:=jm (φ:=-a) hcov hav;have h0:(M.trans R) '' S=R '' (M '' S):=(by ext z;simp[mem_image])
 refine ⟨M.trans R,by change R (M p)=ptI;rw[hMp,de],?_,?_⟩
 ·rw[h0];exact cu hc (by linarith) (by linarith)
 ·rw[h0];exact cv ha (by linarith) (by linarith)
lemma i5 {S S':Set H} {p:H} {α ε:J} (hε:0 < ε) (hloc:S∩ball p ε=S'∩ball p ε) (hc:ao S p α):ao S' p α:=by
 obtain ⟨M,hMp,hcov,hav⟩:=hc
 have h0:(M '' S)∩ball ptI ε=(M '' S')∩ball ptI ε:=by
  have h1:ball ptI ε=M '' ball p ε:=by
   ext w;simp only [mem_ball,mem_image];constructor
   ·intro hw;exact ⟨M.symm w,by rw[<- M.dist_eq,M.apply_symm_apply,hMp];exact hw,M.apply_symm_apply w⟩
   ·rintro ⟨z,hz,rfl⟩;rwa[<- hMp,M.dist_eq]
  rw[h1,<- Set.image_inter M.injective,hloc,Set.image_inter M.injective]
 exact ⟨M,hMp,bg hε h0 hcov,bo hε h0 hav⟩
lemma en {S:Set H} {p:H} {α:J} (g:H ≃ᵢ H) (hc:ao S p α):ao (g '' S) (g p) α:=by
 obtain ⟨M,hMp,hcov,hav⟩:=hc;have h0:(g.symm.trans M) '' (g '' S)=M '' S:=(by ext z;simp[mem_image])
 exact ⟨g.symm.trans M,by change M (g.symm (g p))=ptI;rw[g.symm_apply_apply,hMp],
  h0 ▸ hcov,h0 ▸ hav⟩
lemma d0 {S:Set H} {p:H} {M:H ≃ᵢ H} {ε:J} (hε:0 < ε) (hMp:M p=ptI) (hloc:(M '' S)∩ball ptI ε={w:H | w.re<=0}∩ball ptI ε):ao S p π:=
 ⟨M,hMp,bg hε hloc.symm f4,
  bo hε hloc.symm gm⟩
lemma ii {S:Set H} {p:H} {α:J} (hc:ao S p α) (h0:0 < α) (h2:α < 2*π):p ∈ closure (interior S)/\p ∉ interior S:=by
 obtain ⟨M,hMp,⟨r1,hr1,hr1_lt,hcov⟩,⟨r2,hr2,hr2_lt,hav⟩⟩:=hc;constructor
 ·rw[Metric.mem_closure_iff]
  intro ε hε
  have h1:0 < tanh (ε/2):=by
   rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
  set ρ:=min r1 (tanh (ε/2))/2;have h3:0 < ρ:=(by positivity);have h4:ρ < r1:=(by dsimp[ρ];linarith[qml r1 (tanh (ε/2))]);have h5:ρ < tanh (ε/2):=(by dsimp[ρ];linarith[qmr r1 (tanh (ε/2))])
  have h6:a7 ρ (α/2) ∈ interior (M '' S):=
   hcov ρ ⟨h3,h4⟩ (α/2) ⟨by linarith,by linarith⟩
  rw[al] at h6;obtain ⟨q,hq,hMq⟩:=h6
  refine ⟨q,hq,?_⟩
  rw[<- M.dist_eq,hMp,hMq];exact bq h3 (lt_trans h4 hr1_lt) hε h5
 ·intro h7
  have h8:IsOpen (M '' interior S):=M.toHomeomorph.isOpenMap _ isOpen_interior;obtain ⟨r,hr,hsub⟩:=isOpen_iff.mp h8 ptI ⟨p,h7,hMp⟩
  have h1:0 < tanh (r/2):=by
   rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _)
  set ρ:=min r2 (tanh (r/2))/2;have h3:0 < ρ:=(by positivity);have h9:ρ < r2:=(by dsimp[ρ];linarith[qml r2 (tanh (r/2))]);have h5:ρ < tanh (r/2):=(by dsimp[ρ];linarith[qmr r2 (tanh (r/2))])
  have hd:dist (a7 ρ ((α+2*π)/2)) ptI < r:=by
   rw[dist_comm];exact bq h3 (lt_trans h9 hr2_lt) hr h5
  obtain ⟨q,hq,hMq⟩:=hsub hd;exact hav ρ ⟨h3,h9⟩ _ ⟨by linarith,by linarith⟩ ⟨q,interior_subset hq,hMq⟩
lemma jv {M₁ M₂:H ≃ᵢ H} {p a b:H} {α:J} (h1p:M₁ p=ptI) (h2p:M₂ p=ptI) (h1a_re:(M₁ a).re=0) (h1a_im:1 < (M₁ a).im) (h2b_re:(M₂ b).re=0) (h2b_im:1 < (M₂ b).im) (h1b_re:(M₁ b).re < 0) (h2a_re:0 < (M₂ a).re) (hα0:0 < α) (hαpi:α < π) (hang:b8 a p b=α) (w:H):0<=(M₂ (M₁.symm w)).re↔w ∈ c8 (α - π):=by
 let h:H ≃ᵢ H:=M₂.symm.trans M₁
 have h0:h ptI=ptI:=by
  change M₁ (M₂.symm ptI)=ptI;rw[M₂.symm_apply_eq.mpr h2p.symm,h1p]
 have h2:h (mkH 0 (M₂ b).im (by linarith))=M₁ b:=by
  have:mkH 0 (M₂ b).im (by linarith)=M₂ b:=am (by simpa[mkH_re] using h2b_re.symm) rfl;rw[this];change M₁ (M₂.symm (M₂ b))=M₁ b;rw[M₂.symm_apply_apply]
 obtain ⟨hr_re,hr_ang⟩:=ju h0 h2b_im (M₁ b) h2 h1b_re
 have h3:M₁ b≠ptI:=fun he => by rw[he] at h1b_re;simp[ptI] at h1b_re
 have h4:b8 (mkH 0 2 (by norm_num)) ptI (M₁ b)=α:=by
  have h1:b8 (M₁ a) ptI (M₁ b)=α:=by rw[<- h1p,ax M₁,hang]
  rw[show M₁ a=mkH 0 (M₁ a).im (by linarith) from am h1a_re rfl,
   b9 h1a_im (M₁ b) h3] at h1
  rw[b9 (by norm_num:(1:J) < 2) (M₁ b) h3];exact h1
 rcases gj h h0 _ rfl hr_re hα0 hαpi (hr_ang.trans h4) with hc | hc
 ·
  have:w=b0 (cos (α/2)) (sin (α/2))
    (by linarith[sin_sq_add_cos_sq (α/2)]) (h.symm w):=by
   have:=hc (h.symm w);rwa[h.apply_symm_apply] at this
  change 0<=(h.symm w).re↔w ∈ c8 (α - π)
  conv_rhs => rw[this]
  exact i4 α (h.symm w)
 ·exfalso
  have h5:h (M₂ a)=M₁ a:=by
   change M₁ (M₂.symm (M₂ a))=M₁ a;rw[M₂.symm_apply_apply]
  have h6:=hc (M₂ a);rw[h5] at h6;have h7:=c6 α (ad (M₂ a));rw[<- h6] at h7;have h8:(av (M₁ a)).im=0:=(by rw[ee,h1a_re];simp)
  have h9:0 < (av (M₁ a)).re:=by
   rw[show M₁ a=mkH 0 (M₁ a).im (by linarith) from am h1a_re rfl,
    cc h1a_im,qor0]
   exact div_pos (by linarith) (by linarith)
  have hf:0 < (av (ad (M₂ a))).im:=by
   rw[ee,reflIso_re];exact div_pos (by linarith) (by positivity)
  set u:=av (ad (M₂ a));rw[h7,Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin,qmi0] at h8;rw[h7,Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin,qmr0] at h9
  simp only [qar0,qai0,qmr0,qmi0,
   qor0,qoi0,Complex.I_re,Complex.I_im,
   mul_one,mul_zero,add_zero,zero_add,sub_zero] at h8 h9
  have hg:0 < sin α:=qsp hα0 hαpi;have hh:0 < sin α*(cos α*u.re-sin α*u.im):=mul_pos hg h9
  have hj:-u.im=sin α*(cos α*u.re-sin α*u.im):=by
   linear_combination -cos α*h8+u.im*sin_sq_add_cos_sq α
  linarith
lemma iw {S:Set H} {M₁ M₂:H ≃ᵢ H} {p a b:H} {α ε:J} (hε:0 < ε) (h1p:M₁ p=ptI) (h2p:M₂ p=ptI) (h1a_re:(M₁ a).re=0) (h1a_im:1 < (M₁ a).im) (h2b_re:(M₂ b).re=0) (h2b_im:1 < (M₂ b).im) (h1b_re:(M₁ b).re < 0) (h2a_re:0 < (M₂ a).re) (hα0:0 < α) (hαpi:α < π) (hang:b8 a p b=α) (hloc:(M₁ '' S)∩ball ptI ε= {w:H | w.re<=0/\0<=(M₂ (M₁.symm w)).re}∩ball ptI ε):ao S p α:=by
 have h0:{w:H | w.re<=0/\0<=(M₂ (M₁.symm w)).re}=
   {w:H | w.re<=0}∩c8 (α - π):=by
  ext w;simp only [mem_inter_iff,mem_ofPred_eq]
  exact and_congr_right fun _ =>
   jv h1p h2p h1a_re h1a_im h2b_re h2b_im h1b_re h2a_re hα0 hαpi hang w
 rw[h0] at hloc
 exact ⟨M₁,h1p,bg hε hloc.symm (cj hα0 hαpi),
  bo hε hloc.symm (dn hα0 hαpi)⟩
lemma j4 (t:a3):t.q2≠t.q3/\t.q2≠t.q5/\t.q3≠t.q5:=by
 refine ⟨?_,?_,?_⟩
 ·intro h;have:=qca UpperHalfPlane.re h;simp[a3.q2,a3.q3] at this;linarith[t.q0]
 ·intro h;have:=qca UpperHalfPlane.im h;simp[a3.q2,a3.q5] at this;linarith[t.pm]
 ·intro h;have:=qca UpperHalfPlane.re h;simp[a3.q3,a3.q5] at this;linarith[t.q0]
lemma cq (t:a3):t.q2 ∈ t.pw/\t.q3 ∈ t.pw/\t.q5 ∈ t.pw:=by
 refine ⟨(t.pj _).mpr ?_,
  (t.pj _).mpr ?_,
  (t.pj _).mpr ?_⟩
 ·
  refine ⟨by simp[a3.q2],
   ((ag 0 1 one_pos t.q2).mpr (by
    simp[a3.q2];nlinarith[t.pm,abs_of_pos t.p8])).le,
   ((a2 t.xc t.Rt t.ot t.q2).mpr (by
    simp[a3.q2];linarith[t.ou])).symm.le⟩
 ·
  refine ⟨by simp[a3.q3];linarith[t.q0],
   ((a2 0 1 one_pos t.q3).mpr (by
    simp[a3.q3];linarith[t.q1])).le,
   ((a2 t.xc t.Rt t.ot t.q3).mpr (by
    simp[a3.q3];linarith[t.q4])).symm.le⟩
 ·
  refine ⟨by simp[a3.q5],
   ((a2 0 1 one_pos t.q5).mpr (by simp[a3.q5])).le,
   ((ah t.xc t.Rt t.ot t.q5).mpr (by
    simp[a3.q5];nlinarith[t.ou,t.pm])).le⟩
def k6 (i:Fin 35):Fin 15:=
 match i.val with
 | 0 => 0 | 1 | 2 | 3 => 1 | 4 | 5 | 6 => 2 | 7 => 3 | 8 | 9 | 10 => 4
 | 11 | 12 | 13 => 5 | 14 => 6 | 15 | 16 | 17 => 7 | 18 | 19 | 20 => 8 | 21 => 9
 | 22 | 23 | 24 => 10 | 25 | 26 | 27 => 11 | 28 => 12 | 29 | 30 | 31 => 13 | _ => 14
def mw (r:Fin 15):Set H:=
 match r.val with
 | 0 => {z | z.re=0/\z.im=1/4}
 | 1 => {z | 7/100 < z.re/\z.re < 15/100/\27/100 < z.im/\z.im < 40/100}
 | 2 => {z | 35/100 < z.re/\z.re < 43/100/\27/100 < z.im/\z.im < 40/100}
 | 3 => {z | z.re=1/2/\z.im=1/4}
 | 4 => {z | 57/100 < z.re/\z.re < 65/100/\27/100 < z.im/\z.im < 40/100}
 | 5 => {z | 85/100 < z.re/\z.re < 93/100/\27/100 < z.im/\z.im < 40/100}
 | 6 => {z | z.re=1/\z.im=1/4}
 | 7 => {z | 98/100 < z.re/\z.re<=1/\30/100 < z.im/\z.im < 33/100}
 | 8 => {z | 1<=z.re/\z.re < 103/100/\37/100 < z.im/\z.im < 40/100}
 | 9 => {z | z.re=1/\z.im=1/2}
 | 10 => {z | 70/100 < z.re/\z.re < 85/100/\56/100 < z.im/\z.im < 78/100}
 | 11 => {z | 15/100 < z.re/\z.re < 30/100/\56/100 < z.im/\z.im < 78/100}
 | 12 => {z | z.re=0/\z.im=1/2}
 | 13 => {z | 0<=z.re/\z.re < 3/100/\37/100 < z.im/\z.im < 40/100}
 | _ => {z | -2/100 < z.re/\z.re<=0/\30/100 < z.im/\z.im < 33/100}
lemma lh (i:Fin 35):a5 i ∈ mw (k6 i):=by
 have h1:=cq cs;have h2:=cq co;have h3:=cq bm;have h4:=cq bp
 fin_cases i
 ·exact ⟨rfl,rfl⟩
 ·exact bu ⟨bm.q5,h3.2.2,rfl⟩
 ·exact bu ⟨bm.q3,h3.2.1,rfl⟩
 ·exact bu ⟨bm.q2,h3.1,rfl⟩
 ·exact bn ⟨bp.q5,h4.2.2,rfl⟩
 ·exact bn ⟨bp.q3,h4.2.1,rfl⟩
 ·exact bn ⟨bp.q2,h4.1,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact c3 ⟨bm.q5,h3.2.2,rfl⟩
 ·exact c3 ⟨bm.q3,h3.2.1,rfl⟩
 ·exact c3 ⟨bm.q2,h3.1,rfl⟩
 ·exact br ⟨bp.q5,h4.2.2,rfl⟩
 ·exact br ⟨bp.q3,h4.2.1,rfl⟩
 ·exact br ⟨bp.q2,h4.1,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact cf ⟨cs.q5,h1.2.2,rfl⟩
 ·exact cf ⟨cs.q3,h1.2.1,rfl⟩
 ·exact cf ⟨cs.q2,h1.1,rfl⟩
 ·exact c4 ⟨co.q5,h2.2.2,rfl⟩
 ·exact c4 ⟨co.q3,h2.2.1,rfl⟩
 ·exact c4 ⟨co.q2,h2.1,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ab ⟨bp.q2,h4.1,rfl⟩
 ·exact ab ⟨bp.q3,h4.2.1,rfl⟩
 ·exact ab ⟨bp.q5,h4.2.2,rfl⟩
 ·exact a9 ⟨bm.q2,h3.1,rfl⟩
 ·exact a9 ⟨bm.q3,h3.2.1,rfl⟩
 ·exact a9 ⟨bm.q5,h3.2.2,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact cd ⟨co.q2,h2.1,rfl⟩
 ·exact cd ⟨co.q3,h2.2.1,rfl⟩
 ·exact cd ⟨co.q5,h2.2.2,rfl⟩
 ·exact bx ⟨cs.q2,h1.1,rfl⟩
 ·exact bx ⟨cs.q3,h1.2.1,rfl⟩
 ·exact bx ⟨cs.q5,h1.2.2,rfl⟩
def ew (r:Fin 15):ℤ × ℤ × ℤ × ℤ:=
 match r.val with
 | 0 => (0,0,25,25)
 | 1 => (7,15,27,40)
 | 2 => (35,43,27,40)
 | 3 => (50,50,25,25)
 | 4 => (57,65,27,40)
 | 5 => (85,93,27,40)
 | 6 => (100,100,25,25)
 | 7 => (98,100,30,33)
 | 8 => (100,103,37,40)
 | 9 => (100,100,50,50)
 | 10 => (70,85,56,78)
 | 11 => (15,30,56,78)
 | 12 => (0,0,50,50)
 | 13 => (0,3,37,40)
 | _ => (-2,0,30,33)
lemma mf:∀ r₁ r₂:Fin 15,r₁≠r₂->(ew r₁).2.1 < (ew r₂).1\/(ew r₂).2.1 < (ew r₁).1\/(ew r₁).2.2.2 < (ew r₂).2.2.1\/(ew r₂).2.2.2 < (ew r₁).2.2.1:=by
 decide
lemma ku (r:Fin 15) {z:H} (hz:z ∈ mw r):((ew r).1:J)<=100*z.re/\100*z.re<=((ew r).2.1:J)/\((ew r).2.2.1:J)<=100*z.im/\100*z.im<=((ew r).2.2.2:J):=by
 fin_cases r <;> simp only [mw,ew,mem_ofPred_eq] at hz ⊢ <;> push_cast <;>
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma mg {r₁ r₂:Fin 15} (h:r₁≠r₂) {z:H} (h1:z ∈ mw r₁) (h2:z ∈ mw r₂):False:=by
 have b1:=ku r₁ h1;have b2:=ku r₂ h2
 rcases mf r₁ r₂ h with hc | hc | hc | hc
 ·have:((ew r₁).2.1:J) < ((ew r₂).1:J):=by exact_mod_cast hc
  linarith
 ·have:((ew r₂).2.1:J) < ((ew r₁).1:J):=by exact_mod_cast hc
  linarith
 ·have:((ew r₁).2.2.2:J) < ((ew r₂).2.2.1:J):=by exact_mod_cast hc
  linarith
 ·have:((ew r₂).2.2.2:J) < ((ew r₁).2.2.1:J):=by exact_mod_cast hc
  linarith
def mq (r:Fin 15) (i:Fin 35):Prop:=
 if r.val=0 then i=0
 else if r.val=1 then i=1\/i=2\/i=3
 else if r.val=2 then i=4\/i=5\/i=6
 else if r.val=3 then i=7
 else if r.val=4 then i=8\/i=9\/i=10
 else if r.val=5 then i=11\/i=12\/i=13
 else if r.val=6 then i=14
 else if r.val=7 then i=15\/i=16\/i=17
 else if r.val=8 then i=18\/i=19\/i=20
 else if r.val=9 then i=21
 else if r.val=10 then i=22\/i=23\/i=24
 else if r.val=11 then i=25\/i=26\/i=27
 else if r.val=12 then i=28
 else if r.val=13 then i=29\/i=30\/i=31
 else i=32\/i=33\/i=34
lemma mh (i:Fin 35):mq (k6 i) i:=by
 fin_cases i <;> simp[mq,k6]
lemma li {r:Fin 15} {i:Fin 35} (h:k6 i=r):mq r i:=
 h ▸ mh i
lemma e5 {m:H ≃ᵢ H} {t:a3} {x y z:Fin 35} (hx:a5 x=m t.q5) (hy:a5 y=m t.q3) (hz:a5 z=m t.q2) {i j:Fin 35} (hi:i=x\/i=y\/i=z) (hj:j=x\/j=y\/j=z) (hij:a5 i=a5 j):i=j:=by
 have hd:=j4 t
 rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
  try rfl
 ·rw[hx,hy] at hij;exact absurd (m.injective hij).symm hd.2.2
 ·rw[hx,hz] at hij;exact absurd (m.injective hij).symm hd.2.1
 ·rw[hy,hx] at hij;exact absurd (m.injective hij) hd.2.2
 ·rw[hy,hz] at hij;exact absurd (m.injective hij).symm hd.1
 ·rw[hz,hx] at hij;exact absurd (m.injective hij) hd.2.1
 ·rw[hz,hy] at hij;exact absurd (m.injective hij) hd.1
theorem nf:Function.Injective a5:=fun i j hij => by
 have h0:k6 i=k6 j:=by
  by_contra hne
  exact mg hne (lh i) (hij ▸ lh j)
 set r:=k6 i with hri;have hi:=li hri.symm;have hj:=li (h0.symm.trans hri.symm)
 have h2:r.val=0\/r.val=1\/r.val=2\/r.val=3\/r.val=4\/r.val=5\/r.val=6\/
   r.val=7\/r.val=8\/r.val=9\/r.val=10\/r.val=11\/r.val=12\/r.val=13\/
   r.val=14:=by omega
 rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp only [mq,h,↓reduceIte,OfNat.ofNat_ne_zero,Nat.reduceEqDiff] at hi hj
 ·rw[hi,hj]
 ·exact e5 (m:=ca) (t:=bm) rfl rfl rfl hi hj hij
 ·exact e5 (m:=dr) (t:=bp) rfl rfl rfl hi hj hij
 ·rw[hi,hj]
 ·exact e5 (m:=cb) (t:=bm) rfl rfl rfl hi hj hij
 ·exact e5 (m:=dt) (t:=bp) rfl rfl rfl hi hj hij
 ·rw[hi,hj]
 ·exact e5 (m:=ec) (t:=cs) rfl rfl rfl hi hj hij
 ·exact e5 (m:=fe) (t:=co) rfl rfl rfl hi hj hij
 ·rw[hi,hj]
 ·
  exact e5 (m:=dj) (t:=bp) (x:=24) (y:=23) (z:=22) rfl rfl rfl
   (by rcases hi with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1])
   (by rcases hj with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1]) hij
 ·
  exact e5 (m:=dk) (t:=bm) (x:=27) (y:=26) (z:=25) rfl rfl rfl
   (by rcases hi with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1])
   (by rcases hj with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1]) hij
 ·rw[hi,hj]
 ·
  exact e5 (m:=e9) (t:=co) (x:=31) (y:=30) (z:=29) rfl rfl rfl
   (by rcases hi with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1])
   (by rcases hj with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1]) hij
 ·
  exact e5 (m:=ez) (t:=cs) (x:=34) (y:=33) (z:=32) rfl rfl rfl
   (by rcases hi with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1])
   (by rcases hj with h1 | h1 | h1 <;> [exact Or.inr (Or.inr h1);exact Or.inr (Or.inl h1);exact Or.inl h1]) hij
lemma na {y₀ y₁ y₂:J} (h0:0 < y₀) (h1:y₀ < y₁) (h2:y₀ < y₂) (r:H) (hr:r≠mkH 0 y₀ h0):b8 (mkH 0 y₁ (lt_trans h0 h1)) (mkH 0 y₀ h0) r= b8 (mkH 0 y₂ (lt_trans h0 h2)) (mkH 0 y₀ h0) r:=by
 let S:=ak (1/y₀) (one_div_pos.mpr h0) 0
 have h3:S (mkH 0 y₀ h0)=ptI:=am (by simp[S,a4,ptI])
  (by simp[S,ac,ptI];field_simp [h0.ne'])
 have h4:S (mkH 0 y₁ (lt_trans h0 h1))=mkH 0 (y₁/y₀) (div_pos (lt_trans h0 h1) h0):=
  am (by simp[S,a4]) (by simp[S,ac];ring)
 have h5:S (mkH 0 y₂ (lt_trans h0 h2))=mkH 0 (y₂/y₀) (div_pos (lt_trans h0 h2) h0):=
  am (by simp[S,a4]) (by simp[S,ac];ring)
 have h6:S r≠ptI:=fun h => hr (S.injective (h.trans h3.symm))
 have h7:=ax S (mkH 0 y₁ (lt_trans h0 h1)) (mkH 0 y₀ h0) r;have h8:=ax S (mkH 0 y₂ (lt_trans h0 h2)) (mkH 0 y₀ h0) r;rw[h3,h4] at h7;rw[h3,h5] at h8
 rw[<- h7,<- h8,
  b9 ((one_lt_div h0).mpr h1) _ h6,
  b9 ((one_lt_div h0).mpr h2) _ h6]
lemma mi {y₀ y₁ y₂:J} (h0:0 < y₀) (h1:0 < y₁) (h1':y₁ < y₀) (h2:0 < y₂) (h2':y₂ < y₀) (r:H) (hr:r≠mkH 0 y₀ h0):b8 (mkH 0 y₁ h1) (mkH 0 y₀ h0) r=b8 (mkH 0 y₂ h2) (mkH 0 y₀ h0) r:=by
 let S:=ak (1/y₀) (one_div_pos.mpr h0) 0
 have h3:S (mkH 0 y₀ h0)=ptI:=am (by simp[S,a4,ptI])
  (by simp[S,ac,ptI];field_simp [h0.ne'])
 have h4:S (mkH 0 y₁ h1)=mkH 0 (y₁/y₀) (div_pos h1 h0):=
  am (by simp[S,a4]) (by simp[S,ac];ring)
 have h5:S (mkH 0 y₂ h2)=mkH 0 (y₂/y₀) (div_pos h2 h0):=
  am (by simp[S,a4]) (by simp[S,ac];ring)
 have h6:S r≠ptI:=fun h => hr (S.injective (h.trans h3.symm))
 have h7:=ax S (mkH 0 y₁ h1) (mkH 0 y₀ h0) r;have h8:=ax S (mkH 0 y₂ h2) (mkH 0 y₀ h0) r;rw[h3,h4] at h7;rw[h3,h5] at h8;rw[<- h7,<- h8]
 exact ic (div_pos h1 h0) ((div_lt_one h0).mpr h1')
  (div_pos h2 h0) ((div_lt_one h0).mpr h2') _ h6
lemma f5 (E m1 m2:H ≃ᵢ H) (t1 t2:a3) (s1 s2 y0 y5:J) (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (h01:y0 < s1) (h23:s1*t1.eB < s2) (h45:s2*t2.eB < y5) (hm1:∀ x,m1 x=E (ak s1 hs1 0 x)) (hm2:∀ x,m2 x=E (ad (ak s2 hs2 0 x))):b8 (E (mkH 0 y0 hy0)) (m1 t1.q5) (m1 t1.q3)=π/2/\b8 (m1 t1.q5) (m1 t1.q3) (m1 t1.q2)=t1.γ/\b8 (m1 t1.q3) (m1 t1.q2) (m2 t2.q5)=π - t1.α/\b8 (m1 t1.q2) (m2 t2.q5) (m2 t2.q3)=π/2/\b8 (m2 t2.q5) (m2 t2.q3) (m2 t2.q2)=t2.γ/\b8 (m2 t2.q3) (m2 t2.q2) (E (mkH 0 y5 (by linarith[mul_pos hs2 t2.p8])))=π - t2.α:=by
 have h0:m1 t1.q5=E (mkH 0 s1 hs1):=by
  rw[hm1];exact qca E (am (by simp[a4,a3.q5]) (by simp[ac,a3.q5]))
 have h1:m1 t1.q2=E (mkH 0 (s1*t1.eB) (mul_pos hs1 t1.p8)):=by
  rw[hm1];exact qca E (am (by simp[a4,a3.q2]) (by simp[ac,a3.q2]))
 have h2:m2 t2.q5=E (mkH 0 s2 hs2):=by
  rw[hm2];exact qca E (am (by simp[a4,a3.q5]) (by simp[ac,a3.q5]))
 have h3:m2 t2.q2=E (mkH 0 (s2*t2.eB) (mul_pos hs2 t2.p8)):=by
  rw[hm2];exact qca E (am (by simp[a4,a3.q2]) (by simp[ac,a3.q2]))
 have h4:∀ y (hy:0 < y),E (mkH 0 y hy)=m1 (mkH 0 (y/s1) (div_pos hy hs1)):=fun y hy => by
  rw[hm1];exact qca E (am (by simp[a4]) (by simp[ac];field_simp [hs1.ne']))
 have h5:∀ y (hy:0 < y),E (mkH 0 y hy)=m2 (mkH 0 (y/s2) (div_pos hy hs2)):=fun y hy => by
  rw[hm2];exact qca E (am (by simp[a4]) (by simp[ac];field_simp [hs2.ne']))
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·rw[h4 y0 hy0,ax m1]
  exact ke t1 (div_pos hy0 hs1) ((div_lt_one hs1).mpr h01)
 ·rw[ax m1,b6];exact t1.pb
 ·rw[h2,h4 s2 hs2,ax m1,b6]
  exact kd t1 ((lt_div_iff₀ hs1).mpr (by linarith))
 ·rw[h1,h5 (s1*t1.eB) (mul_pos hs1 t1.p8),ax m2]
  exact ke t2 (div_pos (mul_pos hs1 t1.p8) hs2) ((div_lt_one hs2).mpr h23)
 ·rw[ax m2,b6];exact t2.pb
 ·rw[h5 y5 (by linarith[mul_pos hs2 t2.p8]),ax m2,b6]
  exact kd t2 ((lt_div_iff₀ hs2).mpr (by linarith))
lemma ie:fc=mkH 0 (1/4) (by norm_num)/\ex=mkH 0 (1/2) (by norm_num)/\fv=aw (mkH 0 (1/4) (by norm_num))/\fo=aw (mkH 0 (1/2) (by norm_num))/\ex=ay (mkH 0 (sqrt 2-1) (by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]))/\fo=ay (mkH 0 (sqrt 2+1) (by positivity))/\fc=be (mkH 0 (sqrt 2-1) (by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]))/\fr=be (mkH 0 (sqrt 2+1) (by positivity))/\fr=c2 (mkH 0 (sqrt 2-1) (by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]))/\fv=c2 (mkH 0 (sqrt 2+1) (by positivity)):=
 ⟨rfl,rfl,
  am (by simp[fv,dw]) (by simp[fv,em]),
  am (by simp[fo,dw]) (by simp[fo,em]),
  js.symm,jt.symm,
  by change fc=gL (ay _);rw[js];exact am (by simp[fc,g5,ex]) (by simp[fc,gn,ex];norm_num),
  by change fr=gL (ay _);rw[jt];exact am (by simp[fr,g5,fo]) (by simp[fr,gn,fo];norm_num),
  by change fr=gR (ay _);rw[js];exact am (by simp[fr,j0,ex]) (by simp[fr,j1,ex];norm_num),
  by change fv=gR (ay _);rw[jt];exact am (by simp[fv,j0,fo];norm_num) (by simp[fv,j1,fo];norm_num)⟩
lemma lv (E:H ≃ᵢ H) {y y4 y5:J} (hy0:0 < y) (hy4:0 < y4) (h45:y4 < y5) (hy:y < y5) {p q:H} (hp:p=E (mkH 0 y5 (by linarith))) (hq:q≠p):b8 (E (mkH 0 y4 hy4)) p q=b8 (E (mkH 0 y hy0)) p q:=by
 have h1:=ax E (mkH 0 y4 hy4) (mkH 0 y5 (by linarith)) (E.symm q);have h2:=ax E (mkH 0 y hy0) (mkH 0 y5 (by linarith)) (E.symm q);rw[E.apply_symm_apply,<- hp] at h1 h2;rw[h1,h2]
 exact mi (by linarith) hy4 h45 hy0 hy (E.symm q)
  (fun h => hq (by rw[hp,<- E.apply_symm_apply q,h]))
lemma nt (E:H ≃ᵢ H) {y y1 y5:J} (hy0:0 < y) (h01:y < y1) (h05:y < y5) {p q:H} (hp:p=E (mkH 0 y hy0)) (hq:q≠p):b8 (E (mkH 0 y1 (by linarith))) p q=b8 (E (mkH 0 y5 (by linarith))) p q:=by
 have h1:=ax E (mkH 0 y1 (by linarith)) (mkH 0 y hy0) (E.symm q);have h2:=ax E (mkH 0 y5 (by linarith)) (mkH 0 y hy0) (E.symm q);rw[E.apply_symm_apply,<- hp] at h1 h2;rw[h1,h2]
 exact na hy0 h01 h05 (E.symm q)
  (fun h => hq (by rw[hp,<- E.apply_symm_apply q,h]))
lemma lr:b8 (a5 (bv 0)) (a5 0) (a5 (au 0))=π/4/\b8 (a5 (bv 7)) (a5 7) (a5 (au 7))=π/2/\b8 (a5 (bv 14)) (a5 14) (a5 (au 14))=π/4/\b8 (a5 (bv 21)) (a5 21) (a5 (au 21))=3*π/4/\b8 (a5 (bv 28)) (a5 28) (a5 (au 28))=3*π/4:=by
 have h0:=e8;have h3:=cw;have h4:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h5:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);obtain ⟨hbp0_id,hbp4_id,hbp2_gS,hbp3_gS,hbp4_T,hbp3_T,hbp0_BL,hbp1_BL,hbp1_BR,hbp2_BR⟩:=ie
 have h6:∀ (a b:Fin 35),a≠b->a5 a≠a5 b:=fun a b h he => h (nf he)
 have hC:∀ (E m:H ≃ᵢ H) (s:J) (hs:0 < s) (t:a3),
   (∀ x,m x=E (ak s hs 0 x)\/m x=E (ad (ak s hs 0 x)))->
   m t.q5=E (mkH 0 s hs):=fun E m s hs t hm => by
  rcases hm t.q5 with h | h <;> rw[h] <;>
   exact qca E (am (by simp[a4,a3.q5]) (by simp[ac,a3.q5]))
 have hA:∀ (E m:H ≃ᵢ H) (s:J) (hs:0 < s) (t:a3),
   (∀ x,m x=E (ak s hs 0 x)\/m x=E (ad (ak s hs 0 x)))->
   m t.q2=E (mkH 0 (s*t.eB) (mul_pos hs t.p8)):=fun E m s hs t hm => by
  rcases hm t.q2 with h | h <;> rw[h] <;>
   exact qca E (am (by simp[a4,a3.q2]) (by simp[ac,a3.q2]))
 refine ⟨?_,?_,?_,?_,?_⟩
 ·
  have h1:=nt (qir H) (by norm_num:(0:J) < 1/4) (by norm_num:(1/4:J) < 5/16)
   (by norm_num:(1/4:J) < 1/2) hbp0_id (h6 1 0 (by decide))
  have h2:=nt be (by linarith:0 < sqrt 2-1) (by linarith:sqrt 2-1 < 2/3)
   (by linarith:sqrt 2-1 < sqrt 2+1) hbp0_BL (h6 28 0 (by decide))
  rw[show a5 28=ex from rfl] at h2
  rw[show a5 (bv 0)=ez cs.q5 from rfl,show a5 0=fc from rfl,
   show a5 (au 0)=a5 1 from rfl,
   hC (qir H) ez (5/16) (by norm_num) cs (fun _ => Or.inl rfl),h1,
   show (qir H) (mkH 0 (1/2) (by norm_num))=ex from rfl,b6,
   show a5 1=ca bm.q5 from rfl,
   hC be ca (2/3) (by norm_num) bm (fun _ => Or.inl rfl),h2,<- hbp1_BL,b6]
  exact lp
 ·
  have h1:=lv be (by linarith:0 < sqrt 2-1) (mul_pos (by norm_num) bp.p8:0 < (3/2)*bp.eB)
   (by linarith[h3.2.2]) (by linarith) hbp1_BL (h6 8 7 (by decide))
  have h2:=nt c2 (by linarith:0 < sqrt 2-1) (by linarith:sqrt 2-1 < 2/3)
   (by linarith:sqrt 2-1 < sqrt 2+1) hbp1_BR (h6 0 7 (by decide))
  rw[show a5 0=fc from rfl] at h2
  rw[show a5 (bv 7)=dr bp.q2 from rfl,show a5 7=fr from rfl,
   show a5 (au 7)=a5 8 from rfl,
   hA be dr (3/2) (by norm_num) bp (fun _ => Or.inr rfl),h1,<- hbp0_BL,b6,
   show a5 8=cb bm.q5 from rfl,
   hC c2 cb (2/3) (by norm_num) bm (fun _ => Or.inl rfl),h2,<- hbp2_BR,b6]
  exact mv
 ·
  have h1:=lv c2 (by linarith:0 < sqrt 2-1) (mul_pos (by norm_num) bp.p8:0 < (3/2)*bp.eB)
   (by linarith[h3.2.2]) (by linarith) hbp2_BR (h6 15 14 (by decide))
  have h2:=nt aw (by norm_num:(0:J) < 1/4) (by norm_num:(1/4:J) < 5/16)
   (by norm_num:(1/4:J) < 1/2) hbp2_gS (h6 7 14 (by decide))
  rw[show a5 7=fr from rfl] at h2
  rw[show a5 (bv 14)=dt bp.q2 from rfl,show a5 14=fv from rfl,
   show a5 (au 14)=a5 15 from rfl,
   hA c2 dt (3/2) (by norm_num) bp (fun _ => Or.inr rfl),h1,<- hbp1_BR,b6,
   show a5 15=ec cs.q5 from rfl,
   hC aw ec (5/16) (by norm_num) cs (fun _ => Or.inl rfl),h2,<- hbp3_gS,b6]
  exact nz
 ·
  have h1:=lv aw (by norm_num:(0:J) < 1/4) (mul_pos (by norm_num) co.p8:0 < (3/8)*co.eB)
   (by linarith[h0.2.2]) (by norm_num) hbp3_gS (h6 22 21 (by decide))
  have h2:=lv ay (by linarith:0 < sqrt 2-1) (mul_pos (by norm_num) bp.p8:0 < (3/2)*bp.eB)
   (by linarith[h3.2.2]) (by linarith) hbp3_T (h6 14 21 (by decide))
  rw[show a5 14=fv from rfl] at h2
  rw[show a5 (bv 21)=fe co.q2 from rfl,show a5 21=fo from rfl,
   show a5 (au 21)=a5 22 from rfl,
   hA aw fe (3/8) (by norm_num) co (fun _ => Or.inr rfl),h1,<- hbp2_gS,b6,
   show a5 22=dj bp.q2 from rfl,
   hA ay dj (3/2) (by norm_num) bp (fun _ => Or.inr rfl),h2,<- hbp4_T,b6]
  exact o0
 ·
  have h1:=nt ay (by linarith:0 < sqrt 2-1) (by linarith:sqrt 2-1 < 2/3)
   (by linarith:sqrt 2-1 < sqrt 2+1) hbp4_T (h6 29 28 (by decide))
  have h2:=lv (qir H) (by norm_num:(0:J) < 1/4) (mul_pos (by norm_num) co.p8:0 < (3/8)*co.eB)
   (by linarith[h0.2.2]) (by norm_num) hbp4_id (h6 21 28 (by decide))
  rw[show a5 21=fo from rfl] at h2
  rw[show a5 (bv 28)=dk bm.q5 from rfl,show a5 28=ex from rfl,
   show a5 (au 28)=a5 29 from rfl,
   hC ay dk (2/3) (by norm_num) bm (fun _ => Or.inl rfl),h1,<- hbp3_T,b6,
   show a5 29=e9 co.q2 from rfl,
   hA (qir H) e9 (3/8) (by norm_num) co (fun _ => Or.inr rfl),h2,<- hbp0_id,b6]
  exact lq
lemma e6 {x:J} (h:x<=π):min x (2*π - x)=x:=min_eq_left (by linarith)
lemma fd {x:J} (h:π<=x):min x (2*π - x)=2*π - x:=min_eq_right (by linarith)
lemma mj {i:Fin 35} (hr:i.val ∈ Icc 1 6):b8 (a5 (bv i)) (a5 i) (a5 (au i))= min (a6 i) (2*π - a6 i):=by
 have h0:=d6;have h1:=cw;have h2:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h3:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h4:0 < π:=pi_pos;obtain ⟨_,_,_,_,_,_,hbp0_BL,hbp1_BL,_,_⟩:=ie
 have he:=f5 be ca dr bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith[h0.2.2]) (by linarith[h1.2.2])
  (fun _ => rfl) (fun _ => rfl)
 rcases hr with ⟨a,b⟩
 have hk:i=1\/i=2\/i=3\/i=4\/i=5\/i=6:=by
  have:i.val=1\/i.val=2\/i.val=3\/i.val=4\/i.val=5\/i.val=6:=by omega
  rcases this with h | h | h | h | h | h <;> [exact Or.inl (qfe h);exact Or.inr (Or.inl (qfe h));exact Or.inr (Or.inr (Or.inl (qfe h)));exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h)))))]
 rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
 ·rw[show a5 (bv 1)=fc from rfl,show a5 1=ca bm.q5 from rfl,show a5 (au 1)=ca bm.q3 from rfl,hbp0_BL,he.1,show a6 1=π/2 from rfl,e6 (by linarith)]
 ·rw[show a5 (bv 2)=ca bm.q5 from rfl,show a5 2=ca bm.q3 from rfl,show a5 (au 2)=ca bm.q2 from rfl,he.2.1,show a6 2=2*π - bm.γ from rfl,fd (by linarith[bm.pe])];ring
 ·rw[show a5 (bv 3)=ca bm.q3 from rfl,show a5 3=ca bm.q2 from rfl,show a5 (au 3)=dr bp.q5 from rfl,he.2.2.1,show a6 3=π - bm.α from rfl,e6 (by linarith[bm.hα])]
 ·rw[show a5 (bv 4)=ca bm.q2 from rfl,show a5 4=dr bp.q5 from rfl,show a5 (au 4)=dr bp.q3 from rfl,he.2.2.2.1,show a6 4=3*π/2 from rfl,fd (by linarith)];ring
 ·rw[show a5 (bv 5)=dr bp.q5 from rfl,show a5 5=dr bp.q3 from rfl,show a5 (au 5)=dr bp.q2 from rfl,he.2.2.2.2.1,show a6 5=bp.γ from rfl,e6 (by linarith[bp.pe])]
 ·rw[show a5 (bv 6)=dr bp.q3 from rfl,show a5 6=dr bp.q2 from rfl,show a5 (au 6)=fr from rfl,hbp1_BL,he.2.2.2.2.2,show a6 6=π+bp.α from rfl,fd (by linarith[bp.hα])];ring
lemma ml {i:Fin 35} (hr:i.val ∈ Icc 8 13):b8 (a5 (bv i)) (a5 i) (a5 (au i))= min (a6 i) (2*π - a6 i):=by
 have h0:=d6;have h1:=cw;have h2:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h3:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h4:0 < π:=pi_pos;obtain ⟨_,_,_,_,_,_,_,_,hbp1_BR,hbp2_BR⟩:=ie
 have he:=f5 c2 cb dt bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith[h0.2.2]) (by linarith[h1.2.2])
  (fun _ => rfl) (fun _ => rfl)
 rcases hr with ⟨a,b⟩
 have hk:i=8\/i=9\/i=10\/i=11\/i=12\/i=13:=by
  have:i.val=8\/i.val=9\/i.val=10\/i.val=11\/i.val=12\/i.val=13:=by omega
  rcases this with h | h | h | h | h | h <;> [exact Or.inl (qfe h);exact Or.inr (Or.inl (qfe h));exact Or.inr (Or.inr (Or.inl (qfe h)));exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h)))))]
 rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
 ·rw[show a5 (bv 8)=fr from rfl,show a5 8=cb bm.q5 from rfl,show a5 (au 8)=cb bm.q3 from rfl,hbp1_BR,he.1,show a6 8=π/2 from rfl,e6 (by linarith)]
 ·rw[show a5 (bv 9)=cb bm.q5 from rfl,show a5 9=cb bm.q3 from rfl,show a5 (au 9)=cb bm.q2 from rfl,he.2.1,show a6 9=2*π - bm.γ from rfl,fd (by linarith[bm.pe])];ring
 ·rw[show a5 (bv 10)=cb bm.q3 from rfl,show a5 10=cb bm.q2 from rfl,show a5 (au 10)=dt bp.q5 from rfl,he.2.2.1,show a6 10=π - bm.α from rfl,e6 (by linarith[bm.hα])]
 ·rw[show a5 (bv 11)=cb bm.q2 from rfl,show a5 11=dt bp.q5 from rfl,show a5 (au 11)=dt bp.q3 from rfl,he.2.2.2.1,show a6 11=3*π/2 from rfl,fd (by linarith)];ring
 ·rw[show a5 (bv 12)=dt bp.q5 from rfl,show a5 12=dt bp.q3 from rfl,show a5 (au 12)=dt bp.q2 from rfl,he.2.2.2.2.1,show a6 12=bp.γ from rfl,e6 (by linarith[bp.pe])]
 ·rw[show a5 (bv 13)=dt bp.q3 from rfl,show a5 13=dt bp.q2 from rfl,show a5 (au 13)=fv from rfl,hbp2_BR,he.2.2.2.2.2,show a6 13=π+bp.α from rfl,fd (by linarith[bp.hα])];ring
lemma mx {i:Fin 35} (hr:i.val ∈ Icc 15 20):b8 (a5 (bv i)) (a5 i) (a5 (au i))= min (a6 i) (2*π - a6 i):=by
 have h0:=eh;have h1:=e8;have h2:0 < π:=pi_pos;obtain ⟨_,_,hbp2_gS,hbp3_gS,_,_,_,_,_,_⟩:=ie
 have he:=f5 aw ec fe cs co (5/16) (3/8) (1/4) (1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith[h0.2.2]) (by linarith[h1.2.2])
  (fun _ => rfl) (fun _ => rfl)
 rcases hr with ⟨a,b⟩
 have hk:i=15\/i=16\/i=17\/i=18\/i=19\/i=20:=by
  have:i.val=15\/i.val=16\/i.val=17\/i.val=18\/i.val=19\/i.val=20:=by omega
  rcases this with h | h | h | h | h | h <;> [exact Or.inl (qfe h);exact Or.inr (Or.inl (qfe h));exact Or.inr (Or.inr (Or.inl (qfe h)));exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h)))))]
 rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
 ·rw[show a5 (bv 15)=fv from rfl,show a5 15=ec cs.q5 from rfl,show a5 (au 15)=ec cs.q3 from rfl,hbp2_gS,he.1,show a6 15=π/2 from rfl,e6 (by linarith)]
 ·rw[show a5 (bv 16)=ec cs.q5 from rfl,show a5 16=ec cs.q3 from rfl,show a5 (au 16)=ec cs.q2 from rfl,he.2.1,show a6 16=2*π - cs.γ from rfl,fd (by linarith[cs.pe])];ring
 ·rw[show a5 (bv 17)=ec cs.q3 from rfl,show a5 17=ec cs.q2 from rfl,show a5 (au 17)=fe co.q5 from rfl,he.2.2.1,show a6 17=π - cs.α from rfl,e6 (by linarith[cs.hα])]
 ·rw[show a5 (bv 18)=ec cs.q2 from rfl,show a5 18=fe co.q5 from rfl,show a5 (au 18)=fe co.q3 from rfl,he.2.2.2.1,show a6 18=3*π/2 from rfl,fd (by linarith)];ring
 ·rw[show a5 (bv 19)=fe co.q5 from rfl,show a5 19=fe co.q3 from rfl,show a5 (au 19)=fe co.q2 from rfl,he.2.2.2.2.1,show a6 19=co.γ from rfl,e6 (by linarith[co.pe])]
 ·rw[show a5 (bv 20)=fe co.q3 from rfl,show a5 20=fe co.q2 from rfl,show a5 (au 20)=fo from rfl,hbp3_gS,he.2.2.2.2.2,show a6 20=π+co.α from rfl,fd (by linarith[co.hα])];ring
lemma my {i:Fin 35} (hr:i.val ∈ Icc 22 27):b8 (a5 (bv i)) (a5 i) (a5 (au i))= min (a6 i) (2*π - a6 i):=by
 have h0:=d6;have h1:=cw;have h2:1.41 < sqrt 2:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h3:sqrt 2 < 1.42:=(by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]);have h4:0 < π:=pi_pos;obtain ⟨_,_,_,_,hbp4_T,hbp3_T,_,_,_,_⟩:=ie
 have he:=f5 ay dk dj bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith[h0.2.2]) (by linarith[h1.2.2])
  (fun _ => rfl) (fun _ => rfl)
 rcases hr with ⟨a,b⟩
 have hk:i=22\/i=23\/i=24\/i=25\/i=26\/i=27:=by
  have:i.val=22\/i.val=23\/i.val=24\/i.val=25\/i.val=26\/i.val=27:=by omega
  rcases this with h | h | h | h | h | h <;> [exact Or.inl (qfe h);exact Or.inr (Or.inl (qfe h));exact Or.inr (Or.inr (Or.inl (qfe h)));exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h)))))]
 rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
 ·rw[show a5 (bv 22)=fo from rfl,show a5 22=dj bp.q2 from rfl,show a5 (au 22)=dj bp.q3 from rfl,b6,hbp3_T,he.2.2.2.2.2,show a6 22=π - bp.α from rfl,e6 (by linarith[bp.hα])]
 ·rw[show a5 (bv 23)=dj bp.q2 from rfl,show a5 23=dj bp.q3 from rfl,show a5 (au 23)=dj bp.q5 from rfl,b6,he.2.2.2.2.1,show a6 23=2*π - bp.γ from rfl,fd (by linarith[bp.pe])];ring
 ·rw[show a5 (bv 24)=dj bp.q3 from rfl,show a5 24=dj bp.q5 from rfl,show a5 (au 24)=dk bm.q2 from rfl,b6,he.2.2.2.1,show a6 24=π/2 from rfl,e6 (by linarith)]
 ·rw[show a5 (bv 25)=dj bp.q5 from rfl,show a5 25=dk bm.q2 from rfl,show a5 (au 25)=dk bm.q3 from rfl,b6,he.2.2.1,show a6 25=π+bm.α from rfl,fd (by linarith[bm.hα])];ring
 ·rw[show a5 (bv 26)=dk bm.q2 from rfl,show a5 26=dk bm.q3 from rfl,show a5 (au 26)=dk bm.q5 from rfl,b6,he.2.1,show a6 26=bm.γ from rfl,e6 (by linarith[bm.pe])]
 ·rw[show a5 (bv 27)=dk bm.q3 from rfl,show a5 27=dk bm.q5 from rfl,show a5 (au 27)=ex from rfl,b6,hbp4_T,he.1,show a6 27=3*π/2 from rfl,fd (by linarith)];ring
lemma mz {i:Fin 35} (hr:i.val ∈ Icc 29 34):b8 (a5 (bv i)) (a5 i) (a5 (au i))= min (a6 i) (2*π - a6 i):=by
 have h0:=eh;have h1:=e8;have h2:0 < π:=pi_pos;obtain ⟨hbp0_id,hbp4_id,_,_,_,_,_,_,_,_⟩:=ie
 have he:=f5 (qir H) ez e9 cs co (5/16) (3/8) (1/4) (1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith[h0.2.2]) (by linarith[h1.2.2])
  (fun _ => rfl) (fun _ => rfl)
 rcases hr with ⟨a,b⟩
 have hk:i=29\/i=30\/i=31\/i=32\/i=33\/i=34:=by
  have:i.val=29\/i.val=30\/i.val=31\/i.val=32\/i.val=33\/i.val=34:=by omega
  rcases this with h | h | h | h | h | h <;> [exact Or.inl (qfe h);exact Or.inr (Or.inl (qfe h));exact Or.inr (Or.inr (Or.inl (qfe h)));exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))));exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h)))))]
 rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
 ·rw[show a5 (bv 29)=ex from rfl,show a5 29=e9 co.q2 from rfl,show a5 (au 29)=e9 co.q3 from rfl,b6,hbp4_id,show mkH 0 (1/2) (by norm_num)=(qir H) (mkH 0 (1/2) (by norm_num)) from rfl,he.2.2.2.2.2,show a6 29=π - co.α from rfl,e6 (by linarith[co.hα])]
 ·rw[show a5 (bv 30)=e9 co.q2 from rfl,show a5 30=e9 co.q3 from rfl,show a5 (au 30)=e9 co.q5 from rfl,b6,he.2.2.2.2.1,show a6 30=2*π - co.γ from rfl,fd (by linarith[co.pe])];ring
 ·rw[show a5 (bv 31)=e9 co.q3 from rfl,show a5 31=e9 co.q5 from rfl,show a5 (au 31)=ez cs.q2 from rfl,b6,he.2.2.2.1,show a6 31=π/2 from rfl,e6 (by linarith)]
 ·rw[show a5 (bv 32)=e9 co.q5 from rfl,show a5 32=ez cs.q2 from rfl,show a5 (au 32)=ez cs.q3 from rfl,b6,he.2.2.1,show a6 32=π+cs.α from rfl,fd (by linarith[cs.hα])];ring
 ·rw[show a5 (bv 33)=ez cs.q2 from rfl,show a5 33=ez cs.q3 from rfl,show a5 (au 33)=ez cs.q5 from rfl,b6,he.2.1,show a6 33=cs.γ from rfl,e6 (by linarith[cs.pe])]
 ·rw[show a5 (bv 34)=ez cs.q3 from rfl,show a5 34=ez cs.q5 from rfl,show a5 (au 34)=fc from rfl,b6,hbp0_id,show mkH 0 (1/4) (by norm_num)=(qir H) (mkH 0 (1/4) (by norm_num)) from rfl,he.1,show a6 34=3*π/2 from rfl,fd (by linarith)];ring
lemma mm (i:Fin 35):b8 (a5 (bv i)) (a5 i) (a5 (au i))= min (a6 i) (2*π - a6 i):=by
 have h5:0 < π:=pi_pos;obtain ⟨h0,h7,h14,h21,h28⟩:=lr;have hv:=i.isLt
 by_cases c0 : i.val=0;· rw[show i=0 from qfe c0,h0,show a6 0=π/4 from rfl,e6 (by linarith)]
 by_cases c7 : i.val=7;· rw[show i=7 from qfe c7,h7,show a6 7=π/2 from rfl,e6 (by linarith)]
 by_cases c14 : i.val=14;· rw[show i=14 from qfe c14,h14,show a6 14=π/4 from rfl,e6 (by linarith)]
 by_cases c21 : i.val=21;· rw[show i=21 from qfe c21,h21,show a6 21=3*π/4 from rfl,e6 (by linarith)]
 by_cases c28 : i.val=28;· rw[show i=28 from qfe c28,h28,show a6 28=3*π/4 from rfl,e6 (by linarith)]
 by_cases h1 : i.val ∈ Icc 1 6;· exact mj h1
 by_cases h2 : i.val ∈ Icc 8 13;· exact ml h2
 by_cases h3 : i.val ∈ Icc 15 20;· exact mx h3
 by_cases h4 : i.val ∈ Icc 22 27;· exact my h4
 exact mz (by simp only [mem_Icc] at*;omega)
theorem tileSmallerAngle_rational (i:Fin 35):∃ q:ℚ,b8 (a5 (bv i)) (a5 i) (a5 (au i))=(q:J)*π:=by
 rw[mm i];exact lo i
def ai (i:Fin 35):Set H:=bj (a5 i) (a5 (au i))
lemma aj (g:H ≃ᵢ H) (a b:H):g '' bj a b=bj (g a) (g b):=by
 ext z;simp only [mem_image,bj,mem_ofPred_eq];constructor
 ·rintro ⟨u,hu,rfl⟩;simpa only [g.dist_eq] using hu
 ·intro hz;refine ⟨g.symm z,?_,g.apply_symm_apply z⟩
  have h1:=g.dist_eq a (g.symm z);have h2:=g.dist_eq (g.symm z) b;have h3:=g.dist_eq a b;rw[g.apply_symm_apply] at h1 h2;linarith
lemma dz (t:a3) (z:H):z ∈ bj t.q3 t.q5↔(t.oq.symm z).re=0/\-t.thA<=z.re/\z.re<=0:=by
 set yb:=(t.oq.symm t.q3).im;set yc:=(t.oq.symm t.q5).im;have h0:0 < yb:=(t.oq.symm t.q3).im_pos;have h3:0 < yc:=(t.oq.symm t.q5).im_pos
 have h4:(t.oq.symm t.q3).re=0:=
  (a2 0 1 one_pos t.q3).mpr (by
   simp[a3.q3];linarith[t.q1])
 have h5:(t.oq.symm t.q5).re=0:=
  (a2 0 1 one_pos t.q5).mpr (by simp[a3.q5])
 have hB:t.q3=t.oq (mkH 0 yb h0):=by
  calc t.q3=t.oq (t.oq.symm t.q3):=(t.oq.apply_symm_apply _).symm
       _=t.oq (mkH 0 yb h0):=qca t.oq (am (by simpa[mkH_re] using h4) rfl)
 have hC:t.q5=t.oq (mkH 0 yc h3):=by
  calc t.q5=t.oq (t.oq.symm t.q5):=(t.oq.apply_symm_apply _).symm
       _=t.oq (mkH 0 yc h3):=qca t.oq (am (by simpa[mkH_re] using h5) rfl)
 have h6:(az 0 1 one_pos (mkH 0 yb h0)).re=-t.thA:=by
  change (t.oq (mkH 0 yb h0)).re=_;rw[<- hB];rfl
 have h7:(az 0 1 one_pos (mkH 0 yc h3)).re=0:=by
  change (t.oq (mkH 0 yc h3)).re=_;rw[<- hC];rfl
 have h8:yb<=yc:=by
  have hb:=h6;have hc:=h7;rw[ci] at hb hc;simp only [mkH_re,mkH_im,zero_add,one_mul,one_pow,zero_pow two_ne_zero] at hb hc
  have h1:yb^2 < 1:=by
   have:(yb^2-1)/(1+yb^2) < 0:=by linarith[t.q0]
   linarith[(div_neg_iff.mp this).resolve_left (fun c => by linarith) |>.1]
  have h2:yc^2=1:=by
   linarith[(div_eq_zero_iff.mp (by linarith:(yc^2-1)/(1+yc^2)=0)).resolve_right (by positivity)]
  nlinarith
 rw[hB,hC];change z ∈ bj (az 0 1 one_pos (mkH 0 yb h0)) (az 0 1 one_pos (mkH 0 yc h3))↔_;rw[ig 0 1 one_pos h0 h3 h8,h6,h7]
 exact ⟨fun ⟨hc,h1,h2⟩ => ⟨(a2 0 1 one_pos z).mpr hc,h1,h2⟩,
  fun ⟨hr,h1,h2⟩ => ⟨(a2 0 1 one_pos z).mp hr,h1,h2⟩⟩
lemma dg (t:a3) (z:H):z ∈ bj t.q3 t.q2↔(t.os.symm z).re=0/\-t.thA<=z.re/\z.re<=0:=by
 set yb:=(t.os.symm t.q3).im;set ya:=(t.os.symm t.q2).im;have h0:0 < yb:=(t.os.symm t.q3).im_pos;have h3:0 < ya:=(t.os.symm t.q2).im_pos
 have h4:(t.os.symm t.q3).re=0:=
  (a2 t.xc t.Rt t.ot t.q3).mpr (by
   simp[a3.q3];linarith[t.q4])
 have h5:(t.os.symm t.q2).re=0:=
  (a2 t.xc t.Rt t.ot t.q2).mpr (by
   simp[a3.q2];linarith[t.ou])
 have hB:t.q3=t.os (mkH 0 yb h0):=by
  calc t.q3=t.os (t.os.symm t.q3):=(t.os.apply_symm_apply _).symm
       _=t.os (mkH 0 yb h0):=qca t.os (am (by simpa[mkH_re] using h4) rfl)
 have hA:t.q2=t.os (mkH 0 ya h3):=by
  calc t.q2=t.os (t.os.symm t.q2):=(t.os.apply_symm_apply _).symm
       _=t.os (mkH 0 ya h3):=qca t.os (am (by simpa[mkH_re] using h5) rfl)
 have h6:(az t.xc t.Rt t.ot (mkH 0 yb h0)).re=-t.thA:=by
  change (t.os (mkH 0 yb h0)).re=_;rw[<- hB];rfl
 have h7:(az t.xc t.Rt t.ot (mkH 0 ya h3)).re=0:=by
  change (t.os (mkH 0 ya h3)).re=_;rw[<- hA];rfl
 have h8:yb<=ya:=by
  have hb:=h6;have ha:=h7;rw[ci] at hb ha;simp only [mkH_re,mkH_im,zero_add,one_pow,zero_pow two_ne_zero] at hb ha
  have h9:t.Rt*(ya^2-1)/(1+ya^2)-t.Rt*(yb^2-1)/(1+yb^2)=
    2*t.Rt*(ya-yb)*(ya+yb)/((1+ya^2)*(1+yb^2)):=by
   field_simp [(show 0 < 1+ya^2 by positivity).ne',(show 0 < 1+yb^2 by positivity).ne'];ring
  have hf:0 < 2*t.Rt*(ya-yb)*(ya+yb):=
   (div_pos_iff_of_pos_right (mul_pos (show 0 < 1+ya^2 by positivity)
    (show 0 < 1+yb^2 by positivity))).mp (by linarith[t.q0])
  by_contra hlt;push Not at hlt
  have:2*t.Rt*(ya-yb)*(ya+yb) < 0:=
   mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith[t.ot]) (by linarith)) (by linarith)
  linarith
 rw[hB,hA];change z ∈ bj (az t.xc t.Rt t.ot (mkH 0 yb h0)) (az t.xc t.Rt t.ot (mkH 0 ya h3))↔_;rw[ig t.xc t.Rt t.ot h0 h3 h8,h6,h7]
 exact ⟨fun ⟨hc,h1,h2⟩ => ⟨(a2 t.xc t.Rt t.ot z).mpr hc,h1,h2⟩,
  fun ⟨hr,h1,h2⟩ => ⟨(a2 t.xc t.Rt t.ot z).mp hr,h1,h2⟩⟩
lemma c1 (t:a3):bj t.q3 t.q5 ⊆ t.pw:=fun z hz => by
 obtain ⟨hb,h1,h2⟩:=(dz t z).mp hz
 have h3:z.re^2+z.im^2=1:=by
  simpa using (a2 0 1 one_pos z).mp hb
 have h0:(-t.thA-t.xc)^2+(1-t.thA^2)=t.Rt^2:=by
  have:=t.q4;have:=t.q1;nlinarith
 have h4:(z.re-t.xc)^2+z.im^2<=t.Rt^2:=by nlinarith[t.q8]
 refine (t.pj z).mpr ⟨h2,hb.le,?_⟩
 rcases h4.eq_or_lt with he | hlt
 ·exact ((a2 t.xc t.Rt t.ot z).mpr he).symm.le
 ·exact ((ah t.xc t.Rt t.ot z).mpr hlt).le
lemma bs (t:a3):bj t.q3 t.q2 ⊆ t.pw:=fun z hz => by
 obtain ⟨hh,h1,h2⟩:=(dg t z).mp hz
 have h3:(z.re-t.xc)^2+z.im^2=t.Rt^2:=by
  simpa using (a2 t.xc t.Rt t.ot z).mp hh
 have h0:(-t.thA-t.xc)^2+(1-t.thA^2)=t.Rt^2:=by
  have:=t.q4;have:=t.q1;nlinarith
 have h4:1<=z.re^2+z.im^2:=by nlinarith[t.q8]
 refine (t.pj z).mpr ⟨h2,?_,hh.symm.le⟩
 rcases h4.eq_or_lt with he | hlt
 ·exact ((a2 0 1 one_pos z).mpr (by simpa using he.symm)).le
 ·exact ((ag 0 1 one_pos z).mpr (by simpa using hlt)).le
lemma j6 (t:a3) {z:H} (h1:z ∈ bj t.q3 t.q5) (h2:z ∈ bj t.q3 t.q2):z=t.q3:=by
 have hb:=(a2 0 1 one_pos z).mp ((dz t z).mp h1).1;have hh:=(a2 t.xc t.Rt t.ot z).mp ((dg t z).mp h2).1
 have h0:(-t.thA-t.xc)^2+(1-t.thA^2)=t.Rt^2:=by
  have:=t.q4;have:=t.q1;nlinarith
 have hx:z.re=-t.thA:=(by nlinarith[t.q8]);have h3:z.im^2=t.pf^2:=(by rw[hx] at hb;nlinarith[t.q1]);exact am hx (by change z.im=t.pf;nlinarith[z.im_pos,t.pg])
lemma fl (t:a3) {z:H} (hz:z ∈ bj t.q3 t.q5) (hx:z.re=0):z=t.q5:=by
 have hb:=(a2 0 1 one_pos z).mp ((dz t z).mp hz).1;exact am hx (by simp only [a3.q5,mkH_im];nlinarith[z.im_pos])
lemma el (t:a3) {z:H} (hz:z ∈ bj t.q3 t.q2) (hx:z.re=0):z=t.q2:=by
 have hh:=(a2 t.xc t.Rt t.ot z).mp ((dg t z).mp hz).1;rw[hx] at hh;exact am hx (by simp only [a3.q2,mkH_im];nlinarith[z.im_pos,t.p8,t.ou])
lemma i7 (t:a3) {z:H} (hz:z ∈ bj t.q3 t.q5) (hB:z≠t.q3) (hC:z≠t.q5):-t.thA < z.re/\z.re < 0/\0 < (t.os.symm z).re:=by
 obtain ⟨hb,h1,h2⟩:=(dz t z).mp hz
 have h3:z.re < 0:=lt_of_le_of_ne h2 fun h => hC (fl t hz h)
 have h4:=(a2 0 1 one_pos z).mp hb
 have h5:-t.thA < z.re:=lt_of_le_of_ne h1 fun h => by
  have h4:z.re^2+z.im^2=1:=(by nlinarith[t.q8]);have h6:z.im^2=t.pf^2:=(by rw[<- h] at h4;nlinarith[t.q1]);exact hB (am h.symm (by simp only [a3.q3,mkH_im];nlinarith[z.im_pos,t.pg]))
 have h0:(-t.thA-t.xc)^2+(1-t.thA^2)=t.Rt^2:=by
  have:=t.q4;have:=t.q1;nlinarith
 exact ⟨h5,h3,(ah t.xc t.Rt t.ot z).mpr (by nlinarith[t.q8])⟩
lemma i8 (t:a3) {z:H} (hz:z ∈ bj t.q3 t.q2) (hB:z≠t.q3) (hA:z≠t.q2):-t.thA < z.re/\z.re < 0/\(t.oq.symm z).re < 0:=by
 obtain ⟨hh,h1,h2⟩:=(dg t z).mp hz
 have h3:z.re < 0:=lt_of_le_of_ne h2 fun h => hA (el t hz h)
 have h4:=(a2 t.xc t.Rt t.ot z).mp hh
 have h0:(-t.thA-t.xc)^2+(1-t.thA^2)=t.Rt^2:=by
  have:=t.q4;have:=t.q1;nlinarith
 have h5:-t.thA < z.re:=lt_of_le_of_ne h1 fun h => by
  have h6:z.re^2+z.im^2=1:=(by nlinarith[t.q8]);have h7:z.im^2=t.pf^2:=(by rw[<- h] at h6;nlinarith[t.q1]);exact hB (am h.symm (by simp only [a3.q3,mkH_im];nlinarith[z.im_pos,t.pg]))
 exact ⟨h5,h3,(ag 0 1 one_pos z).mpr
  (by simpa using (show (1:J) < z.re^2+z.im^2 by nlinarith[t.q8]))⟩
lemma bz (t:a3) {z:H} (hz:z ∈ interior t.pw):z ∈ t.pw \ (bj t.q3 t.q5∪bj t.q3 t.q2):=by
 have h3:∀ {S:Set H} {w:H},w ∈ interior S->S ⊆ {u:H | u.re<=0}->w.re < 0:=
  fun {S} {w} hw hsub => by
   have h4:w ∈ interior {u:H | u.re<=0}:=interior_mono hsub hw
   have h5:w.re<=0:=(interior_subset (s:={u:H | u.re<=0})) h4
   obtain ⟨r₀,hr₀,hrsub⟩:=isOpen_iff.mp isOpen_interior w h4;set r:=min r₀ 1;have hr:0 < r:=lt_min hr₀ one_pos;have h6:r<=1:=qmr _ _
   by_contra hge;push Not at hge
   have h0:w.re=0:=le_antisymm h5 hge;set δ:=w.im*(Real.exp r-1)/2;have hδ:0 < δ:=div_pos (mul_pos w.im_pos (by linarith[Real.one_lt_exp_iff.mpr hr])) two_pos
   have hd:dist (mkH δ w.im w.im_pos) w < r:=by
    have h7:cosh (dist (mkH δ w.im w.im_pos) w)=1+δ^2/(2*w.im^2):=by
     rw[an];simp[mkH_re,mkH_im,h0];field_simp [w.im_pos.ne']
    have h8:cosh (dist (mkH δ w.im w.im_pos) w) < cosh r:=by
     rw[h7,cosh_eq];have he:1 < Real.exp r:=Real.one_lt_exp_iff.mpr hr
     have h9:Real.exp r < 4:=by
      have:=Real.exp_le_exp.mpr h6;linarith[Real.exp_one_lt_d9]
     have hf:Real.exp r*Real.exp (-r)=1:=by rw[<- Real.exp_add,add_neg_cancel,Real.exp_zero]
     have hg:δ^2/(2*w.im^2)=(Real.exp r-1)^2/8:=by
      dsimp[δ];field_simp [w.im_pos.ne'];ring
     rw[hg]
     have hh:(Real.exp r+Real.exp (-r))/2-(1+(Real.exp r-1)^2/8)=
       (Real.exp r-1)^2*(4-Real.exp r)/(8*Real.exp r):=by
      field_simp [(Real.exp_pos r).ne'];nlinarith[hf]
     have hj:0 < (Real.exp r-1)^2*(4-Real.exp r)/(8*Real.exp r):=
      div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (mul_pos (by norm_num) (Real.exp_pos r))
     linarith
    have hk:=cosh_lt_cosh.mp h8;rwa[abs_of_nonneg dist_nonneg,abs_of_pos hr] at hk
   have hl:(mkH δ w.im w.im_pos).re<=0:=
    (interior_subset (s:={u:H | u.re<=0})) (hrsub (ball_subset_ball (qml _ _) hd))
   simp[mkH_re] at hl;linarith
 have h1:(t.oq.symm z).re < 0:=
  h3 (S:=t.oq.symm '' t.pw) (by rw[al];exact ⟨z,hz,rfl⟩)
   fun w ⟨x,hx,hxw⟩ => by
    rw[<- hxw];exact ((t.pj x).mp hx).2.1
 have h2:0 < (t.os.symm z).re:=by
  have:=h3 (S:=(t.os.symm.trans ad) '' t.pw)
   (by rw[al];exact ⟨z,hz,rfl⟩)
   fun w ⟨x,hx,hxw⟩ => by
    rw[<- hxw];change (ad (t.os.symm x)).re<=0;rw[reflIso_re];linarith[((t.pj x).mp hx).2.2]
  change (ad (t.os.symm z)).re < 0 at this;rw[reflIso_re] at this;linarith
 exact (cl t z).mpr ⟨((t.pj z).mp (interior_subset hz)).1,h1,h2⟩
lemma gq {α:J} (h0:0 < α) (hpi:α < π) {w:H} (hw_re:w.re=0) (hw_im:1 < w.im):(b0 (cos (-(α - π)/2)) (sin (-(α - π)/2)) (by linarith[sin_sq_add_cos_sq (-(α - π)/2)]) w).re < 0:=by
 rw[di];have ha:-(α - π)/2=π/2 - α/2:=(by ring);have hc:cos (-(α - π)/2)=sin (α/2):=(by rw[ha,cos_pi_div_two_sub]);have hs:sin (-(α - π)/2)=cos (α/2):=(by rw[ha,qps])
 have h1:0 < (-sin (-(α - π)/2)*w.re+cos (-(α - π)/2))^2+
   (-sin (-(α - π)/2)*w.im)^2:=
  cm (a:=cos (-(α - π)/2)) (b:=sin (-(α - π)/2))
   (c:=-sin (-(α - π)/2)) (d:=cos (-(α - π)/2))
   (by nlinarith[sin_sq_add_cos_sq (-(α - π)/2)]) w
 rw[hw_re] at h1 ⊢
 have h2:(cos (-(α - π)/2)^2-sin (-(α - π)/2)^2)*0 -
   cos (-(α - π)/2)*sin (-(α - π)/2)*(0^2+w.im^2-1)=
   -(sin α/2)*(w.im^2-1):=by
  rw[hc,hs]
  have h3:sin α=2*sin (α/2)*cos (α/2):=by
   simpa[show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
  rw[h3];ring
 rw[h2]
 exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
  (by linarith[qsp h0 hpi]) (by nlinarith)) h1
lemma iu {ρ:J} (h0:0 < ρ) (h1:ρ < 1):(a7 ρ (2*π)).re=0/\1 < (a7 ρ (2*π)).im:=by
 have hc:av (a7 ρ (2*π))=((ρ:J):O):=by
  rw[bl h0 h1,show ((2*π:J):O)*qI=2*π*qI by push_cast;ring,
   Complex.exp_two_pi_mul_I,mul_one]
 have hr:=qca Complex.re hc;have hi:=qca Complex.im hc;rw[l6] at hr;rw[ee] at hi;have hd:0 < (a7 ρ (2*π)).re^2+((a7 ρ (2*π)).im+1)^2:=(by positivity)
 have h2:(a7 ρ (2*π)).re=0:=by
  have:=(div_eq_zero_iff.mp (by simpa using hi)).resolve_right hd.ne';linarith
 refine ⟨h2,?_⟩
 rw[h2] at hr;simp at hr
 have h3:0 < (a7 ρ (2*π)).im^2-1:=
  (div_pos_iff_of_pos_right (by positivity:0 < ((a7 ρ (2*π)).im+1)^2)).mp (by linarith)
 nlinarith[(a7 ρ (2*π)).im_pos]
lemma ey {ρ θ:J} (h0:0 < ρ) (h1:ρ < 1) (hθ1:π < θ) (hθ2:θ < 2*π):0 < (a7 ρ θ).re:=
 (cn h0 h1).2 (by
  have hs:=qsp (show 0 < θ - π by linarith) (show θ - π < π by linarith)
  rw[show θ=(θ - π)+π by ring,Real.sin_add_pi];linarith)
lemma gk {α:J} (h0:0 < α) (hpi:α < π):
  let S:={w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (α - π))
  ba S π (2*π+α)/\bd S α π:=by
 intro S;constructor
 ·obtain ⟨r2,hr2,hr2_lt,hs2⟩:=cj h0 hpi
  refine ⟨r2,hr2,hr2_lt,fun ρ hρ θ hθ => ?_⟩
  have h1:ρ < 1:=lt_trans hρ.2 hr2_lt
  by_cases hlt : θ < 2*π
  ·
   exact interior_mono subset_union_left
    (interior_maximal (fun (z:H) (hz:0 < z.re) => le_of_lt hz)
     (isOpen_lt qkc (qcr))
     (ey hρ.1 h1 hθ.1 hlt))
  ·by_cases hgt : 2*π < θ
   ·
    rw[show a7 ρ θ=a7 ρ (θ - 2*π) by
     conv_lhs => rw[show θ=(θ - 2*π)+2*π by ring,f9]]
    exact interior_mono subset_union_right (hs2 ρ hρ _ ⟨by linarith,by linarith[hθ.2]⟩)
   ·have he:θ=2*π:=le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
    rw[he]
    let R:=b0 (cos (-(α - π)/2)) (sin (-(α - π)/2))
     (by linarith[sin_sq_add_cos_sq (-(α - π)/2)])
    have h2:IsOpen {z:H | (R z).re < 0}:=
     isOpen_lt (qcr0.comp (qcc.comp R.continuous)) qkc
    have h3:{z:H | (R z).re < 0} ⊆ S:=fun z hz => by
     by_cases hr : 0<=z.re;· exact Or.inl hr
     exact Or.inr ⟨le_of_not_ge hr,show (R z).re<=0 from le_of_lt hz⟩
    obtain ⟨hre0,him1⟩:=iu hρ.1 h1;exact interior_maximal h3 h2 (gq h0 hpi hre0 him1)
 ·
  obtain ⟨r1,hr1,hr1_lt,hs1⟩:=cv (dn h0 hpi)
   (c:=α) (d:=π) le_rfl (by linarith)
  exact ⟨r1,hr1,hr1_lt,fun ρ hρ θ hθ hm => by
   rcases hm with hr | hw
   ·
    have h4:(a7 ρ θ).re < 0:=(cn hρ.1 (lt_trans hρ.2 hr1_lt)).1
     (qsp (by linarith[hθ.1]) hθ.2)
    have h5:0<=(a7 ρ θ).re:=hr;linarith
   ·exact hs1 ρ hρ θ hθ hw⟩
lemma i9 {α:J} (h0:0 < α) (hpi:α < π):
  let R:=b0 (cos (-(α - π)/2)) (sin (-(α - π)/2))
   (by linarith[sin_sq_add_cos_sq (-(α - π)/2)])
  let S:={w:H | w.re<=0/\0<=(R w).re}
  ba S α π/\bd S π (2*π+α):=by
 intro R S;constructor
 ·
  obtain ⟨r1,hr1,hr1_lt,hs1⟩:=cv (fm (α - π))
   (c:=α) (d:=π) (by linarith) (by linarith)
  refine ⟨r1,hr1,hr1_lt,fun ρ hρ θ hθ => ?_⟩
  have h3:IsOpen {w:H | w.re < 0/\0 < (R w).re}:=
   (isOpen_lt (qcr) qkc).inter
    (isOpen_lt qkc (qcr0.comp (qcc.comp R.continuous)))
  have h4:{w:H | w.re < 0/\0 < (R w).re} ⊆ S:=fun w hw => ⟨hw.1.le,hw.2.le⟩
  have h1:(a7 ρ θ).re < 0:=
   (cn hρ.1 (lt_trans hρ.2 hr1_lt)).1 (qsp (by linarith[hθ.1]) hθ.2)
  have h2:0 < (R (a7 ρ θ)).re:=lt_of_not_ge fun hle => hs1 ρ hρ θ hθ hle
  exact interior_maximal h4 h3 ⟨h1,h2⟩
 ·obtain ⟨r2,hr2,hr2_lt,_⟩:=eo (α - π)
  refine ⟨r2,hr2,hr2_lt,fun ρ hρ θ hθ hm => ?_⟩
  have h5:ρ < 1:=lt_trans hρ.2 hr2_lt
  by_cases hlt : θ < 2*π
  ·linarith[ey hρ.1 h5 hθ.1 hlt,hm.1]
  ·by_cases hgt : 2*π < θ
   ·
    rw[show a7 ρ θ=a7 ρ (θ - 2*π) by
     conv_lhs => rw[show θ=(θ - 2*π)+2*π by ring,f9]] at hm
    have h6:(R (a7 ρ (θ - 2*π))).re < 0:=by
     rw[show R (a7 ρ (θ - 2*π))=a7 ρ (θ - 2*π+-(α - π)) from
      bt _ _ _]
     exact (cn hρ.1 h5).1
      (qsp (by linarith[hpi]) (by linarith[hθ.2]))
    linarith[hm.2]
   ·have he:θ=2*π:=le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
    rw[he] at hm;obtain ⟨hre0,him1⟩:=iu hρ.1 h5;linarith[gq h0 hpi hre0 him1,hm.2]
lemma m5 {t:a3} {g:H ≃ᵢ H} {q:H} (hq:q ∈ g '' t.pw) (hloc:∃ ε:J,0 < ε/\∀ z ∈ ball q ε,z ∈ tileP↔0<=(g.symm z).re\/z ∈ g '' t.pw):q ∈ interior tileP\/ao tileP q π\/(q=g t.q5/\ao tileP q (3*π/2))\/(q=g t.q3/\ao tileP q t.γ)\/(q=g t.q2/\ao tileP q (π+t.α)):=by
 obtain ⟨ε₀,hε₀,hloc₀⟩:=hloc;set u:=g.symm q with hu_def;have hu:u ∈ t.pw:=(by obtain ⟨x,hx,hxq⟩:=hq;simpa[u,<- hxq] using hx);have h1:=(t.pj u).mp hu
 have h3:∀ w:H,w ∈ g.symm '' tileP↔g w ∈ tileP:=fun w =>
  ⟨fun ⟨x,hx,hxw⟩ => by rwa[<- hxw,g.apply_symm_apply],fun h => ⟨g w,h,g.symm_apply_apply w⟩⟩
 have h4:∀ w:H,g w ∈ g '' t.pw↔w ∈ t.pw:=fun w =>
  ⟨fun ⟨x,hx,hxw⟩ => by rwa[<- g.injective hxw],fun h => ⟨w,h,rfl⟩⟩
 have h5:∀ w ∈ ball u ε₀,w ∈ g.symm '' tileP↔0<=w.re\/w ∈ t.pw:=fun w hw => by
  have h6:g w ∈ ball q ε₀:=by
   have:dist (g w) q=dist w u:=(by rw[<- g.dist_eq w u,g.apply_symm_apply]);rw[mem_ball,this];exact mem_ball.mp hw
  rw[h3,hloc₀ (g w) h6,g.symm_apply_apply,h4]
 have h7:∀ {α:J},ao (g.symm '' tileP) u α->ao tileP q α:=fun hc => by
  have:=en g hc;have h8:g '' (g.symm '' tileP)=tileP:=(by ext z;simp[mem_image])
  rw[h8,show g u=q by rw[hu_def,g.apply_symm_apply]] at this;exact this
 have h9:∀ (M:H ≃ᵢ H) (ε:J) (hM:M u=ptI),
   ball ptI ε=M '' ball u ε:=fun M ε hM => by
  ext w;simp only [mem_ball,mem_image]
  exact ⟨fun hw => ⟨M.symm w,by rw[<- M.dist_eq,M.apply_symm_apply,hM];exact hw,M.apply_symm_apply w⟩,
   fun ⟨z,hz,hzw⟩ => by rw[<- hzw,<- hM,M.dist_eq];exact hz⟩
 have hf:∀ {U:Set H},IsOpen U->u ∈ U->U ⊆ g.symm '' tileP->q ∈ interior tileP:=
  fun hUo huU hUs => by
   have h:u ∈ interior (g.symm '' tileP):=interior_maximal hUs hUo huU;rw[al] at h;obtain ⟨z,hz,hze⟩:=h;have:z=q:=(by rw[<- g.apply_symm_apply z,hze,hu_def,g.apply_symm_apply]);rwa[<- this]
 by_cases hre0 : u.re=0
 ·by_cases hC : u=t.q5
  ·right;right;left;refine ⟨by rw[<- hC,hu_def,g.apply_symm_apply],h7 ?_⟩
   obtain ⟨ε₁,hε₁,hlocC⟩:=j3 t;set ε:=min ε₀ ε₁;have hε:0 < ε:=lt_min hε₀ hε₁
   have hg:(g.symm '' tileP)∩ball ptI ε=
     ({w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (π/2 - π)))∩ball ptI ε:=by
    ext w;simp only [mem_inter_iff,mem_union,mem_ofPred_eq,
     show π/2 - π=-π/2 by ring]
    constructor
    ·rintro ⟨hw,hb⟩
     have hh:w ∈ ball u ε₀:=(by rw[hC];exact ball_subset_ball (qml _ _) hb);have hj:=ball_subset_ball (qmr _ _) hb
     rcases (h5 w hh).mp hw with hr | ht
     ·exact ⟨Or.inl hr,hb⟩
     ·exact ⟨Or.inr ((Set.ext_iff.mp hlocC w).mp ⟨ht,hj⟩).1,hb⟩
    ·rintro ⟨hrw,hb⟩
     have hh:w ∈ ball u ε₀:=(by rw[hC];exact ball_subset_ball (qml _ _) hb);have hj:=ball_subset_ball (qmr _ _) hb
     rcases hrw with hr | hw
     ·exact ⟨(h5 w hh).mpr (Or.inl hr),hb⟩
     ·exact ⟨(h5 w hh).mpr (Or.inr ((Set.ext_iff.mp hlocC w).mpr ⟨hw,hj⟩).1),hb⟩
   obtain ⟨hc,ha⟩:=gk (α:=π/2) (by positivity) (by linarith[pi_pos])
   have hk:(qir H) '' (g.symm '' tileP)∩ball ptI ε=
     ({w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (π/2 - π)))∩ball ptI ε:=by
    rw[show (qir H) '' (g.symm '' tileP)=g.symm '' tileP from image_id _];exact hg
   have hl:=cx (S:=g.symm '' tileP) (p:=u) (M:=qir H)
    (a:=π) (b:=2*π+π/2) hC
    (bg hε hk.symm hc)
    (bo hε hk.symm (by
     simpa[show π/2+2*π=2*π+π/2 by ring] using iq 1 ha))
   simpa[show 2*π+π/2 - π=3*π/2 by ring] using hl
  by_cases hA : u=t.q2
  ·right;right;right;right;refine ⟨by rw[<- hA,hu_def,g.apply_symm_apply],h7 ?_⟩
   obtain ⟨M_A,ε₁,hε₁,hMA_A,_,_,hMA_re,_,_,_,hlocA⟩:=kt t;set ε:=min ε₀ ε₁;have hε:0 < ε:=lt_min hε₀ hε₁;have hn:M_A u=ptI:=hA ▸ hMA_A
   have hg:(M_A '' (g.symm '' tileP))∩ball ptI ε=
     ({w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (t.α - π)))∩ball ptI ε:=by
    ext w;simp only [mem_inter_iff,mem_union,mem_ofPred_eq]
    have hh:∀ hb:w ∈ ball ptI ε,M_A.symm w ∈ ball u ε₀:=fun hb => by
     have:=ball_subset_ball (qml _ _) hb;rw[h9 M_A ε₀ hn] at this;obtain ⟨z,hz,hzw⟩:=this;rw[<- hzw,M_A.symm_apply_apply];exact hz
    constructor
    ·rintro ⟨⟨x,hx,rfl⟩,hb⟩
     have hj:=ball_subset_ball (qmr _ _) hb
     rcases (h5 x (by have:=hh hb;rwa[M_A.symm_apply_apply] at this)).mp hx with hr | ht
     ·exact ⟨Or.inl ((hMA_re (M_A x)).mp (by rwa[M_A.symm_apply_apply])),hb⟩
     ·exact ⟨Or.inr ((Set.ext_iff.mp hlocA (M_A x)).mp ⟨⟨x,ht,rfl⟩,hj⟩).1,hb⟩
    ·rintro ⟨hrw,hb⟩
     have hj:=ball_subset_ball (qmr _ _) hb
     refine ⟨⟨M_A.symm w,(h5 _ (hh hb)).mpr ?_,M_A.apply_symm_apply w⟩,hb⟩
     rcases hrw with hr | hw
     ·exact Or.inl ((hMA_re w).mpr hr)
     ·obtain ⟨x,hx,hxw⟩:=((Set.ext_iff.mp hlocA w).mpr ⟨hw,hj⟩).1
      exact Or.inr (by rwa[<- M_A.injective (hxw.trans (M_A.apply_symm_apply w).symm)])
   obtain ⟨hc,ha⟩:=gk t.hα (by linarith[t.pd,pi_pos])
   have hl:=cx (S:=g.symm '' tileP) (p:=u) (M:=M_A)
    (a:=π) (b:=2*π+t.α) hn
    (bg hε hg.symm hc)
    (bo hε hg.symm (by
     simpa[show t.α+2*π=2*π+t.α by ring] using iq 1 ha))
   simpa[show 2*π+t.α - π=π+t.α by ring] using hl
  ·left
   have ho:1 < u.im:=lt_of_le_of_ne (by
    rcases h1.2.1.eq_or_lt with h0 | hlt
    ·have j5:((az 0 1 one_pos).symm u).re=0:=h0
     have:=(a2 0 1 one_pos u).mp j5;rw[hre0] at this
     rcases (sq_eq_one_iff.mp (by nlinarith:u.im^2=1)) with hp | hm
     ·linarith
     ·linarith[u.im_pos]
    ·have:=(ag 0 1 one_pos u).mp hlt
     rw[hre0] at this;have u0:1 < u.im^2:=(by nlinarith)
     nlinarith[u.im_pos])
    (fun h => hC (am hre0 (by simp only [a3.q5,mkH_im];exact h.symm)))
   have u1:u.im < t.eB:=lt_of_le_of_ne (by
    rcases h1.2.2.eq_or_lt with h0 | hlt
    ·have j5:((az t.xc t.Rt t.ot).symm u).re=0:=by simpa[a3.os] using h0.symm
     have:=(a2 t.xc t.Rt t.ot u).mp j5;rw[hre0] at this;nlinarith[u.im_pos,t.p8,t.ou]
    ·have:=(ah t.xc t.Rt t.ot u).mp hlt
     rw[hre0] at this;nlinarith[u.im_pos,t.p8,t.ou])
    (fun h => hA (am hre0 (by simp only [a3.q2,mkH_im];exact h)))
   exact hf (Metric.isOpen_ball.inter
    ((isOpen_lt (qcr0.comp (qcc.comp t.oq.symm.continuous)) qkc).inter
     (isOpen_lt qkc (qcr0.comp (qcc.comp t.os.symm.continuous)))))
    ⟨Metric.mem_ball_self hε₀,
     (ag 0 1 one_pos u).mpr (by rw[hre0];nlinarith[ho]),
     (ah t.xc t.Rt t.ot u).mpr (by rw[hre0];nlinarith[u1,t.p8,t.ou])⟩
    fun w ⟨hb,hr2,hr3⟩ => (h5 w hb).mpr (by
     by_cases h0 : 0<=w.re;· exact Or.inl h0
     exact Or.inr ((t.pj w).mpr ⟨le_of_not_ge h0,hr2.le,hr3.le⟩))
 ·have u2:u.re < 0:=lt_of_le_of_ne h1.1 hre0
  have u3:IsOpen {w:H | w.re < 0}:=
   isOpen_lt (qcr) qkc
  obtain ⟨ε₁,hε₁,hneg_sub⟩:=isOpen_iff.mp u3 u u2;set ε:=min ε₀ ε₁;have hε:0 < ε:=lt_min hε₀ hε₁
  have u4:(g.symm '' tileP)∩ball u ε=t.pw∩ball u ε:=by
   ext w;simp only [mem_inter_iff]
   refine ⟨fun ⟨hw,hb⟩ => ⟨(h5 w (ball_subset_ball (qml _ _) hb)).mp hw |>.resolve_left
     (not_le_of_gt (hneg_sub (ball_subset_ball (qmr _ _) hb))),hb⟩,
    fun ⟨ht,hb⟩ => ⟨(h5 w (ball_subset_ball (qml _ _) hb)).mpr (Or.inr ht),hb⟩⟩
  have u5:=t.px hu
  by_cases hB : u=t.q3
  ·right;right;right;left;refine ⟨by rw[<- hB,hu_def,g.apply_symm_apply],h7 ?_⟩
   obtain ⟨M_B,ε₂,hε₂,hMB_B,_,_,hlocB⟩:=gp t
   exact i5 hε u4.symm
    ⟨M_B,hB ▸ hMB_B,
     bg hε₂ hlocB.symm (cj t.hγ (by linarith[t.pe,pi_pos])),
     bo hε₂ hlocB.symm (dn t.hγ (by linarith[t.pe,pi_pos]))⟩
  by_cases hbot0 : (t.oq.symm u).re=0
  ·right;left
   have u6:u ∈ bj t.q3 t.q5:=(dz t u).mpr ⟨hbot0,u5.1,u5.2.1⟩
   have u7:=i7 t u6 hB (fun h => by rw[h] at u2;simp[a3.q5] at u2)
   have u8:IsOpen {w:H | 0 < (t.os.symm w).re/\w.re < 0}:=
    (isOpen_lt qkc (qcr0.comp (qcc.comp t.os.symm.continuous))).inter u3
   obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp u8 u ⟨u7.2.2,u2⟩;set δ:=min ε ε₂;have hδ:0 < δ:=lt_min hε hε₂;let S:=t.oq.symm.trans (ak (1/(t.oq.symm u).im) (one_div_pos.mpr (t.oq.symm u).im_pos) 0)
   have u9:S u=ptI:=am
    (by dsimp only [S];rw[trans_apply,a4,hbot0];change _=0;ring)
    (by dsimp only [S];rw[trans_apply,ac];change _=1;field_simp [(t.oq.symm u).im_pos.ne'])
   have ua:∀ z:H,(S z).re<=0↔(t.oq.symm z).re<=0:=fun z => by
    dsimp only [S];rw[trans_apply,a4,add_zero];have hp:0 < 1/(t.oq.symm u).im:=one_div_pos.mpr (t.oq.symm u).im_pos
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hp,fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h⟩
   exact h7 (d0 (M:=S) hδ u9 (by
    ext w;simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
    have ub:w ∈ ball ptI δ->S.symm w ∈ ball u δ:=fun hb => by
     rw[mem_ball] at hb ⊢;rwa[<- S.dist_eq,S.apply_symm_apply,u9]
    constructor
    ·rintro ⟨⟨z,hz,rfl⟩,hb⟩
     have hm:=ub hb;rw[S.symm_apply_apply] at hm
     exact ⟨(ua z).mpr ((t.pj z).mp
      ((Set.ext_iff.mp u4 z).mp ⟨hz,ball_subset_ball (qml _ _) hm⟩).1).2.1,hb⟩
    ·rintro ⟨hwr,hb⟩
     have hm:=ub hb;have h2:=hsub2 (ball_subset_ball (qmr _ _) hm)
     have ht:S.symm w ∈ t.pw:=(t.pj _).mpr
      ⟨h2.2.le,(ua _).mp (by rwa[S.apply_symm_apply]),h2.1.le⟩
     exact ⟨⟨S.symm w,((Set.ext_iff.mp u4 _).mpr ⟨ht,ball_subset_ball (qml _ _) hm⟩).1,
      S.apply_symm_apply w⟩,hb⟩))
  by_cases hhyp0 : (t.os.symm u).re=0
  ·right;left
   have u6:u ∈ bj t.q3 t.q2:=(dg t u).mpr ⟨hhyp0,u5.1,u5.2.1⟩
   have u7:=i8 t u6 hB (fun h => by rw[h] at u2;simp[a3.q2] at u2)
   have uc:IsOpen {w:H | (t.oq.symm w).re < 0/\w.re < 0}:=
    (isOpen_lt (qcr0.comp (qcc.comp t.oq.symm.continuous)) qkc).inter u3
   obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp uc u ⟨u7.2.2,u2⟩;set δ:=min ε ε₂;have hδ:0 < δ:=lt_min hε hε₂;let S:=(t.os.symm.trans ad).trans (ak (1/(t.os.symm u).im) (one_div_pos.mpr (t.os.symm u).im_pos) 0)
   have u9:S u=ptI:=am
    (by dsimp only [S];rw[trans_apply,trans_apply,a4,reflIso_re,hhyp0];change _=0;ring)
    (by dsimp only [S];rw[trans_apply,trans_apply,ac,reflIso_im];change _=1;field_simp [(t.os.symm u).im_pos.ne'])
   have ua:∀ z:H,(S z).re<=0↔0<=(t.os.symm z).re:=fun z => by
    dsimp only [S];rw[trans_apply,trans_apply,a4,reflIso_re,add_zero];have hp:0 < 1/(t.os.symm u).im:=one_div_pos.mpr (t.os.symm u).im_pos
    exact ⟨fun h => by linarith[nonpos_of_mul_nonpos_right h hp],
     fun h => mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)⟩
   exact h7 (d0 (M:=S) hδ u9 (by
    ext w;simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
    have ub:w ∈ ball ptI δ->S.symm w ∈ ball u δ:=fun hb => by
     rw[mem_ball] at hb ⊢;rwa[<- S.dist_eq,S.apply_symm_apply,u9]
    constructor
    ·rintro ⟨⟨z,hz,rfl⟩,hb⟩
     have hm:=ub hb;rw[S.symm_apply_apply] at hm
     exact ⟨(ua z).mpr ((t.pj z).mp
      ((Set.ext_iff.mp u4 z).mp ⟨hz,ball_subset_ball (qml _ _) hm⟩).1).2.2,hb⟩
    ·rintro ⟨hwr,hb⟩
     have hm:=ub hb;have h2:=hsub2 (ball_subset_ball (qmr _ _) hm)
     have ht:S.symm w ∈ t.pw:=(t.pj _).mpr
      ⟨h2.2.le,h2.1.le,(ua _).mp (by rwa[S.apply_symm_apply])⟩
     exact ⟨⟨S.symm w,((Set.ext_iff.mp u4 _).mpr ⟨ht,ball_subset_ball (qml _ _) hm⟩).1,
      S.apply_symm_apply w⟩,hb⟩))
  ·left
   exact hf (Metric.isOpen_ball.inter
    (u3.inter
     ((isOpen_lt (qcr0.comp (qcc.comp t.oq.symm.continuous)) qkc).inter
      (isOpen_lt qkc (qcr0.comp (qcc.comp t.os.symm.continuous))))))
    ⟨Metric.mem_ball_self hε,u2,lt_of_le_of_ne h1.2.1 hbot0,lt_of_le_of_ne h1.2.2 (Ne.symm hhyp0)⟩
    fun w ⟨hb,hr2,hr3,hr4⟩ => ((Set.ext_iff.mp u4 w).mpr
     ⟨(t.pj w).mpr ⟨hr2.le,hr3.le,hr4.le⟩,hb⟩).1
lemma m6 {t:a3} {g:H ≃ᵢ H} {q:H} (hleg:g.symm q ∈ bj t.q3 t.q5\/g.symm q ∈ bj t.q3 t.q2) (hloc:∃ ε:J,0 < ε/\∀ z ∈ ball q ε,z ∈ tileP↔(g.symm z).re<=0/\z ∉ ar t g):(q=g t.q5/\ao tileP q (π/2))\/(q=g t.q2/\ao tileP q (π - t.α))\/(q=g t.q3/\ao tileP q (2*π - t.γ)/\∃ M:H ≃ᵢ H,M q=ptI/\ba (M '' tileP) t.γ (2*π)/\bd (M '' tileP) 0 t.γ)\/ao tileP q π:=by
 obtain ⟨ε₀,hε₀,hloc₀⟩:=hloc;set u:=g.symm q with hu_def
 have hu:u ∈ t.pw:=hleg.elim (fun h => c1 t h) (fun h => bs t h)
 have h1:∀ w:H,w ∈ g.symm '' tileP↔g w ∈ tileP:=fun w =>
  ⟨fun ⟨x,hx,hxw⟩ => by rwa[<- hxw,g.apply_symm_apply],fun h => ⟨g w,h,g.symm_apply_apply w⟩⟩
 have h3:∀ w ∈ ball u ε₀,
   w ∈ g.symm '' tileP↔w.re<=0/\¬(w.re<=0/\(t.oq.symm w).re < 0/\0 < (t.os.symm w).re):=fun w hw => by
  have h4:g w ∈ ball q ε₀:=by
   have:dist (g w) q=dist w u:=(by rw[<- g.dist_eq w u,g.apply_symm_apply]);rw[mem_ball,this];exact mem_ball.mp hw
  have h5:g w ∈ ar t g↔w.re<=0/\(t.oq.symm w).re < 0/\0 < (t.os.symm w).re:=by
   simp only [ar,mem_image,cl]
   exact ⟨fun ⟨x,hx,hxe⟩ => by rwa[<- g.injective hxe],fun hw' => ⟨w,hw',rfl⟩⟩
  rw[h1,hloc₀ (g w) h4,g.symm_apply_apply,h5]
 have h6:∀ {α:J},ao (g.symm '' tileP) u α->ao tileP q α:=fun hc => by
  have:=en g hc;have h7:g '' (g.symm '' tileP)=tileP:=(by ext z;simp[mem_image])
  rw[h7,show g u=q by rw[hu_def,g.apply_symm_apply]] at this;exact this
 have h8:∀ (M:H ≃ᵢ H) (ε:J) (hM:M u=ptI),
   ball ptI ε=M '' ball u ε:=fun M ε hM => by
  ext w;simp only [mem_ball,mem_image]
  exact ⟨fun hw => ⟨M.symm w,by rw[<- M.dist_eq,M.apply_symm_apply,hM];exact hw,M.apply_symm_apply w⟩,
   fun ⟨z,hz,hzw⟩ => by rw[<- hzw,<- hM,M.dist_eq];exact hz⟩
 by_cases hC : u=t.q5
 ·left;refine ⟨by rw[<- hC,hu_def,g.apply_symm_apply],h6 ?_⟩
  obtain ⟨ε₁,hε₁,_⟩:=j3 t
  have h9:IsOpen {w:H | 0 < (t.os.symm w).re}:=
   isOpen_lt qkc (qcr0.comp (qcc.comp t.os.symm.continuous))
  have hf:0 < (t.os.symm ptI).re:=
   (ah t.xc t.Rt t.ot ptI).mpr (by simp[ptI];nlinarith[t.ou,t.pm])
  obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp h9 ptI hf;set ε:=min ε₀ ε₂;have hε:0 < ε:=lt_min hε₀ hε₂
  let R:=b0 (cos (-(π/2 - π)/2)) (sin (-(π/2 - π)/2))
   (by linarith[sin_sq_add_cos_sq (-(π/2 - π)/2)])
  have hj:∀ w:H,0<=(R w).re↔0<=(t.oq.symm w).re:=fun w => by
   have ha:-(π/2 - π)/2=π/4:=by ring
   have hk:(R w).re=-(w.re^2+w.im^2-1)/
      (2*((-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2)):=by
    simp only [R,di,ha,cos_pi_div_four,sin_pi_div_four];have hl:sqrt 2^2=2:=sq_sqrt two_pos.le
    have hn:0 < (-(sqrt 2/2)*w.re+sqrt 2/2)^2+(-(sqrt 2/2)*w.im)^2:=
      cm (a:=sqrt 2/2) (b:=sqrt 2/2)
       (c:=-(sqrt 2/2)) (d:=sqrt 2/2) (by nlinarith[hl]) w
    have ho:(-(sqrt 2/2)*w.re+sqrt 2/2)^2+(-(sqrt 2/2)*w.im)^2=
       (-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2:=by ring
    have j5:0 < (-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2:=
      ho ▸ hn
    rw[ho];field_simp [j5.ne'];ring_nf;rw[hl];ring
   rw[hk]
   have hn:0 < 2*((-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2):=by
    have:=cm (a:=cos (π/4)) (b:=sin (π/4))
      (c:=-sin (π/4)) (d:=cos (π/4))
      (by nlinarith[sin_sq_add_cos_sq (π/4)]) w
    rw[cos_pi_div_four,sin_pi_div_four] at this
    have ho:2*((-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2)=
       2*((-(sqrt 2/2)*w.re+sqrt 2/2)^2+(-(sqrt 2/2)*w.im)^2):=by ring
    rw[ho];exact mul_pos two_pos this
   have u0:0<=-(w.re^2+w.im^2-1)/
      (2*((-sqrt 2/2*w.re+sqrt 2/2)^2+(-sqrt 2/2*w.im)^2))↔
      w.re^2+w.im^2<=1:=
    ⟨fun h => by by_contra hg;push Not at hg;linarith[div_neg_of_neg_of_pos (show -(w.re^2+w.im^2-1) < 0 by linarith) hn],
     fun h => div_nonneg (by linarith) hn.le⟩
   rw[u0]
   exact ⟨fun h => by
      rcases h.eq_or_lt with h0 | hlt
      ·exact ((a2 0 1 one_pos w).mpr (by simpa using h0)).symm.le
      ·exact ((ah 0 1 one_pos w).mpr (by simpa using hlt)).le,
    fun h => by
      rcases h.eq_or_lt with h0 | hlt
      ·have u1:((az 0 1 one_pos).symm w).re=0:=h0.symm
       have:=(a2 0 1 one_pos w).mp u1;linarith
      ·have:=(ah 0 1 one_pos w).mp hlt;linarith⟩
  have u2:{w:H | w.re<=0/\0<=(R w).re}∩ball ptI ε=
    (qir H) '' (g.symm '' tileP)∩ball ptI ε:=by
   rw[show (qir H) '' (g.symm '' tileP)=g.symm '' tileP from image_id _];ext w;simp only [mem_inter_iff,mem_ofPred_eq]
   refine ⟨fun ⟨⟨hr,hR⟩,hb⟩ => ?_,fun ⟨hw,hb⟩ => ?_⟩
   ·have u3:w ∈ ball u ε₀:=by rw[hC];exact ball_subset_ball (qml _ _) hb
    exact ⟨(h3 w u3).mpr ⟨hr,fun h => not_lt_of_ge ((hj w).mp hR) h.2.1⟩,hb⟩
   ·have u3:w ∈ ball u ε₀:=by rw[hC];exact ball_subset_ball (qml _ _) hb
    have hh:=hsub2 (ball_subset_ball (qmr _ _) hb);obtain ⟨hr,hnc⟩:=(h3 w u3).mp hw
    exact ⟨⟨hr,(hj w).mpr (not_lt.mp fun hlt => hnc ⟨hr,hlt,hh⟩)⟩,hb⟩
  obtain ⟨hc,ha⟩:=i9 (α:=π/2) (by positivity) (by linarith[pi_pos])
  have u4:bd {w:H | w.re<=0/\0<=(R w).re} π (π/2+2*π):=by
   rw[show π/2+2*π=2*π+π/2 by ring]
   convert ha using 3
  have u5:=cx (S:=g.symm '' tileP) (p:=u) (M:=qir H)
   (a:=π/2) (b:=π) hC
   (bg hε u2 hc)
   (bo hε u2 u4)
  simpa[show π - π/2=π/2 by ring] using u5
 by_cases hA : u=t.q2
 ·right;left;refine ⟨by rw[<- hA,hu_def,g.apply_symm_apply],h6 ?_⟩
  obtain ⟨M_A,ε₁,hε₁,hMA_A,_,_,_,hMA_le,_,hMA_hyp,_⟩:=kt t;have u6:M_A u=ptI:=hA ▸ hMA_A
  have u7:IsOpen {w:H | (t.oq.symm (M_A.symm w)).re < 0}:=
   isOpen_lt (qcr0.comp (qcc.comp (t.oq.symm.continuous.comp M_A.symm.continuous))) qkc
  have u8:(t.oq.symm (M_A.symm ptI)).re < 0:=by
   rw[M_A.symm_apply_eq.mpr hMA_A.symm];exact (ag 0 1 one_pos t.q2).mpr (by simp[a3.q2];nlinarith[t.pm,abs_of_pos t.p8])
  obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp u7 ptI u8;set ε:=min ε₀ ε₂;have hε:0 < ε:=lt_min hε₀ hε₂
  have u2:{w:H | w.re<=0/\
    0<=(b0 (cos (-(t.α - π)/2)) (sin (-(t.α - π)/2))
      (by linarith[sin_sq_add_cos_sq (-(t.α - π)/2)]) w).re}∩ball ptI ε=
    (M_A '' (g.symm '' tileP))∩ball ptI ε:=by
   ext w;simp only [mem_inter_iff,mem_ofPred_eq]
   have u3:∀ hb:w ∈ ball ptI ε,M_A.symm w ∈ ball u ε₀:=fun hb => by
    have:=ball_subset_ball (qml _ _) hb;rw[h8 M_A ε₀ u6] at this;obtain ⟨z,hz,hzw⟩:=this;rw[<- hzw,M_A.symm_apply_apply];exact hz
   constructor
   ·rintro ⟨⟨hr,hR⟩,hb⟩
    refine ⟨⟨M_A.symm w,(h3 _ (u3 hb)).mpr ⟨(hMA_le w).mpr hr,
      fun hc => not_lt_of_ge hR ((hMA_hyp w).mp hc.2.2)⟩,M_A.apply_symm_apply w⟩,hb⟩
   ·rintro ⟨⟨x,hx,rfl⟩,hb⟩
    have u9:=hsub2 (ball_subset_ball (qmr _ _) hb);obtain ⟨hr,hnc⟩:=(h3 x (by have:=u3 hb;rwa[M_A.symm_apply_apply] at this)).mp hx
    exact ⟨⟨(hMA_le (M_A x)).mp (by rwa[M_A.symm_apply_apply]),
      not_lt.mp fun hlt => hnc ⟨hr,by change (t.oq.symm (M_A.symm (M_A x))).re < 0 at u9;rwa[M_A.symm_apply_apply] at u9,
       by have:=(hMA_hyp (M_A x)).mpr hlt;rwa[M_A.symm_apply_apply] at this⟩⟩,hb⟩
  obtain ⟨hc,ha⟩:=i9 t.hα (by linarith[t.pd,pi_pos])
  exact cx (S:=g.symm '' tileP) (p:=u) (M:=M_A)
   (a:=t.α) (b:=π) u6
   (bg hε u2 hc)
   (bo hε u2 (by
    simpa[show t.α+2*π=2*π+t.α by ring] using ha))
 by_cases hB : u=t.q3
 ·right;right;left
  obtain ⟨M_B,ε₁,hε₁,hMB_B,_,_,hlocB⟩:=gp t;have ua:M_B u=ptI:=hB ▸ hMB_B
  have ub:IsOpen {w:H | (M_B.symm w).re < 0}:=
   isOpen_lt (qcr0.comp (qcc.comp M_B.symm.continuous)) qkc
  have uc:(M_B.symm ptI).re < 0:=by
   rw[M_B.symm_apply_eq.mpr hMB_B.symm];simp[a3.q3];linarith[t.q0]
  obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp ub ptI uc;set ε:=min (min ε₀ ε₁) ε₂;have hε:0 < ε:=lt_min (lt_min hε₀ hε₁) hε₂
  let W:Set H:={w:H | w.re<=0}∩c8 (t.γ - π)
  have ud:IsClosed W:=
   (isClosed_le (qcr) qkc).inter
    (isClosed_le (qcr0.comp (qcc.comp
      (b0 _ _ _).continuous)) qkc)
  have ⟨hcov,hav⟩:=fy (S:=M_B '' (g.symm '' tileP)) (S₀:=W)
   hε ud
   (cj t.hγ (by linarith[t.pe,pi_pos]))
   (dn t.hγ (by linarith[t.pe,pi_pos]))
   (fun w hb hnotW => by
    have u3:M_B.symm w ∈ ball u ε₀:=by
      have:=ball_subset_ball ((qml _ _).trans (qml _ _)) hb;rw[h8 M_B ε₀ ua] at this;obtain ⟨z,hz,hzw⟩:=this;rw[<- hzw,M_B.symm_apply_apply];exact hz
    have ue:=ball_subset_ball ((qml _ _).trans (qmr _ _)) hb;have uf:=hsub2 (ball_subset_ball (qmr _ _) hb)
    have ug:M_B.symm w ∉ t.pw:=fun ht =>
      hnotW ((Set.ext_iff.mp hlocB w).mp ⟨⟨M_B.symm w,ht,M_B.apply_symm_apply w⟩,ue⟩).1
    refine ⟨M_B.symm w,(h3 _ u3).mpr ⟨uf.le,fun hc => ug
      (mem_of_mem_of_subset ((cl t _).mpr ⟨hc.1,hc.2.1,hc.2.2⟩) sdiff_subset)⟩,M_B.apply_symm_apply w⟩)
   (fun w hb hint ⟨x,hx,hxw⟩ => by
    have uh:x=M_B.symm w:=M_B.injective (hxw.trans (M_B.apply_symm_apply w).symm)
    have u3:M_B.symm w ∈ ball u ε₀:=by
      have:=ball_subset_ball ((qml _ _).trans (qml _ _)) hb;rw[h8 M_B ε₀ ua] at this;obtain ⟨z,hz,hzw⟩:=this;rw[<- hzw,M_B.symm_apply_apply];exact hz
    have ue:=ball_subset_ball ((qml _ _).trans (qmr _ _)) hb
    have ui:w ∈ interior (M_B '' t.pw):=by
      obtain ⟨r,hr,hsub⟩:=isOpen_iff.mp isOpen_interior w hint;obtain ⟨r',hr',hsub'⟩:=isOpen_iff.mp Metric.isOpen_ball w ue
      exact interior_maximal (fun y hy => ((Set.ext_iff.mp hlocB y).mpr ⟨interior_subset (hsub hy.1),hsub' hy.2⟩).1)
       (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨Metric.mem_ball_self hr,Metric.mem_ball_self hr'⟩
    rw[al] at ui;obtain ⟨z,hz,hzw⟩:=ui;have uj:z=M_B.symm w:=M_B.injective (hzw.trans (M_B.apply_symm_apply w).symm);have h5:=(cl t (M_B.symm w)).mp (bz t (uj ▸ hz))
    exact ((h3 _ u3).mp (uh ▸ hx)).2 ⟨h5.1,h5.2.1,h5.2.2⟩)
  have uk:(g.symm.trans M_B) '' tileP=M_B '' (g.symm '' tileP):=by ext z;simp[mem_image]
  refine ⟨by rw[<- hB,hu_def,g.apply_symm_apply],
   k5 (M:=g.symm.trans M_B) (by change M_B u=ptI;exact ua)
    (uk ▸ hcov) (uk ▸ hav),
   g.symm.trans M_B,by change M_B u=ptI;exact ua,uk ▸ hcov,uk ▸ hav⟩
 ·right;right;right
  rcases hleg with hBC | hBA
  ·have ul:=i7 t hBC hB hC
   have um:(t.oq.symm u).re=0:=((dz t u).mp hBC).1
   have u7:IsOpen {w:H | w.re < 0/\0 < (t.os.symm w).re}:=
    (isOpen_lt (qcr) qkc).inter
      (isOpen_lt qkc (qcr0.comp (qcc.comp t.os.symm.continuous)))
   obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp u7 u ⟨ul.2.1,ul.2.2⟩;set δ:=min ε₀ ε₂;have hδ:0 < δ:=lt_min hε₀ hε₂;let S:=(t.oq.symm.trans ad).trans (ak (1/(t.oq.symm u).im) (one_div_pos.mpr (t.oq.symm u).im_pos) 0)
   have un:S u=ptI:=am
    (by dsimp only [S];rw[trans_apply,trans_apply,a4,reflIso_re,um];change _=0;ring)
    (by dsimp only [S];rw[trans_apply,trans_apply,ac,reflIso_im];change _=1;field_simp [(t.oq.symm u).im_pos.ne'])
   have uo:∀ z:H,(S z).re<=0↔0<=(t.oq.symm z).re:=fun z => by
    dsimp only [S];rw[trans_apply,trans_apply,a4,reflIso_re,add_zero];have hp:0 < 1/(t.oq.symm u).im:=one_div_pos.mpr (t.oq.symm u).im_pos
    exact ⟨fun h => by linarith[nonpos_of_mul_nonpos_right h hp],
      fun h => mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith)⟩
   exact h6 (d0 (M:=S) hδ un (by
    ext w;simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
    have up:w ∈ ball ptI δ->S.symm w ∈ ball u δ:=fun hb => by
      rw[mem_ball] at hb ⊢;rwa[<- S.dist_eq,S.apply_symm_apply,un]
    constructor
    ·
      rintro ⟨⟨z,hz,rfl⟩,hb⟩
      have hm:=up hb;rw[S.symm_apply_apply] at hm;have h2:=hsub2 (ball_subset_ball (qmr _ _) hm);obtain ⟨hr,hnc⟩:=(h3 z (ball_subset_ball (qml _ _) hm)).mp hz
      exact ⟨(uo z).mpr (not_lt.mp fun hlt => hnc ⟨hr,hlt,h2.2⟩),hb⟩
    ·
      rintro ⟨hwr,hb⟩
      have hm:=up hb;have h2:=hsub2 (ball_subset_ball (qmr _ _) hm)
      exact ⟨⟨S.symm w,(h3 _ (ball_subset_ball (qml _ _) hm)).mpr
       ⟨h2.1.le,fun hc => not_lt_of_ge ((uo _).mp (by rwa[S.apply_symm_apply])) hc.2.1⟩,
       S.apply_symm_apply w⟩,hb⟩))
  ·have ul:=i8 t hBA hB hA
   have uq:(t.os.symm u).re=0:=((dg t u).mp hBA).1
   have u7:IsOpen {w:H | w.re < 0/\(t.oq.symm w).re < 0}:=
    (isOpen_lt (qcr) qkc).inter
      (isOpen_lt (qcr0.comp (qcc.comp t.oq.symm.continuous)) qkc)
   obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp u7 u ⟨ul.2.1,ul.2.2⟩;set δ:=min ε₀ ε₂;have hδ:0 < δ:=lt_min hε₀ hε₂;let S:=t.os.symm.trans (ak (1/(t.os.symm u).im) (one_div_pos.mpr (t.os.symm u).im_pos) 0)
   have un:S u=ptI:=am
    (by dsimp only [S];rw[trans_apply,a4,uq];change _=0;ring)
    (by dsimp only [S];rw[trans_apply,ac];change _=1;field_simp [(t.os.symm u).im_pos.ne'])
   have uo:∀ z:H,(S z).re<=0↔(t.os.symm z).re<=0:=fun z => by
    dsimp only [S];rw[trans_apply,a4,add_zero];have hp:0 < 1/(t.os.symm u).im:=one_div_pos.mpr (t.os.symm u).im_pos
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hp,fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h⟩
   exact h6 (d0 (M:=S) hδ un (by
    ext w;simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
    have up:w ∈ ball ptI δ->S.symm w ∈ ball u δ:=fun hb => by
      rw[mem_ball] at hb ⊢;rwa[<- S.dist_eq,S.apply_symm_apply,un]
    constructor
    ·
      rintro ⟨⟨z,hz,rfl⟩,hb⟩
      have hm:=up hb;rw[S.symm_apply_apply] at hm;have h2:=hsub2 (ball_subset_ball (qmr _ _) hm);obtain ⟨hr,hnc⟩:=(h3 z (ball_subset_ball (qml _ _) hm)).mp hz
      exact ⟨(uo z).mpr (not_lt.mp fun hlt => hnc ⟨hr,h2.2,hlt⟩),hb⟩
    ·
      rintro ⟨hwr,hb⟩
      have hm:=up hb;have h2:=hsub2 (ball_subset_ball (qmr _ _) hm)
      exact ⟨⟨S.symm w,(h3 _ (ball_subset_ball (qml _ _) hm)).mpr
       ⟨h2.1.le,fun hc => not_lt_of_ge ((uo _).mp (by rwa[S.apply_symm_apply])) hc.2.2⟩,
       S.apply_symm_apply w⟩,hb⟩))
def ap (E m1 m2:H ≃ᵢ H) (t1 t2:a3) (s1 s2 y0 y5:J) (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (k:Fin 7):Set H:=
 if k.val=0 then bj (E (mkH 0 y0 hy0)) (E (mkH 0 s1 hs1))
 else if k.val=1 then m1 '' bj t1.q3 t1.q5
 else if k.val=2 then m1 '' bj t1.q3 t1.q2
 else if k.val=3 then bj (E (mkH 0 (s1*t1.eB) (mul_pos hs1 t1.p8))) (E (mkH 0 s2 hs2))
 else if k.val=4 then m2 '' bj t2.q3 t2.q5
 else if k.val=5 then m2 '' bj t2.q3 t2.q2
 else bj (E (mkH 0 (s2*t2.eB) (mul_pos hs2 t2.p8))) (E (mkH 0 y5 hy5))
def er (E m1 m2:H ≃ᵢ H) (t1 t2:a3) (s1 s2 y0 y5:J) (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (k:Fin 7):Set H:=
 if k.val=0 then {E (mkH 0 y0 hy0),E (mkH 0 s1 hs1)}
 else if k.val=1 then {m1 t1.q3,m1 t1.q5}
 else if k.val=2 then {m1 t1.q3,m1 t1.q2}
 else if k.val=3 then {E (mkH 0 (s1*t1.eB) (mul_pos hs1 t1.p8)),E (mkH 0 s2 hs2)}
 else if k.val=4 then {m2 t2.q3,m2 t2.q5}
 else if k.val=5 then {m2 t2.q3,m2 t2.q2}
 else {E (mkH 0 (s2*t2.eB) (mul_pos hs2 t2.p8)),E (mkH 0 y5 hy5)}
lemma bb (a b:H):bj a b=bj b a:=by
 ext z;simp only [bj,mem_ofPred_eq,dist_comm a z,dist_comm z b,dist_comm a b,add_comm]
lemma aq (E:H ≃ᵢ H) {a b:J} (ha:0 < a) (hb:0 < b) (hle:a<=b) (z:H):z ∈ bj (E (mkH 0 a ha)) (E (mkH 0 b hb))↔ (E.symm z).re=0/\a<=(E.symm z).im/\(E.symm z).im<=b:=by
 rw[<- aj E,mem_image];constructor
 ·rintro ⟨u,hu,rfl⟩;simpa using (dm ha hb hle u).mp hu
 ·intro h;exact ⟨E.symm z,(dm ha hb hle _).mpr h,E.apply_symm_apply z⟩
lemma bh (E m:H ≃ᵢ H) (s:J) (hs:0 < s) (t:a3) (hm:(∀ x,m x=E (ak s hs 0 x))\/(∀ x,m x=E (ad (ak s hs 0 x)))):m t.q5=E (mkH 0 s hs):=by
 rcases hm with h | h <;> rw[h] <;>
  exact qca E (am (by simp[a4,a3.q5]) (by simp[ac,a3.q5]))
lemma bi (E m:H ≃ᵢ H) (s:J) (hs:0 < s) (t:a3) (hm:(∀ x,m x=E (ak s hs 0 x))\/(∀ x,m x=E (ad (ak s hs 0 x)))):m t.q2=E (mkH 0 (s*t.eB) (mul_pos hs t.p8)):=by
 rcases hm with h | h <;> rw[h] <;>
  exact qca E (am (by simp[a4,a3.q2]) (by simp[ac,a3.q2]))
lemma b7 (E m:H ≃ᵢ H) (s:J) (hs:0 < s) (t:a3) (hm:(∀ x,m x=E (ak s hs 0 x))\/(∀ x,m x=E (ad (ak s hs 0 x)))) {z:H} (hz:z ∈ m '' bj t.q3 t.q5\/z ∈ m '' bj t.q3 t.q2):s*t.pf<=(E.symm z).im/\(E.symm z).im<=s*t.eB/\((E.symm z).re=0->(z ∈ m '' bj t.q3 t.q5->z=m t.q5)/\(z ∈ m '' bj t.q3 t.q2->z=m t.q2)):=by
 have h0:∀ u,(E.symm (m u)).re=0->u.re=0:=fun u h => by
  rcases hm with h1 | h1
  ·rw[h1,E.symm_apply_apply,a4,add_zero] at h
   exact (mul_eq_zero.mp h).resolve_left hs.ne'
  ·rw[h1,E.symm_apply_apply,reflIso_re,a4,add_zero] at h
   exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hs.ne'
 have h2:∀ u ∈ t.pw,s*t.pf<=(E.symm (m u)).im/\(E.symm (m u)).im<=s*t.eB:=fun u hu => by
  have hb:=t.px hu
  rcases hm with h1 | h1
  ·rw[h1,E.symm_apply_apply,ac];exact ⟨by nlinarith[hb.2.2.1],by nlinarith[hb.2.2.2]⟩
  ·rw[h1,E.symm_apply_apply,reflIso_im,ac];exact ⟨by nlinarith[hb.2.2.1],by nlinarith[hb.2.2.2]⟩
 have h3:z ∈ m '' t.pw:=hz.elim (fun h => image_mono (c1 t) h)
  (fun h => image_mono (bs t) h)
 obtain ⟨u,hu,rfl⟩:=h3;obtain ⟨hlo,hhi⟩:=h2 u hu
 refine ⟨hlo,hhi,fun hr => ⟨?_,?_⟩⟩
 ·rintro ⟨w,hw,hwu⟩;have he:=m.injective hwu;rw[he] at hw
  rw[fl t hw (h0 u hr)]
 ·rintro ⟨w,hw,hwu⟩;have he:=m.injective hwu;rw[he] at hw
  rw[el t hw (h0 u hr)]
lemma fh (E m1 m2:H ≃ᵢ H) (t1 t2:a3) (s1 s2 y0 y5:J) (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (h01:y0 < s1) (h12:s1*t1.eB < s2) (h25:s2*t2.eB < y5) (hsep:s1*t1.eB < s2*t2.pf) (hm1:(∀ x,m1 x=E (ak s1 hs1 0 x))\/(∀ x,m1 x=E (ad (ak s1 hs1 0 x)))) (hm2:(∀ x,m2 x=E (ak s2 hs2 0 x))\/(∀ x,m2 x=E (ad (ak s2 hs2 0 x)))) (k l:Fin 7) (hne:k≠l):ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 k∩ ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 l ⊆ er E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 k∩ er E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 l:=by
 have h0:=bh E m1 s1 hs1 t1 hm1;have h1:=bi E m1 s1 hs1 t1 hm1;have h2:=bh E m2 s2 hs2 t2 hm2;have h3:=bi E m2 s2 hs2 t2 hm2;have h4:s1 < s1*t1.eB:=(by nlinarith[t1.pm]);have h5:s2 < s2*t2.eB:=(by nlinarith[t2.pm])
 have h6:∀ (a b:Fin 7),a.val < b.val->
   ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 a∩
    ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 b ⊆
   er E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 a∩
    er E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 b:=fun a b hlt z ⟨ha,hb⟩ => by
  have h7:a.val=0\/a.val=1\/a.val=2\/a.val=3\/a.val=4\/a.val=5:=(by omega);have h8:b.val=1\/b.val=2\/b.val=3\/b.val=4\/b.val=5\/b.val=6:=(by omega)
  rcases h7 with ea | ea | ea | ea | ea | ea <;> rcases h8 with eb | eb | eb | eb | eb | eb <;>
   try omega
  all_goals simp only [ap,er,ea,eb,↓reduceIte,Nat.reduceEqDiff] at ha hb ⊢
  ·obtain ⟨hr,_,_⟩:=(aq E hy0 hs1 h01.le z).mp ha
   have he:=(b7 E m1 s1 hs1 t1 hm1 (Or.inl hb)).2.2 hr |>.1 hb
   exact ⟨Or.inr (he.trans h0),Or.inr he⟩
  ·obtain ⟨hr,_,hle⟩:=(aq E hy0 hs1 h01.le z).mp ha
   have he:=(b7 E m1 s1 hs1 t1 hm1 (Or.inr hb)).2.2 hr |>.2 hb
   have:=qca (fun w => (E.symm w).im) (he.trans h1);rw[E.symm_apply_apply,mkH_im] at this;linarith
  ·obtain ⟨_,_,hle⟩:=(aq E hy0 hs1 h01.le z).mp ha
   obtain ⟨_,hge,_⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp hb;linarith
  ·obtain ⟨_,_,hle⟩:=(aq E hy0 hs1 h01.le z).mp ha
   obtain ⟨hge,_,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inl hb);linarith
  ·obtain ⟨_,_,hle⟩:=(aq E hy0 hs1 h01.le z).mp ha
   obtain ⟨hge,_,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inr hb);linarith
  ·obtain ⟨_,_,hle⟩:=(aq E hy0 hs1 h01.le z).mp ha
   obtain ⟨_,hge,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hb;linarith
  ·obtain ⟨u,hu,rfl⟩:=ha;obtain ⟨w,hw,hwu⟩:=hb
   rw[m1.injective hwu] at hw;have:=j6 t1 hu hw;exact ⟨Or.inl (qca m1 this),Or.inl (qca m1 this)⟩
  ·obtain ⟨hr,hge,_⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp hb
   have he:=(b7 E m1 s1 hs1 t1 hm1 (Or.inl ha)).2.2 hr |>.1 ha
   have:=qca (fun w => (E.symm w).im) (he.trans h0);rw[E.symm_apply_apply,mkH_im] at this;linarith
  ·obtain ⟨_,hle,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inl ha)
   obtain ⟨hge,_,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inl hb);linarith
  ·obtain ⟨_,hle,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inl ha)
   obtain ⟨hge,_,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inr hb);linarith
  ·obtain ⟨_,hle,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inl ha)
   obtain ⟨_,hge,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hb;linarith
  ·obtain ⟨hr,_,_⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp hb
   have he:=(b7 E m1 s1 hs1 t1 hm1 (Or.inr ha)).2.2 hr |>.2 ha
   exact ⟨Or.inr he,Or.inl (he.trans h1)⟩
  ·obtain ⟨_,hle,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inr ha)
   obtain ⟨hge,_,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inl hb);linarith
  ·obtain ⟨_,hle,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inr ha)
   obtain ⟨hge,_,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inr hb);linarith
  ·obtain ⟨_,hle,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inr ha)
   obtain ⟨_,hge,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hb;linarith
  ·obtain ⟨hr,_,_⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp ha
   have he:=(b7 E m2 s2 hs2 t2 hm2 (Or.inl hb)).2.2 hr |>.1 hb
   exact ⟨Or.inr (he.trans h2),Or.inr he⟩
  ·obtain ⟨hr,_,hle⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp ha
   have he:=(b7 E m2 s2 hs2 t2 hm2 (Or.inr hb)).2.2 hr |>.2 hb
   have:=qca (fun w => (E.symm w).im) (he.trans h3);rw[E.symm_apply_apply,mkH_im] at this;linarith
  ·obtain ⟨_,_,hle⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp ha
   obtain ⟨_,hge,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hb;linarith
  ·obtain ⟨u,hu,rfl⟩:=ha;obtain ⟨w,hw,hwu⟩:=hb
   rw[m2.injective hwu] at hw;have:=j6 t2 hu hw;exact ⟨Or.inl (qca m2 this),Or.inl (qca m2 this)⟩
  ·obtain ⟨hr,hge,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hb
   have he:=(b7 E m2 s2 hs2 t2 hm2 (Or.inl ha)).2.2 hr |>.1 ha
   have:=qca (fun w => (E.symm w).im) (he.trans h2);rw[E.symm_apply_apply,mkH_im] at this;linarith
  ·obtain ⟨hr,_,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hb
   have he:=(b7 E m2 s2 hs2 t2 hm2 (Or.inr ha)).2.2 hr |>.2 ha
   exact ⟨Or.inr he,Or.inl (he.trans h3)⟩
 rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
 ·exact h6 k l hlt
 ·exact fun z hz => (h6 l k hgt ⟨hz.2,hz.1⟩).symm
lemma es (E m1 m2:H ≃ᵢ H) (t1 t2:a3) (s1 s2 y0 y5:J) (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (h01:y0 < s1*t1.pf) (h12:s1*t1.eB < s2*t2.pf) (h25:s2*t2.eB < y5) (hm1:(∀ x,m1 x=E (ak s1 hs1 0 x))\/(∀ x,m1 x=E (ad (ak s1 hs1 0 x)))) (hm2:(∀ x,m2 x=E (ak s2 hs2 0 x))\/(∀ x,m2 x=E (ad (ak s2 hs2 0 x)))) (k:Fin 7) {z:H} (hz:z ∈ ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 k) (he:z=E (mkH 0 y0 hy0)\/z=E (mkH 0 y5 hy5)):z ∈ er E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 k:=by
 have h0:s1*t1.pf < s1:=by
  have:t1.pf < 1:=(div_lt_one t1.ov).mpr t1.pk;nlinarith
 have h1:s1 < s1*t1.eB:=by nlinarith[t1.pm]
 have h2:s2*t2.pf < s2:=by
  have:t2.pf < 1:=(div_lt_one t2.ov).mpr t2.pk;nlinarith
 have h3:s2 < s2*t2.eB:=by nlinarith[t2.pm]
 have h4:(E.symm z).im=y0\/(E.symm z).im=y5:=by
  rcases he with rfl | rfl <;> [exact Or.inl (by simp);exact Or.inr (by simp)]
 have h5:k.val=0\/k.val=1\/k.val=2\/k.val=3\/k.val=4\/k.val=5\/k.val=6:=by omega
 rcases h5 with hk | hk | hk | hk | hk | hk | hk <;>
  simp only [ap,er,hk,↓reduceIte,Nat.reduceEqDiff] at hz ⊢
 ·rcases he with rfl | rfl
  ·exact Or.inl rfl
  ·obtain ⟨_,_,hle⟩:=(aq E hy0 hs1 (by linarith) _).mp hz;simp at hle;linarith
 ·obtain ⟨hlo,hhi,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inl hz);rcases h4 with h | h <;> linarith
 ·obtain ⟨hlo,hhi,_⟩:=b7 E m1 s1 hs1 t1 hm1 (Or.inr hz);rcases h4 with h | h <;> linarith
 ·obtain ⟨_,hlo,hhi⟩:=(aq E (mul_pos hs1 t1.p8) hs2 (by linarith) _).mp hz
  rcases h4 with h | h <;> linarith
 ·obtain ⟨hlo,hhi,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inl hz);rcases h4 with h | h <;> linarith
 ·obtain ⟨hlo,hhi,_⟩:=b7 E m2 s2 hs2 t2 hm2 (Or.inr hz);rcases h4 with h | h <;> linarith
 ·rcases he with rfl | rfl
  ·obtain ⟨_,hge,_⟩:=(aq E (mul_pos hs2 t2.p8) hy5 (by linarith) _).mp hz;simp at hge;linarith
  ·exact Or.inr rfl
lemma e0:1.41 < sqrt 2/\sqrt 2 < 1.42:=
 ⟨by
 nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2],
  by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2]⟩
lemma c5:fc=be (mkH 0 (sqrt 2-1) (by linarith[e0.1]))/\fr=be (mkH 0 (sqrt 2+1) (by positivity))/\fr=c2 (mkH 0 (sqrt 2-1) (by linarith[e0.1]))/\fv=c2 (mkH 0 (sqrt 2+1) (by positivity))/\fv=aw (mkH 0 (1/4) (by norm_num))/\fo=aw (mkH 0 (1/2) (by norm_num))/\ex=ay (mkH 0 (sqrt 2-1) (by linarith[e0.1]))/\fo=ay (mkH 0 (sqrt 2+1) (by positivity))/\fc=(qir H) (mkH 0 (1/4) (by norm_num))/\ex=(qir H) (mkH 0 (1/2) (by norm_num)):=
 ⟨by
 change fc=gL (ay _);rw[js];exact am (by simp[fc,g5,ex]) (by simp[fc,gn,ex];norm_num),
  by change fr=gL (ay _);rw[jt];exact am (by simp[fr,g5,fo]) (by simp[fr,gn,fo];norm_num),
  by change fr=gR (ay _);rw[js];exact am (by simp[fr,j0,ex]) (by simp[fr,j1,ex];norm_num),
  by change fv=gR (ay _);rw[jt];exact am (by simp[fv,j0,fo];norm_num) (by simp[fv,j1,fo];norm_num),
  am (by simp[fv,dw]) (by simp[fv,em]),
  am (by simp[fo,dw]) (by simp[fo,em]),
  js.symm,jt.symm,rfl,rfl⟩
noncomputable def gr (k:Fin 7):Set H:=
 ap be ca dr bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith[e0.1]) (by positivity) k
noncomputable def gs (k:Fin 7):Set H:=
 ap c2 cb dt bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith[e0.1]) (by positivity) k
noncomputable def j7 (k:Fin 7):Set H:=
 ap aw ec fe cs co (5/16) (3/8) (1/4) (1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
noncomputable def j8 (k:Fin 7):Set H:=
 ap ay dk dj bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith[e0.1]) (by positivity) k
noncomputable def j9 (k:Fin 7):Set H:=
 ap (qir H) ez e9 cs co (5/16) (3/8) (1/4) (1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
def ok (k:Fin 7):Set H:=
 er be ca dr bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith[e0.1]) (by positivity) k
def ol (k:Fin 7):Set H:=
 er c2 cb dt bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith[e0.1]) (by positivity) k
def om (k:Fin 7):Set H:=
 er aw ec fe cs co (5/16) (3/8) (1/4) (1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
def oo (k:Fin 7):Set H:=
 er ay dk dj bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
  (by norm_num) (by norm_num) (by linarith[e0.1]) (by positivity) k
def op (k:Fin 7):Set H:=
 er (qir H) ez e9 cs co (5/16) (3/8) (1/4) (1/2)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
lemma k7 {i:Fin 35} (hi:i.val < 7):ai i=gr ⟨i.val,hi⟩/\({a5 i,a5 (au i)}:Set H)=ok ⟨i.val,hi⟩:=by
 obtain ⟨h0,h1,_,_,_,_,_,_,_,_⟩:=c5
 have h2:=bh be ca (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have h3:=bi be ca (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have h4:=bh be dr (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have h5:=bi be dr (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have hk:i=0\/i=1\/i=2\/i=3\/i=4\/i=5\/i=6:=by
  have:i.val=0\/i.val=1\/i.val=2\/i.val=3\/i.val=4\/i.val=5\/i.val=6:=by omega
  rcases this with h|h|h|h|h|h|h <;> first
   | exact Or.inl (qfe h) | exact Or.inr (Or.inl (qfe h)) | exact Or.inr (Or.inr (Or.inl (qfe h)))
   | exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))
   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h))))))
 rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [ai,au,a5,gr,ok,ap,er,
   h0,h1,h2,h3,h4,h5,aj]
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨rfl,rfl⟩
lemma k8 {i:Fin 35} (hlo:7<=i.val) (hhi:i.val < 14):ai i=gs ⟨i.val-7,by omega⟩/\({a5 i,a5 (au i)}:Set H)=ol ⟨i.val-7,by omega⟩:=by
 obtain ⟨_,_,h1,h2,_,_,_,_,_,_⟩:=c5
 have h0:=bh c2 cb (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have h3:=bi c2 cb (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have h4:=bh c2 dt (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have h5:=bi c2 dt (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have hk:i=7\/i=8\/i=9\/i=10\/i=11\/i=12\/i=13:=by
  have:i.val=7\/i.val=8\/i.val=9\/i.val=10\/i.val=11\/i.val=12\/i.val=13:=by omega
  rcases this with h|h|h|h|h|h|h <;> first
   | exact Or.inl (qfe h) | exact Or.inr (Or.inl (qfe h)) | exact Or.inr (Or.inr (Or.inl (qfe h)))
   | exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))
   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h))))))
 rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [ai,au,a5,gs,ol,ap,er,
   h1,h2,h0,h3,h4,h5,aj]
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨rfl,rfl⟩
lemma l9 {i:Fin 35} (hlo:14<=i.val) (hhi:i.val < 21):ai i=j7 ⟨i.val-14,by omega⟩/\({a5 i,a5 (au i)}:Set H)=om ⟨i.val-14,by omega⟩:=by
 obtain ⟨_,_,_,_,h2,h3,_,_,_,_⟩:=c5
 have h0:=bh aw ec (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have h1:=bi aw ec (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have h4:=bh aw fe (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have h5:=bi aw fe (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have hk:i=14\/i=15\/i=16\/i=17\/i=18\/i=19\/i=20:=by
  have:i.val=14\/i.val=15\/i.val=16\/i.val=17\/i.val=18\/i.val=19\/i.val=20:=by omega
  rcases this with h|h|h|h|h|h|h <;> first
   | exact Or.inl (qfe h) | exact Or.inr (Or.inl (qfe h)) | exact Or.inr (Or.inr (Or.inl (qfe h)))
   | exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))
   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h))))))
 rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [ai,au,a5,j7,om,ap,er,
   h2,h3,h0,h1,h4,h5,aj]
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨rfl,rfl⟩
lemma la {i:Fin 35} (hlo:21<=i.val) (hhi:i.val < 28):ai i=j8 ⟨27-i.val,by omega⟩/\({a5 i,a5 (au i)}:Set H)=oo ⟨27-i.val,by omega⟩:=by
 obtain ⟨_,_,_,_,_,_,h4,h3,_,_⟩:=c5
 have h0:=bh ay dk (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have h1:=bi ay dk (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have h2:=bh ay dj (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have h5:=bi ay dj (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have hk:i=21\/i=22\/i=23\/i=24\/i=25\/i=26\/i=27:=by
  have:i.val=21\/i.val=22\/i.val=23\/i.val=24\/i.val=25\/i.val=26\/i.val=27:=by omega
  rcases this with h|h|h|h|h|h|h <;> first
   | exact Or.inl (qfe h) | exact Or.inr (Or.inl (qfe h)) | exact Or.inr (Or.inr (Or.inl (qfe h)))
   | exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))
   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h))))))
 rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [ai,au,a5,j8,oo,ap,er,
   h4,h3,h0,h1,h2,h5,aj]
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
lemma lb {i:Fin 35} (hlo:28<=i.val):ai i=j9 ⟨34-i.val,by omega⟩/\({a5 i,a5 (au i)}:Set H)=op ⟨34-i.val,by omega⟩:=by
 obtain ⟨_,_,_,_,_,_,_,_,h0,h4⟩:=c5
 have h1:=bh (qir H) ez (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have h2:=bi (qir H) ez (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have h3:=bh (qir H) e9 (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have h5:=bi (qir H) e9 (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have hk:i=28\/i=29\/i=30\/i=31\/i=32\/i=33\/i=34:=by
  have:i.val=28\/i.val=29\/i.val=30\/i.val=31\/i.val=32\/i.val=33\/i.val=34:=by omega
  rcases this with h|h|h|h|h|h|h <;> first
   | exact Or.inl (qfe h) | exact Or.inr (Or.inl (qfe h)) | exact Or.inr (Or.inr (Or.inl (qfe h)))
   | exact Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))
   | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (qfe h)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qfe h))))))
 rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [ai,au,a5,j9,op,ap,er,
   h0,h4,h1,h2,h3,h5,aj]
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
 ·exact ⟨rfl,rfl⟩
 ·exact ⟨bb _ _,Set.pair_comm _ _⟩
lemma f6 {y1 y2:J} (h1:0 < y1) (h2:0 < y2) (hle:y1<=y2) (hlo:sqrt 2-1<=y1) (hhi:y2<=sqrt 2+1) {z:H} (hseg:z ∈ bj (be (mkH 0 y1 h1)) (be (mkH 0 y2 h2))):(z.re-1/4)^2+z.im^2=1/8/\0<=z.re/\z.re<=1/2/\1/4<=z.im/\z.im<=4/10:=by
 have hr:=(aq be h1 h2 hle z).mp hseg;set yz:=(be.symm z).im;have h3:0 < yz:=(be.symm z).im_pos
 have h4:z=be (mkH 0 yz h3):=by
  calc z=be (be.symm z):=(be.apply_symm_apply z).symm
       _=be (mkH 0 yz h3):=qca be (am hr.1 rfl)
 have h5:((ay (mkH 0 yz h3)).re-1/2)^2+(ay (mkH 0 yz h3)).im^2=1/2:=by
  have h6:(sqrt 2/2)^2=1/2:=(by rw[div_pow,sq_sqrt two_pos.le];norm_num);have h7:(ay.symm (ay (mkH 0 yz h3))).re=0:=(by rw[ay.symm_apply_apply];rfl);have h8:=(a2 (1/2) (sqrt 2/2) (by positivity) _).mp h7;rw[h6] at h8;exact h8
 have h9:(z.re-1/4)^2+z.im^2=1/8:=by
  rw[h4];change ((gL (ay (mkH 0 yz h3))).re-1/4)^2+(gL (ay (mkH 0 yz h3))).im^2=1/8;rw[g5,gn];linarith
 have hf:∀ (a b:J) (ha:0 < a) (hb:0 < b),a<=b->
   (be (mkH 0 a ha)).re<=(be (mkH 0 b hb)).re:=fun a b ha hb hab => by
  change (gL (ay (mkH 0 a ha))).re<=(gL (ay (mkH 0 b hb))).re;rw[g5,g5,ay,ci,ci];simp only [mkH_re,mkH_im,zero_add,one_pow,zero_pow two_ne_zero];have da:0 < 1+a^2:=(by positivity);have db:0 < 1+b^2:=(by positivity)
  have hd:sqrt 2/2*(b^2-1)/(1+b^2)-sqrt 2/2*(a^2-1)/(1+a^2)=
    sqrt 2*(b-a)*(b+a)/((1+b^2)*(1+a^2)):=by
   field_simp [da.ne',db.ne'];ring
  have hg:0<=sqrt 2*(b-a)*(b+a)/((1+b^2)*(1+a^2)):=
   div_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg 2) (by linarith)) (by linarith)) (by positivity)
  linarith
 have h0:(be (mkH 0 (sqrt 2-1) (by linarith[e0.1]))).re=0:=by
  rw[<- c5.1];rfl
 have h8:(be (mkH 0 (sqrt 2+1) (by positivity))).re=1/2:=by
  rw[<- c5.2.1];rfl
 have x1:0<=z.re:=(by rw[h4];exact le_trans h0.symm.le (hf _ _ (by linarith[e0.1]) h3 (by linarith[hr.2.1])));have x2:z.re<=1/2:=(by rw[h4];exact le_trans (hf _ _ h3 (by positivity) (by linarith[hr.2.2])) h8.le);exact ⟨h9,x1,x2,by nlinarith[z.im_pos],by nlinarith[z.im_pos]⟩
lemma gu {y1 y2:J} (h1:0 < y1) (h2:0 < y2) (hle:y1<=y2) (hlo:sqrt 2-1<=y1) (hhi:y2<=sqrt 2+1) {z:H} (hseg:z ∈ bj (c2 (mkH 0 y1 h1)) (c2 (mkH 0 y2 h2))):(z.re-3/4)^2+z.im^2=1/8/\1/2<=z.re/\z.re<=1/\1/4<=z.im/\z.im<=4/10:=by
 let gH:H ≃ᵢ H:=ak 1 one_pos (1/2)
 have h0:∀ u,gH (be u)=c2 u:=fun u =>
  am (by dsimp[gH,be,c2];rw[a4,g5,j0];ring)
    (by dsimp[gH,be,c2];rw[ac,gn,j1];ring)
 have hg:gH.symm z ∈ bj (be (mkH 0 y1 h1)) (be (mkH 0 y2 h2)):=by
  have h3:gH.symm z ∈ gH.symm '' bj (c2 (mkH 0 y1 h1)) (c2 (mkH 0 y2 h2)):=
   Set.mem_image_of_mem gH.symm hseg
  rw[aj] at h3
  have h4:gH.symm (c2 (mkH 0 y1 h1))=be (mkH 0 y1 h1):=by
   rw[<- h0];exact gH.symm_apply_apply _
  have h5:gH.symm (c2 (mkH 0 y2 h2))=be (mkH 0 y2 h2):=by
   rw[<- h0];exact gH.symm_apply_apply _
  rwa[h4,h5] at h3
 obtain ⟨hc,x1,x2,y1',y2'⟩:=f6 h1 h2 hle hlo hhi hg;have hr:=qca UpperHalfPlane.re (gH.apply_symm_apply z);have hi:=qca UpperHalfPlane.im (gH.apply_symm_apply z);dsimp only [gH] at hr hi;rw[a4] at hr;rw[ac] at hi;exact ⟨by nlinarith,by linarith,by linarith,by linarith,by linarith⟩
lemma ij {y1 y2:J} (h1:0 < y1) (h2:0 < y2) (hle:y1<=y2) (hlo:sqrt 2-1<=y1) (hhi:y2<=sqrt 2+1) {z:H} (hseg:z ∈ bj (ay (mkH 0 y1 h1)) (ay (mkH 0 y2 h2))):(z.re-1/2)^2+z.im^2=1/2/\0<=z.re/\z.re<=1/\1/2<=z.im:=by
 have hg:gL z ∈ bj (be (mkH 0 y1 h1)) (be (mkH 0 y2 h2)):=by
  have h0:gL z ∈ gL '' bj (ay (mkH 0 y1 h1)) (ay (mkH 0 y2 h2)):=
   Set.mem_image_of_mem gL hseg
  rwa[aj] at h0
 obtain ⟨hc,x1,x2,y1',_⟩:=f6 h1 h2 hle hlo hhi hg;rw[g5,gn] at hc;rw[g5] at x1 x2;rw[gn] at y1';exact ⟨by linarith,by linarith,by linarith,by linarith⟩
lemma o8 {i:Fin 35} (hi:i.val < 7) {z:H} (hz:z ∈ ai i):z.re<=5/10/\z.im<=41/100/\(z.re<=3/100->z.im<=28/100)/\(z.re=0->z=fc)/\(z.re=1/2->z=fr):=by
 have h0:=d6;have h1:=cw;have h2:=e0;rw[(k7 hi).1] at hz;have hm:i.val=0\/i.val=1\/i.val=2\/i.val=3\/i.val=4\/i.val=5\/i.val=6:=(by omega)
 rcases hm with h|h|h|h|h|h|h <;> simp only [gr,ap,h,↓reduceIte,Nat.reduceEqDiff] at hz
 ·obtain ⟨hc,x1,x2,y1,y2⟩:=f6 _ _ (by linarith) le_rfl (by linarith) hz
  exact ⟨by linarith,by linarith,fun hx => by nlinarith[z.im_pos],
   fun hx => am hx (by simp[fc];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fr];nlinarith[z.im_pos])⟩
 ·have hb:=bu (image_mono (c1 bm) hz)
  exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=bu (image_mono (bs bm) hz)
  exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hc,x1,x2,y1,y2⟩:=f6 _ _ (by linarith[h0.2.2]) (by linarith[bm.pm]) (by linarith) hz
  exact ⟨by linarith,by linarith,fun hx => by nlinarith[z.im_pos],
   fun hx => am hx (by simp[fc];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fr];nlinarith[z.im_pos])⟩
 ·have hb:=bn (image_mono (c1 bp) hz)
  exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=bn (image_mono (bs bp) hz)
  exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hc,x1,x2,y1,y2⟩:=f6 _ _ (by linarith[h1.2.2]) (by linarith[bp.pm]) le_rfl hz
  exact ⟨by linarith,by linarith,fun hx => by nlinarith[z.im_pos],
   fun hx => am hx (by simp[fc];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fr];nlinarith[z.im_pos])⟩
lemma o1 {i:Fin 35} (hlo:7<=i.val) (hhi:i.val < 14) {z:H} (hz:z ∈ ai i):5/10<=z.re/\z.re<=1/\z.im<=41/100/\(97/100<=z.re->z.im<=28/100)/\(z.re=1/2->z=fr)/\(z.re=1->z=fv):=by
 have h0:=d6;have h1:=cw;have h2:=e0;rw[(k8 hlo hhi).1] at hz
 have hm:i.val-7=0\/i.val-7=1\/i.val-7=2\/i.val-7=3\/
   i.val-7=4\/i.val-7=5\/i.val-7=6:=by omega
 rcases hm with h|h|h|h|h|h|h <;> simp only [gs,ap,h,↓reduceIte,Nat.reduceEqDiff] at hz
 ·obtain ⟨hc,x1,x2,y1,y2⟩:=gu _ _ (by linarith) le_rfl (by linarith) hz
  exact ⟨by linarith,x2,by linarith,fun hx => by nlinarith[z.im_pos],
   fun hx => am hx (by simp[fr];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fv];nlinarith[z.im_pos])⟩
 ·have hb:=c3 (image_mono (c1 bm) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=c3 (image_mono (bs bm) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hc,x1,x2,y1,y2⟩:=gu _ _ (by linarith[h0.2.2]) (by linarith[bm.pm]) (by linarith) hz
  exact ⟨by linarith,x2,by linarith,fun hx => by nlinarith[z.im_pos],
   fun hx => am hx (by simp[fr];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fv];nlinarith[z.im_pos])⟩
 ·have hb:=br (image_mono (c1 bp) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=br (image_mono (bs bp) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hc,x1,x2,y1,y2⟩:=gu _ _ (by linarith[h1.2.2]) (by linarith[bp.pm]) le_rfl hz
  exact ⟨by linarith,x2,by linarith,fun hx => by nlinarith[z.im_pos],
   fun hx => am hx (by simp[fr];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fv];nlinarith[z.im_pos])⟩
lemma o3 {i:Fin 35} (hlo:14<=i.val) (hhi:i.val < 21) {z:H} (hz:z ∈ ai i):97/100<=z.re/\z.im<=5/10/\(z.im<=28/100->z.re=1)/\(z.im=1/4->z=fv)/\(z.im=1/2->z=fo):=by
 have h0:=eh;have h1:=e8;rw[(l9 hlo hhi).1] at hz
 have hm:i.val-14=0\/i.val-14=1\/i.val-14=2\/i.val-14=3\/
   i.val-14=4\/i.val-14=5\/i.val-14=6:=by omega
 rcases hm with h|h|h|h|h|h|h <;> simp only [j7,ap,h,↓reduceIte,Nat.reduceEqDiff] at hz
 ·obtain ⟨hr,_,h2⟩:=(aq aw (by norm_num) (by norm_num) (by norm_num) z).mp hz
  have hx:z.re=1:=(by have:=qca UpperHalfPlane.re (aw.apply_symm_apply z);rw[dw,hr] at this;linarith);have hy:z.im=(aw.symm z).im:=(by have:=qca UpperHalfPlane.im (aw.apply_symm_apply z);rw[em] at this;exact this.symm)
  exact ⟨by linarith,by linarith,fun _ => hx,fun h => am hx h,fun h => am hx h⟩
 ·have hb:=cf (image_mono (c1 cs) hz);exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=cf (image_mono (bs cs) hz);exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hr,_,h2⟩:=(aq aw (mul_pos (by norm_num) cs.p8) (by norm_num) (by linarith[h0.2.2]) z).mp hz
  have hx:z.re=1:=(by have:=qca UpperHalfPlane.re (aw.apply_symm_apply z);rw[dw,hr] at this;linarith);have hy:z.im=(aw.symm z).im:=(by have:=qca UpperHalfPlane.im (aw.apply_symm_apply z);rw[em] at this;exact this.symm)
  exact ⟨by linarith,by linarith,fun _ => hx,fun h => am hx h,fun h => am hx h⟩
 ·have hb:=c4 (image_mono (c1 co) hz);exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=c4 (image_mono (bs co) hz);exact ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hr,_,h2⟩:=(aq aw (mul_pos (by norm_num) co.p8) (by norm_num) (by linarith[h1.2.2]) z).mp hz
  have hx:z.re=1:=(by have:=qca UpperHalfPlane.re (aw.apply_symm_apply z);rw[dw,hr] at this;linarith);have hy:z.im=(aw.symm z).im:=(by have:=qca UpperHalfPlane.im (aw.apply_symm_apply z);rw[em] at this;exact this.symm)
  exact ⟨by linarith,by linarith,fun _ => hx,fun h => am hx h,fun h => am hx h⟩
lemma nu {i:Fin 35} (hlo:21<=i.val) (hhi:i.val < 28) {z:H} (hz:z ∈ ai i):0<=z.re/\z.re<=1/\1/2<=z.im/\(z.re=0->z=ex)/\(z.re=1->z=fo):=by
 have h0:=d6;have h1:=cw;have h2:=e0;rw[(la hlo hhi).1] at hz
 have hm:27-i.val=0\/27-i.val=1\/27-i.val=2\/27-i.val=3\/
   27-i.val=4\/27-i.val=5\/27-i.val=6:=by omega
 rcases hm with h|h|h|h|h|h|h <;> simp only [j8,ap,h,↓reduceIte,Nat.reduceEqDiff] at hz
 ·obtain ⟨hc,x1,x2,y1⟩:=ij _ _ (by linarith) le_rfl (by linarith) hz
  exact ⟨x1,x2,y1,fun hx => am hx (by simp[ex];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fo];nlinarith[z.im_pos])⟩
 ·have hb:=a9 (image_mono (c1 bm) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=a9 (image_mono (bs bm) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hc,x1,x2,y1⟩:=ij _ _ (by linarith[h0.2.2]) (by linarith[bm.pm]) (by linarith) hz
  exact ⟨x1,x2,y1,fun hx => am hx (by simp[ex];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fo];nlinarith[z.im_pos])⟩
 ·have hb:=ab (image_mono (c1 bp) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=ab (image_mono (bs bp) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hc,x1,x2,y1⟩:=ij _ _ (by linarith[h1.2.2]) (by linarith[bp.pm]) le_rfl hz
  exact ⟨x1,x2,y1,fun hx => am hx (by simp[ex];nlinarith[z.im_pos]),
   fun hx => am hx (by simp[fo];nlinarith[z.im_pos])⟩
lemma nv {i:Fin 35} (hlo:28<=i.val) {z:H} (hz:z ∈ ai i):z.re<=3/100/\1/4<=z.im/\z.im<=1/2/\(z.im<=28/100->z.re=0)/\(z.im=1/4->z=fc)/\(z.im=1/2->z=ex):=by
 have h0:=eh;have h3:=e8;rw[(lb hlo).1] at hz
 have hm:34-i.val=0\/34-i.val=1\/34-i.val=2\/34-i.val=3\/
   34-i.val=4\/34-i.val=5\/34-i.val=6:=by omega
 rcases hm with h|h|h|h|h|h|h <;> simp only [j9,ap,h,↓reduceIte,Nat.reduceEqDiff] at hz
 ·obtain ⟨hr,h1,h2⟩:=(dm (by norm_num) (by norm_num) (by norm_num) z).mp hz
  exact ⟨by linarith,h1,by linarith,fun _ => hr,fun hy => am hr hy,fun hy => am hr hy⟩
 ·have hb:=bx (image_mono (c1 cs) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=bx (image_mono (bs cs) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hr,h1,h2⟩:=(dm (mul_pos (by norm_num) cs.p8) (by norm_num) (by linarith[h0.2.2]) z).mp hz
  exact ⟨by linarith,by nlinarith[cs.pm],by linarith,fun _ => hr,fun hy => am hr hy,fun hy => am hr hy⟩
 ·have hb:=cd (image_mono (c1 co) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·have hb:=cd (image_mono (bs co) hz)
  exact ⟨by linarith,by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩
 ·obtain ⟨hr,h1,h2⟩:=(dm (mul_pos (by norm_num) co.p8) (by norm_num) (by linarith[h3.2.2]) z).mp hz
  exact ⟨by linarith,by nlinarith[co.pm],h2,fun _ => hr,fun hy => am hr hy,fun hy => am hr hy⟩
lemma ng (i:Fin 35) {z:H} (hz:z ∈ ai i) (hbp:z=fc\/z=fr\/z=fv\/z=fo\/z=ex):z ∈ ({a5 i,a5 (au i)}:Set H):=by
 have h4:=eh;have h5:=e8;have h6:=d6;have h7:=cw;have h8:=e0;obtain ⟨p0BL,p1BL,p1BR,p2BR,p2R,p3R,p4T,p3T,p0L,p4L⟩:=c5
 by_cases h0 : i.val < 7
 ·obtain ⟨hs,he⟩:=k7 h0;rw[hs] at hz;rw[he]
  have h9:=o8 h0 (hs.symm ▸ hz)
  have:z=fc\/z=fr:=by rcases hbp with rfl|rfl|rfl|rfl|rfl <;> [exact Or.inl rfl;exact Or.inr rfl;(exfalso;simp[fv] at h9;linarith);(exfalso;simp[fo] at h9;linarith);(exfalso;simp[ex] at h9;linarith)]
  exact es be ca dr bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
   (by norm_num) (by norm_num) (by linarith[h8.1]) (by positivity)
   (by linarith[h6.2.1,h8.2]) (by linarith[h6.2.2,h7.2.1]) (by linarith[h7.2.2,h8.1])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ hz (this.imp (fun h => h.trans p0BL) (fun h => h.trans p1BL))
 by_cases h1 : i.val < 14
 ·obtain ⟨hs,he⟩:=k8 (by omega) h1;rw[hs] at hz;rw[he]
  have h9:=o1 (by omega) h1 (hs.symm ▸ hz)
  have:z=fr\/z=fv:=by rcases hbp with rfl|rfl|rfl|rfl|rfl <;> [(exfalso;simp[fc] at h9;linarith);exact Or.inl rfl;exact Or.inr rfl;(exfalso;simp[fo] at h9;linarith);(exfalso;simp[ex] at h9;linarith)]
  exact es c2 cb dt bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
   (by norm_num) (by norm_num) (by linarith[h8.1]) (by positivity)
   (by linarith[h6.2.1,h8.2]) (by linarith[h6.2.2,h7.2.1]) (by linarith[h7.2.2,h8.1])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ hz (this.imp (fun h => h.trans p1BR) (fun h => h.trans p2BR))
 by_cases h2 : i.val < 21
 ·obtain ⟨hs,he⟩:=l9 (by omega) h2;rw[hs] at hz;rw[he]
  have h9:=o3 (by omega) h2 (hs.symm ▸ hz)
  have:z=fv\/z=fo:=by rcases hbp with rfl|rfl|rfl|rfl|rfl <;> [(exfalso;simp[fc] at h9;linarith);(exfalso;simp[fr] at h9;linarith);exact Or.inl rfl;exact Or.inr rfl;(exfalso;simp[ex] at h9;linarith)]
  exact es aw ec fe cs co (5/16) (3/8) (1/4) (1/2)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by linarith[h4.2.1]) (by linarith[h4.2.2,h5.2.1]) (by linarith[h5.2.2])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ hz (this.imp (fun h => h.trans p2R) (fun h => h.trans p3R))
 by_cases h3 : i.val < 28
 ·obtain ⟨hs,he⟩:=la (by omega) h3;rw[hs] at hz;rw[he]
  have h9:=nu (by omega) h3 (hs.symm ▸ hz)
  have:z=ex\/z=fo:=by rcases hbp with rfl|rfl|rfl|rfl|rfl <;> [(exfalso;simp[fc] at h9;linarith);(exfalso;simp[fr] at h9;linarith);(exfalso;simp[fv] at h9;linarith);exact Or.inr rfl;exact Or.inl rfl]
  exact es ay dk dj bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
   (by norm_num) (by norm_num) (by linarith[h8.1]) (by positivity)
   (by linarith[h6.2.1,h8.2]) (by linarith[h6.2.2,h7.2.1]) (by linarith[h7.2.2,h8.1])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ hz (this.imp (fun h => h.trans p4T) (fun h => h.trans p3T))
 ·obtain ⟨hs,he⟩:=lb (i:=i) (by omega);rw[hs] at hz;rw[he]
  have h9:=nv (i:=i) (by omega) (hs.symm ▸ hz)
  have:z=fc\/z=ex:=by rcases hbp with rfl|rfl|rfl|rfl|rfl <;> [exact Or.inl rfl;(exfalso;simp[fr] at h9;linarith);(exfalso;simp[fv] at h9;linarith);(exfalso;simp[fo] at h9;linarith);exact Or.inr rfl]
  exact es (qir H) ez e9 cs co (5/16) (3/8) (1/4) (1/2)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by linarith[h4.2.1]) (by linarith[h4.2.2,h5.2.1]) (by linarith[h5.2.2])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ hz (this.imp (fun h => h.trans p0L) (fun h => h.trans p4L))
theorem kv (i j:Fin 35) (hne:i≠j):ai i∩ai j ⊆ ({a5 i,a5 (au i)}:Set H)∩{a5 j,a5 (au j)}:=by
 have h4:=eh;have h5:=e8;have h6:=d6;have h7:=cw;have h8:=e0
 have h9:∀ (a b:Fin 35) {z:H},z ∈ ai a->z ∈ ai b->
   a.val/7 < b.val/7->z=fc\/z=fr\/z=fv\/z=fo\/z=ex:=fun a b z hza hzb hlt => by
  by_cases ha0 : a.val < 7
  ·have ra:=o8 ha0 hza
   by_cases hb1' : b.val < 14
   ·have rb:=o1 (by omega) hb1' hzb;exact Or.inr (Or.inl (ra.2.2.2.2 (by linarith)))
   by_cases hb2' : b.val < 21
   ·have rb:=o3 (by omega) hb2' hzb;exfalso;linarith
   by_cases hb3' : b.val < 28
   ·have rb:=nu (by omega) hb3' hzb;exfalso;linarith
   ·have rb:=nv (by omega) hzb
    have hy:z.im<=28/100:=ra.2.2.1 (by linarith);exact Or.inl (ra.2.2.2.1 (rb.2.2.2.1 hy))
  by_cases ha1 : a.val < 14
  ·have ra:=o1 (by omega) ha1 hza
   by_cases hb2' : b.val < 21
   ·have rb:=o3 (by omega) hb2' hzb
    have hy:z.im<=28/100:=ra.2.2.2.1 (by linarith);exact Or.inr (Or.inr (Or.inl (ra.2.2.2.2.2 (rb.2.2.1 hy))))
   by_cases hb3' : b.val < 28
   ·have rb:=nu (by omega) hb3' hzb;exfalso;linarith
   ·have rb:=nv (by omega) hzb;exfalso;linarith
  by_cases ha2 : a.val < 21
  ·have ra:=o3 (by omega) ha2 hza
   by_cases hb3' : b.val < 28
   ·have rb:=nu (by omega) hb3' hzb;exact Or.inr (Or.inr (Or.inr (Or.inl (ra.2.2.2.2 (by linarith)))))
   ·have rb:=nv (by omega) hzb;exfalso;linarith
  ·have hf:a.val < 28:=by omega
   have ra:=nu (by omega) hf hza;have rb:=nv (by omega) hzb;exact Or.inr (Or.inr (Or.inr (Or.inr (rb.2.2.2.2.2 (by linarith)))))
 by_cases hse : i.val/7=j.val/7
 ·by_cases h0 : i.val < 7
  ·obtain ⟨hsi,hei⟩:=k7 h0;obtain ⟨hsj,hej⟩:=k7 (i:=j) (by omega)
   rw[hsi,hsj,hei,hej]
   exact fh be ca dr bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
    (by norm_num) (by norm_num) (by linarith[h8.1]) (by positivity)
    (by linarith[h8.2]) (by linarith[h6.2.2]) (by linarith[h7.2.2,h8.1])
    (by linarith[h6.2.2,h7.2.1]) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ _
    (fun e => hne (qfe (Fin.mk.inj e)))
  by_cases h1 : i.val < 14
  ·obtain ⟨hsi,hei⟩:=k8 (by omega) h1;obtain ⟨hsj,hej⟩:=k8 (i:=j) (by omega) (by omega)
   rw[hsi,hsj,hei,hej]
   exact fh c2 cb dt bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
    (by norm_num) (by norm_num) (by linarith[h8.1]) (by positivity)
    (by linarith[h8.2]) (by linarith[h6.2.2]) (by linarith[h7.2.2,h8.1])
    (by linarith[h6.2.2,h7.2.1]) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ _
    (fun e => hne (qfe (by have h:=qca Fin.val e;dsimp only at h;omega)))
  by_cases h2 : i.val < 21
  ·obtain ⟨hsi,hei⟩:=l9 (by omega) h2;obtain ⟨hsj,hej⟩:=l9 (i:=j) (by omega) (by omega)
   rw[hsi,hsj,hei,hej]
   exact fh aw ec fe cs co (5/16) (3/8) (1/4) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith[h4.2.2]) (by linarith[h5.2.2])
    (by linarith[h4.2.2,h5.2.1]) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ _
    (fun e => hne (qfe (by have h:=qca Fin.val e;dsimp only at h;omega)))
  by_cases h3 : i.val < 28
  ·obtain ⟨hsi,hei⟩:=la (by omega) h3;obtain ⟨hsj,hej⟩:=la (i:=j) (by omega) (by omega)
   rw[hsi,hsj,hei,hej]
   exact fh ay dk dj bm bp (2/3) (3/2) (sqrt 2-1) (sqrt 2+1)
    (by norm_num) (by norm_num) (by linarith[h8.1]) (by positivity)
    (by linarith[h8.2]) (by linarith[h6.2.2]) (by linarith[h7.2.2,h8.1])
    (by linarith[h6.2.2,h7.2.1]) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ _
    (fun e => hne (qfe (by have h:=qca Fin.val e;dsimp only at h;omega)))
  ·obtain ⟨hsi,hei⟩:=lb (i:=i) (by omega);obtain ⟨hsj,hej⟩:=lb (i:=j) (by omega)
   rw[hsi,hsj,hei,hej]
   exact fh (qir H) ez e9 cs co (5/16) (3/8) (1/4) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith[h4.2.2]) (by linarith[h5.2.2])
    (by linarith[h4.2.2,h5.2.1]) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl) _ _
    (fun e => hne (qfe (by have h:=qca Fin.val e;dsimp only at h;omega)))
 ·intro z ⟨hzi,hzj⟩
  have hg:z=fc\/z=fr\/z=fv\/z=fo\/z=ex:=
   (lt_or_gt_of_ne hse).elim (h9 i j hzi hzj) (h9 j i hzj hzi)
  exact ⟨ng i hzi hg,ng j hzj hg⟩
lemma gv {xc R:J} (hR:0 < R) (z:H):((az xc R hR).symm z).re<=0↔R^2<=(z.re-xc)^2+z.im^2:=by
 constructor
 ·intro h;rcases h.eq_or_lt with h0 | hlt
  ·exact ((a2 xc R hR z).mp h0).ge
  ·exact ((ag xc R hR z).mp hlt).le
 ·intro h;rcases h.eq_or_lt with h0 | hgt
  ·exact ((a2 xc R hR z).mpr h0.symm).le
  ·exact ((ag xc R hR z).mpr hgt).le
lemma kw {xc R:J} (hR:0 < R) (z:H):0<=((az xc R hR).symm z).re↔(z.re-xc)^2+z.im^2<=R^2:=by
 constructor
 ·intro h;rcases h.eq_or_lt with h0 | hlt
  ·exact ((a2 xc R hR z).mp h0.symm).le
  ·exact ((ah xc R hR z).mp hlt).le
 ·intro h;rcases h.eq_or_lt with h0 | hlt
  ·exact ((a2 xc R hR z).mpr h0).symm.le
  ·exact ((ah xc R hR z).mpr hlt).le
lemma lj (z:H):(gL.symm z).re=2*z.re/\(gL.symm z).im=2*z.im:=by
 have hr:=qca UpperHalfPlane.re (gL.apply_symm_apply z);have hi:=qca UpperHalfPlane.im (gL.apply_symm_apply z);rw[g5] at hr;rw[gn] at hi;exact ⟨by linarith,by linarith⟩
lemma lk (z:H):(gR.symm z).re=2*z.re-1/\(gR.symm z).im=2*z.im:=by
 have hr:=qca UpperHalfPlane.re (gR.apply_symm_apply z);have hi:=qca UpperHalfPlane.im (gR.apply_symm_apply z);rw[j0] at hr;rw[j1] at hi;exact ⟨by linarith,by linarith⟩
lemma kx (z:H):(aw.symm z).re=z.re-1:=by
 have hr:=qca UpperHalfPlane.re (aw.apply_symm_apply z);rw[dw] at hr;linarith
lemma nh {a b c d:J} (z:H) (h:a < z.re/\z.re < b/\c < z.im/\z.im < d):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,a < w.re/\w.re < b/\c < w.im/\w.im < d:=by
 have h0:Continuous (fun w:H => w.re):=qcr
 have h1:Continuous (fun w:H => w.im):=qci
 exact isOpen_iff.mp
  ((isOpen_lt qkc h0).inter ((isOpen_lt h0 qkc).inter
   ((isOpen_lt qkc h1).inter (isOpen_lt h1 qkc)))) z h
lemma fi {t:a3} {g:H ≃ᵢ H} {z:H} {a b c d:J} (hrect:a < z.re/\z.re < b/\c < z.im/\z.im < d) (hd:∀ w,a < w.re/\w.re < b/\c < w.im/\w.im < d->w ∉ jj/\w ∉ jn/\w ∉ iv/\w ∉ fw/\w ∉ g7) (hb:∀ w,a < w.re/\w.re < b/\c < w.im/\w.im < d->(w ∈ ib∪it∪g6∪f8∪ff↔w ∈ g '' t.pw)) (hbase:∀ w,a < w.re/\w.re < b/\c < w.im/\w.im < d->(w ∈ a8↔0<=(g.symm w).re)):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔0<=(g.symm w).re\/w ∈ g '' t.pw:=by
 obtain ⟨ε,hε,hsub⟩:=nh z hrect
 refine ⟨ε,hε,fun w hw => ?_⟩
 have hr:=hsub w hw;have ⟨d1,d2,d3,d4,d5⟩:=hd w hr
 have h0:w ∉ ar co e9∪ar cs ec∪ar bp dj∪ar bm ca∪ar bm cb:=by
  rintro ((((h|h)|h)|h)|h)
  ·exact d1 (image_mono sdiff_subset h)
  ·exact d2 (image_mono sdiff_subset h)
  ·exact d3 (image_mono sdiff_subset h)
  ·exact d4 (image_mono sdiff_subset h)
  ·exact d5 (image_mono sdiff_subset h)
 rw[tileP,mem_union,Set.mem_sdiff,hbase w hr,hb w hr]
 exact ⟨fun h => h.elim (fun h1 => Or.inl h1.1) Or.inr,
  fun h => h.elim (fun h1 => Or.inl ⟨h1,h0⟩) Or.inr⟩
lemma fj {t:a3} {g:H ≃ᵢ H} {z:H} {a b c d:J} (hrect:a < z.re/\z.re < b/\c < z.im/\z.im < d) (hb:∀ w,a < w.re/\w.re < b/\c < w.im/\w.im < d->w ∉ ib/\w ∉ it/\w ∉ g6/\w ∉ f8/\w ∉ ff) (hd:∀ w,a < w.re/\w.re < b/\c < w.im/\w.im < d->(w ∈ ar co e9∪ar cs ec∪ar bp dj∪ar bm ca∪ar bm cb↔ w ∈ ar t g)) (hbase:∀ w,a < w.re/\w.re < b/\c < w.im/\w.im < d->(w ∈ a8↔(g.symm w).re<=0)):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔(g.symm w).re<=0/\w ∉ ar t g:=by
 obtain ⟨ε,hε,hsub⟩:=nh z hrect
 refine ⟨ε,hε,fun w hw => ?_⟩
 have hr:=hsub w hw;have ⟨b1,b2,b3,b4,b5⟩:=hb w hr
 have h0:w ∉ ib∪it∪g6∪f8∪ff:=by
  rintro ((((h|h)|h)|h)|h) <;> contradiction
 rw[tileP,mem_union,Set.mem_sdiff,hbase w hr,hd w hr]
 exact ⟨fun h => h.resolve_right h0,Or.inl⟩
lemma jw {z:H} (hz:z ∈ ib):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔0<=(ez.symm w).re\/w ∈ ib:=by
 have hb:=bx hz
 exact fi (a:=-5/100) (b:=2/100) (c:=29/100) (d:=34/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(cd h).2.2.1],fun h => by linarith[(cf h).1],
   fun h => by linarith[(ab h).2.2.1],fun h => by linarith[(bu h).1],
   fun h => by linarith[(c3 h).1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·exact h
    ·linarith[(c4 h).1]
    ·linarith[(a9 h).2.2.1]
    ·linarith[(bn h).1]
    ·linarith[(br h).1],
   fun h => Or.inl (Or.inl (Or.inl (Or.inl h)))⟩)
  (fun w r => by
   have h0:0<=(ez.symm w).re↔0<=w.re:=by
    have:=qca UpperHalfPlane.re ((ak (5/16) (by norm_num) 0).apply_symm_apply w);rw[a4,add_zero] at this;change 0<=((ak (5/16) (by norm_num) 0).symm w).re↔_
    exact ⟨fun h => by nlinarith,fun h => by nlinarith⟩
   rw[h0];exact ⟨fun h => h.1,fun h => ⟨h,by linarith,by nlinarith,fun _ => by nlinarith,fun hx => by linarith⟩⟩)
lemma jx {z:H} (hz:z ∈ it):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔0<=(fe.symm w).re\/w ∈ it:=by
 have hb:=c4 hz
 exact fi (a:=96/100) (b:=104/100) (c:=36/100) (d:=41/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(cd h).2.1],fun h => by linarith[(cf h).2.2.2],
   fun h => by linarith[(ab h).2.2.1],fun h => by linarith[(bu h).2.1],
   fun h => by linarith[(c3 h).2.1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(bx h).2.1]
    ·exact h
    ·linarith[(a9 h).2.2.1]
    ·linarith[(bn h).2.1]
    ·linarith[(br h).2.1],
   fun h => Or.inl (Or.inl (Or.inl (Or.inr h)))⟩)
  (fun w r => by
   have h1:0<=(fe.symm w).re↔w.re<=1:=by
    have h0:=qca UpperHalfPlane.re ((ak (3/8) (by norm_num) 0).apply_symm_apply (ad.symm (aw.symm w)));rw[a4,add_zero] at h0;have hr:=qca UpperHalfPlane.re (ad.apply_symm_apply (aw.symm w));rw[reflIso_re] at hr;have hs:=kx w;change 0<=((ak (3/8) (by norm_num) 0).symm (ad.symm (aw.symm w))).re↔_
    constructor <;> intro h <;> nlinarith
   rw[h1];exact ⟨fun h => h.2.1,fun h => ⟨by linarith,h,by nlinarith,fun hx => by linarith,fun _ => by nlinarith⟩⟩)
lemma jy {z:H} (hz:z ∈ g6):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔0<=(dk.symm w).re\/w ∈ g6:=by
 have hb:=a9 hz
 exact fi (a:=14/100) (b:=31/100) (c:=55/100) (d:=79/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(cd h).2.1],fun h => by linarith[(cf h).1],
   fun h => by linarith[(ab h).1],fun h => by linarith[(bu h).2.2.2],
   fun h => by linarith[(c3 h).1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(bx h).2.1]
    ·linarith[(c4 h).1]
    ·exact h
    ·linarith[(bn h).2.2.2]
    ·linarith[(br h).2.2.2],
   fun h => Or.inl (Or.inl (Or.inr h))⟩)
  (fun w r => by
   have h1:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
   have h2:0<=(dk.symm w).re↔w.im^2<=1/2-(w.re-1/2)^2:=by
    have h0:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm w));rw[a4,add_zero] at h0;change 0<=((ak (2/3) (by norm_num) 0).symm (ay.symm w)).re↔_;have hs:=kw (xc:=1/2) (R:=sqrt 2/2) (by positivity) w;change 0<=(ay.symm w).re↔_ at hs;rw[h1] at hs
    exact ⟨fun h => by linarith[hs.mp (by nlinarith)],fun h => by have:=hs.mpr (by linarith);nlinarith⟩
   rw[h2];exact ⟨fun h => h.2.2.1,fun h => ⟨by linarith,by linarith,h,fun _ => by nlinarith,fun _ => by nlinarith⟩⟩)
lemma ja {z:H} (hz:z ∈ f8):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔0<=(dr.symm w).re\/w ∈ f8:=by
 have hb:=bn hz
 exact fi (a:=34/100) (b:=44/100) (c:=26/100) (d:=41/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(cd h).2.1],fun h => by linarith[(cf h).1],
   fun h => by linarith[(ab h).2.2.1],fun h => by linarith[(bu h).2.1],
   fun h => by linarith[(c3 h).1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(bx h).2.1]
    ·linarith[(c4 h).1]
    ·linarith[(a9 h).2.2.1]
    ·exact h
    ·linarith[(br h).1],
   fun h => Or.inl (Or.inr h)⟩)
  (fun w r => by
   have h1:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
   have h2:0<=(dr.symm w).re↔1/8-(w.re-1/4)^2<=w.im^2:=by
    have h0:=qca UpperHalfPlane.re ((ak (3/2) (by norm_num) 0).apply_symm_apply (ad.symm (ay.symm (gL.symm w))));rw[a4,add_zero] at h0;have hr:=qca UpperHalfPlane.re (ad.apply_symm_apply (ay.symm (gL.symm w)));rw[reflIso_re] at hr;have hs:=gv (xc:=1/2) (R:=sqrt 2/2) (by positivity) (gL.symm w);change (ay.symm (gL.symm w)).re<=0↔_ at hs;obtain ⟨glr,gli⟩:=lj w;rw[h1,glr,gli] at hs;change 0<=((ak (3/2) (by norm_num) 0).symm (ad.symm (ay.symm (gL.symm w)))).re↔_
    exact ⟨fun h => by linarith[hs.mp (by nlinarith)],fun h => by have:=hs.mpr (by linarith);nlinarith⟩
   rw[h2];exact ⟨fun h => h.2.2.2.1 (by linarith),fun h => ⟨by linarith,by linarith,by nlinarith,fun _ => h,fun hx => by linarith⟩⟩)
lemma k9 {z:H} (hz:z ∈ ff):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔0<=(dt.symm w).re\/w ∈ ff:=by
 have hb:=br hz
 exact fi (a:=84/100) (b:=94/100) (c:=26/100) (d:=41/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(cd h).2.1],fun h => by linarith[(cf h).1],
   fun h => by linarith[(ab h).2.2.1],fun h => by linarith[(bu h).2.1],
   fun h => by linarith[(c3 h).2.1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(bx h).2.1]
    ·linarith[(c4 h).1]
    ·linarith[(a9 h).2.2.1]
    ·linarith[(bn h).2.1]
    ·exact h,
   fun h => Or.inr h⟩)
  (fun w r => by
   have h1:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
   have h2:0<=(dt.symm w).re↔1/8-(w.re-3/4)^2<=w.im^2:=by
    have h0:=qca UpperHalfPlane.re ((ak (3/2) (by norm_num) 0).apply_symm_apply (ad.symm (ay.symm (gR.symm w))));rw[a4,add_zero] at h0;have hr:=qca UpperHalfPlane.re (ad.apply_symm_apply (ay.symm (gR.symm w)));rw[reflIso_re] at hr;have hs:=gv (xc:=1/2) (R:=sqrt 2/2) (by positivity) (gR.symm w);change (ay.symm (gR.symm w)).re<=0↔_ at hs;obtain ⟨grr,gri⟩:=lk w;rw[h1,grr,gri] at hs;change 0<=((ak (3/2) (by norm_num) 0).symm (ad.symm (ay.symm (gR.symm w)))).re↔_
    exact ⟨fun h => by linarith[hs.mp (by nlinarith)],fun h => by have:=hs.mpr (by linarith);nlinarith⟩
   rw[h2];exact ⟨fun h => h.2.2.2.2 (by linarith),fun h => ⟨by linarith,by linarith,by nlinarith,fun hx => by linarith,fun _ => h⟩⟩)
lemma ni {z:H} (hz:z ∈ jj):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔(e9.symm w).re<=0/\w ∉ ar co e9:=by
 have hb:=cd hz
 exact fj (a:=-2/100) (b:=4/100) (c:=36/100) (d:=41/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(bx h).2.2.2],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).2.2.1],fun h => by linarith[(bn h).1],
   fun h => by linarith[(br h).1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·exact h
    ·linarith[(cf (image_mono sdiff_subset h)).1]
    ·linarith[(ab (image_mono sdiff_subset h)).2.2.1]
    ·linarith[(bu (image_mono sdiff_subset h)).1]
    ·linarith[(c3 (image_mono sdiff_subset h)).1],
   fun h => Or.inl (Or.inl (Or.inl (Or.inl h)))⟩)
  (fun w r => by
   have h1:(e9.symm w).re<=0↔0<=w.re:=by
    have h0:=qca UpperHalfPlane.re ((ak (3/8) (by norm_num) 0).apply_symm_apply (ad.symm w));rw[a4,add_zero] at h0;have hr:=qca UpperHalfPlane.re (ad.apply_symm_apply w);rw[reflIso_re] at hr;change ((ak (3/8) (by norm_num) 0).symm (ad.symm w)).re<=0↔_
    constructor <;> intro h <;> nlinarith
   rw[h1];exact ⟨fun h => h.1,fun h => ⟨h,by linarith,by nlinarith,fun _ => by nlinarith,fun hx => by linarith⟩⟩)
lemma nj {z:H} (hz:z ∈ jn):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔(ec.symm w).re<=0/\w ∉ ar cs ec:=by
 have hb:=cf hz
 exact fj (a:=97/100) (b:=102/100) (c:=29/100) (d:=34/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(bx h).2.1],fun h => by linarith[(c4 h).2.2.1],
   fun h => by linarith[(a9 h).2.2.1],fun h => by linarith[(bn h).2.1],
   fun h => by linarith[(br h).2.1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(cd (image_mono sdiff_subset h)).2.1]
    ·exact h
    ·linarith[(ab (image_mono sdiff_subset h)).2.2.1]
    ·linarith[(bu (image_mono sdiff_subset h)).2.1]
    ·linarith[(c3 (image_mono sdiff_subset h)).2.1],
   fun h => Or.inl (Or.inl (Or.inl (Or.inr h)))⟩)
  (fun w r => by
   have h1:(ec.symm w).re<=0↔w.re<=1:=by
    have h0:=qca UpperHalfPlane.re ((ak (5/16) (by norm_num) 0).apply_symm_apply (aw.symm w));rw[a4,add_zero] at h0;have hs:=kx w;change ((ak (5/16) (by norm_num) 0).symm (aw.symm w)).re<=0↔_
    constructor <;> intro h <;> nlinarith
   rw[h1];exact ⟨fun h => h.2.1,fun h => ⟨by linarith,h,by nlinarith,fun hx => by linarith,fun _ => by nlinarith⟩⟩)
lemma nk {z:H} (hz:z ∈ iv):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔(dj.symm w).re<=0/\w ∉ ar bp dj:=by
 have hb:=ab hz
 exact fj (a:=69/100) (b:=86/100) (c:=55/100) (d:=79/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(bx h).2.1],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).2.1],fun h => by linarith[(bn h).2.2.2],
   fun h => by linarith[(br h).2.2.2]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(cd (image_mono sdiff_subset h)).2.1]
    ·linarith[(cf (image_mono sdiff_subset h)).1]
    ·exact h
    ·linarith[(bu (image_mono sdiff_subset h)).2.2.2]
    ·linarith[(c3 (image_mono sdiff_subset h)).2.2.2],
   fun h => Or.inl (Or.inl (Or.inr h))⟩)
  (fun w r => by
   have h1:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
   have h2:(dj.symm w).re<=0↔w.im^2<=1/2-(w.re-1/2)^2:=by
    have h0:=qca UpperHalfPlane.re ((ak (3/2) (by norm_num) 0).apply_symm_apply (ad.symm (ay.symm w)));rw[a4,add_zero] at h0;have hr:=qca UpperHalfPlane.re (ad.apply_symm_apply (ay.symm w));rw[reflIso_re] at hr;have hs:=kw (xc:=1/2) (R:=sqrt 2/2) (by positivity) w;change 0<=(ay.symm w).re↔_ at hs;rw[h1] at hs;change ((ak (3/2) (by norm_num) 0).symm (ad.symm (ay.symm w))).re<=0↔_
    exact ⟨fun h => by linarith[hs.mp (by nlinarith)],fun h => by have:=hs.mpr (by linarith);nlinarith⟩
   rw[h2];exact ⟨fun h => h.2.2.1,fun h => ⟨by linarith,by linarith,h,fun hx => by linarith,fun _ => by nlinarith⟩⟩)
lemma n0 {z:H} (hz:z ∈ fw):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔(ca.symm w).re<=0/\w ∉ ar bm ca:=by
 have hb:=bu hz
 exact fj (a:=6/100) (b:=16/100) (c:=26/100) (d:=41/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(bx h).2.1],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).2.2.1],fun h => by linarith[(bn h).1],
   fun h => by linarith[(br h).1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(cd (image_mono sdiff_subset h)).2.1]
    ·linarith[(cf (image_mono sdiff_subset h)).1]
    ·linarith[(ab (image_mono sdiff_subset h)).2.2.1]
    ·exact h
    ·linarith[(c3 (image_mono sdiff_subset h)).1],
   fun h => Or.inl (Or.inr h)⟩)
  (fun w r => by
   have h1:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
   have h2:(ca.symm w).re<=0↔1/8-(w.re-1/4)^2<=w.im^2:=by
    have h0:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm (gL.symm w)));rw[a4,add_zero] at h0;have hs:=gv (xc:=1/2) (R:=sqrt 2/2) (by positivity) (gL.symm w);change (ay.symm (gL.symm w)).re<=0↔_ at hs;obtain ⟨glr,gli⟩:=lj w;rw[h1,glr,gli] at hs;change ((ak (2/3) (by norm_num) 0).symm (ay.symm (gL.symm w))).re<=0↔_
    exact ⟨fun h => by linarith[hs.mp (by nlinarith)],fun h => by have:=hs.mpr (by linarith);nlinarith⟩
   rw[h2];exact ⟨fun h => h.2.2.2.1 (by linarith),fun h => ⟨by linarith,by linarith,by nlinarith,fun _ => h,fun hx => by linarith⟩⟩)
lemma n1 {z:H} (hz:z ∈ g7):∃ ε:J,0 < ε/\∀ w ∈ ball z ε,w ∈ tileP↔(cb.symm w).re<=0/\w ∉ ar bm cb:=by
 have hb:=c3 hz
 exact fj (a:=56/100) (b:=66/100) (c:=26/100) (d:=41/100)
  ⟨by linarith,by linarith,by linarith,by linarith⟩
  (fun w r => ⟨fun h => by linarith[(bx h).2.1],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).2.2.1],fun h => by linarith[(bn h).2.1],
   fun h => by linarith[(br h).1]⟩)
  (fun w r => ⟨fun h => by
    rcases h with ((((h|h)|h)|h)|h)
    ·linarith[(cd (image_mono sdiff_subset h)).2.1]
    ·linarith[(cf (image_mono sdiff_subset h)).1]
    ·linarith[(ab (image_mono sdiff_subset h)).2.2.1]
    ·linarith[(bu (image_mono sdiff_subset h)).2.1]
    ·exact h,
   fun h => Or.inr h⟩)
  (fun w r => by
   have h1:(sqrt 2/2)^2=1/2:=by rw[div_pow,sq_sqrt two_pos.le];norm_num
   have h2:(cb.symm w).re<=0↔1/8-(w.re-3/4)^2<=w.im^2:=by
    have h0:=qca UpperHalfPlane.re ((ak (2/3) (by norm_num) 0).apply_symm_apply (ay.symm (gR.symm w)));rw[a4,add_zero] at h0;have hs:=gv (xc:=1/2) (R:=sqrt 2/2) (by positivity) (gR.symm w);change (ay.symm (gR.symm w)).re<=0↔_ at hs;obtain ⟨grr,gri⟩:=lk w;rw[h1,grr,gri] at hs;change ((ak (2/3) (by norm_num) 0).symm (ay.symm (gR.symm w))).re<=0↔_
    exact ⟨fun h => by linarith[hs.mp (by nlinarith)],fun h => by have:=hs.mpr (by linarith);nlinarith⟩
   rw[h2];exact ⟨fun h => h.2.2.2.2 (by linarith),fun h => ⟨by linarith,by linarith,by nlinarith,fun hx => by linarith,fun _ => h⟩⟩)
noncomputable def lw:H ≃ᵢ H:=(b0 0 1 (by norm_num)).trans ad
lemma nl:lw ptI=ptI:=by
 change ad (b0 0 1 (by norm_num) ptI)=ptI;rw[de];exact am (by simp[reflIso_re,ptI]) (by simp[reflIso_im,ptI])
lemma n2 (z:H):(lw z).re=z.re/(z.re^2+z.im^2):=by
 change (ad (b0 0 1 (by norm_num) z)).re=_;rw[reflIso_re,di];ring
lemma nw (z:H):(lw z).im=z.im/(z.re^2+z.im^2):=by
 change (ad (b0 0 1 (by norm_num) z)).im=_;rw[reflIso_im,f7];ring
lemma jb (z:H):((lw z).re < 0↔z.re < 0)/\(0 < (lw z).re↔0 < z.re)/\((lw z).re<=0↔z.re<=0)/\(0<=(lw z).re↔0<=z.re):=by
 have hd:0 < z.re^2+z.im^2:=(by positivity [z.im_pos]);rw[n2]
 exact ⟨div_neg_iff.trans ⟨fun h => h.elim (fun x => by linarith) (fun x => x.1),fun h => Or.inr ⟨h,hd⟩⟩,
  div_pos_iff_of_pos_right hd,
  div_nonpos_iff.trans ⟨fun h => h.elim (fun x => by linarith) (fun x => x.1),fun h => Or.inr ⟨h,hd.le⟩⟩,
  div_nonneg_iff.trans ⟨fun h => h.elim (fun x => x.1) (fun x => by linarith),fun h => Or.inl ⟨h,hd.le⟩⟩⟩
lemma io {xc R:J} (hR:0 < R) (w:H):((az xc R hR).symm w).re<=0↔R^2<=(w.re-xc)^2+w.im^2:=
 ⟨fun h => h.eq_or_lt.elim (fun e => ((a2 xc R hR w).mp e).ge)
    (fun l => ((ag xc R hR w).mp l).le),
  fun h => h.eq_or_lt.elim (fun e => ((a2 xc R hR w).mpr e.symm).le)
    (fun g => ((ag xc R hR w).mpr g).le)⟩
lemma ky {xc R:J} (hR:0 < R) (w:H):0<=((az xc R hR).symm w).re↔(w.re-xc)^2+w.im^2<=R^2:=
 ⟨fun h => h.eq_or_lt.elim (fun e => ((a2 xc R hR w).mp e.symm).le)
    (fun g => ((ah xc R hR w).mp g).le),
  fun h => h.eq_or_lt.elim (fun e => ((a2 xc R hR w).mpr e).symm.le)
    (fun l => ((ah xc R hR w).mpr l).le)⟩
lemma g8:(sqrt 2/2)^2=1/2:=by
 rw[div_pow,sq_sqrt two_pos.le];norm_num
lemma m8 (w:H):0<=(ay.symm w).re↔w.im^2<=1/2-(w.re-1/2)^2:=by
 have h:=ky (xc:=1/2) (R:=sqrt 2/2) (by positivity) w;change 0<=(ay.symm w).re↔_ at h;rw[g8] at h
 exact h.trans ⟨fun x => by linarith,fun x => by linarith⟩
lemma ka (w:H):(be.symm w).re<=0↔1/8-(w.re-1/4)^2<=w.im^2:=by
 have hr:=qca UpperHalfPlane.re (gL.apply_symm_apply w);have hi:=qca UpperHalfPlane.im (gL.apply_symm_apply w);rw[g5] at hr;rw[gn] at hi;have h:=io (xc:=1/2) (R:=sqrt 2/2) (by positivity) (gL.symm w);change (be.symm w).re<=0↔_ at h;rw[g8] at h
 exact h.trans ⟨fun x => by rw[<- hr,<- hi];nlinarith,fun x => by rw[<- hr,<- hi] at*;nlinarith⟩
lemma lx (w:H):(c2.symm w).re<=0↔1/8-(w.re-3/4)^2<=w.im^2:=by
 have hr:=qca UpperHalfPlane.re (gR.apply_symm_apply w);have hi:=qca UpperHalfPlane.im (gR.apply_symm_apply w);rw[j0] at hr;rw[j1] at hi;have h:=io (xc:=1/2) (R:=sqrt 2/2) (by positivity) (gR.symm w);change (c2.symm w).re<=0↔_ at h;rw[g8] at h
 exact h.trans ⟨fun x => by rw[<- hr,<- hi];nlinarith,fun x => by rw[<- hr,<- hi] at*;nlinarith⟩
lemma m7 {z:H} (h1:z ∉ ib) (h2:z ∉ jj) (h3:z ∉ jn) (h4:z ∉ it) (h5:z ∉ g6) (h6:z ∉ iv) (h7:z ∉ fw) (h8:z ∉ f8) (h9:z ∉ g7) (h10:z ∉ ff):∃ ε:J,0 < ε/\a8∩ball z ε=tileP∩ball z ε:=by
 have hc:∀ (t:a3) (g:H ≃ᵢ H),IsClosed (g '' t.pw):=fun t g =>
  g.toHomeomorph.isClosedEmbedding.isClosed_iff_image_isClosed.mp (kc t)
 let K:Set H:=ib∪jj∪jn∪it∪g6∪iv∪fw∪f8∪g7∪ff
 have h0:IsClosed K:=((((((((hc cs ez).union (hc co e9)).union (hc cs ec)).union
  (hc co fe)).union (hc bm dk)).union (hc bp dj)).union (hc bm ca)).union
  (hc bp dr)).union (hc bm cb) |>.union (hc bp dt)
 have hf:z ∉ K:=by rintro (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> contradiction
 obtain ⟨ε,hε,hsub⟩:=isOpen_iff.mp h0.isOpen_compl z hf
 refine ⟨ε,hε,Set.ext fun w => and_congr_left fun hw => ?_⟩
 have hg:=hsub hw
 have hh:w ∉ ib∪it∪g6∪f8∪ff:=by
  rintro ((((h|h)|h)|h)|h) <;> exact hg (by simp[K,h])
 have hj:w ∉ ar co e9∪ar cs ec∪ar bp dj∪ar bm ca∪ar bm cb:=by
  rintro ((((h|h)|h)|h)|h) <;> exact hg (by
   have:=image_mono sdiff_subset h;simp[K,jj,jn,iv,fw,g7,this])
 simp[tileP,hh,hj]
lemma e7:Continuous (fun w:H => w.re):=qcr
lemma ix:Continuous (fun w:H => w.im):=qci
lemma o4:(ad.trans (ak 1 one_pos 1)) '' a8=a8:=by
 let R:=ad.trans (ak 1 one_pos 1)
 have hR:∀ w,(R w).re=1-w.re/\(R w).im=w.im:=fun w => by
  simp only [R,trans_apply,a4,ac,reflIso_re,reflIso_im];exact ⟨by ring,by ring⟩
 have h0:∀ w ∈ a8,R w ∈ a8:=fun w h => by
  obtain ⟨hr,hi⟩:=hR w
  exact ⟨by linarith[h.2.1],by linarith[h.1],by rw[hr,hi];linarith[h.2.2.1,show (1-w.re-1/2)^2=(w.re-1/2)^2 by ring],
   fun hx => by rw[hr,hi];linarith[h.2.2.2.2 (by linarith:1/2<=w.re),show (1-w.re-1/4)^2=(w.re-3/4)^2 by ring],
   fun hx => by rw[hr,hi];linarith[h.2.2.2.1 (by linarith:w.re<=1/2),show (1-w.re-3/4)^2=(w.re-1/4)^2 by ring]⟩
 ext w;exact ⟨fun ⟨x,hx,he⟩ => he ▸ h0 x hx,fun hw => ⟨R w,h0 w hw,
  am (by rw[(hR (R w)).1,(hR w).1];ring) (by rw[(hR (R w)).2,(hR w).2])⟩⟩
lemma o9 (M₁ M₂:H ≃ᵢ H) {p a b:H} {α:J} {U:Set H} (hUo:IsOpen U) (hp:p ∈ U) (h1p:M₁ p=ptI) (h2p:M₂ p=ptI) (h1a:(M₁ a).re=0) (h1ai:1 < (M₁ a).im) (h2b:(M₂ b).re=0) (h2bi:1 < (M₂ b).im) (h1bn:(M₁ b).re < 0) (h2ap:0 < (M₂ a).re) (hα0:0 < α) (hαp:α < π) (ha:b8 a p b=α) (hiff:∀ w ∈ U,w ∈ a8↔(M₁ w).re<=0/\0<=(M₂ w).re):ao a8 p α:=by
 obtain ⟨ε,hε,hsub⟩:=isOpen_iff.mp hUo p hp
 refine iw hε h1p h2p h1a h1ai h2b h2bi h1bn h2ap hα0 hαp ha (Set.ext fun w => ?_)
 have h0:w ∈ ball ptI ε->M₁.symm w ∈ ball p ε:=fun hb => by
  rw[mem_ball,<- M₁.dist_eq,M₁.apply_symm_apply,h1p];exact hb
 simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
 exact ⟨fun ⟨⟨x,hx,he⟩,hb⟩ => by
   subst he;have xm:=h0 hb;rw[M₁.symm_apply_apply] at xm;have h:=(hiff x (hsub xm)).mp hx;exact ⟨⟨h.1,by rw[M₁.symm_apply_apply];exact h.2⟩,hb⟩,
  fun ⟨⟨h1,h2⟩,hb⟩ => ⟨⟨M₁.symm w,(hiff _ (hsub (h0 hb))).mpr ⟨by rwa[M₁.apply_symm_apply],h2⟩,
   M₁.apply_symm_apply w⟩,hb⟩⟩
lemma o5:ao a8 fc (π/4):=by
 have h1:0 < sqrt 2-1:=(by linarith[e0.1]);have h2:0 < 1/(sqrt 2-1):=one_div_pos.mpr h1;obtain ⟨p0BL,p1BL,_,_,_,_,_,_,_,_⟩:=c5;let M₁:=(ak 4 (by norm_num) 0).trans ad;let M₂:=(be.symm.trans (ak (1/(sqrt 2-1)) h2 0)).trans ad
 have h3:∀ w,(M₁ w).re<=0↔0<=w.re:=fun w => by
  simp only [M₁,trans_apply,reflIso_re,a4,add_zero];exact ⟨fun h => by linarith,fun h => by linarith⟩
 have h4:∀ w,0<=(M₂ w).re↔1/8-(w.re-1/4)^2<=w.im^2:=fun w => by
  simp only [M₂,trans_apply,reflIso_re,a4,add_zero]
  exact (Iff.intro (fun h => nonpos_of_mul_nonpos_right (by linarith) h2) (fun h => by linarith[mul_nonpos_of_nonneg_of_nonpos h2.le h]):
   0<=-(1/(sqrt 2-1)*(be.symm w).re)↔(be.symm w).re<=0).trans (ka w)
 exact o9 M₁ M₂ (U:={w | w.re < (1/2:J)/\w.im < (1/2:J)})
  ((isOpen_lt e7 qkc).inter (isOpen_lt ix qkc))
  ⟨by simp[fc],by simp[fc];norm_num⟩
  (am (by simp[M₁,fc,ptI,a4,reflIso_re]) (by simp[M₁,fc,ptI,ac,reflIso_im]))
  (by
    simp only [M₂,trans_apply,p0BL,be.symm_apply_apply]
    exact am (by simp[reflIso_re,a4,ptI]) (by simp[reflIso_im,ac,ptI];field_simp [h1.ne']))
  (by simp[M₁,ex,a4,reflIso_re]) (by simp[M₁,ex,ac,reflIso_im];norm_num)
  (by simp only [M₂,trans_apply,p1BL,be.symm_apply_apply,reflIso_re,a4,mkH_re];ring)
  (by
    simp only [M₂,trans_apply,p1BL,be.symm_apply_apply,reflIso_im,ac,mkH_im]
    rw[one_div_mul_eq_div,one_lt_div h1];linarith)
  (by simp[M₁,fr,a4,reflIso_re])
  (by
    have:=(h4 ex).mpr (by simp[ex];norm_num)
    exact lt_of_le_of_ne this fun e => by
     have h0:((az (1/2) (sqrt 2/2) (by positivity)).symm (gL.symm ex)).re=0:=by
      simp only [M₂,trans_apply,reflIso_re,a4,add_zero] at e;exact (mul_eq_zero.mp (neg_eq_zero.mp e.symm)).resolve_left h2.ne'
     have hr:=qca UpperHalfPlane.re (gL.apply_symm_apply ex);have hi:=qca UpperHalfPlane.im (gL.apply_symm_apply ex);rw[g5] at hr;rw[gn] at hi;have hc:=(a2 (1/2) (sqrt 2/2) (by positivity) (gL.symm ex)).mp h0
     rw[g8] at hc;have:ex.re=0:=rfl;have:ex.im=1/2:=rfl;nlinarith)
  (by linarith[pi_pos]) (by linarith[pi_pos]) lp
  (fun w hw => by rw[h3,h4];exact ⟨fun h => ⟨h.1,h.2.2.2.1 hw.1.le⟩,
   fun h => ⟨h.1,by linarith[hw.1],by nlinarith[hw.1,hw.2,w.im_pos],fun _ => h.2,fun g => by linarith[hw.1]⟩⟩)
lemma o6:ao a8 ex (3*π/4):=by
 have h0:0 < sqrt 2-1:=(by linarith[e0.1]);have h1:0 < 1/(sqrt 2-1):=one_div_pos.mpr h0;obtain ⟨_,_,_,_,_,_,p4T,p3T,_,_⟩:=c5;let M₁:=(ay.symm.trans (ak (1/(sqrt 2-1)) h1 0)).trans ad;let M₂:=(ak 2 (by norm_num) 0).trans lw
 have h2:∀ w,(M₁ w).re<=0↔w.im^2<=1/2-(w.re-1/2)^2:=fun w => by
  simp only [M₁,trans_apply,reflIso_re,a4,add_zero]
  exact (Iff.intro (fun h => nonneg_of_mul_nonneg_right (by linarith) h1) (fun h => by linarith[mul_nonneg h1.le h])).trans (m8 w)
 have h3:∀ w,0<=(M₂ w).re↔0<=w.re:=fun w => by
  simp only [M₂,trans_apply,(jb _).2.2.2,a4,add_zero];exact ⟨fun h => by linarith,fun h => by linarith⟩
 exact o9 M₁ M₂ (U:={w | w.re < (1/2:J)/\(1/2:J)-(1/10:J) < w.im})
  ((isOpen_lt e7 qkc).inter (isOpen_lt qkc ix))
  ⟨by simp[ex],by simp[ex]⟩
  (by
    simp only [M₁,trans_apply,p4T,ay.symm_apply_apply]
    exact am (by simp[reflIso_re,a4,ptI]) (by simp[reflIso_im,ac,ptI];field_simp [h0.ne']))
  (by
    have he:ak 2 (by norm_num) 0 ex=ptI:=am (by simp[a4,ex,ptI]) (by simp[ac,ex,ptI])
    simp only [M₂,trans_apply,he,nl])
  (by simp only [M₁,trans_apply,p3T,ay.symm_apply_apply,reflIso_re,a4,mkH_re];ring)
  (by
    simp only [M₁,trans_apply,p3T,ay.symm_apply_apply,reflIso_im,ac,mkH_im]
    rw[one_div_mul_eq_div,one_lt_div h0];linarith)
  (by simp[M₂,n2,a4,fc])
  (by simp[M₂,nw,a4,ac,fc];norm_num)
  (by
    simp only [M₁,trans_apply,reflIso_re,a4,add_zero]
    exact neg_neg_of_pos (mul_pos h1 ((ah (1/2) (sqrt 2/2) (by positivity) fc).mpr (by rw[g8];simp[fc];norm_num))))
  (by simp only [M₂,trans_apply,(jb _).2.1,a4,fo];norm_num)
  (by linarith[pi_pos]) (by linarith[pi_pos]) lq
  (fun w hw => by rw[h2,h3];exact ⟨fun h => ⟨h.2.2.1,h.1⟩,
   fun h => ⟨h.2,by linarith[hw.1],h.1,fun _ => by nlinarith[hw.2],fun g => by linarith[hw.1]⟩⟩)
lemma o7:ao a8 fr (π/2):=by
 have h0:0 < sqrt 2-1:=(by linarith[e0.1]);have h1:0 < sqrt 2+1:=(by positivity);have h2:0 < 1/(sqrt 2-1):=one_div_pos.mpr h0;have h3:0 < 1/(sqrt 2+1):=one_div_pos.mpr h1;obtain ⟨p0BL,p1BL,p1BR,p2BR,_,_,_,_,_,_⟩:=c5;let M₁:=c2.symm.trans (ak (1/(sqrt 2-1)) h2 0);let M₂:=((be.symm.trans (ak (1/(sqrt 2+1)) h3 0)).trans lw).trans ad
 have h4:∀ w,(M₁ w).re<=0↔1/8-(w.re-3/4)^2<=w.im^2:=fun w => by
  simp only [M₁,trans_apply,a4,add_zero]
  exact (Iff.intro (fun h => nonpos_of_mul_nonpos_right h h2) (fun h => mul_nonpos_of_nonneg_of_nonpos h2.le h)).trans (lx w)
 have h5:∀ w,0<=(M₂ w).re↔1/8-(w.re-1/4)^2<=w.im^2:=fun w => by
  simp only [M₂,trans_apply,reflIso_re]
  exact (Iff.intro (fun h => (jb _).2.2.1.mp (by linarith)) (fun h => by linarith[(jb _).2.2.1.mpr h])).trans
   ((Iff.intro (fun h => by rw[a4,add_zero] at h;exact nonpos_of_mul_nonpos_right h h3)
     (fun h => by rw[a4,add_zero];exact mul_nonpos_of_nonneg_of_nonpos h3.le h)).trans (ka w))
 exact o9 M₁ M₂ (p:=fr) (a:=fv) (b:=fc) (U:={w | (0:J) < w.re/\w.re < (1:J)/\w.im < (1/2:J)})
  ((isOpen_lt qkc e7).inter ((isOpen_lt e7 qkc).inter (isOpen_lt ix qkc)))
  ⟨by simp[fr],by simp[fr];norm_num,by simp[fr];norm_num⟩
  (by
    simp only [M₁,trans_apply,p1BR,c2.symm_apply_apply]
    exact am (by simp[a4,ptI]) (by simp[ac,ptI];field_simp [h0.ne']))
  (by
    simp only [M₂,trans_apply,p1BL,be.symm_apply_apply]
    have he:ak (1/(sqrt 2+1)) h3 0 (mkH 0 (sqrt 2+1) h1)=ptI:=
      am (by simp[a4,ptI]) (by simp[ac,ptI];field_simp [h1.ne'])
    rw[he,nl];exact am (by simp[reflIso_re,ptI]) (by simp[reflIso_im,ptI]))
  (by simp only [M₁,trans_apply,p2BR,c2.symm_apply_apply,a4,mkH_re];ring)
  (by
    simp only [M₁,trans_apply,p2BR,c2.symm_apply_apply,ac,mkH_im]
    rw[one_div_mul_eq_div,one_lt_div h0];linarith[e0.1])
  (by simp only [M₂,trans_apply,p0BL,be.symm_apply_apply,reflIso_re,n2,a4,mkH_re];ring)
  (by
    simp only [M₂,trans_apply,p0BL,be.symm_apply_apply,reflIso_im,nw,a4,ac,mkH_re,mkH_im]
    have h6:0 < 1/(sqrt 2+1)*(sqrt 2-1):=mul_pos h3 h0;have h7:1/(sqrt 2+1)*(sqrt 2-1) < 1:=(by rw[one_div_mul_eq_div,div_lt_one h1];linarith);simp only [mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    rw[show (1/(sqrt 2+1)*(sqrt 2-1))/(1/(sqrt 2+1)*(sqrt 2-1))^2=
      1/(1/(sqrt 2+1)*(sqrt 2-1)) by field_simp [h6.ne']]
    exact one_lt_one_div h6 h7)
  (by
    simp only [M₁,trans_apply,a4,add_zero]
    have hr:=qca UpperHalfPlane.re (gR.apply_symm_apply fc);have hi:=qca UpperHalfPlane.im (gR.apply_symm_apply fc);rw[j0] at hr;rw[j1] at hi;have h8:fc.re=0:=rfl;have h9:fc.im=1/4:=rfl
    have hf:((az (1/2) (sqrt 2/2) (by positivity)).symm (gR.symm fc)).re < 0:=
      (ag (1/2) (sqrt 2/2) (by positivity) (gR.symm fc)).mpr (by rw[g8];nlinarith)
    exact mul_neg_of_pos_of_neg h2 hf)
  (by
    simp only [M₂,trans_apply,reflIso_re]
    have hr:=qca UpperHalfPlane.re (gL.apply_symm_apply fv);have hi:=qca UpperHalfPlane.im (gL.apply_symm_apply fv);rw[g5] at hr;rw[gn] at hi;have hg:fv.re=1:=rfl;have hh:fv.im=1/4:=rfl
    have hf:((az (1/2) (sqrt 2/2) (by positivity)).symm (gL.symm fv)).re < 0:=
      (ag (1/2) (sqrt 2/2) (by positivity) (gL.symm fv)).mpr (by rw[g8];nlinarith)
    exact neg_pos.mpr ((jb _).1.mpr (by
      rw[a4,add_zero];exact mul_neg_of_pos_of_neg h3 hf)))
  (by linarith[pi_pos]) (by linarith[pi_pos]) (by rw[b6];exact mv)
  (fun w hw => by
   rw[h4,h5]
   exact ⟨fun h => ⟨by by_cases c : 1/2<=w.re;exact h.2.2.2.2 c;have:=h.2.2.2.1 (le_of_not_ge c);have:=(show (w.re-3/4)^2>=(w.re-1/4)^2 by nlinarith);linarith,
      by by_cases c : w.re<=1/2;exact h.2.2.2.1 c;have:=h.2.2.2.2 (le_of_not_ge c);have:=(show (w.re-1/4)^2>=(w.re-3/4)^2 by nlinarith);linarith⟩,
    fun h => ⟨hw.1.le,hw.2.1.le,by nlinarith[hw.1,hw.2.1,hw.2.2,w.im_pos],fun _ => h.2,fun _ => h.1⟩⟩)
lemma ly:ao tileP fc (π/4)/\ao tileP fr (π/2)/\ao tileP fv (π/4)/\ao tileP fo (3*π/4)/\ao tileP ex (3*π/4):=by
 let R:=ad.trans (ak 1 one_pos 1);have h0:=o5;have h1:=o7;have h2:=o6
 have h3:ao a8 fv (π/4):=by
  have h:=en R h0;rw[o4,show R fc=fv from am (by simp[R,fc,fv,a4]) (by simp[R,fc,fv,ac])] at h;exact h
 have h4:ao a8 fo (3*π/4):=by
  have h:=en R h2;rw[o4,show R ex=fo from am (by simp[R,ex,fo,a4]) (by simp[R,ex,fo,ac])] at h;exact h
 have h5:∀ {p:H} {α:J},ao a8 p α->
   (p ∉ ib/\p ∉ jj/\p ∉ jn/\p ∉ it/\p ∉ g6/\p ∉ iv/\p ∉ fw/\p ∉ f8/\p ∉ g7/\p ∉ ff)->
   ao tileP p α:=fun hc hno => by
  obtain ⟨ε,hε,heq⟩:=m7 hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2.1
   hno.2.2.2.2.2.1 hno.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.2
  exact i5 hε heq hc
 exact ⟨h5 h0 ⟨fun h => by linarith[(bx h).2.2.1,show fc.im=1/4 from rfl],fun h => by linarith[(cd h).2.2.1,show fc.im=1/4 from rfl],
   fun h => by linarith[(cf h).1,show fc.re=0 from rfl],fun h => by linarith[(c4 h).1,show fc.re=0 from rfl],
   fun h => by linarith[(a9 h).1,show fc.re=0 from rfl],fun h => by linarith[(ab h).1,show fc.re=0 from rfl],
   fun h => by linarith[(bu h).1,show fc.re=0 from rfl],fun h => by linarith[(bn h).1,show fc.re=0 from rfl],
   fun h => by linarith[(c3 h).1,show fc.re=0 from rfl],fun h => by linarith[(br h).1,show fc.re=0 from rfl]⟩,
  h5 h1 ⟨fun h => by linarith[(bx h).2.1,show fr.re=1/2 from rfl],fun h => by linarith[(cd h).2.1,show fr.re=1/2 from rfl],
   fun h => by linarith[(cf h).1,show fr.re=1/2 from rfl],fun h => by linarith[(c4 h).1,show fr.re=1/2 from rfl],
   fun h => by linarith[(a9 h).2.2.1,show fr.im=1/4 from rfl],fun h => by linarith[(ab h).2.2.1,show fr.im=1/4 from rfl],
   fun h => by linarith[(bu h).2.1,show fr.re=1/2 from rfl],fun h => by linarith[(bn h).2.1,show fr.re=1/2 from rfl],
   fun h => by linarith[(c3 h).1,show fr.re=1/2 from rfl],fun h => by linarith[(br h).1,show fr.re=1/2 from rfl]⟩,
  h5 h3 ⟨fun h => by linarith[(bx h).2.1,show fv.re=1 from rfl],fun h => by linarith[(cd h).2.1,show fv.re=1 from rfl],
   fun h => by linarith[(cf h).2.2.1,show fv.im=1/4 from rfl],fun h => by linarith[(c4 h).2.2.1,show fv.im=1/4 from rfl],
   fun h => by linarith[(a9 h).2.1,show fv.re=1 from rfl],fun h => by linarith[(ab h).2.1,show fv.re=1 from rfl],
   fun h => by linarith[(bu h).2.1,show fv.re=1 from rfl],fun h => by linarith[(bn h).2.1,show fv.re=1 from rfl],
   fun h => by linarith[(c3 h).2.1,show fv.re=1 from rfl],fun h => by linarith[(br h).2.1,show fv.re=1 from rfl]⟩,
  h5 h4 ⟨fun h => by linarith[(bx h).2.1,show fo.re=1 from rfl],fun h => by linarith[(cd h).2.1,show fo.re=1 from rfl],
   fun h => by linarith[(cf h).2.2.2,show fo.im=1/2 from rfl],fun h => by linarith[(c4 h).2.2.2,show fo.im=1/2 from rfl],
   fun h => by linarith[(a9 h).2.1,show fo.re=1 from rfl],fun h => by linarith[(ab h).2.1,show fo.re=1 from rfl],
   fun h => by linarith[(bu h).2.1,show fo.re=1 from rfl],fun h => by linarith[(bn h).2.1,show fo.re=1 from rfl],
   fun h => by linarith[(c3 h).2.1,show fo.re=1 from rfl],fun h => by linarith[(br h).2.1,show fo.re=1 from rfl]⟩,
  h5 h2 ⟨fun h => by linarith[(bx h).2.2.2,show ex.im=1/2 from rfl],fun h => by linarith[(cd h).2.2.2,show ex.im=1/2 from rfl],
   fun h => by linarith[(cf h).1,show ex.re=0 from rfl],fun h => by linarith[(c4 h).1,show ex.re=0 from rfl],
   fun h => by linarith[(a9 h).1,show ex.re=0 from rfl],fun h => by linarith[(ab h).1,show ex.re=0 from rfl],
   fun h => by linarith[(bu h).1,show ex.re=0 from rfl],fun h => by linarith[(bn h).1,show ex.re=0 from rfl],
   fun h => by linarith[(c3 h).1,show ex.re=0 from rfl],fun h => by linarith[(br h).1,show ex.re=0 from rfl]⟩⟩
def dh (z:H):Prop:=
 (∃ j:Fin 35,z=a5 j/\ao tileP z (a6 j))\/ao tileP z π
lemma jc {t:a3} {g:H ≃ᵢ H} {jC jB jA:Fin 35} {q:H} (hvC:a5 jC=g t.q5) (hvB:a5 jB=g t.q3) (hvA:a5 jA=g t.q2) (haC:a6 jC=3*π/2) (haB:a6 jB=t.γ) (haA:a6 jA=π+t.α) (hleg:q ∈ g '' bj t.q3 t.q5\/q ∈ g '' bj t.q3 t.q2) (hf:∀ {x},x ∈ g '' t.pw->∃ ε:J,0 < ε/\∀ w ∈ ball x ε,w ∈ tileP↔0<=(g.symm w).re\/w ∈ g '' t.pw):dh q:=by
 have h0:=hf (hleg.elim (fun h => image_mono (c1 t) h) (fun h => image_mono (bs t) h))
 rcases m5 (hleg.elim (fun h => image_mono (c1 t) h) (fun h => image_mono (bs t) h)) h0 with
  hint | hpi | ⟨he,hc⟩ | ⟨he,hb⟩ | ⟨he,ha⟩
 ·exfalso
  obtain ⟨ε₀,hε₀,h0₀⟩:=h0;obtain ⟨ε₁,hε₁,hsub⟩:=isOpen_iff.mp isOpen_interior q hint;set u:=g.symm q
  have h3:u ∈ bj t.q3 t.q5\/u ∈ bj t.q3 t.q2:=by
   rcases hleg with ⟨x,hx,he⟩ | ⟨x,hx,he⟩
   ·exact Or.inl (by dsimp only [u];rw[<- he,g.symm_apply_apply];exact hx)
   ·exact Or.inr (by dsimp only [u];rw[<- he,g.symm_apply_apply];exact hx)
  have h4:∀ {x:J},0<=x->1+x^2/4<=cosh x:=fun {x} hx => by
   have h1:=sum_le_exp_of_nonneg hx 3;simp[Finset.sum_range_succ,Nat.factorial] at h1;have h2:=add_one_le_exp (-x);rw[cosh_eq];linarith
  by_cases hre0 : u.re=0
  ·set δ:=min (min ε₀ ε₁) 1/4;have hδ:0 < δ:=by positivity
   have h5:δ < 1/2:=by dsimp[δ];linarith[qmr (min ε₀ ε₁) 1]
   have h6:∀ (p:H),dist p u < min ε₀ ε₁->p ∈ t.pw\/0<=p.re:=fun p hd => by
    have h7:dist (g p) q < min ε₀ ε₁:=by
     rw[show q=g u by simp[u],g.dist_eq];exact hd
    have h8:=interior_subset (hsub (lt_of_lt_of_le h7 (qmr _ _)));have h9:=(h0₀ (g p) (lt_of_lt_of_le h7 (qml _ _))).mp h8;rw[g.symm_apply_apply] at h9
    exact h9.symm.imp (fun ⟨w,hw,hwp⟩ => g.injective hwp ▸ hw) id
   rcases h3 with hBC | hBA
   ·have hg:=fl t hBC hre0
    set p:=mkH (-δ) (1 - δ) (by linarith)
    have hd:dist p u < min ε₀ ε₁:=by
     rw[hg]
     have hh:cosh (dist p t.q5)=1+2*δ^2/(2*(1 - δ)):=by
      rw[an];simp[p,a3.q5];field_simp [(show 0 < 1 - δ by linarith).ne'];ring
     have hj:=cosh_lt_cosh.mp (by
      have h1:=h4 (lt_min hε₀ hε₁).le
      have:2*δ^2/(2*(1 - δ)) < (min ε₀ ε₁)^2/4:=by
       rw[div_lt_div_iff₀ (by linarith) (by norm_num)];dsimp[δ];have hk:=qml (min ε₀ ε₁) 1;have hl:=qmr (min ε₀ ε₁) 1;have hm:0 < min (min ε₀ ε₁) 1:=lt_min (lt_min hε₀ hε₁) one_pos;nlinarith[sq_nonneg (min ε₀ ε₁),sq_nonneg (min (min ε₀ ε₁) 1)]
      linarith:cosh (dist p t.q5) < cosh (min ε₀ ε₁))
     rwa[abs_of_nonneg dist_nonneg,abs_of_pos (lt_min hε₀ hε₁)] at hj
    rcases h6 p hd with ht | hr
    ·have:=(io one_pos p).mp ((t.pj p).mp ht).2.1
     simp[p] at this;nlinarith
    ·simp[p] at hr;linarith
   ·have hn:=el t hBA hre0
    set p:=mkH (-δ) (t.eB+δ) (by linarith[t.p8])
    have hd:dist p u < min ε₀ ε₁:=by
     rw[hn]
     have hh:cosh (dist p t.q2)=1+2*δ^2/(2*(t.eB+δ)*t.eB):=by
      rw[an];simp[p,a3.q2];field_simp [t.p8.ne',(show 0 < t.eB+δ by linarith[t.p8]).ne'];ring
     have hj:=cosh_lt_cosh.mp (by
      have h1:=h4 (lt_min hε₀ hε₁).le
      have:2*δ^2/(2*(t.eB+δ)*t.eB) < (min ε₀ ε₁)^2/4:=by
       rw[div_lt_div_iff₀ (by positivity [t.p8]) (by norm_num)];dsimp[δ];have hk:=qml (min ε₀ ε₁) 1;have hm:0 < min (min ε₀ ε₁) 1:=lt_min (lt_min hε₀ hε₁) one_pos;have ho:min (min ε₀ ε₁) 1^2<=min ε₀ ε₁^2:=(by nlinarith);have j5:2 < 2*(t.eB+min (min ε₀ ε₁) 1/4)*t.eB:=(by nlinarith[t.pm]);have u0:0 < min ε₀ ε₁^2:=sq_pos_of_pos (lt_min hε₀ hε₁);nlinarith
      linarith:cosh (dist p t.q2) < cosh (min ε₀ ε₁))
     rwa[abs_of_nonneg dist_nonneg,abs_of_pos (lt_min hε₀ hε₁)] at hj
    rcases h6 p hd with ht | hr
    ·have:=(ky t.ot p).mp ((t.pj p).mp ht).2.2
     simp[p] at this;nlinarith[t.q8,t.p8,t.ou]
    ·simp[p] at hr;linarith
  ·have hj:=lt_of_le_of_ne ((t.pj u).mp (h3.elim (fun h => c1 t h) (fun h => bs t h))).1 hre0
   obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp (isOpen_lt e7 qkc) u hj
   refine (bz t (interior_maximal (fun w hw => ?_)
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.inter Metric.isOpen_ball))
    ⟨Metric.mem_ball_self hε₀,Metric.mem_ball_self hε₁,Metric.mem_ball_self hε₂⟩)).2 h3
   have u1:∀ {r:J},w ∈ ball u r->g w ∈ ball q r:=fun h => by
    rw[mem_ball,show q=g u by simp[u],g.dist_eq];exact mem_ball.mp h
   have hr:=(h0₀ (g w) (u1 hw.1)).mp (interior_subset (hsub (u1 hw.2.1)));rw[g.symm_apply_apply] at hr;obtain ⟨x,hx,hxw⟩:=hr.resolve_left (not_le_of_gt (hsub2 hw.2.2));exact g.injective hxw ▸ hx
 ·exact Or.inr hpi
 ·exact Or.inl ⟨jC,he.trans hvC.symm,haC ▸ hc⟩
 ·exact Or.inl ⟨jB,he.trans hvB.symm,haB ▸ hb⟩
 ·exact Or.inl ⟨jA,he.trans hvA.symm,haA ▸ ha⟩
lemma jd {t:a3} {g:H ≃ᵢ H} {jC jB jA:Fin 35} {q:H} (hvC:a5 jC=g t.q5) (hvB:a5 jB=g t.q3) (hvA:a5 jA=g t.q2) (haC:a6 jC=π/2) (haB:a6 jB=2*π - t.γ) (haA:a6 jA=π - t.α) (hleg:q ∈ g '' bj t.q3 t.q5\/q ∈ g '' bj t.q3 t.q2) (hf:∀ {x},x ∈ g '' t.pw->∃ ε:J,0 < ε/\∀ w ∈ ball x ε,w ∈ tileP↔(g.symm w).re<=0/\w ∉ ar t g):dh q:=by
 have h0:g.symm q ∈ bj t.q3 t.q5\/g.symm q ∈ bj t.q3 t.q2:=by
  rcases hleg with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;> [left;right] <;> rwa[g.symm_apply_apply]
 rcases m6 h0 (hf (hleg.elim (fun h => image_mono (c1 t) h) (fun h => image_mono (bs t) h))) with
  ⟨he,hc⟩ | ⟨he,ha⟩ | ⟨he,hb,_⟩ | hpi
 ·exact Or.inl ⟨jC,he.trans hvC.symm,haC ▸ hc⟩
 ·exact Or.inl ⟨jA,he.trans hvA.symm,haA ▸ ha⟩
 ·exact Or.inl ⟨jB,he.trans hvB.symm,haB ▸ hb⟩
 ·exact Or.inr hpi
lemma je {z:H} (M:H ≃ᵢ H) {U:Set H} (hUo:IsOpen U) (hzU:z ∈ U) (hMz:M z=ptI) (hbp:∀ w ∈ U,w ∈ a8↔(M w).re<=0) (hno:z ∉ ib/\z ∉ jj/\z ∉ jn/\z ∉ it/\z ∉ g6/\z ∉ iv/\z ∉ fw/\z ∉ f8/\z ∉ g7/\z ∉ ff):ao tileP z π:=by
 obtain ⟨ε₀,hε₀,hloc0⟩:=m7 hno.1 hno.2.1 hno.2.2.1 hno.2.2.2.1 hno.2.2.2.2.1
  hno.2.2.2.2.2.1 hno.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.1 hno.2.2.2.2.2.2.2.2.2
 obtain ⟨ε₁,hε₁,hsubU⟩:=isOpen_iff.mp hUo z hzU;set ε:=min ε₀ ε₁
 exact d0 (M:=M) (lt_min hε₀ hε₁) hMz (Set.ext fun w => by
  have h0:w ∈ ball ptI ε->M.symm w ∈ ball z ε:=fun hb => by
   rw[mem_ball,<- M.dist_eq,M.apply_symm_apply,hMz];exact hb
  simp only [mem_inter_iff,mem_image,mem_ofPred_eq]
  exact ⟨fun ⟨⟨x,hx,he⟩,hb⟩ => by
    subst he;have xm:=h0 hb;rw[M.symm_apply_apply] at xm
    exact ⟨(hbp x (hsubU (ball_subset_ball (qmr _ _) xm))).mp
      ((Set.ext_iff.mp hloc0 x).mpr ⟨hx,ball_subset_ball (qml _ _) xm⟩).1,hb⟩,
   fun ⟨hr,hb⟩ => ⟨⟨M.symm w,((Set.ext_iff.mp hloc0 _).mp
    ⟨(hbp _ (hsubU (ball_subset_ball (qmr _ _) (h0 hb)))).mpr (by rwa[M.apply_symm_apply]),
     ball_subset_ball (qml _ _) (h0 hb)⟩).1,M.apply_symm_apply w⟩,hb⟩⟩)
lemma ik {E m:H ≃ᵢ H} {s:J} (hs:0 < s) (t:a3) {z:H} (hm:(∀ x,m x=E (ak s hs 0 x))\/(∀ x,m x=E (ad (ak s hs 0 x)))) (hr0:(E.symm z).re=0) (hw:(E.symm z).im < s\/s*t.eB < (E.symm z).im):z ∉ m '' t.pw:=
 fun ⟨u,hu,hzu⟩ => by
  have hr:u.re=0:=by
   have h0:(E.symm z).re=0:=hr0;rw[<- hzu] at h0
   rcases hm with h | h <;> rw[h,E.symm_apply_apply] at h0 <;> simp[reflIso_re,a4] at h0 <;>
    exact h0.resolve_left hs.ne'
  have hi:(E.symm z).im=s*u.im:=by
   rw[<- hzu];rcases hm with h | h <;> rw[h,E.symm_apply_apply] <;> simp[reflIso_im,ac]
  have h1:=(io one_pos u).mp ((t.pj u).mp hu).2.1;rw[hr] at h1;have h2:1<=u.im:=(by nlinarith[u.im_pos]);have h3:u.im<=t.eB:=(t.px hu).2.2.2
  rcases hw with h | h <;> nlinarith
lemma oh {z:H} (hx:z.re=0) (hy:1/4 < z.im/\z.im < 5/16\/(5/16)*cs.eB < z.im/\z.im < 3/8\/(3/8)*co.eB < z.im/\z.im < 1/2):ao tileP z π:=by
 have h0:=eh;have h1:=e8;have hp:=one_div_pos.mpr z.im_pos;let M:=(ak (1/z.im) hp 0).trans ad
 have h2:∀ c xc:J,Continuous (fun w:H => c-(w.re-xc)^2):=fun c xc => qkc.sub ((e7.sub qkc).pow 2)
 have h3:Continuous (fun w:H => w.im^2):=ix.pow 2
 exact je M
  (U:={w | w.re < (1/4:J)}∩({w | 1/8-(w.re-1/4)^2 < w.im^2}∩({w | 1/8-(w.re-3/4)^2 < w.im^2}∩{w | w.im^2 < 1/2-(w.re-1/2)^2})))
  ((isOpen_lt e7 qkc).inter
    ((isOpen_lt (h2 (1/8) (1/4)) h3).inter
      ((isOpen_lt (h2 (1/8) (3/4)) h3).inter (isOpen_lt h3 (h2 (1/2) (1/2))))))
  ⟨show z.re < 1/4 by linarith,
   show 1/8-(z.re-1/4)^2 < z.im^2 by
      have:1/4 < z.im:=by rcases hy with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> linarith[cs.pm,co.pm]
      rw[hx];nlinarith,
   show 1/8-(z.re-3/4)^2 < z.im^2 by
      have:1/4 < z.im:=by rcases hy with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> linarith[cs.pm,co.pm]
      rw[hx];nlinarith,
   show z.im^2 < 1/2-(z.re-1/2)^2 by
      have:1/4 < z.im:=by rcases hy with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> linarith[cs.pm,co.pm]
      have:z.im < 1/2:=by rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> linarith
      rw[hx];nlinarith⟩
  (am (by simp[M,reflIso_re,a4,hx,ptI]) (by simp[M,reflIso_im,ac,ptI];field_simp [z.im_pos.ne']))
  (fun w hw => by
    have hm:(M w).re<=0↔0<=w.re:=by
      simp only [M,trans_apply,reflIso_re,a4,add_zero]
      exact Iff.intro (fun h => nonneg_of_mul_nonneg_right (by linarith) hp) (fun h => by linarith[mul_nonneg hp.le h])
    have h4:w.re < 1/4:=hw.1;have h5:1/8-(w.re-1/4)^2 < w.im^2:=hw.2.1;have h6:1/8-(w.re-3/4)^2 < w.im^2:=hw.2.2.1;have h7:w.im^2 < 1/2-(w.re-1/2)^2:=hw.2.2.2
    rw[hm];exact ⟨fun h => h.1,fun h => ⟨h,by linarith,h7.le,fun _ => h5.le,fun _ => h6.le⟩⟩)
  ⟨ik (E:=qir H) (by norm_num) cs (Or.inl fun _ => rfl) hx
     (by
       rcases hy with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩
       ·exact Or.inl (by change z.im < _;exact h)
       ·exact Or.inr (by change _ < z.im;exact h)
       ·exact Or.inr (by change _ < z.im;linarith[h0.2.2,co.pm])),
   ik (E:=qir H) (by norm_num) co (Or.inr fun _ => rfl) hx
     (by
       rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩
       ·exact Or.inl (by change z.im < _;linarith)
       ·exact Or.inl (by change z.im < _;exact h)
       ·exact Or.inr (by change _ < z.im;exact h)),
   fun h => by linarith[(cf h).1],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).1],fun h => by linarith[(ab h).1],
   fun h => by linarith[(bu h).1],fun h => by linarith[(bn h).1],
   fun h => by linarith[(c3 h).1],fun h => by linarith[(br h).1]⟩
lemma oi {z:H} (hx:z.re=1) (hy:1/4 < z.im/\z.im < 5/16\/(5/16)*cs.eB < z.im/\z.im < 3/8\/(3/8)*co.eB < z.im/\z.im < 1/2):ao tileP z π:=by
 have h0:=eh;have h1:=e8;have hp:=one_div_pos.mpr z.im_pos
 have h2:(aw.symm z).re=0/\(aw.symm z).im=z.im:=by
  have hr:=qca UpperHalfPlane.re (aw.apply_symm_apply z);have hi:=qca UpperHalfPlane.im (aw.apply_symm_apply z);rw[dw] at hr;rw[em] at hi;exact ⟨by linarith,hi⟩
 let M:=aw.symm.trans (ak (1/z.im) hp 0)
 have h3:∀ c xc:J,Continuous (fun w:H => c-(w.re-xc)^2):=fun c xc => qkc.sub ((e7.sub qkc).pow 2)
 have h4:Continuous (fun w:H => w.im^2):=ix.pow 2
 exact je M
  (U:={w | (3/4:J) < w.re}∩({w | 1/8-(w.re-1/4)^2 < w.im^2}∩({w | 1/8-(w.re-3/4)^2 < w.im^2}∩{w | w.im^2 < 1/2-(w.re-1/2)^2})))
  ((isOpen_lt qkc e7).inter
    ((isOpen_lt (h3 (1/8) (1/4)) h4).inter
     ((isOpen_lt (h3 (1/8) (3/4)) h4).inter (isOpen_lt h4 (h3 (1/2) (1/2))))))
  ⟨show 3/4 < z.re by linarith,
   show 1/8-(z.re-1/4)^2 < z.im^2 by
     have:1/4 < z.im:=by rcases hy with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> linarith[cs.pm,co.pm]
     rw[hx];nlinarith,
   show 1/8-(z.re-3/4)^2 < z.im^2 by
     have:1/4 < z.im:=by rcases hy with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> linarith[cs.pm,co.pm]
     rw[hx];nlinarith,
   show z.im^2 < 1/2-(z.re-1/2)^2 by
     have:1/4 < z.im:=by rcases hy with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> linarith[cs.pm,co.pm]
     have:z.im < 1/2:=by rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> linarith
     rw[hx];nlinarith⟩
  (am (by simp[M,a4,h2.1,ptI]) (by simp[M,ac,h2.2,ptI];field_simp [z.im_pos.ne']))
  (fun w hw => by
    have hr:=qca UpperHalfPlane.re (aw.apply_symm_apply w);rw[dw] at hr
    have hm:(M w).re<=0↔w.re<=1:=by
     simp only [M,trans_apply,a4,add_zero]
     exact Iff.intro (fun h => by linarith[nonpos_of_mul_nonpos_right h hp]) (fun h => mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith))
    have h5:3/4 < w.re:=hw.1;have h6:1/8-(w.re-1/4)^2 < w.im^2:=hw.2.1;have h7:1/8-(w.re-3/4)^2 < w.im^2:=hw.2.2.1;have h8:w.im^2 < 1/2-(w.re-1/2)^2:=hw.2.2.2
    rw[hm];exact ⟨fun h => h.2.1,fun h => ⟨by linarith,h,h8.le,fun _ => h6.le,fun _ => h7.le⟩⟩)
  ⟨fun h => by linarith[(bx h).2.1],fun h => by linarith[(cd h).2.1],
   ik (E:=aw) (by norm_num) cs (Or.inl fun _ => rfl) h2.1 (by rw[h2.2];rcases hy with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩ <;> [left;right;right] <;> linarith[h0.2.2,co.pm]),
   ik (E:=aw) (by norm_num) co (Or.inr fun _ => rfl) h2.1 (by rw[h2.2];rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩ <;> [left;left;right] <;> linarith[h0.2.2]),
   fun h => by linarith[(a9 h).2.1],fun h => by linarith[(ab h).2.1],
   fun h => by linarith[(bu h).2.1],fun h => by linarith[(bn h).2.1],
   fun h => by linarith[(c3 h).2.1],fun h => by linarith[(br h).2.1]⟩
lemma oj {z:H} (hr0:(ay.symm z).re=0) (hy:sqrt 2-1 < (ay.symm z).im/\(ay.symm z).im < 2/3\/(2/3)*bm.eB < (ay.symm z).im/\(ay.symm z).im < 3/2\/(3/2)*bp.eB < (ay.symm z).im/\(ay.symm z).im < sqrt 2+1):ao tileP z π:=by
 have h0:=d6;have h1:=cw;have h2:=e0
 have h3:sqrt 2-1 < (ay.symm z).im:=by rcases hy with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> linarith[bm.pm,bp.pm]
 have h4:(ay.symm z).im < sqrt 2+1:=by rcases hy with ⟨_,b⟩|⟨_,b⟩|⟨_,b⟩ <;> linarith[h0.2.2,h1.2.2]
 have h5:=(aq ay (by linarith[h2.1]) (by positivity) (by linarith[h2.1]) z).mpr ⟨hr0,h3.le,h4.le⟩;obtain ⟨hc,x1,x2,y1⟩:=ij _ _ (by linarith[h2.1]) le_rfl le_rfl h5
 have h6:0 < z.re:=lt_of_le_of_ne x1 fun e => by
  have he:z=ex:=am e.symm (by simp[ex];nlinarith[z.im_pos]);rw[he,c5.2.2.2.2.2.2.1,ay.symm_apply_apply] at h3;simp at h3
 have h7:z.re < 1:=lt_of_le_of_ne x2 fun e => by
  have he:z=fo:=am e (by simp[fo];nlinarith[z.im_pos]);rw[he,c5.2.2.2.2.2.2.2.1,ay.symm_apply_apply] at h4;simp at h4
 have h8:1/2 < z.im:=(by nlinarith[z.im_pos]);have hp:=one_div_pos.mpr (ay.symm z).im_pos;let M:=(ay.symm.trans (ak (1/(ay.symm z).im) hp 0)).trans ad
 exact je M (U:={w | (0:J) < w.re/\w.re < (1:J)/\(1/2:J) < w.im})
  ((isOpen_lt qkc e7).inter ((isOpen_lt e7 qkc).inter (isOpen_lt qkc ix)))
  ⟨h6,h7,h8⟩
  (am (by simp[M,reflIso_re,a4,hr0,ptI]) (by simp[M,reflIso_im,ac,ptI];field_simp [(ay.symm z).im_pos.ne']))
  (fun w hw => by
    have hm:(M w).re<=0↔w.im^2<=1/2-(w.re-1/2)^2:=by
     simp only [M,trans_apply,reflIso_re,a4,add_zero]
     exact (Iff.intro (fun h => nonneg_of_mul_nonneg_right (by linarith) hp) (fun h => by linarith[mul_nonneg hp.le h])).trans (m8 w)
    rw[hm];exact ⟨fun h => h.2.2.1,fun h => ⟨hw.1.le,hw.2.1.le,h,fun _ => by nlinarith[hw.2.2],fun _ => by nlinarith[hw.2.2]⟩⟩)
  ⟨fun h => by linarith[(bx h).2.2.2],fun h => by linarith[(cd h).2.2.2],
   fun h => by linarith[(cf h).2.2.2],fun h => by linarith[(c4 h).2.2.2],
   ik (E:=ay) (by norm_num) bm (Or.inl fun _ => rfl) hr0 (by rcases hy with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩ <;> [left;right;right] <;> linarith[h0.2.2,bp.pm]),
   ik (E:=ay) (by norm_num) bp (Or.inr fun _ => rfl) hr0 (by rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩ <;> [left;left;right] <;> linarith[h0.2.2]),
   fun h => by linarith[(bu h).2.2.2],fun h => by linarith[(bn h).2.2.2],
   fun h => by linarith[(c3 h).2.2.2],fun h => by linarith[(br h).2.2.2]⟩
lemma oa {z:H} (hr0:(be.symm z).re=0) (hy:sqrt 2-1 < (be.symm z).im/\(be.symm z).im < 2/3\/(2/3)*bm.eB < (be.symm z).im/\(be.symm z).im < 3/2\/(3/2)*bp.eB < (be.symm z).im/\(be.symm z).im < sqrt 2+1):ao tileP z π:=by
 have h0:=d6;have h1:=cw;have h2:=e0
 have h3:sqrt 2-1 < (be.symm z).im:=by rcases hy with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> linarith[bm.pm,bp.pm]
 have h4:(be.symm z).im < sqrt 2+1:=by rcases hy with ⟨_,b⟩|⟨_,b⟩|⟨_,b⟩ <;> linarith[h0.2.2,h1.2.2]
 have h5:=(aq be (by linarith[h2.1]) (by positivity) (by linarith[h2.1]) z).mpr ⟨hr0,h3.le,h4.le⟩;obtain ⟨hc,x1,x2,_,y2⟩:=f6 _ _ (by linarith[h2.1]) le_rfl le_rfl h5
 have h6:0 < z.re:=lt_of_le_of_ne x1 fun e => by
  have he:z=fc:=am e.symm (by simp[fc];nlinarith[z.im_pos]);rw[he,c5.1,be.symm_apply_apply] at h3;simp at h3
 have h7:z.re < 1/2:=lt_of_le_of_ne x2 fun e => by
  have he:z=fr:=am e (by simp[fr];nlinarith[z.im_pos]);rw[he,c5.2.1,be.symm_apply_apply] at h4;simp at h4
 have hp:=one_div_pos.mpr (be.symm z).im_pos;let M:=be.symm.trans (ak (1/(be.symm z).im) hp 0)
 exact je M (U:={w | (0:J) < w.re/\w.re < (1/2:J)/\w.im < (1/2:J)})
  ((isOpen_lt qkc e7).inter ((isOpen_lt e7 qkc).inter (isOpen_lt ix qkc)))
  ⟨h6,h7,by linarith⟩
  (am (by simp[M,a4,hr0,ptI]) (by simp[M,ac,ptI];field_simp [(be.symm z).im_pos.ne']))
  (fun w hw => by
    have hm:(M w).re<=0↔1/8-(w.re-1/4)^2<=w.im^2:=by
     simp only [M,trans_apply,a4,add_zero]
     exact (Iff.intro (fun h => nonpos_of_mul_nonpos_right h hp) (fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h)).trans (ka w)
    rw[hm];exact ⟨fun h => h.2.2.2.1 hw.2.1.le,fun h => ⟨hw.1.le,by linarith[hw.2.1],by nlinarith[hw.1,hw.2.1,hw.2.2,w.im_pos],fun _ => h,fun hx => by linarith[hw.2.1]⟩⟩)
  ⟨fun h => by linarith[(bx h).2.1],
   fun h => by have:=cd h;nlinarith[z.im_pos],
   fun h => by linarith[(cf h).1],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).2.2.1],fun h => by linarith[(ab h).1],
   ik (E:=be) (by norm_num) bm (Or.inl fun _ => rfl) hr0 (by rcases hy with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩ <;> [left;right;right] <;> linarith[h0.2.2,bp.pm]),
   ik (E:=be) (by norm_num) bp (Or.inr fun _ => rfl) hr0 (by rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩ <;> [left;left;right] <;> linarith[h0.2.2]),
   fun h => by linarith[(c3 h).1],fun h => by linarith[(br h).1]⟩
lemma oc {z:H} (hr0:(c2.symm z).re=0) (hy:sqrt 2-1 < (c2.symm z).im/\(c2.symm z).im < 2/3\/(2/3)*bm.eB < (c2.symm z).im/\(c2.symm z).im < 3/2\/(3/2)*bp.eB < (c2.symm z).im/\(c2.symm z).im < sqrt 2+1):ao tileP z π:=by
 have h0:=d6;have h1:=cw;have h2:=e0
 have h3:sqrt 2-1 < (c2.symm z).im:=by rcases hy with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩ <;> linarith[bm.pm,bp.pm]
 have h4:(c2.symm z).im < sqrt 2+1:=by rcases hy with ⟨_,b⟩|⟨_,b⟩|⟨_,b⟩ <;> linarith[h0.2.2,h1.2.2]
 have h5:=(aq c2 (by linarith[h2.1]) (by positivity) (by linarith[h2.1]) z).mpr ⟨hr0,h3.le,h4.le⟩;obtain ⟨hc,x1,x2,_,y2⟩:=gu _ _ (by linarith[h2.1]) le_rfl le_rfl h5
 have h6:1/2 < z.re:=lt_of_le_of_ne x1 fun e => by
  have he:z=fr:=am e.symm (by simp[fr];nlinarith[z.im_pos]);rw[he,c5.2.2.1,c2.symm_apply_apply] at h3;simp at h3
 have h7:z.re < 1:=lt_of_le_of_ne x2 fun e => by
  have he:z=fv:=am e (by simp[fv];nlinarith[z.im_pos]);rw[he,c5.2.2.2.1,c2.symm_apply_apply] at h4;simp at h4
 have hp:=one_div_pos.mpr (c2.symm z).im_pos;let M:=c2.symm.trans (ak (1/(c2.symm z).im) hp 0)
 exact je M (U:={w | (1/2:J) < w.re/\w.re < (1:J)/\w.im < (1/2:J)})
  ((isOpen_lt qkc e7).inter ((isOpen_lt e7 qkc).inter (isOpen_lt ix qkc)))
  ⟨h6,h7,by linarith⟩
  (am (by simp[M,a4,hr0,ptI]) (by simp[M,ac,ptI];field_simp [(c2.symm z).im_pos.ne']))
  (fun w hw => by
    have hm:(M w).re<=0↔1/8-(w.re-3/4)^2<=w.im^2:=by
     simp only [M,trans_apply,a4,add_zero]
     exact (Iff.intro (fun h => nonpos_of_mul_nonpos_right h hp) (fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h)).trans (lx w)
    rw[hm];exact ⟨fun h => h.2.2.2.2 hw.1.le,fun h => ⟨by linarith[hw.1],hw.2.1.le,by nlinarith[hw.1,hw.2.1,hw.2.2,w.im_pos],fun hx => by linarith[hw.1],fun _ => h⟩⟩)
  ⟨fun h => by linarith[(bx h).2.1],fun h => by linarith[(cd h).2.1],
   fun h => by have:=cf h;nlinarith[z.im_pos],fun h => by linarith[(c4 h).1],
   fun h => by linarith[(a9 h).2.1],fun h => by linarith[(ab h).2.2.1],
   fun h => by linarith[(bu h).2.1],fun h => by linarith[(bn h).2.1],
   ik (E:=c2) (by norm_num) bm (Or.inl fun _ => rfl) hr0 (by rcases hy with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩ <;> [left;right;right] <;> linarith[h0.2.2,bp.pm]),
   ik (E:=c2) (by norm_num) bp (Or.inr fun _ => rfl) hr0 (by rcases hy with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩ <;> [left;left;right] <;> linarith[h0.2.2])⟩
lemma mn {E m1 m2:H ≃ᵢ H} {s1 s2 y0 y5:J} {t1 t2:a3} (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (h01:y0 < s1) (h12:s1*t1.eB < s2) (h25:s2*t2.eB < y5) (hm1:(∀ x,m1 x=E (ak s1 hs1 0 x))\/(∀ x,m1 x=E (ad (ak s1 hs1 0 x)))) (hm2:(∀ x,m2 x=E (ak s2 hs2 0 x))\/(∀ x,m2 x=E (ad (ak s2 hs2 0 x)))) (hC1:dh (m1 t1.q5)) (hA1:dh (m1 t1.q2)) (hC2:dh (m2 t2.q5)) (hA2:dh (m2 t2.q2)) (h0:dh (E (mkH 0 y0 hy0))) (h5:dh (E (mkH 0 y5 hy5))) (hopen:∀ z:H,(E.symm z).re=0->(y0 < (E.symm z).im/\(E.symm z).im < s1\/s1*t1.eB < (E.symm z).im/\(E.symm z).im < s2\/s2*t2.eB < (E.symm z).im/\(E.symm z).im < y5)->ao tileP z π) {k:Fin 7} (hk:k.val=0\/k.val=3\/k.val=6) {z:H} (hz:z ∈ ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 k):dh z:=by
 have h1:∀ {a:J} (ha:0 < a),(E.symm z).re=0->(E.symm z).im=a->z=E (mkH 0 a ha):=
  fun ha hr hi => (E.apply_symm_apply z).symm.trans (qca E (am hr hi))
 rcases hk with h|h|h <;> simp only [ap,h,↓reduceIte,Nat.reduceEqDiff] at hz
 ·obtain ⟨hr,a,b⟩:=(aq E hy0 hs1 h01.le z).mp hz
  rcases a.eq_or_lt with e|g;· rw[h1 hy0 hr e.symm];exact h0
  rcases b.eq_or_lt with e|l;· rw[h1 hs1 hr e,<- bh E m1 s1 hs1 t1 hm1];exact hC1
  exact Or.inr (hopen z hr (Or.inl ⟨g,l⟩))
 ·obtain ⟨hr,a,b⟩:=(aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mp hz
  rcases a.eq_or_lt with e|g;· rw[h1 (mul_pos hs1 t1.p8) hr e.symm,<- bi E m1 s1 hs1 t1 hm1];exact hA1
  rcases b.eq_or_lt with e|l;· rw[h1 hs2 hr e,<- bh E m2 s2 hs2 t2 hm2];exact hC2
  exact Or.inr (hopen z hr (Or.inr (Or.inl ⟨g,l⟩)))
 ·obtain ⟨hr,a,b⟩:=(aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mp hz
  rcases a.eq_or_lt with e|g;· rw[h1 (mul_pos hs2 t2.p8) hr e.symm,<- bi E m2 s2 hs2 t2 hm2];exact hA2
  rcases b.eq_or_lt with e|l;· rw[h1 hy5 hr e];exact h5
  exact Or.inr (hopen z hr (Or.inr (Or.inr ⟨g,l⟩)))
lemma jf {E m1 m2:H ≃ᵢ H} {s1 s2 y0 y5:J} {t1 t2:a3} (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (h01:y0 < s1) (h12:s1*t1.eB < s2) (h25:s2*t2.eB < y5) (hm1:(∀ x,m1 x=E (ak s1 hs1 0 x))\/(∀ x,m1 x=E (ad (ak s1 hs1 0 x)))) (hm2:(∀ x,m2 x=E (ak s2 hs2 0 x))\/(∀ x,m2 x=E (ad (ak s2 hs2 0 x)))) (h1:∀ {q},q ∈ m1 '' bj t1.q3 t1.q5\/q ∈ m1 '' bj t1.q3 t1.q2->dh q) (h2:∀ {q},q ∈ m2 '' bj t2.q3 t2.q5\/q ∈ m2 '' bj t2.q3 t2.q2->dh q) (h0:dh (E (mkH 0 y0 hy0))) (h5:dh (E (mkH 0 y5 hy5))) (hopen:∀ z:H,(E.symm z).re=0->(y0 < (E.symm z).im/\(E.symm z).im < s1\/s1*t1.eB < (E.symm z).im/\(E.symm z).im < s2\/s2*t2.eB < (E.symm z).im/\(E.symm z).im < y5)->ao tileP z π) {k:Fin 7} {z:H} (hz:z ∈ ap E m1 m2 t1 t2 s1 s2 y0 y5 hs1 hs2 hy0 hy5 k):dh z:=by
 have hm:k.val=1\/k.val=2\/k.val=4\/k.val=5\/k.val=0\/k.val=3\/k.val=6:=by omega
 rcases hm with h|h|h|h|hk
 ·simp only [ap,h,↓reduceIte,Nat.reduceEqDiff] at hz;exact h1 (Or.inl hz)
 ·simp only [ap,h,↓reduceIte,Nat.reduceEqDiff] at hz;exact h1 (Or.inr hz)
 ·simp only [ap,h,↓reduceIte,Nat.reduceEqDiff] at hz;exact h2 (Or.inl hz)
 ·simp only [ap,h,↓reduceIte,Nat.reduceEqDiff] at hz;exact h2 (Or.inr hz)
 ·
  exact mn hs1 hs2 hy0 hy5 h01 h12 h25 hm1 hm2
   (h1 (Or.inl ⟨t1.q5,by simp[bj],rfl⟩))
   (h1 (Or.inr ⟨t1.q2,by simp[bj],rfl⟩))
   (h2 (Or.inl ⟨t2.q5,by simp[bj],rfl⟩))
   (h2 (Or.inr ⟨t2.q2,by simp[bj],rfl⟩))
   h0 h5 hopen hk hz
lemma nb (i:Fin 35) {z:H} (hz:z ∈ ai i):(i.val < 7/\∃ k:Fin 7,z ∈ gr k)\/(7<=i.val/\i.val < 14/\∃ k:Fin 7,z ∈ gs k)\/(14<=i.val/\i.val < 21/\∃ k:Fin 7,z ∈ j7 k)\/(21<=i.val/\i.val < 28/\∃ k:Fin 7,z ∈ j8 k)\/(28<=i.val/\∃ k:Fin 7,z ∈ j9 k):=by
 obtain ⟨p0BL,p1BL,p1BR,p2BR,p2R,p3R,p4T,p3T,p0L,p4L⟩:=c5
 have cBL1:=bh be ca (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have aBL1:=bi be ca (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have cBL2:=bh be dr (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have aBL2:=bi be dr (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have cBR1:=bh c2 cb (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have aBR1:=bi c2 cb (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have cBR2:=bh c2 dt (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have aBR2:=bi c2 dt (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have cR1:=bh aw ec (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have aR1:=bi aw ec (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have cR2:=bh aw fe (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have aR2:=bi aw fe (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have cT1:=bh ay dk (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have aT1:=bi ay dk (2/3) (by norm_num) bm (Or.inl fun _ => rfl)
 have cT2:=bh ay dj (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have aT2:=bi ay dj (3/2) (by norm_num) bp (Or.inr fun _ => rfl)
 have cL1:=bh (qir H) ez (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have aL1:=bi (qir H) ez (5/16) (by norm_num) cs (Or.inl fun _ => rfl)
 have cL2:=bh (qir H) e9 (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 have aL2:=bi (qir H) e9 (3/8) (by norm_num) co (Or.inr fun _ => rfl)
 by_cases hi0 : i.val < 7
 ·left;refine ⟨hi0,⟨i.val,hi0⟩,?_⟩
  have hv:i.val=0\/i.val=1\/i.val=2\/i.val=3\/i.val=4\/i.val=5\/i.val=6:=by omega
  rcases hv with h|h|h|h|h|h|h
  ·have hi:i=⟨0,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,p0BL,cBL1,aj] at hz ⊢;exact hz
  ·have hi:i=⟨1,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;rwa[bb] at hz
  ·have hi:i=⟨2,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;exact hz
  ·have hi:i=⟨3,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aBL1,cBL2,aj] at hz ⊢;exact hz
  ·have hi:i=⟨4,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;rwa[bb] at hz
  ·have hi:i=⟨5,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;exact hz
  ·have hi:i=⟨6,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gr,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aBL2,p1BL,aj] at hz ⊢;exact hz
 by_cases hi1 : i.val < 14
 ·right;left;refine ⟨by omega,hi1,⟨i.val-7,by omega⟩,?_⟩
  have hv:i.val=7\/i.val=8\/i.val=9\/i.val=10\/i.val=11\/i.val=12\/i.val=13:=by omega
  rcases hv with h|h|h|h|h|h|h
  ·have hi:i=⟨7,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,p1BR,cBR1,aj] at hz ⊢;exact hz
  ·have hi:i=⟨8,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;rwa[bb] at hz
  ·have hi:i=⟨9,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;exact hz
  ·have hi:i=⟨10,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aBR1,cBR2,aj] at hz ⊢;exact hz
  ·have hi:i=⟨11,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;rwa[bb] at hz
  ·have hi:i=⟨12,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;exact hz
  ·have hi:i=⟨13,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,gs,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aBR2,p2BR,aj] at hz ⊢;exact hz
 by_cases hi2 : i.val < 21
 ·right;right;left;refine ⟨by omega,hi2,⟨i.val-14,by omega⟩,?_⟩
  have hv:i.val=14\/i.val=15\/i.val=16\/i.val=17\/i.val=18\/i.val=19\/i.val=20:=by omega
  rcases hv with h|h|h|h|h|h|h
  ·have hi:i=⟨14,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,p2R,cR1,aj] at hz ⊢;exact hz
  ·have hi:i=⟨15,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;rwa[bb] at hz
  ·have hi:i=⟨16,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;exact hz
  ·have hi:i=⟨17,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aR1,cR2,aj] at hz ⊢;exact hz
  ·have hi:i=⟨18,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;rwa[bb] at hz
  ·have hi:i=⟨19,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;exact hz
  ·have hi:i=⟨20,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j7,ap,Fin.val_mk,↓reduceIte,Nat.reduceEqDiff,aR2,p3R,aj] at hz ⊢;exact hz
 by_cases hi3 : i.val < 28
 ·right;right;right;left;refine ⟨by omega,hi3,⟨27-i.val,by omega⟩,?_⟩
  have hv:i.val=21\/i.val=22\/i.val=23\/i.val=24\/i.val=25\/i.val=26\/i.val=27:=by omega
  rcases hv with h|h|h|h|h|h|h
  ·have hi:i=⟨21,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,p3T,aT2,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨22,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨23,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨24,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,cT2,aT1,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨25,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨26,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨27,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j8,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,cT1,p4T,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
 ·right;right;right;right;refine ⟨by omega,⟨34-i.val,by omega⟩,?_⟩
  have hv:i.val=28\/i.val=29\/i.val=30\/i.val=31\/i.val=32\/i.val=33\/i.val=34:=by omega
  rcases hv with h|h|h|h|h|h|h
  ·have hi:i=⟨28,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,p4L,aL2,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨29,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨30,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨31,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,cL2,aL1,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨32,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨33,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
  ·have hi:i=⟨34,by norm_num⟩:=qfe h;subst hi;simp only [ai,au,a5,j9,ap,Fin.val_mk,Nat.reduceSub,↓reduceIte,Nat.reduceEqDiff,cL1,p0L,aj] at hz ⊢;first | exact hz | (rw[bb];exact hz)
lemma g9 {t:a3} {g:H ≃ᵢ H} {q:H} (hq:q ∈ g '' t.pw) (hnl:q ∉ g '' bj t.q3 t.q5/\q ∉ g '' bj t.q3 t.q2) (hloc:∃ ε:J,0 < ε/\∀ w ∈ ball q ε,w ∈ tileP↔0<=(g.symm w).re\/w ∈ g '' t.pw):q ∈ interior tileP:=by
 obtain ⟨ε,hε,hloc₀⟩:=hloc;obtain ⟨u,hu,rfl⟩:=hq
 have ⟨_,hbot,hhyp⟩:=(cl t u).mp ⟨hu,fun h => h.elim (fun x => hnl.1 ⟨u,x,rfl⟩) (fun x => hnl.2 ⟨u,x,rfl⟩)⟩
 refine interior_maximal (fun w hw => (hloc₀ w hw.1).mpr (by
   by_cases hr : 0<=(g.symm w).re;· exact Or.inl hr
   exact Or.inr ⟨g.symm w,(t.pj _).mpr ⟨le_of_not_ge hr,hw.2.1.le,hw.2.2.le⟩,g.apply_symm_apply w⟩))
  (Metric.isOpen_ball.inter ((isOpen_lt (e7.comp (t.oq.symm.continuous.comp g.symm.continuous)) qkc).inter
   (isOpen_lt qkc (e7.comp (t.os.symm.continuous.comp g.symm.continuous)))))
  ⟨Metric.mem_ball_self hε,by simpa using hbot,by simpa using hhyp⟩
lemma jg {E m1 m2:H ≃ᵢ H} {s1 s2 y0 y5:J} {t1 t2:a3} {i0 i3 i6:Fin 35} (hs1:0 < s1) (hs2:0 < s2) (hy0:0 < y0) (hy5:0 < y5) (h01:y0 < s1) (h12:s1*t1.eB < s2) (h25:s2*t2.eB < y5) (hm1:(∀ x,m1 x=E (ak s1 hs1 0 x))\/(∀ x,m1 x=E (ad (ak s1 hs1 0 x)))) (hm2:(∀ x,m2 x=E (ak s2 hs2 0 x))\/(∀ x,m2 x=E (ad (ak s2 hs2 0 x)))) (hs0:bj (E (mkH 0 y0 hy0)) (E (mkH 0 s1 hs1)) ⊆ ai i0) (hs3:bj (E (mkH 0 (s1*t1.eB) (mul_pos hs1 t1.p8))) (E (mkH 0 s2 hs2)) ⊆ ai i3) (hs6:bj (E (mkH 0 (s2*t2.eB) (mul_pos hs2 t2.p8))) (E (mkH 0 y5 hy5)) ⊆ ai i6) {z:H} (hr:(E.symm z).re=0) (hy_lo:y0<=(E.symm z).im) (hy_hi:(E.symm z).im<=y5) (hnot:z ∉ ⋃ i,ai i):z ∈ m1 '' t1.pw\/z ∈ m2 '' t2.pw:=by
 have h0:∀ (m:H ≃ᵢ H) (s:J) (hs:0 < s) (t:a3),
   ((∀ x,m x=E (ak s hs 0 x))\/(∀ x,m x=E (ad (ak s hs 0 x))))->
   s<=(E.symm z).im->(E.symm z).im<=s*t.eB->z ∈ m '' t.pw:=fun m s hs t hm h1 h2 => by
  have h3:(m.symm z).re=0/\1<=(m.symm z).im/\(m.symm z).im<=t.eB:=by
   rcases hm with h | h <;> (
    have he:=qca E.symm (h (m.symm z));rw[m.apply_symm_apply,E.symm_apply_apply] at he;have h4:=qca UpperHalfPlane.re he;have h5:=qca UpperHalfPlane.im he;simp only [reflIso_re,reflIso_im,a4,ac,add_zero] at h4 h5
    exact ⟨by nlinarith,by nlinarith,by nlinarith⟩)
  exact ⟨m.symm z,(t.pj _).mpr ⟨h3.1.le,
   (io one_pos _).mpr (by rw[h3.1];nlinarith),
   (ky t.ot _).mpr (by rw[h3.1];nlinarith[t.p8,t.ou])⟩,m.apply_symm_apply z⟩
 have h6:∀ {i:Fin 35},z ∉ ai i:=fun h => hnot (mem_iUnion.mpr ⟨_,h⟩)
 have h7:s1 < (E.symm z).im:=lt_of_not_ge fun hle => h6 (hs0 ((aq E hy0 hs1 h01.le z).mpr ⟨hr,hy_lo,hle⟩))
 by_cases h1 : (E.symm z).im<=s1*t1.eB;· exact Or.inl (h0 m1 s1 hs1 t1 hm1 h7.le h1)
 have h8:s2 < (E.symm z).im:=lt_of_not_ge fun hle => h6 (hs3 ((aq E (mul_pos hs1 t1.p8) hs2 h12.le z).mpr ⟨hr,le_of_not_ge h1,hle⟩))
 by_cases h2 : (E.symm z).im<=s2*t2.eB;· exact Or.inr (h0 m2 s2 hs2 t2 hm2 h8.le h2)
 exact absurd (hs6 ((aq E (mul_pos hs2 t2.p8) hy5 h25.le z).mpr ⟨hr,le_of_not_ge h2,hy_hi⟩)) h6
lemma n3 {w:H} (hw0:0<=w.re) (hw1:w.re<=1) (h0:(ay.symm w).re=0):sqrt 2-1<=(ay.symm w).im/\(ay.symm w).im<=sqrt 2+1:=by
 set y:=(ay.symm w).im;have h1:w=ay (mkH 0 y (ay.symm w).im_pos):=(ay.apply_symm_apply w).symm.trans (qca ay (am h0 rfl));have hd:0 < 1+y^2:=(by positivity)
 have hx:w.re=1/2+sqrt 2/2*(y^2-1)/(1+y^2):=by
  calc w.re=(az (1/2) (sqrt 2/2) (by positivity) (mkH 0 y (ay.symm w).im_pos)).re:=qca UpperHalfPlane.re h1
       _=1/2+sqrt 2/2*(y^2-1)/(1+y^2):=by rw[ci];simp[mkH_re,mkH_im]
 have h2:0<=(1+sqrt 2)*y^2+(1-sqrt 2):=by
  have ht:0<=w.re:=hw0;rw[hx] at ht;field_simp [hd.ne'] at ht;linarith
 have h3:0<=(1-sqrt 2)*y^2+(1+sqrt 2):=by
  have ht:0<=1-w.re:=sub_nonneg.mpr hw1;rw[hx] at ht;field_simp [hd.ne'] at ht;linarith
 have s1:(sqrt 2-1)^2=3-2*sqrt 2:=(by nlinarith[sq_sqrt two_pos.le]);have s2:(sqrt 2+1)^2=3+2*sqrt 2:=(by nlinarith[sq_sqrt two_pos.le])
 exact ⟨by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2,(ay.symm w).im_pos],
    by nlinarith[sq_sqrt two_pos.le,sqrt_nonneg 2,(ay.symm w).im_pos]⟩
lemma n4 {z:H} (hbp:z ∈ a8) (hnot:z ∉ ⋃ i,ai i) (d4:z ∉ fw) (h4:z ∉ f8) (hle:z.re<=1/2):1/8-(z.re-1/4)^2 < z.im^2:=by
 have h0:=d6;have h3:=cw;have h5:=e0;obtain ⟨p0BL,p1BL,_,_,_,_,_,_,_,_⟩:=c5
 have h6:∀ (i:Fin 35) (a b:H),a5 i=a->a5 (au i)=b->bj a b ⊆ ai i:=
  fun i a b h1 h2 => by rw[ai,h1,h2]
 refine lt_of_le_of_ne (hbp.2.2.2.1 hle) fun e => ?_
 have h7:=qca UpperHalfPlane.re (gL.apply_symm_apply z);have h8:=qca UpperHalfPlane.im (gL.apply_symm_apply z);rw[g5] at h7;rw[gn] at h8
 have h9:((gL.symm z).re-1/2)^2+(gL.symm z).im^2=1/2:=by
  rw[<- h7,<- h8] at e;linarith[show ((gL.symm z).re-1/2)^2+(gL.symm z).im^2=4*(((gL.symm z).re/2-1/4)^2+((gL.symm z).im/2)^2) by ring]
 have hf:(be.symm z).re=0:=by
  change ((az (1/2) (sqrt 2/2) (by positivity)).symm (gL.symm z)).re=0;exact (a2 (1/2) (sqrt 2/2) (by positivity) (gL.symm z)).mpr (by rw[g8];exact h9)
 have hr:=n3 (w:=gL.symm z) (by linarith[hbp.1]) (by linarith) hf
 rcases jg (E:=be) (m1:=ca) (m2:=dr) (t1:=bm) (t2:=bp)
  (s1:=2/3) (s2:=3/2) (y0:=sqrt 2-1) (y5:=sqrt 2+1) (i0:=0) (i3:=3) (i6:=6)
  (by norm_num) (by norm_num) (by linarith[h5.1]) (by positivity) (by linarith[h5.2]) (by linarith[h0.2.2]) (by linarith[h3.2.2,h5.1])
  (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
  (h6 0 _ _ p0BL (bh be ca (2/3) (by norm_num) bm (Or.inl fun _ => rfl)))
  (h6 3 _ _ (bi be ca (2/3) (by norm_num) bm (Or.inl fun _ => rfl)) (bh be dr (3/2) (by norm_num) bp (Or.inr fun _ => rfl)))
  (h6 6 _ _ (bi be dr (3/2) (by norm_num) bp (Or.inr fun _ => rfl)) p1BL)
  hf hr.1 hr.2 hnot with h|h <;> [exact d4 h;exact h4 h]
lemma n5 {z:H} (hbp:z ∈ a8) (hnot:z ∉ ⋃ i,ai i) (d5:z ∉ g7) (h5:z ∉ ff) (hge:1/2<=z.re):1/8-(z.re-3/4)^2 < z.im^2:=by
 have h0:=d6;have h3:=cw;have h4:=e0;obtain ⟨_,_,p1BR,p2BR,_,_,_,_,_,_⟩:=c5
 have h6:∀ (i:Fin 35) (a b:H),a5 i=a->a5 (au i)=b->bj a b ⊆ ai i:=
  fun i a b h1 h2 => by rw[ai,h1,h2]
 refine lt_of_le_of_ne (hbp.2.2.2.2 hge) fun e => ?_
 have h7:=qca UpperHalfPlane.re (gR.apply_symm_apply z);have h8:=qca UpperHalfPlane.im (gR.apply_symm_apply z);rw[j0] at h7;rw[j1] at h8
 have h9:((gR.symm z).re-1/2)^2+(gR.symm z).im^2=1/2:=by
  rw[<- h7,<- h8] at e;linarith[show ((gR.symm z).re-1/2)^2+(gR.symm z).im^2=4*(((gR.symm z).re/2+1/2-3/4)^2+((gR.symm z).im/2)^2) by ring]
 have hf:(c2.symm z).re=0:=by
  change ((az (1/2) (sqrt 2/2) (by positivity)).symm (gR.symm z)).re=0;exact (a2 (1/2) (sqrt 2/2) (by positivity) (gR.symm z)).mpr (by rw[g8];exact h9)
 have hr:=n3 (w:=gR.symm z) (by linarith) (by linarith[hbp.2.1]) hf
 rcases jg (E:=c2) (m1:=cb) (m2:=dt) (t1:=bm) (t2:=bp)
  (s1:=2/3) (s2:=3/2) (y0:=sqrt 2-1) (y5:=sqrt 2+1) (i0:=7) (i3:=10) (i6:=13)
  (by norm_num) (by norm_num) (by linarith[h4.1]) (by positivity) (by linarith[h4.2]) (by linarith[h0.2.2]) (by linarith[h3.2.2,h4.1])
  (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
  (h6 7 _ _ p1BR (bh c2 cb (2/3) (by norm_num) bm (Or.inl fun _ => rfl)))
  (h6 10 _ _ (bi c2 cb (2/3) (by norm_num) bm (Or.inl fun _ => rfl)) (bh c2 dt (3/2) (by norm_num) bp (Or.inr fun _ => rfl)))
  (h6 13 _ _ (bi c2 dt (3/2) (by norm_num) bp (Or.inr fun _ => rfl)) p2BR)
  hf hr.1 hr.2 hnot with h|h <;> [exact d5 h;exact h5 h]
lemma nc {z:H} (hbp:z ∈ a8) (hnot:z ∉ ⋃ i,ai i) (d4:z ∉ fw) (h4:z ∉ f8) (d5:z ∉ g7) (h5:z ∉ ff):1/8-(z.re-1/4)^2 < z.im^2/\1/8-(z.re-3/4)^2 < z.im^2:=
 ⟨by
    by_cases hx : z.re<=1/2
    ·exact n4 hbp hnot d4 h4 hx
    ·have:=n5 hbp hnot d5 h5 (le_of_not_ge hx);nlinarith,
  by
    by_cases hx : 1/2<=z.re
    ·exact n5 hbp hnot d5 h5 hx
    ·have:=n4 hbp hnot d4 h4 (le_of_not_ge hx);nlinarith⟩
lemma kk {z:H} (hz:z ∈ tileP) (hnot:z ∉ ⋃ i,ai i):z ∈ interior tileP:=by
 have h0:=eh;have h6:=e8;have h7:=d6;have h8:=cw;have h9:=e0;obtain ⟨_,_,_,_,p2R,p3R,p4T,p3T,p0L,p4L⟩:=c5
 have hf:∀ (i:Fin 35) (g:H ≃ᵢ H) (a b:H),a5 i=g a->a5 (au i)=g b->
   g '' bj a b ⊆ ⋃ j,ai j:=fun i g a b h1 h2 => by
  rw[aj,<- h1,<- h2];exact Set.subset_iUnion ai i
 have hg:∀ (i:Fin 35) (g:H ≃ᵢ H) (a b:H),a5 i=g b->a5 (au i)=g a->
   g '' bj a b ⊆ ⋃ j,ai j:=fun i g a b h1 h2 => by
  rw[aj,bb,<- h1,<- h2];exact Set.subset_iUnion ai i
 have hh:∀ (i:Fin 35) (a b:H),a5 i=a->a5 (au i)=b->bj a b ⊆ ai i:=
  fun i a b h1 h2 => by rw[ai,h1,h2]
 have hj:∀ (i:Fin 35) (a b:H),a5 i=b->a5 (au i)=a->bj a b ⊆ ai i:=
  fun i a b h1 h2 => by rw[ai,h1,h2,bb]
 have hk:∀ {t:a3} {g:H ≃ᵢ H},
   (g '' bj t.q3 t.q5 ⊆ ⋃ i,ai i)->(g '' bj t.q3 t.q2 ⊆ ⋃ i,ai i)->
   z ∉ g '' bj t.q3 t.q5/\z ∉ g '' bj t.q3 t.q2:=fun h1 h2 =>
  ⟨fun h => hnot (h1 h),fun h => hnot (h2 h)⟩
 have hm:=hk (hf 33 ez cs.q3 cs.q5 rfl rfl) (hg 32 ez cs.q3 cs.q2 rfl rfl);have hn:=hk (hg 18 fe co.q3 co.q5 rfl rfl) (hf 19 fe co.q3 co.q2 rfl rfl);have ho:=hk (hf 26 dk bm.q3 bm.q5 rfl rfl) (hg 25 dk bm.q3 bm.q2 rfl rfl);have j5:=hk (hg 4 dr bp.q3 bp.q5 rfl rfl) (hf 5 dr bp.q3 bp.q2 rfl rfl);have u0:=hk (hg 11 dt bp.q3 bp.q5 rfl rfl) (hf 12 dt bp.q3 bp.q2 rfl rfl)
 rcases hz with ⟨hbp,hndc⟩ | ((((hb|hb)|hb)|hb)|hb)
 ·by_cases h1 : z ∈ ib;· exact g9 h1 hm (jw h1)
  by_cases h2 : z ∈ it;· exact g9 h2 hn (jx h2)
  by_cases h3 : z ∈ g6;· exact g9 h3 ho (jy h3)
  by_cases h4 : z ∈ f8;· exact g9 h4 j5 (ja h4)
  by_cases h5 : z ∈ ff;· exact g9 h5 u0 (k9 h5)
  have u1:∀ {t:a3} {g:H ≃ᵢ H},
    g '' bj t.q3 t.q5 ⊆ ⋃ i,ai i->g '' bj t.q3 t.q2 ⊆ ⋃ i,ai i->
    z ∉ ar t g->z ∉ g '' t.pw:=fun {t} {g} ha hb hnc ⟨u,hu,hgu⟩ => by
   by_cases hl : u ∈ bj t.q3 t.q5∪bj t.q3 t.q2
   ·exact hl.elim (fun x => hnot (ha ⟨u,x,hgu⟩)) (fun x => hnot (hb ⟨u,x,hgu⟩))
   ·exact hnc ⟨u,⟨hu,hl⟩,hgu⟩
  have d1:=u1 (hf 30 e9 co.q3 co.q5 rfl rfl) (hg 29 e9 co.q3 co.q2 rfl rfl) (fun h => hndc (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have d2:=u1 (hg 15 ec cs.q3 cs.q5 rfl rfl) (hf 16 ec cs.q3 cs.q2 rfl rfl) (fun h => hndc (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have d3:=u1 (hf 23 dj bp.q3 bp.q5 rfl rfl) (hg 22 dj bp.q3 bp.q2 rfl rfl) (fun h => hndc (Or.inl (Or.inl (Or.inr h))))
  have d4:=u1 (hg 1 ca bm.q3 bm.q5 rfl rfl) (hf 2 ca bm.q3 bm.q2 rfl rfl) (fun h => hndc (Or.inl (Or.inr h)))
  have d5:=u1 (hg 8 cb bm.q3 bm.q5 rfl rfl) (hf 9 cb bm.q3 bm.q2 rfl rfl) (fun h => hndc (Or.inr h))
  obtain ⟨ε,hε,hloc⟩:=m7 h1 d1 d2 h2 h3 d3 d4 h4 d5 h5
  have u2:0 < z.re:=lt_of_le_of_ne hbp.1 fun e => by
   have y1:1/4<=z.im:=(by have:=hbp.2.2.2.1 (by linarith);rw[<- e] at this;nlinarith[z.im_pos]);have y2:z.im<=1/2:=(by have:=hbp.2.2.1;rw[<- e] at this;nlinarith[z.im_pos])
   rcases jg (E:=qir H) (m1:=ez) (m2:=e9) (t1:=cs) (t2:=co)
    (s1:=5/16) (s2:=3/8) (y0:=1/4) (y5:=1/2) (i0:=34) (i3:=31) (i6:=28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith[h0.2.2]) (by linarith[h6.2.2])
    (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
    (hj 34 _ _ (bh (qir H) ez (5/16) (by norm_num) cs (Or.inl fun _ => rfl)) p0L)
    (hj 31 _ _ (bh (qir H) e9 (3/8) (by norm_num) co (Or.inr fun _ => rfl)) (bi (qir H) ez (5/16) (by norm_num) cs (Or.inl fun _ => rfl)))
    (hj 28 _ _ p4L (bi (qir H) e9 (3/8) (by norm_num) co (Or.inr fun _ => rfl)))
    e.symm y1 y2 hnot with h|h <;> [exact h1 h;exact d1 h]
  have u3:z.re < 1:=lt_of_le_of_ne hbp.2.1 fun e => by
   have y1:1/4<=z.im:=(by have:=hbp.2.2.2.2 (by linarith);rw[e] at this;nlinarith[z.im_pos]);have y2:z.im<=1/2:=(by have:=hbp.2.2.1;rw[e] at this;nlinarith[z.im_pos])
   have u4:(aw.symm z).re=0/\(aw.symm z).im=z.im:=by
    have hr:=qca UpperHalfPlane.re (aw.apply_symm_apply z);have hi:=qca UpperHalfPlane.im (aw.apply_symm_apply z);rw[dw] at hr;rw[em] at hi;exact ⟨by linarith,hi⟩
   rcases jg (E:=aw) (m1:=ec) (m2:=fe) (t1:=cs) (t2:=co)
    (s1:=5/16) (s2:=3/8) (y0:=1/4) (y5:=1/2) (i0:=14) (i3:=17) (i6:=20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith[h0.2.2]) (by linarith[h6.2.2])
    (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
    (hh 14 _ _ p2R (bh aw ec (5/16) (by norm_num) cs (Or.inl fun _ => rfl)))
    (hh 17 _ _ (bi aw ec (5/16) (by norm_num) cs (Or.inl fun _ => rfl)) (bh aw fe (3/8) (by norm_num) co (Or.inr fun _ => rfl)))
    (hh 20 _ _ (bi aw fe (3/8) (by norm_num) co (Or.inr fun _ => rfl)) p3R)
    u4.1 (u4.2 ▸ y1) (u4.2 ▸ y2) hnot with h|h <;> [exact d2 h;exact h2 h]
  have u5:z.im^2 < 1/2-(z.re-1/2)^2:=lt_of_le_of_ne hbp.2.2.1 fun e => by
   have u6:(ay.symm z).re=0:=(a2 (1/2) (sqrt 2/2) (by positivity) z).mpr (by rw[g8];linarith);have hr:=n3 hbp.1 hbp.2.1 u6
   rcases jg (E:=ay) (m1:=dk) (m2:=dj) (t1:=bm) (t2:=bp)
    (s1:=2/3) (s2:=3/2) (y0:=sqrt 2-1) (y5:=sqrt 2+1) (i0:=27) (i3:=24) (i6:=21)
    (by norm_num) (by norm_num) (by linarith[h9.1]) (by positivity) (by linarith[h9.2]) (by linarith[h7.2.2]) (by linarith[h8.2.2,h9.1])
    (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
    (hj 27 _ _ (bh ay dk (2/3) (by norm_num) bm (Or.inl fun _ => rfl)) p4T)
    (hj 24 _ _ (bh ay dj (3/2) (by norm_num) bp (Or.inr fun _ => rfl)) (bi ay dk (2/3) (by norm_num) bm (Or.inl fun _ => rfl)))
    (hj 21 _ _ p3T (bi ay dj (3/2) (by norm_num) bp (Or.inr fun _ => rfl)))
    u6 hr.1 hr.2 hnot with h|h <;> [exact h3 h;exact d3 h]
  obtain ⟨hbl_s,hbr_s⟩:=nc hbp hnot d4 h4 d5 h5
  have u7:∀ c xc:J,Continuous (fun w:H => c-(w.re-xc)^2):=fun c xc => qkc.sub ((e7.sub qkc).pow 2)
  have u8:Continuous (fun w:H => w.im^2):=ix.pow 2
  have u9:IsOpen (ball z ε∩({w | (0:J) < w.re}∩({w | w.re < (1:J)}∩
    ({w | w.im^2 < 1/2-(w.re-1/2)^2}∩({w | 1/8-(w.re-1/4)^2 < w.im^2}∩{w | 1/8-(w.re-3/4)^2 < w.im^2}))))):=
   Metric.isOpen_ball.inter ((isOpen_lt qkc e7).inter ((isOpen_lt e7 qkc).inter
    ((isOpen_lt u8 (u7 (1/2) (1/2))).inter ((isOpen_lt (u7 (1/8) (1/4)) u8).inter (isOpen_lt (u7 (1/8) (3/4)) u8)))))
  exact interior_maximal (fun w hw => ((Set.ext_iff.mp hloc w).mp ⟨⟨hw.2.1.le,hw.2.2.1.le,hw.2.2.2.1.le,
    fun _ => hw.2.2.2.2.1.le,fun _ => hw.2.2.2.2.2.le⟩,hw.1⟩).1) u9
   ⟨Metric.mem_ball_self hε,u2,u3,u5,hbl_s,hbr_s⟩
 ·exact g9 hb hm (jw hb)
 ·exact g9 hb hn (jx hb)
 ·exact g9 hb ho (jy hb)
 ·exact g9 hb j5 (ja hb)
 ·exact g9 hb u0 (k9 hb)
theorem du (z:H):(z ∈ ⋃ i,ai i->dh z)/\(z ∈ tileP->z ∉ ⋃ i,ai i->z ∈ interior tileP):=by
 have h0:=eh;have h1:=e8;have h2:=d6;have h3:=cw;have h4:=e0;obtain ⟨hc0,hc1,hc2,hc3,hc4⟩:=ly;obtain ⟨p0BL,p1BL,p1BR,p2BR,p2R,p3R,p4T,p3T,p0L,p4L⟩:=c5
 refine ⟨fun hs => ?_,kk⟩
 obtain ⟨i,hi⟩:=mem_iUnion.mp hs
 rcases nb i hi with ⟨_,k,hk⟩ | ⟨_,_,k,hk⟩ | ⟨_,_,k,hk⟩ | ⟨_,_,k,hk⟩ | ⟨_,k,hk⟩
 ·
  exact jf (E:=be) (s1:=2/3) (s2:=3/2) (y0:=sqrt 2-1) (y5:=sqrt 2+1)
   (by norm_num) (by norm_num) (by linarith[h4.1]) (by positivity)
   (by linarith[h4.2]) (by linarith[h2.2.2]) (by linarith[h3.2.2,h4.1])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
   (fun h => jd (jC:=1) (jB:=2) (jA:=3) rfl rfl rfl rfl rfl rfl h n0)
   (fun h => jc (jC:=4) (jB:=5) (jA:=6) rfl rfl rfl rfl rfl rfl h ja)
   (Or.inl ⟨0,p0BL.symm,p0BL ▸ hc0⟩) (Or.inl ⟨7,p1BL.symm,p1BL ▸ hc1⟩) (fun _ hr hw => oa hr hw) hk
 ·
  exact jf (E:=c2) (s1:=2/3) (s2:=3/2) (y0:=sqrt 2-1) (y5:=sqrt 2+1)
   (by norm_num) (by norm_num) (by linarith[h4.1]) (by positivity)
   (by linarith[h4.2]) (by linarith[h2.2.2]) (by linarith[h3.2.2,h4.1])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
   (fun h => jd (jC:=8) (jB:=9) (jA:=10) rfl rfl rfl rfl rfl rfl h n1)
   (fun h => jc (jC:=11) (jB:=12) (jA:=13) rfl rfl rfl rfl rfl rfl h k9)
   (Or.inl ⟨7,p1BR.symm,p1BR ▸ hc1⟩) (Or.inl ⟨14,p2BR.symm,p2BR ▸ hc2⟩) (fun _ hr hw => oc hr hw) hk
 ·
  exact jf (E:=aw) (s1:=5/16) (s2:=3/8) (y0:=1/4) (y5:=1/2)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by linarith[h0.2.2]) (by linarith[h1.2.2])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
   (fun h => jd (jC:=15) (jB:=16) (jA:=17) rfl rfl rfl rfl rfl rfl h nj)
   (fun h => jc (jC:=18) (jB:=19) (jA:=20) rfl rfl rfl rfl rfl rfl h jx)
   (Or.inl ⟨14,p2R.symm,p2R ▸ hc2⟩) (Or.inl ⟨21,p3R.symm,p3R ▸ hc3⟩)
   (fun w hr hw => oi (by have:=qca UpperHalfPlane.re (aw.apply_symm_apply w);rw[dw,hr] at this;linarith)
    (by have:=qca UpperHalfPlane.im (aw.apply_symm_apply w);rw[em] at this;exact this ▸ hw)) hk
 ·
  exact jf (E:=ay) (s1:=2/3) (s2:=3/2) (y0:=sqrt 2-1) (y5:=sqrt 2+1)
   (by norm_num) (by norm_num) (by linarith[h4.1]) (by positivity)
   (by linarith[h4.2]) (by linarith[h2.2.2]) (by linarith[h3.2.2,h4.1])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
   (fun h => jc (jC:=27) (jB:=26) (jA:=25) rfl rfl rfl rfl rfl rfl h jy)
   (fun h => jd (jC:=24) (jB:=23) (jA:=22) rfl rfl rfl rfl rfl rfl h nk)
   (Or.inl ⟨28,p4T.symm,p4T ▸ hc4⟩) (Or.inl ⟨21,p3T.symm,p3T ▸ hc3⟩) (fun _ hr hw => oj hr hw) hk
 ·
  exact jf (E:=qir H) (s1:=5/16) (s2:=3/8) (y0:=1/4) (y5:=1/2)
   (by norm_num) (by norm_num) (by norm_num) (by norm_num)
   (by norm_num) (by linarith[h0.2.2]) (by linarith[h1.2.2])
   (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
   (fun h => jc (jC:=34) (jB:=33) (jA:=32) rfl rfl rfl rfl rfl rfl h jw)
   (fun h => jd (jC:=31) (jB:=30) (jA:=29) rfl rfl rfl rfl rfl rfl h ni)
   (Or.inl ⟨0,p0L.symm,p0L ▸ hc0⟩) (Or.inl ⟨28,p4L.symm,p4L ▸ hc4⟩) (fun _ hr hw => oh hr hw) hk
theorem fz:tileP=closure (interior tileP):=by
 refine subset_antisymm ?_ (ei.closure_subset_iff.mpr interior_subset)
 intro z hz
 by_cases hs : z ∈ ⋃ i,ai i
 ·rcases (du z).1 hs with ⟨j,_,hc⟩ | hpi
  ·exact (ii hc (lt_of_lt_of_le (by linarith[pi_pos]) (ef j)) (cr j)).1
  ·exact (ii hpi pi_pos (by linarith[pi_pos])).1
 ·exact subset_closure ((du z).2 hz hs)
theorem kz:frontier tileP=⋃ i,ai i:=by
 rw[frontier,ei.closure_eq];ext z;simp only [Set.mem_sdiff];constructor
 ·rintro ⟨hz,hni⟩;by_contra hn;exact hni ((du z).2 hz hn)
 ·intro hs
  rcases (du z).1 hs with ⟨j,_,hc⟩ | hpi
  ·have h:=ii hc (lt_of_lt_of_le (by linarith[pi_pos]) (ef j)) (cr j)
   exact ⟨ei.closure_subset_iff.mpr interior_subset h.1,h.2⟩
  ·have h:=ii hpi pi_pos (by linarith[pi_pos])
   exact ⟨ei.closure_subset_iff.mpr interior_subset h.1,h.2⟩
theorem tileP_isPolygon:3<=35/\Function.Injective a5/\IsCompact tileP/\(interior tileP).Nonempty/\tileP=closure (interior tileP)/\frontier tileP=(⋃ i,ai i)/\∀ i j,i≠j->ai i∩ai j ⊆ ({a5 i,a5 (au i)}:Set H)∩{a5 j,a5 (au j)}:=
 ⟨by
 norm_num,nf,me,gi,
  fz,kz,kv⟩
def e3 (P:Set H) (T:Set (Set H)):Prop:=
 (∀ A ∈ T,∃ g:H ≃ᵢ H,A=g '' P)/\
 ⋃₀ T=Set.univ/\
 (∀ A ∈ T,∀ B ∈ T,A≠B->Disjoint (interior A) (interior B))/\
 ∀ K:Set H,IsCompact K->{A ∈ T | (A∩K).Nonempty}.Finite
lemma kf {x:J} (hx:0 < x):0 < tanh x:=by
 rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)
lemma p4 (t:a3):dist t.q3 t.q5 < dist t.q3 t.q2:=by
 have hy:0 < t.pf:=t.pg;have h0:t.thA^2+t.pf^2=1:=t.q1
 have h1:cosh (dist t.q3 t.q5)=1/t.pf:=by
  rw[an];simp only [a3.q3,a3.q5,mkH_re,mkH_im];field_simp [hy.ne'];nlinarith[h0]
 have h2:cosh (dist t.q3 t.q2)=(1+t.eB^2)/(2*t.pf*t.eB):=by
  rw[an];simp only [a3.q3,a3.q2,mkH_re,mkH_im];field_simp [hy.ne',t.p8.ne'];nlinarith[h0]
 have h3:cosh (dist t.q3 t.q5) < cosh (dist t.q3 t.q2):=by
  rw[h1,h2,div_lt_div_iff₀ hy (by positivity [t.p8])];have:0 < (t.eB-1)^2:=sq_pos_of_pos (by linarith[t.pm]);nlinarith
 have h:=cosh_lt_cosh.mp h3;rwa[abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg] at h
lemma lz (z:H) (hz:z≠ptI):∃ ρ θ:J,0 < ρ/\ρ < 1/\z=a7 ρ θ:=by
 have h0:av z≠0:=fun h => hz (ev (by rw[h,mr]))
 have h1:0 < ‖av z‖:=norm_pos_iff.mpr h0;have h2:‖av z‖ < 1:=gf z
 refine ⟨‖av z‖,Complex.arg (av z),h1,h2,ev ?_⟩
 rw[bl h1 h2,Complex.norm_mul_exp_arg_mul_I]
lemma gd (φ:J):‖Complex.exp ((φ:O)*qI)‖=1:=
 Complex.norm_exp_ofReal_mul_I φ
lemma l0 {ρ φ:J} (h0:0 < ρ) (h1:ρ < 1):(a7 ρ φ).re=-2*ρ*sin φ/(1+ρ^2-2*ρ*cos φ)/\(a7 ρ φ).im=(1 - ρ^2)/(1+ρ^2-2*ρ*cos φ):=by
 set w:=(ρ:O)*Complex.exp ((φ:O)*qI)
 have h2:w.re=ρ*cos φ:=by
  rw[qmr0,qor0,qoi0,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im];ring
 have h3:w.im=ρ*sin φ:=by
  rw[qmi0,qor0,qoi0,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im];ring
 have h4:‖w‖=ρ:=by rw[norm_mul,Complex.norm_of_nonneg h0.le,gd,mul_one]
 have hc:(a7 ρ φ:O)=qI*(1+w)/(1-w):=by
  have h5:=bl h0 h1 (θ:=φ)
  have h6:(1-w)≠0:=fun h => by have:=sub_eq_zero.mp h;rw[<- this,norm_one] at h4;linarith
  have h7:(a7 ρ φ:O)-qI=w*((a7 ρ φ:O)+qI):=
   (div_eq_iff (gb _)).mp h5
  apply mul_right_cancel₀ h6;rw[div_mul_cancel₀ _ h6];linear_combination h7
 have h8:w.re^2+w.im^2=ρ^2:=by
  have h9:=Complex.normSq_eq_norm_sq w;rw[qna,h4] at h9;linarith
 have hf:(1-w.re)*(1-w.re)+(0-w.im)*(0-w.im)=1+ρ^2-2*ρ*cos φ:=by
  rw[h2] at*;linarith
 refine ⟨?_,?_⟩
 ·change ((a7 ρ φ:O)).re=_;rw[hc,Complex.div_re]
  simp only [qmr0,qmi0,Complex.I_re,Complex.I_im,qar0,qai0,
   Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,qna]
  rw[hf,h3];ring
 ·change ((a7 ρ φ:O)).im=_;rw[hc,Complex.div_im]
  simp only [qmr0,qmi0,Complex.I_re,Complex.I_im,qar0,qai0,
   Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,qna]
  rw[hf,<- sub_div,show (0*(0+w.im)+1*(1+w.re))*(1-w.re) -
   (0*(1+w.re)-1*(0+w.im))*(0-w.im)=1-(w.re^2+w.im^2) by ring,h8]
lemma d9 {ρ θ:J} (h0:0 < ρ) (h1:ρ < 1):cosh (dist ptI (a7 ρ θ))=(1+ρ^2)/(1 - ρ^2):=by
 set z:=a7 ρ θ
 have h2:‖av z‖^2=ρ^2:=by
  rw[bl h0 h1,norm_mul,Complex.norm_of_nonneg h0.le,gd,mul_one]
 have h3:‖av z‖^2=(z.re^2+(z.im-1)^2)/(z.re^2+(z.im+1)^2):=by
  rw[av,Complex.sq_norm,Complex.normSq_div]
  simp only [qna,Complex.sub_re,Complex.sub_im,qar0,
   qai0,Complex.I_re,Complex.I_im,qur,qui,
   sub_zero,add_zero];ring
 have hd:0 < z.re^2+(z.im+1)^2:=(by positivity [z.im_pos]);rw[h3] at h2;have h4:z.re^2+(z.im-1)^2=ρ^2*(z.re^2+(z.im+1)^2):=(div_eq_iff hd.ne').mp h2;have h5:0 < 1 - ρ^2:=(by nlinarith);have hsum:(1 - ρ^2)*(z.re^2+z.im^2+1)=(1+ρ^2)*(2*z.im):=(by nlinarith[h4]);rw[an,show ptI.re=0 from rfl,show ptI.im=1 from rfl];field_simp [z.im_pos.ne',h5.ne'];nlinarith[hsum]
lemma kb {ρ₁ ρ₂ θ:J} (h10:0 < ρ₁) (h11:ρ₁ < 1) (h20:0 < ρ₂) (h21:ρ₂ < 1):cosh (dist (a7 ρ₁ 0) (a7 ρ₂ θ))= ((1+ρ₁^2)*(1+ρ₂^2)-4*ρ₁*ρ₂*cos θ)/((1 - ρ₁^2)*(1 - ρ₂^2)):=by
 obtain ⟨r1,i1⟩:=l0 h10 h11 (φ:=0);obtain ⟨r2,i2⟩:=l0 h20 h21 (φ:=θ);simp only [Real.sin_zero,Real.cos_zero,mul_zero,zero_div,mul_one] at r1 i1;have h0:0 < 1+ρ₁^2-2*ρ₁:=(by nlinarith);have h1:0 < 1+ρ₂^2-2*ρ₂*cos θ:=(by nlinarith[cos_le_one θ]);have h2:0 < 1 - ρ₁^2:=(by nlinarith);have h3:0 < 1 - ρ₂^2:=(by nlinarith);rw[an,r1,i1,r2,i2];have h4:sin θ^2=1-cos θ^2:=(by linarith[sin_sq_add_cos_sq θ]);field_simp [h0.ne',h1.ne',h2.ne',h3.ne']
 rw[show (0*(1+ρ₂^2-2*ρ₂*cos θ) - -(2*ρ₂*sin θ))^2=
  4*ρ₂^2*(1-cos θ^2) by rw[<- h4];ring];ring
lemma jq {ρ₁ ρ₂ θ:J} (h10:0 < ρ₁) (h11:ρ₁ < 1) (h20:0 < ρ₂) (h21:ρ₂ < 1):cos (b8 (a7 ρ₁ 0) ptI (a7 ρ₂ θ))=cos θ:=by
 have h2:∀ {ρ φ:J},0 < ρ->ρ < 1->
   sinh (dist ptI (a7 ρ φ))=2*ρ/(1 - ρ^2):=fun {ρ φ} h0 h1 => by
  have h3:=d9 h0 h1 (θ:=φ);have h4:0 < 1 - ρ^2:=(by nlinarith)
  have h5:sinh (dist ptI (a7 ρ φ))^2=(2*ρ/(1 - ρ^2))^2:=by
   have:=Real.cosh_sq_sub_sinh_sq (dist ptI (a7 ρ φ));rw[h3] at this;field_simp [h4.ne'] at this ⊢;linarith
  have h6:0<=sinh (dist ptI (a7 ρ φ)):=Real.sinh_nonneg_iff.mpr dist_nonneg;have h7:0<=2*ρ/(1 - ρ^2):=(by positivity);nlinarith
 have h4:0 < 1 - ρ₁^2:=(by nlinarith);have h8:0 < 1 - ρ₂^2:=(by nlinarith)
 have h9:(cosh (dist ptI (a7 ρ₁ 0))*cosh (dist ptI (a7 ρ₂ θ)) -
   cosh (dist (a7 ρ₁ 0) (a7 ρ₂ θ)))/
   (sinh (dist ptI (a7 ρ₁ 0))*sinh (dist ptI (a7 ρ₂ θ)))=cos θ:=by
  rw[d9 h10 h11,d9 h20 h21,
   kb h10 h11 h20 h21,h2 h10 h11,h2 h20 h21]
  field_simp [h4.ne',h8.ne',h10.ne',h20.ne'];ring
 unfold b8;rw[h9,Real.cos_arccos (Real.neg_one_le_cos θ) (cos_le_one θ)]
lemma gw (k:ℤ) (z:H):b0 (cos ((2*π*k)/2)) (sin ((2*π*k)/2)) (by linarith[sin_sq_add_cos_sq ((2*π*k)/2)]) z=z:=by
 apply ev
 rw[c6 (2*π*k) z,
  show ((2*π*k:J):O)*qI=k*(2*π*qI) by push_cast;ring,
  Complex.exp_int_mul_two_pi_mul_I,one_mul]
lemma ga {φ γ:J} (hγ0:0 < γ) (hγ_pi:γ < π) (hd:∀ θ ∈ Ioo φ (φ+γ),∀ ψ ∈ Ioo γ (2*π),∀ k:ℤ,θ≠ψ+2*π*k):∃ k:ℤ,φ=2*π*k:=by
 have h3:(0:J) < 2*π:=(by positivity);let k:ℤ:=⌊φ/(2*π)⌋;set r:=φ - 2*π*k
 have h4:0<=r:=by
  have:=(le_div_iff₀ h3).mp (Int.floor_le (φ/(2*π)));dsimp[r,k];linarith
 have h5:r < 2*π:=by
  have:=(div_lt_iff₀ h3).mp (Int.lt_floor_add_one (φ/(2*π)));dsimp[r,k];linarith
 by_cases h0 : r=0
 ·exact ⟨k,by dsimp[r] at h0;linarith⟩
 exfalso
 have h6:0 < r:=lt_of_le_of_ne h4 (Ne.symm h0)
 by_cases h1 : r+γ<=2*π
 ·by_cases h2 : r < γ
  ·set t:=(γ+(r+γ))/2
   exact hd (t+2*π*k) ⟨by dsimp[t,r];linarith,by dsimp[t,r];linarith⟩
    t ⟨by dsimp[t];linarith,by dsimp[t];linarith⟩ k rfl
  ·set t:=r+γ/2
   exact hd (t+2*π*k) ⟨by dsimp[t,r];linarith,by dsimp[t,r];linarith⟩
    t ⟨by dsimp[t];linarith,by dsimp[t];linarith⟩ k rfl
 ·set t:=(r+2*π)/2
  exact hd (t+2*π*k) ⟨by dsimp[t,r];linarith,by dsimp[t,r];linarith⟩
   t ⟨by dsimp[t];linarith,by dsimp[t];linarith⟩ k rfl
lemma n6 {ρC ρA θ:J} (hC0:0 < ρC) (hCA:ρC < ρA) (hA1:ρA < 1):a7 ρC θ ∈ bj ptI (a7 ρA θ)/\a7 ρC θ≠ptI/\a7 ρC θ≠a7 ρA θ:=by
 have h1:∀ {ρ:J},0 < ρ->ρ < 1->
   dist ptI (a7 ρ θ)=log ((1+ρ)/(1 - ρ)):=fun {ρ} h0 h1 => by
  have h2:=d9 h0 h1 (θ:=θ);have h3:0 < (1+ρ)/(1 - ρ):=div_pos (by linarith) (by linarith)
  have h4:cosh (log ((1+ρ)/(1 - ρ)))=(1+ρ^2)/(1 - ρ^2):=by
   rw[cosh_eq,qel h3,Real.exp_neg,qel h3];have h5:1 - ρ≠0:=(by linarith);have h6:1+ρ≠0:=(by linarith);have h7:1 - ρ^2≠0:=(by nlinarith);field_simp [h5,h6,h7];ring
  have h8:0 < log ((1+ρ)/(1 - ρ)):=Real.log_pos (by rw[one_lt_div (by linarith)];linarith)
  have h9:|dist ptI (a7 ρ θ)|=|log ((1+ρ)/(1 - ρ))|:=by
   by_contra hne
   rcases lt_or_gt_of_ne hne with hl | hg
   ·exact ne_of_lt (cosh_lt_cosh.mpr hl) (h2.trans h4.symm)
   ·exact ne_of_gt (cosh_lt_cosh.mpr hg) (h2.trans h4.symm)
  rwa[abs_of_nonneg dist_nonneg,abs_of_pos h8] at h9
 have hf:dist (a7 ρC θ) (a7 ρA θ)=
   log ((1+ρA)/(1 - ρA))-log ((1+ρC)/(1 - ρC)):=by
  let R:=b0 (cos (-θ/2)) (sin (-θ/2)) (by linarith[sin_sq_add_cos_sq (-θ/2)])
  have hy:∀ {ρ:J} (h0:0 < ρ) (h1:ρ < 1),
    R (a7 ρ θ)=mkH 0 ((1+ρ)/(1 - ρ)) (div_pos (by linarith[h0]) (by linarith[h1])):=fun {ρ} h0 h1 => by
   have hp:=bt (-θ) ρ θ
   rw[show θ+-θ=0 by ring] at hp
   change R (a7 ρ θ)=_;rw[hp];apply ev;rw[bl h0 h1,cc (by rw[one_lt_div (by linarith)];linarith)];simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one];have h5:1 - ρ≠0:=(by linarith);congr 1;field_simp [h5];ring
  have hc:0 < (1+ρC)/(1 - ρC):=div_pos (by linarith) (by linarith);have ha:0 < (1+ρA)/(1 - ρA):=div_pos (by linarith) (by linarith)
  have hh:(1+ρC)/(1 - ρC) < (1+ρA)/(1 - ρA):=by
   rw[div_lt_div_iff₀ (by linarith) (by linarith)];nlinarith
  rw[<- R.dist_eq,hy hC0 (hCA.trans hA1),hy (hC0.trans hCA) hA1,ce hc ha,
   abs_of_pos (Real.log_pos ((one_lt_div hc).mpr hh)),
   Real.log_div ha.ne' hc.ne']
 refine ⟨?_,?_,?_⟩
 ·change dist ptI (a7 ρC θ)+dist (a7 ρC θ) (a7 ρA θ)=dist ptI (a7 ρA θ)
  rw[h1 hC0 (hCA.trans hA1),h1 (hC0.trans hCA) hA1,hf];ring
 ·intro h;have:=qca (fun x => ‖av x‖) h
  rw[bl hC0 (hCA.trans hA1),mr,norm_zero,norm_mul,
   Complex.norm_of_nonneg hC0.le,gd,mul_one] at this;linarith
 ·intro h;have:=qca (fun x => ‖av x‖) h
  rw[bl hC0 (hCA.trans hA1),bl (hC0.trans hCA) hA1,norm_mul,norm_mul,
   Complex.norm_of_nonneg hC0.le,Complex.norm_of_nonneg (hC0.trans hCA).le] at this
  rw[gd] at this;linarith
lemma ls {t:a3} {mD:H ≃ᵢ H} (hD:∃ ε:J,0 < ε/\∀ w ∈ ball (mD t.q3) ε,w ∈ tileP↔(mD.symm w).re<=0/\w ∉ ar t mD):∃ (M_B:H ≃ᵢ H) (ε₁:J),0 < ε₁/\M_B t.q3=ptI/\(M_B t.q5).re=0/\1 < (M_B t.q5).im/\(M_B '' t.pw)∩ball ptI ε₁= ({w:H | w.re<=0}∩c8 (t.γ - π))∩ball ptI ε₁/\(∀ z,(M_B z).re=(t.oq.symm z).re/(t.oq.symm t.q3).im)/\ba ((mD.symm.trans M_B) '' tileP) t.γ (2*π)/\bd ((mD.symm.trans M_B) '' tileP) 0 t.γ:=by
 obtain ⟨ε₀,hε₀,hloc₀⟩:=hD
 have h0:∀ w:H,w ∈ mD.symm '' tileP↔mD w ∈ tileP:=fun w =>
  ⟨fun ⟨x,hx,hxw⟩ => by rwa[<- hxw,mD.apply_symm_apply],fun h => ⟨mD w,h,mD.symm_apply_apply w⟩⟩
 have h1:∀ w ∈ ball t.q3 ε₀,
   w ∈ mD.symm '' tileP↔w.re<=0/\¬(w.re<=0/\(t.oq.symm w).re < 0/\0 < (t.os.symm w).re):=fun w hw => by
  have h2:mD w ∈ ball (mD t.q3) ε₀:=by rw[mem_ball,mD.dist_eq];exact mem_ball.mp hw
  have h3:mD w ∈ ar t mD↔w.re<=0/\(t.oq.symm w).re < 0/\0 < (t.os.symm w).re:=by
   simp only [ar,mem_image,cl]
   exact ⟨fun ⟨x,hx,hxe⟩ => by rwa[<- mD.injective hxe],fun hw' => ⟨w,hw',rfl⟩⟩
  rw[h0,hloc₀ (mD w) h2,mD.symm_apply_apply,h3]
 obtain ⟨M_B,ε₁,hε₁,hMB_B,hMB_Cr,hMB_Ci,hlocB⟩:=gp t
 have h4:IsOpen {w:H | (M_B.symm w).re < 0}:=
  isOpen_lt (qcr0.comp (qcc.comp M_B.symm.continuous)) qkc
 have h5:(M_B.symm ptI).re < 0:=by
  rw[M_B.symm_apply_eq.mpr hMB_B.symm];simp[a3.q3];linarith[t.q0]
 obtain ⟨ε₂,hε₂,hsub2⟩:=isOpen_iff.mp h4 ptI h5;set ε:=min (min ε₀ ε₁) ε₂;have hε:0 < ε:=lt_min (lt_min hε₀ hε₁) hε₂
 let W:Set H:={w:H | w.re<=0}∩c8 (t.γ - π)
 have h6:IsClosed W:=
  (isClosed_le (qcr) qkc).inter
   (isClosed_le (qcr0.comp (qcc.comp (b0 _ _ _).continuous)) qkc)
 have h7:∀ w ∈ ball ptI ε,M_B.symm w ∈ ball t.q3 ε₀:=fun w hb => by
  rw[mem_ball,<- M_B.dist_eq,M_B.apply_symm_apply,hMB_B];exact mem_ball.mp (ball_subset_ball ((qml _ _).trans (qml _ _)) hb)
 have ⟨hcov,hav⟩:=fy (S:=M_B '' (mD.symm '' tileP)) (S₀:=W)
  hε h6
  (cj t.hγ (by linarith[t.pe,pi_pos]))
  (dn t.hγ (by linarith[t.pe,pi_pos]))
  (fun w hb hnotW => by
   have h8:=ball_subset_ball ((qml _ _).trans (qmr _ _)) hb;have h9:=hsub2 (ball_subset_ball (qmr _ _) hb)
   have hg:M_B.symm w ∉ t.pw:=fun ht =>
    hnotW ((Set.ext_iff.mp hlocB w).mp ⟨⟨M_B.symm w,ht,M_B.apply_symm_apply w⟩,h8⟩).1
   refine ⟨M_B.symm w,(h1 _ (h7 w hb)).mpr ⟨h9.le,fun hc => hg
    (mem_of_mem_of_subset ((cl t _).mpr ⟨hc.1,hc.2.1,hc.2.2⟩) sdiff_subset)⟩,M_B.apply_symm_apply w⟩)
  (fun w hb hint ⟨x,hx,hxw⟩ => by
   have hh:x=M_B.symm w:=M_B.injective (hxw.trans (M_B.apply_symm_apply w).symm);have h8:=ball_subset_ball ((qml _ _).trans (qmr _ _)) hb
   have hj:w ∈ interior (M_B '' t.pw):=by
    obtain ⟨r,hr,hsub⟩:=isOpen_iff.mp isOpen_interior w hint;obtain ⟨r',hr',hsub'⟩:=isOpen_iff.mp Metric.isOpen_ball w h8
    exact interior_maximal (fun y hy => ((Set.ext_iff.mp hlocB y).mpr ⟨interior_subset (hsub hy.1),hsub' hy.2⟩).1)
     (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨Metric.mem_ball_self hr,Metric.mem_ball_self hr'⟩
   rw[al] at hj;obtain ⟨z,hz,hzw⟩:=hj;have hk:z=M_B.symm w:=M_B.injective (hzw.trans (M_B.apply_symm_apply w).symm);have h3:=(cl t (M_B.symm w)).mp (bz t (hk ▸ hz))
   exact ((h1 _ (h7 w hb)).mp (hh ▸ hx)).2 ⟨h3.1,h3.2.1,h3.2.2⟩)
 have hl:(mD.symm.trans M_B) '' tileP=M_B '' (mD.symm '' tileP):=by ext z;simp[mem_image]
 have hm:∀ z,(M_B z).re=(t.oq.symm z).re/(t.oq.symm t.q3).im:=by
  let M0:=t.oq.symm.trans (ak (1/(t.oq.symm t.q3).im) (one_div_pos.mpr (t.oq.symm t.q3).im_pos) 0)
  have hn:(t.oq.symm t.q3).re=0:=
   (a2 0 1 one_pos t.q3).mpr (by simp[a3.q3];linarith[t.q1])
  have ho:M0 t.q3=ptI:=am
   (by simp[M0,a4,hn,ptI])
   (by simp[M0,ac,ptI];field_simp [(t.oq.symm t.q3).im_pos.ne'])
  have j5:(t.oq.symm t.q5).re=0:=(a2 0 1 one_pos t.q5).mpr (by simp[a3.q5])
  have u0:(t.oq.symm t.q5).im=1:=by
   have hC:=qca UpperHalfPlane.re (t.oq.apply_symm_apply t.q5);rw[show t.oq.symm t.q5=mkH 0 (t.oq.symm t.q5).im (t.oq.symm t.q5).im_pos from am j5 rfl] at hC;change (az 0 1 one_pos _).re=0 at hC;rw[ci] at hC;simp only [mkH_re,mkH_im,zero_add,one_mul,one_pow,zero_pow two_ne_zero] at hC;nlinarith[(div_eq_zero_iff.mp hC).resolve_right (by positivity),(t.oq.symm t.q5).im_pos]
  have u1:(t.oq.symm t.q3).im < 1:=by
   have hB:=qca UpperHalfPlane.re (t.oq.apply_symm_apply t.q3);rw[show t.oq.symm t.q3=mkH 0 (t.oq.symm t.q3).im (t.oq.symm t.q3).im_pos from am hn rfl] at hB;change (az 0 1 one_pos _).re=-t.thA at hB;rw[ci] at hB;simp only [mkH_re,mkH_im,zero_add,one_mul,one_pow,zero_pow two_ne_zero] at hB;have h9:((t.oq.symm t.q3).im^2-1)/(1+(t.oq.symm t.q3).im^2) < 0:=(by linarith[t.q0])
   nlinarith[((div_neg_iff.mp h9).resolve_left (fun c => by linarith)).1]
  have u2:(M0 t.q5).re=0:=by simp[M0,a4,j5]
  have u3:1 < (M0 t.q5).im:=by
   simp only [M0,trans_apply,ac,u0,mul_one];rw[one_lt_div (t.oq.symm t.q3).im_pos];exact u1
  have u4:mkH 0 (M0 t.q5).im (by linarith)=M0 t.q5:=am u2.symm rfl
  have u5:M_B t.q5=mkH 0 (M0 t.q5).im (by linarith):=by
   have hd:dist ptI (M_B t.q5)=dist ptI (M0 t.q5):=
    calc dist ptI (M_B t.q5)=dist (M_B t.q3) (M_B t.q5):=by rw[hMB_B]
         _=dist t.q3 t.q5:=M_B.dist_eq _ _
         _=dist (M0 t.q3) (M0 t.q5):=(M0.dist_eq _ _).symm
         _=dist ptI (M0 t.q5):=by rw[ho]
   have u6:0 < (M_B t.q5).im:=(by linarith[hMB_Ci]);have u7:0 < (M0 t.q5).im:=(by linarith[u3])
   rw[show M_B t.q5=mkH 0 (M_B t.q5).im u6 from am hMB_Cr rfl,
    <- u4,show ptI=mkH 0 1 one_pos from rfl,
    ce one_pos u6,ce one_pos u7,
    div_one,div_one,abs_of_pos (Real.log_pos hMB_Ci),abs_of_pos (Real.log_pos u3)] at hd
   exact am hMB_Cr (Real.log_injOn_pos u6 u7 hd)
  have u8:=d8 (M0.symm.trans M_B) (M0 t.q5).im u3
   (by change M_B (M0.symm ptI)=ptI;rw[M0.symm_apply_eq.mpr ho.symm,hMB_B])
   (by
     change M_B (M0.symm (mkH 0 (M0 t.q5).im (by linarith)))=mkH 0 (M0 t.q5).im (by linarith)
     rw[show mkH 0 (M0 t.q5).im (by linarith)=M0 t.q5 from am u2.symm rfl,M0.symm_apply_apply]
     exact u5.trans u4)
  have u9:∀ z,M_B z=M0 z:=by
   rcases u8 with h | h
   ·intro z;have:=qca (fun f:H ≃ᵢ H => f (M0 z)) h
    change M_B (M0.symm (M0 z))=M0 z at this;rwa[M0.symm_apply_apply] at this
   ·exfalso
    obtain ⟨r,hr0,hr1,hs⟩:=bg hε₁ hlocB.symm
     (a:=0) (b:=t.γ) (cj t.hγ (by linarith[t.pe,pi_pos]))
    set ρ:=r/2;have ua:0 < ρ:=half_pos hr0;have ub:ρ < 1:=lt_trans (half_lt_self hr0) hr1;obtain ⟨x,hx,hxe⟩:=interior_subset (hs ρ ⟨ua,half_lt_self hr0⟩ (t.γ/2) ⟨by linarith[t.hγ],by linarith[t.hγ]⟩)
    have hf:=qca (fun f:H ≃ᵢ H => f (M0 x)) h
    simp only [trans_apply,M0.symm_apply_apply] at hf;have uc:=qca UpperHalfPlane.re (hxe.symm.trans hf);rw[reflIso_re] at uc
    have ud:(a7 ρ (t.γ/2)).re < 0:=
     (cn ua ub).1 (qsp (by linarith[t.hγ]) (by linarith[t.pe,pi_pos]))
    have ue:(M0 x).re<=0:=by
     simp only [M0,trans_apply,a4,add_zero];exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.mpr (t.oq.symm t.q3).im_pos).le ((t.pj x).mp hx).2.1
    linarith
  intro z;rw[u9 z];simp[M0,a4,div_eq_mul_inv,mul_comm]
 exact ⟨M_B,ε₁,hε₁,hMB_B,hMB_Cr,hMB_Ci,hlocB,hm,hl ▸ hcov,hl ▸ hav⟩
theorem et {t:a3} {mD:H ≃ᵢ H} {T:Set (Set H)} (hT:e3 tileP T) (hPT:tileP ∈ T) (hD:∀ {x:H},x ∈ mD '' t.pw->∃ ε:J,0 < ε/\∀ w ∈ ball x ε,w ∈ tileP↔(mD.symm w).re<=0/\w ∉ ar t mD) (h2min:t.γ < 2*(π/12)):∃ (Q:Set H) (g:H ≃ᵢ H) (i:Fin 35),Q ∈ T/\Q≠tileP/\Q=g '' tileP/\a6 i=t.γ/\g (a5 i)=mD t.q3/\∀ (mB:H ≃ᵢ H) (jC:Fin 35),a5 i=mB t.q3->a5 jC=mB t.q5->(∀ {x:H},x ∈ mB '' t.pw->∃ ε:J,0 < ε/\∀ w ∈ ball x ε,w ∈ tileP↔0<=(mB.symm w).re\/w ∈ mB '' t.pw)->g=mB.symm.trans mD:=by
 obtain ⟨M_B,ε₁,hε₁,hMB_B,hMB_Cr,hMB_Ci,hlocB,hMB_re,hP_cov,hP_av⟩:=
  ls (hD ⟨t.q3,(cq t).2.1,rfl⟩)
 let M:H ≃ᵢ H:=mD.symm.trans M_B;have h0:M (mD t.q3)=ptI:=(by change M_B (mD.symm (mD t.q3))=ptI;rw[mD.symm_apply_apply,hMB_B])
 have h3:∀ q ∈ tileP,q ∈ interior tileP\/ao tileP q π\/
   ∃ i:Fin 35,q=a5 i/\ao tileP q (a6 i):=fun q hq => by
  by_cases hs : q ∈ ⋃ i,ai i
  ·rcases (du q).1 hs with ⟨i,hi,hc⟩ | hpi
   ·exact Or.inr (Or.inr ⟨i,hi,hc⟩)
   ·exact Or.inr (Or.inl hpi)
  ·exact Or.inl ((du q).2 hq hs)
 obtain ⟨Q,g,i,hQT,hQP,hQg,hgv,hαi,_,hQ_av⟩:=
  kn ei hT.2.1 hT.1 hT.2.2.1 hT.2.2.2 hPT h0 hP_cov hP_av
   t.hγ (by linarith[pi_pos]) h2min (by linarith[t.pe,pi_pos])
   ef cr h3
 refine ⟨Q,g,i,hQT,hQP,hQg,hαi,hgv,fun mB jC hiB hjC hB => ?_⟩
 obtain ⟨εB,hεB,hlocB_p⟩:=hB ⟨t.q3,(cq t).2.1,rfl⟩;let u:H ≃ᵢ H:=M_B.symm.trans (mB.trans (g.trans M))
 have h4:u ptI=ptI:=by
  change M (g (mB (M_B.symm ptI)))=ptI;rw[M_B.symm_apply_eq.mpr hMB_B.symm,<- hiB,hgv,h0]
 have h5:bd (u '' (M_B '' t.pw)) t.γ (2*π):=by
  obtain ⟨r,hr0,hr1,hav⟩:=hQ_av
  refine ⟨min r (tanh (εB/2)),lt_min hr0 (kf (half_pos hεB)),
   lt_of_le_of_lt (qml _ _) hr1,fun ρ hρ θ hθ hm => ?_⟩
  obtain ⟨y,⟨x,hx,rfl⟩,hyw⟩:=hm
  have h6:dist (mB x) (mB t.q3) < εB:=by
   have h7:dist ptI (a7 ρ θ) < εB:=
    bq hρ.1 (lt_of_lt_of_le hρ.2 ((qml _ _).trans hr1.le)) hεB
     (lt_of_lt_of_le hρ.2 (qmr _ _))
   have h8:dist (M (g (mB t.q3))) (M (g (mB x))) < εB:=by
    rw[<- hiB,hgv,h0,show M (g (mB x))=u (M_B x) from by simp[u,trans_apply],hyw]
    exact h7
   rw[M.dist_eq,g.dist_eq,dist_comm] at h8;exact h8
  have h9:mB x ∈ tileP:=(hlocB_p (mB x) h6).mpr (Or.inr ⟨x,hx,rfl⟩)
  have hf:a7 ρ θ ∈ M '' Q:=by
   rw[hQg];refine ⟨g (mB x),⟨mB x,h9,rfl⟩,?_⟩
   simpa[u,trans_apply] using hyw
  exact hav ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qml _ _)⟩ θ hθ hf
 obtain ⟨r0,hr0,hr0_lt,hW_cov⟩:=bg hε₁ hlocB.symm
  (a:=0) (b:=t.γ) (cj t.hγ (by linarith[t.pe,pi_pos]))
 obtain ⟨φ,hrot | hrefl⟩:=fx u h4
 ·
  have hd:∀ θ ∈ Ioo φ (φ+t.γ),∀ ψ ∈ Ioo t.γ (2*π),∀ k:ℤ,θ≠ψ+2*π*k:=by
   intro θ hθ ψ hψ k up;obtain ⟨r1,hr1,_,hav⟩:=h5;set ρ:=min r0 r1/2;have hg:0 < ρ:=(by positivity);have hh:ρ < r0:=(by dsimp[ρ];linarith[qml r0 r1]);have hj:ρ < r1:=(by dsimp[ρ];linarith[qmr r0 r1])
   have hl:a7 ρ θ ∈ u '' (M_B '' t.pw):=by
    refine ⟨a7 ρ (θ - φ),interior_subset (hW_cov ρ ⟨hg,hh⟩ (θ - φ) ⟨by linarith[hθ.1],by linarith[hθ.2]⟩),?_⟩
    rw[hrot,bt];congr 1;ring
   have hn:a7 ρ θ=a7 ρ ψ:=(dc hg (lt_trans hh hr0_lt)).mpr ⟨k,up⟩;exact hav ρ ⟨hg,hj⟩ ψ hψ (hn ▸ hl)
  obtain ⟨k,hk⟩:=ga t.hγ (by linarith[t.pe,pi_pos]) hd
  have ho:∀ z,u z=z:=fun z => by rw[hrot,hk,gw]
  ext z;have h1:=ho (M_B (mB.symm z));simp only [u,M,trans_apply,M_B.symm_apply_apply,mB.apply_symm_apply] at h1;simpa[trans_apply] using qca mD (M_B.injective h1)
 ·exfalso
  have hd:∀ θ ∈ Ioo (φ - t.γ) φ,∀ ψ ∈ Ioo t.γ (2*π),∀ k:ℤ,θ≠ψ+2*π*k:=by
   intro θ hθ ψ hψ k up;obtain ⟨r1,hr1,_,hav⟩:=h5;set ρ:=min r0 r1/2;have hg:0 < ρ:=(by positivity);have hh:ρ < r0:=(by dsimp[ρ];linarith[qml r0 r1]);have hj:ρ < r1:=(by dsimp[ρ];linarith[qmr r0 r1])
   have hl:a7 ρ θ ∈ u '' (M_B '' t.pw):=by
    refine ⟨a7 ρ (φ - θ),interior_subset (hW_cov ρ ⟨hg,hh⟩ (φ - θ) ⟨by linarith[hθ.2],by linarith[hθ.1]⟩),?_⟩
    rw[hrefl,gc,bt];congr 1;ring
   have hn:a7 ρ θ=a7 ρ ψ:=(dc hg (lt_trans hh hr0_lt)).mpr ⟨k,up⟩;exact hav ρ ⟨hg,hj⟩ ψ hψ (hn ▸ hl)
  obtain ⟨k,hk⟩:=ga (φ:=φ - t.γ) t.hγ (by linarith[t.pe,pi_pos]) (by simpa[sub_add_cancel] using hd);have hφ:φ=t.γ+2*π*k:=(by linarith);set yC:=(M_B t.q5).im;set ρC:=(yC-1)/(yC+1);have j5:0 < ρC:=div_pos (by linarith[hMB_Ci]) (by linarith[hMB_Ci]);have u0:ρC < 1:=(div_lt_one (by linarith[hMB_Ci])).mpr (by linarith)
  have u1:M_B t.q5=a7 ρC 0:=by
   apply ev
   rw[show M_B t.q5=mkH 0 yC (by linarith[hMB_Ci]) from am hMB_Cr rfl,
    cc hMB_Ci,bl j5 u0];simp[ρC]
  have u2:M_B t.q2≠ptI:=fun h => (j4 t).1 (M_B.injective (h.trans hMB_B.symm))
  obtain ⟨ρA,θA,hρA0,hρA1,hMBA_eq⟩:=lz (M_B t.q2) u2
  have u3:cos θA=cos t.γ:=by
   rw[<- jq j5 u0 hρA0 hρA1,<- u1,<- hMBA_eq,<- hMB_B,
    ax,b6,t.pb]
  have u4:(M_B t.q2).re<=0:=by
   rw[hMB_re];exact div_nonpos_of_nonpos_of_nonneg ((t.pj t.q2).mp (cq t).1).2.1 (t.oq.symm t.q3).im_pos.le
  obtain ⟨m,hm⟩:∃ m:ℤ,θA=t.γ+2*π*m:=by
   obtain ⟨m,hm | hm⟩:=cos_eq_cos_iff.mp u3
   ·exact ⟨-m,by push_cast;linarith⟩
   ·exfalso
    have u5:sin θA < 0:=by
     rw[show θA=-t.γ+m*(2*π) by linarith,Real.sin_add_int_mul_two_pi,Real.sin_neg]
     linarith[qsp t.hγ (by linarith[t.pe,pi_pos])]
    have u6:0 < (a7 ρA θA).re:=(cn hρA0 hρA1).2 u5;rw[hMBA_eq] at u4;linarith
  have u7:M_B t.q2=a7 ρA t.γ:=by rw[hMBA_eq,hm,(dc hρA0 hρA1).mpr ⟨m,rfl⟩]
  have u8:ρC < ρA:=by
   have u9:dist ptI (a7 ρC 0) < dist ptI (a7 ρA t.γ):=by
    rw[<- u1,<- u7,<- hMB_B,M_B.dist_eq,M_B.dist_eq];exact p4 t
   have hc:=cosh_lt_cosh.mpr (by rw[abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg];exact u9:
    |dist ptI (a7 ρC 0)| < |dist ptI (a7 ρA t.γ)|)
   rw[d9 j5 u0,d9 hρA0 hρA1,
    div_lt_div_iff₀ (by nlinarith) (by nlinarith)] at hc;nlinarith
  have ua:u (M_B t.q5)=a7 ρC t.γ:=by
   rw[u1,hrefl,gc,bt,neg_zero,zero_add,hφ];exact (dc j5 u0).mpr ⟨k,rfl⟩
  obtain ⟨hseg,hneB,hneA⟩:=n6 j5 u8 hρA1 (θ:=t.γ);set q:=M_B.symm (a7 ρC t.γ)
  have ub:q ∈ bj t.q3 t.q2:=by
   change dist t.q3 q+dist q t.q2=dist t.q3 t.q2;have:=hseg;change dist ptI (a7 ρC t.γ)+dist (a7 ρC t.γ) (a7 ρA t.γ)=dist ptI (a7 ρA t.γ) at this;rwa[<- hMB_B,<- u7,<- M_B.apply_symm_apply (a7 ρC t.γ),M_B.dist_eq,M_B.dist_eq,M_B.dist_eq] at this
  have uc:q≠t.q3:=fun h => hneB (by rw[<- hMB_B,<- h,M_B.apply_symm_apply])
  have ud:q≠t.q2:=fun h => hneA (by rw[<- u7,<- h,M_B.apply_symm_apply])
  have ue:q ∈ t.pw:=bs t ub
  have uf:q.re < 0:=lt_of_le_of_ne ((t.pj q).mp ue).1
   (fun e => ud (el t ub e))
  have ug:(t.os.symm q).re=0:=((dg t q).mp ub).1
  have uh:g (a5 jC)=mD q:=by
   have h1:M_B (mD.symm (g (mB t.q5)))=M_B q:=by
    calc M_B (mD.symm (g (mB t.q5)))=u (M_B t.q5):=by simp[u,M,trans_apply]
         _=a7 ρC t.γ:=ua
         _=M_B q:=(M_B.apply_symm_apply _).symm
   rw[hjC];exact (mD.apply_symm_apply _).symm.trans (qca mD (M_B.injective h1))
  obtain ⟨εq,hεq,hlocq⟩:=hD ⟨q,ue,rfl⟩;let scQ:=ak (1/(t.os.symm q).im) (one_div_pos.mpr (t.os.symm q).im_pos) 0;let N:H ≃ᵢ H:=mD.symm.trans (t.os.symm.trans scQ)
  have ui:N (mD q)=ptI:=am
   (by simp[N,scQ,a4,ug,ptI])
   (by simp[N,scQ,ac,ptI];field_simp [(t.os.symm q).im_pos.ne'])
  have uj:IsOpen {w:H | (mD.symm w).re < 0}:=
   isOpen_lt (qcr0.comp (qcc.comp mD.symm.continuous)) qkc
  obtain ⟨εq2,hεq2,hsubq2⟩:=isOpen_iff.mp uj (mD q) (show (mD.symm (mD q)).re < 0 by rwa[mD.symm_apply_apply])
  set δ:=min εq εq2;have hδ:0 < δ:=lt_min hεq hεq2
  have uk:ba (N '' tileP) 0 π:=by
   obtain ⟨r,hr0,hr1,_⟩:=f4
   refine ⟨min r (tanh (δ/2)),lt_min hr0 (kf (half_pos hδ)),
    lt_of_le_of_lt (qml _ _) hr1,fun ρ hρ θ hθ => ?_⟩
   have ul:ball ptI δ∩{w:H | w.re < 0} ⊆ N '' tileP:=fun w ⟨hb,hwr⟩ => by
    refine ⟨N.symm w,?_,N.apply_symm_apply w⟩
    have um:N.symm w ∈ ball (mD q) δ:=by
     rw[mem_ball,<- N.dist_eq,N.apply_symm_apply,ui];exact mem_ball.mp hb
    have un:(mD.symm (N.symm w)).re < 0:=hsubq2 (ball_subset_ball (qmr _ _) um)
    have uo:(t.os.symm (mD.symm (N.symm w))).re < 0:=by
     have hr:(scQ (t.os.symm (mD.symm (N.symm w)))).re < 0:=by
      have he:scQ (t.os.symm (mD.symm (N.symm w)))=w:=by
       change N (N.symm w)=w;exact N.apply_symm_apply w
      rw[he];exact hwr
     rw[a4,add_zero] at hr;exact neg_of_mul_neg_right hr (one_div_pos.mpr (t.os.symm q).im_pos).le
    exact (hlocq _ (ball_subset_ball (qml _ _) um)).mpr
     ⟨un.le,fun ⟨x,hx,hxe⟩ => by
      have:=((t.pj x).mp hx.1).2.2;have up:x=mD.symm (N.symm w):=(by rw[<- hxe,mD.symm_apply_apply])
      rw[up] at this;linarith⟩
   have h7:a7 ρ θ ∈ ball ptI δ:=by
    rw[mem_ball,dist_comm]
    exact bq hρ.1 (lt_of_lt_of_le hρ.2 ((qml _ _).trans hr1.le)) hδ
     (lt_of_lt_of_le hρ.2 (qmr _ _))
   have uq:(a7 ρ θ).re < 0:=(cn hρ.1 (lt_of_lt_of_le hρ.2 ((qml _ _).trans hr1.le))).1
    (qsp hθ.1 hθ.2)
   exact interior_maximal ul (Metric.isOpen_ball.inter (isOpen_lt (qcr) qkc)) ⟨h7,uq⟩
  obtain ⟨εC,hεC,hlocC⟩:=hB ⟨t.q5,(cq t).2.2,rfl⟩;obtain ⟨εC2,hεC2,hstdC⟩:=j3 t;set δC:=min εC εC2;have ur:0 < δC:=lt_min hεC hεC2
  have us:(mB.symm '' tileP)∩ball ptI δC=
    ({w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (-π/2)))∩ball ptI δC:=by
   ext w;refine and_congr_left fun hw => ?_
   have ut:mB w ∈ ball (mB t.q5) εC:=by
    rw[mem_ball,show mB t.q5=mB ptI from rfl,mB.dist_eq];exact mem_ball.mp (ball_subset_ball (qml _ _) hw)
   have hl:w ∈ mB.symm '' tileP↔mB w ∈ tileP:=
    ⟨fun ⟨x,hx,hxw⟩ => by rwa[<- hxw,mB.apply_symm_apply],fun h => ⟨mB w,h,mB.symm_apply_apply w⟩⟩
   rw[hl,hlocC (mB w) ut,mB.symm_apply_apply,
    show mB w ∈ mB '' t.pw↔w ∈ t.pw from ⟨fun ⟨x,hx,hxw⟩ => mB.injective hxw ▸ hx,fun h => ⟨w,h,rfl⟩⟩]
   exact or_congr_right (Iff.intro
    (fun h => ((Set.ext_iff.mp hstdC w).mp ⟨h,ball_subset_ball (qmr _ _) hw⟩).1)
    (fun h => ((Set.ext_iff.mp hstdC w).mpr ⟨h,ball_subset_ball (qmr _ _) hw⟩).1))
  have uu:ao tileP (mB t.q5) (3*π/2):=by
   have uv:ba (mB.symm '' tileP) (-π) (π/2):=by
    have h1:ba ({w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (-π/2))) (-π) 0:=by
     have hs:=mc (-1) ma;simp only [Int.cast_neg,Int.cast_one] at hs
     rw[show π+2*π*-1=-π by ring,show 2*π+2*π*-1=0 by ring] at hs
     exact kp hs
    have h2:ba ({w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (-π/2))) 0 (π/2):=
     kg (ir
      (cu f4 le_rfl (by linarith[pi_pos]))
      (cu (eo (-π/2)) (by linarith[pi_pos]) (by linarith[pi_pos])))
    obtain ⟨r1,hr1,hr1_lt,hs1⟩:=h1;obtain ⟨r2,hr2,_,hs2⟩:=h2;obtain ⟨r3,hr3,_,hs3⟩:=eo (-π/2)
    have uw:c8 (-π/2) ⊆ {w:H | 0<=w.re}∪({w:H | w.re<=0}∩c8 (-π/2)):=
     fun w hw => by by_cases hr : 0<=w.re;exact Or.inl hr;exact Or.inr ⟨le_of_not_ge hr,hw⟩
    refine bg ur us.symm ⟨min (min r1 r2) r3,lt_min (lt_min hr1 hr2) hr3,
     lt_of_le_of_lt ((qml _ _).trans (qml _ _)) hr1_lt,fun ρ hρ θ hθ => ?_⟩
    by_cases hlt : θ < 0
    ·exact hs1 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 ((qml _ _).trans (qml _ _))⟩ θ ⟨hθ.1,hlt⟩
    by_cases hgt : 0 < θ
    ·exact hs2 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 ((qml _ _).trans (qmr _ _))⟩ θ ⟨hgt,hθ.2⟩
    have ux:θ=0:=(by linarith);subst ux
    exact interior_mono uw (hs3 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qmr _ _)⟩ 0
     ⟨by linarith[pi_pos],by linarith[pi_pos]⟩)
   have uy:bd (mB.symm '' tileP) (π/2) π:=
    bo ur us.symm (md
     (cv mb (by linarith[pi_pos]) le_rfl)
     (gz (cv (fm (-π/2))
      (by linarith[pi_pos]) (by linarith[pi_pos]))))
   have h:=cx (M:=mB.symm) (a:=-π) (b:=π/2)
    (by change mB.symm (mB t.q5)=ptI;rw[mB.symm_apply_apply];rfl)
    uv (by simpa[show -π+2*π=π by ring] using uy)
   rwa[show π/2 - -π=3*π/2 by ring] at h
  have uz:ao Q (mD q) (3*π/2):=by
   have:=en g uu;rw[<- hQg,<- hjC,uh] at this;exact this
  obtain ⟨θ₀,hcov_Q,_⟩:=f0 uz N ui
  have v0:Disjoint (interior (N '' tileP)) (interior (N '' Q)):=by
   rw[al,al];exact Set.disjoint_image_of_injective N.injective (hT.2.2.1 tileP hPT Q hQT hQP.symm)
  have v1:=df uk hcov_Q v0;let l:ℤ:=-⌊θ₀/(2*π)⌋;set ψ:=θ₀+2*π*l;have v2:(0:J) < 2*π:=(by positivity);have v3:0<=ψ:=(by have:=(le_div_iff₀ v2).mp (Int.floor_le (θ₀/(2*π)));dsimp[ψ,l];push_cast;linarith);have v4:ψ < 2*π:=(by have:=(div_lt_iff₀ v2).mp (Int.lt_floor_add_one (θ₀/(2*π)));dsimp[ψ,l];push_cast;linarith)
  by_cases hc : ψ < π
  ·set τ:=(ψ+π)/2
   exact v1 τ ⟨by dsimp[τ];linarith,by dsimp[τ];linarith⟩
    (τ - 2*π*l) ⟨by dsimp[τ,ψ];linarith,by dsimp[τ,ψ];linarith⟩ l (by ring)
  ·set τ:=π/4
   exact v1 τ ⟨by dsimp[τ];linarith[pi_pos],by dsimp[τ];linarith[pi_pos]⟩
    (τ+2*π - 2*π*l) ⟨by dsimp[τ,ψ];linarith,by dsimp[τ,ψ];linarith⟩ (l-1) (by push_cast;ring)
theorem o2 {T:Set (Set H)} (hT:e3 tileP T) (hPT:tileP ∈ T):aw.symm '' tileP ∈ T:=by
 obtain ⟨Q,g,i,hQT,_,hQg,hαi,_,hpin⟩:=
  et hT hPT ni (by simp[co];linarith[pi_pos])
 have hi:i=19:=(ek i).mp (by simpa[co] using hαi);subst hi;have hg:=hpin fe 18 rfl rfl jx;have h0:g=aw.symm:=(by rw[hg];ext z;simp[fe,trans_apply]);rwa[hQg,h0] at hQT
theorem nx {T:Set (Set H)} (hT:e3 tileP T) (hPT:tileP ∈ T):aw '' tileP ∈ T:=by
 obtain ⟨Q,g,i,hQT,_,hQg,hαi,_,hpin⟩:=
  et hT hPT nj (by simp[cs];linarith[pi_pos])
 have hi:i=33:=(ej i).mp (by simpa[cs] using hαi);subst hi;have hg:=hpin ez 34 rfl rfl jw;have h0:g=aw:=(by rw[hg];ext z;simp[ec,trans_apply]);rwa[hQg,h0] at hQT
theorem od {T:Set (Set H)} (hT:e3 tileP T) (hPT:tileP ∈ T):gL '' tileP ∈ T:=by
 obtain ⟨Q,g,i,hQT,_,hQg,hαi,_,hpin⟩:=
  et hT hPT n0 (by simp[bm];linarith[pi_pos])
 have hi:i=26:=(il i).mp (by simpa[bm] using hαi);subst hi;have hg:=hpin dk 27 rfl rfl jy;have h0:g=gL:=(by rw[hg];ext z;simp[ca,trans_apply]);rwa[hQg,h0] at hQT
theorem oe {T:Set (Set H)} (hT:e3 tileP T) (hPT:tileP ∈ T):gR '' tileP ∈ T:=by
 obtain ⟨Q,g,i,hQT,_,hQg,hαi,_,hpin⟩:=
  et hT hPT n1 (by simp[bm];linarith[pi_pos])
 have hi:i=26:=(il i).mp (by simpa[bm] using hαi);subst hi;have hg:=hpin dk 27 rfl rfl jy;have h0:g=gR:=(by rw[hg];ext z;simp[cb,trans_apply]);rwa[hQg,h0] at hQT
theorem og {T:Set (Set H)} (hT:e3 tileP T) (hPT:tileP ∈ T):gL.symm '' tileP ∈ T\/gR.symm '' tileP ∈ T:=by
 obtain ⟨Q,g,i,hQT,_,hQg,hαi,_,hpin⟩:=
  et hT hPT nk (by simp[bp];linarith[pi_pos])
 rcases (ep i).mp (by simpa[bp] using hαi) with rfl | rfl
 ·left
  have hg:=hpin dr 4 rfl rfl ja;have h0:g=gL.symm:=(by rw[hg];ext z;simp[dr,trans_apply]);rwa[hQg,h0] at hQT
 ·right
  have hg:=hpin dt 11 rfl rfl k9;have h0:g=gR.symm:=(by rw[hg];ext z;simp[dt,trans_apply]);rwa[hQg,h0] at hQT
noncomputable def aa (m:ℤ) (x:J):H ≃ᵢ H:=
 ak ((2:J)^m) (by positivity) x
lemma d7 (m:ℤ) (x:J) (z:H):(aa m x z).re=(2:J)^m*z.re+x:=by
 simp[aa,a4]
lemma cg (m:ℤ) (x:J) (z:H):(aa m x z).im=(2:J)^m*z.im:=by
 simp[aa,ac]
lemma bk {m₁ m₂:ℤ} {x₁ x₂:J} (hm:m₁=m₂) (hx:x₁=x₂):aa m₁ x₁=aa m₂ x₂:=by rw[hm,hx]
lemma ll:aa 0 0=qir H:=by
 apply IsometryEquiv.ext;intro z;apply am
 ·simp[d7];rfl
 ·simp[cg];rfl
lemma nm {x:J} (hx:0 < x):0 < tanh x:=by
 rw[tanh_eq_sinh_div_cosh];exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)
lemma af (m₁ m₂:ℤ) (x₁ x₂:J):(aa m₁ x₁).trans (aa m₂ x₂)=aa (m₁+m₂) ((2:J)^m₂*x₁+x₂):=by
 apply IsometryEquiv.ext;intro z;apply am
 ·change (aa m₂ x₂ (aa m₁ x₁ z)).re=_
  rw[d7,d7,d7,zpow_add₀ (by norm_num:(2:J)≠0)];ring
 ·change (aa m₂ x₂ (aa m₁ x₁ z)).im=_
  rw[cg,cg,cg,zpow_add₀ (by norm_num:(2:J)≠0)];ring
lemma c9 (m:ℤ) (x:J):(aa m x).symm=aa (-m) (-(2:J)^(-m)*x):=by
 apply IsometryEquiv.ext;intro z;apply (aa m x).injective;rw[(aa m x).apply_symm_apply]
 have h0:(2:J)^m*(2:J)^(-m)=1:=by
  rw[<- zpow_add₀ (by norm_num:(2:J)≠0),add_neg_cancel,zpow_zero]
 apply am
 ·rw[d7,d7];linear_combination -h0*(z.re-x)
 ·rw[cg,cg];linear_combination -h0*z.im
lemma e4:aw=aa 0 1:=by
 apply IsometryEquiv.ext;intro z;apply am <;> simp[aw,aa,a4,ac]
lemma dd:gL=aa (-1) 0:=by
 apply IsometryEquiv.ext;intro z;apply am <;> simp[gL,aa,a4,ac]
lemma dp:gR=aa (-1) (1/2):=by
 apply IsometryEquiv.ext;intro z;apply am <;> simp[gR,aa,a4,ac]
def cz (s:ℤ->J):Set (Set H):=
 {A | ∃ m k:ℤ,A=aa m (s m+(k:J)*(2:J)^m) '' tileP}
def nn:Set (Set H):=cz (fun _ => 0)
def fk (s:ℤ->J):Prop:=
 ∀ m:ℤ,s (m+1)=s m\/s (m+1)=s m-(2:J)^m
def eg (T:Set (Set H)) (g:H ≃ᵢ H):Prop:=
 ∀ A:Set H,A ∈ T↔g '' A ∈ T
def fs (T:Set (Set H)):Prop:=
 ∃ K:Set H,IsCompact K/\∀ x:H,∃ g:H ≃ᵢ H,eg T g/\x ∈ g '' K
def l3 (P:Set H):Prop:=
 (∃ T,e3 P T)/\∀ T,e3 P T->¬ fs T
lemma ia {u:J} (hu0:0<=u) (hu1:u<=1):∃ yb yt:J,0 < yb/\yb < 1/2/\1/2<=yt/\yt<=sqrt 2/2/\(∀ z:H,z.re=u->(z ∈ a8↔yb<=z.im/\z.im<=yt))/\((u<=1/2->yb^2=1/8-(u-1/4)^2)/\(1/2<=u->yb^2=1/8-(u-3/4)^2))/\yt^2=1/2-(u-1/2)^2:=by
 set sb:J:=if u<=1/2 then 1/8-(u-1/4)^2 else 1/8-(u-3/4)^2;set st:J:=1/2-(u-1/2)^2
 have h0:1/16<=sb:=by dsimp[sb];split_ifs with h <;> nlinarith
 have h3:sb<=1/8:=by dsimp[sb];split_ifs with h <;> nlinarith
 have h4:1/4<=st:=(by dsimp[st];nlinarith);have h5:st<=1/2:=(by dsimp[st];nlinarith)
 refine ⟨sqrt sb,sqrt st,
  sqrt_pos.mpr (by linarith),
  by nlinarith[sq_sqrt (by linarith:0<=sb),sqrt_nonneg sb],
  by nlinarith[sq_sqrt (by linarith:0<=st),sqrt_nonneg st],
  by nlinarith[sq_sqrt (by linarith:0<=st),sq_sqrt two_pos.le,sqrt_nonneg st,sqrt_nonneg 2],
  fun z hz => ?_,⟨fun h => ?_,fun h => ?_⟩,sq_sqrt (by linarith)⟩
 ·constructor
  ·intro hp
   have h1:sb<=z.im^2:=by
     dsimp[sb];split_ifs with h
     ·rw[<- hz];exact hp.2.2.2.1 (hz.symm ▸ h)
     ·rw[<- hz];exact hp.2.2.2.2 (hz.symm ▸ le_of_not_ge h)
   have h2:z.im^2<=st:=by dsimp[st];rw[<- hz];exact hp.2.2.1
   exact ⟨sqrt_le_iff.mpr ⟨z.im_pos.le,h1⟩,
     by nlinarith[sq_sqrt (by linarith:0<=st),sqrt_nonneg st,z.im_pos]⟩
  ·rintro ⟨h1,h2⟩
   have h6:sb<=z.im^2:=(by nlinarith[sq_sqrt (by linarith:0<=sb),sqrt_nonneg sb,z.im_pos]);have h7:z.im^2<=st:=(by nlinarith[sq_sqrt (by linarith:0<=st),sqrt_nonneg st,z.im_pos])
   refine ⟨hz.symm ▸ hu0,hz.symm ▸ hu1,by rw[hz];exact h7,fun hle => ?_,fun hge => ?_⟩
   ·rw[hz] at hle;rw[hz];dsimp[sb] at h6;rwa[if_pos hle] at h6
   ·
     rw[hz] at hge;rw[hz];dsimp[sb] at h6
     by_cases h : u<=1/2
     ·have he:u=1/2:=le_antisymm h hge;rw[he] at*;linarith
     ·rwa[if_neg h] at h6
 ·rw[sq_sqrt (by linarith)];dsimp[sb];rw[if_pos h]
 ·rw[sq_sqrt (by linarith)];dsimp[sb]
  by_cases h' : u<=1/2
  ·have he:u=1/2:=le_antisymm h' h;rw[he];simp;norm_num
  ·rw[if_neg h']
set_option maxHeartbeats 400000 in
lemma kl {s:ℤ->J} (hs:fk s) (z:H):∃ m k:ℤ,z ∈ aa m (s m+(k:J)*(2:J)^m) '' a8:=by
 have h0:∀ m:ℤ,(0:J) < (2:J)^m:=fun m => by positivity
 let m₀:ℤ:=⌊logb 2 (4*z.im)⌋;have h3:0 < 4*z.im:=(by linarith[z.im_pos])
 have h4:(2:J)^m₀<=4*z.im:=by
  have:=rpow_le_rpow_of_exponent_le (by norm_num:(1:J)<=2) (Int.floor_le (logb 2 (4*z.im)));simpa[rpow_logb two_pos (by norm_num) h3] using this
 have h5:4*z.im < (2:J)^(m₀+1):=by
  have:=rpow_lt_rpow_of_exponent_lt (by norm_num:(1:J) < 2) (Int.lt_floor_add_one (logb 2 (4*z.im)));rw[rpow_logb two_pos (by norm_num) h3] at this;simpa[<- rpow_intCast,Int.cast_add,Int.cast_one] using this
 let k₀:ℤ:=⌊(z.re-s m₀)/(2:J)^m₀⌋;set u:=(z.re-s m₀)/(2:J)^m₀ - k₀;set v:=z.im/(2:J)^m₀
 have h6:0<=u:=by
  change 0<=(z.re-s m₀)/(2:J)^m₀ - ⌊(z.re-s m₀)/(2:J)^m₀⌋;linarith[Int.floor_le ((z.re-s m₀)/(2:J)^m₀)]
 have h7:u<=1:=by
  change (z.re-s m₀)/(2:J)^m₀ - ⌊(z.re-s m₀)/(2:J)^m₀⌋<=1;linarith[Int.lt_floor_add_one ((z.re-s m₀)/(2:J)^m₀)]
 have h8:1/4<=v:=by dsimp[v];rw[le_div_iff₀ (h0 m₀)];linarith
 have h9:v < 1/2:=by
  dsimp[v];rw[div_lt_iff₀ (h0 m₀)];rw[zpow_add₀ (by norm_num:(2:J)≠0),zpow_one] at h5;linarith
 obtain ⟨yb,yt,_,hyb_lt,hyt_ge,_,hiff,⟨hbl,hbr⟩,_⟩:=ia h6 h7
 by_cases hv_ge : yb<=v
 ·have hf:0 < v:=by linarith[h8]
  have hg:v<=yt:=by linarith only [h9,hyt_ge]
  refine ⟨m₀,k₀,mkH u v hf,(hiff _ rfl).mpr ⟨hv_ge,hg⟩,am ?_ ?_⟩
  ·simp only [d7,mkH_re];dsimp[u];field_simp [(h0 m₀).ne'];ring
  ·simp only [cg,mkH_im];dsimp[v];exact mul_div_cancel₀ _ (h0 m₀).ne'
 ·push_neg at hv_ge
  have hj:v^2 < yb^2:=by nlinarith
  have hk:(2:J)^(m₀ - 1)=(2:J)^m₀/2:=by
   rw[show m₀ - 1=m₀+(-1) by ring,zpow_add₀ (by norm_num:(2:J)≠0)];norm_num;ring
  have hl:=hs (m₀ - 1);rw[show m₀ - 1+1=m₀ by ring] at hl
  set k':ℤ:=⌊(z.re-s (m₀ - 1))/(2:J)^(m₀ - 1)⌋;set u':=(z.re-s (m₀ - 1))/(2:J)^(m₀ - 1)-k';set v':=z.im/(2:J)^(m₀ - 1)
  have hm:0<=u':=by
   show 0<=(z.re-s (m₀ - 1))/(2:J)^(m₀ - 1)-(k':J)
   have:=Int.floor_le ((z.re-s (m₀ - 1))/(2:J)^(m₀ - 1));linarith
  have hn:u'<=1:=by
   show (z.re-s (m₀ - 1))/(2:J)^(m₀ - 1)-(k':J)<=1
   have:=Int.lt_floor_add_one ((z.re-s (m₀ - 1))/(2:J)^(m₀ - 1));linarith
  have ho:v'=2*v:=by dsimp[v',v];rw[hk];field_simp [(h0 m₀).ne']
  have j5:u'=2*u\/u'=2*u-1:=by
   have u0:(z.re-s (m₀ - 1))/(2:J)^(m₀ - 1)=2*((z.re-s m₀)/(2:J)^m₀)\/
     (z.re-s (m₀ - 1))/(2:J)^(m₀ - 1)=2*((z.re-s m₀)/(2:J)^m₀)-1:=by
    rcases hl with he | he
    ·left;rw[he,hk];field_simp [(h0 m₀).ne']
    ·right;rw[he,hk];field_simp [(h0 m₀).ne'];ring
   have u1:∀ (a:J) (j₁ j₂:ℤ),j₁=⌊a⌋->j₂=⌊2*a⌋->
     (2*a-j₂=2*(a-j₁)\/2*a-j₂=2*(a-j₁)-1):=by
    intro a j₁ j₂ h1 h2;have a0:0<=a-j₁:=(by rw[h1];linarith[Int.floor_le a]);have a1:a-j₁ < 1:=(by rw[h1];linarith[Int.lt_floor_add_one a])
    by_cases hh : a-j₁ < 1/2
    ·left
     have:j₂=2*j₁:=(by rw[h2];exact Int.floor_eq_iff.mpr ⟨by push_cast;linarith,by push_cast;linarith⟩);rw[this];push_cast;ring
    ·right
     have:j₂=2*j₁+1:=(by rw[h2];exact Int.floor_eq_iff.mpr ⟨by push_cast;linarith,by push_cast;linarith⟩);rw[this];push_cast;ring
   rcases u0 with hd | hd
   ·have h:=u1 ((z.re-s m₀)/(2:J)^m₀) k₀ k' rfl (by dsimp[k'];rw[hd])
    simpa[u',u,hd] using h
   ·
    have u2:k'=⌊2*((z.re-s m₀)/(2:J)^m₀)⌋ - 1:=by
     dsimp[k'];rw[hd,show 2*((z.re-s m₀)/(2:J)^m₀)-1=
      2*((z.re-s m₀)/(2:J)^m₀)+(-1:ℤ) by push_cast;ring,Int.floor_add_intCast];ring
    have:=u1 _ k₀ (⌊2*((z.re-s m₀)/(2:J)^m₀)⌋) rfl rfl;dsimp[u',u];rw[hd,u2];push_cast
    rcases this with h | h <;> [left;right] <;> linarith
  obtain ⟨yb',yt',_,hyb'_lt,_,_,hiff',_,hyt'⟩:=ia hm hn;have u3:yb'<=v':=(by linarith)
  have u4:v'<=yt':=by
   have u5:v'^2<=yt'^2:=by
    rw[ho,hyt']
    rcases j5 with h | h
    ·rw[hbl (by linarith)] at hj;rw[h];nlinarith
    ·rw[hbr (by linarith)] at hj;rw[h];nlinarith
   nlinarith[(show 0<=v' by linarith),(show 0<=yt' by linarith)]
  refine ⟨m₀ - 1,k',mkH u' v' (by linarith),(hiff' _ rfl).mpr ⟨u3,u4⟩,am ?_ ?_⟩
  ·simp only [d7,mkH_re];dsimp[u'];field_simp [(h0 (m₀ - 1)).ne'];ring
  ·simp only [cg,mkH_im];dsimp[v'];field_simp [(h0 (m₀ - 1)).ne']
lemma jz {s:ℤ->J} (hs:fk s):⋃₀ cz s=Set.univ:=by
 ext z;simp only [mem_sUnion,mem_univ,iff_true];obtain ⟨m,k,hz⟩:=kl hs z;let g:=aa m (s m+(k:J)*(2:J)^m);obtain ⟨w,hw,rfl⟩:=hz
 by_cases htile : w ∈ tileP
 ·exact ⟨g '' tileP,⟨m,k,rfl⟩,⟨w,htile,rfl⟩⟩
 have h0:w ∈ ar co e9∪ar cs ec∪ar bp dj∪ar bm ca∪ar bm cb:=by
  by_contra hn;exact htile (Or.inl ⟨hw,hn⟩)
 have h1:∀ {t:a3} {M:H ≃ᵢ H},w ∈ ar t M->w ∈ M '' t.pw:=
  fun ⟨u,hu,he⟩ => ⟨u,hu.1,he⟩
 have h2:∀ {B:Set H},B ⊆ ib∪it∪g6∪f8∪ff->B ⊆ tileP:=
  fun h => h.trans subset_union_right
 have h3:aw.symm.trans g=aa m (s m+((k-1:ℤ):J)*(2:J)^m):=by
  rw[e4,c9,af];exact bk (by ring) (by norm_num;push_cast;ring)
 have h4:aw.trans g=aa m (s m+((k+1:ℤ):J)*(2:J)^m):=by
  rw[e4,af];exact bk (by ring) (by norm_num;push_cast;ring)
 have h5:∀ {b:H ≃ᵢ H},(b=gL\/b=gR)->
   ∃ k':ℤ,b.trans g=aa (m-1) (s (m-1)+(k':J)*(2:J)^(m-1)):=fun {b} hb => by
  have h6:=hs (m-1);rw[show m-1+1=m by ring] at h6
  have h7:(2:J)^m=2*(2:J)^(m-1):=by
   rw[show m=(m-1)+1 by ring,zpow_add₀ (by norm_num:(2:J)≠0)];ring
  rcases hb with rfl | rfl <;> rcases h6 with he | he
  ·exact ⟨2*k,by rw[dd,af,he,h7];exact bk (by ring) (by push_cast;ring)⟩
  ·exact ⟨2*k-1,by rw[dd,af,he,h7];exact bk (by ring) (by push_cast;ring)⟩
  ·exact ⟨2*k+1,by rw[dp,af,he,h7];exact bk (by ring) (by push_cast;ring)⟩
  ·exact ⟨2*k,by rw[dp,af,he,h7];exact bk (by ring) (by push_cast;ring)⟩
 rcases h0 with ((((h | h) | h) | h) | h)
 ·
  refine ⟨aa m (s m+((k-1:ℤ):J)*(2:J)^m) '' tileP,⟨m,k-1,rfl⟩,
   aw w,h2 (fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))) (jl ▸ ⟨w,h1 h,rfl⟩),?_⟩
  have:=qca (fun f:H ≃ᵢ H => f (aw w)) h3
  simpa[trans_apply] using this.symm
 ·
  refine ⟨aa m (s m+((k+1:ℤ):J)*(2:J)^m) '' tileP,⟨m,k+1,rfl⟩,
   aw.symm w,h2 (fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))) (by
    have h8:w ∈ aw '' ib:=by rw[jk];exact h1 h
    obtain ⟨u,hu,rfl⟩:=h8;simpa using hu),?_⟩
  have:=qca (fun f:H ≃ᵢ H => f (aw.symm w)) h4
  simpa[trans_apply] using this.symm
 ·have h7:(2:J)^(m+1)=2*(2:J)^m:=by rw[zpow_add₀ (by norm_num:(2:J)≠0)];ring
  rcases hs m with he | he
  ·by_cases hev : k % 2=0
   ·set q:=k/2;have hk:k=2*q:=by omega
    refine ⟨aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)) '' tileP,⟨m+1,q,rfl⟩,
     gL w,h2 (fun x hx => Or.inl (Or.inr hx)) (l7 ▸ ⟨w,h1 h,rfl⟩),?_⟩
    have h9:gL.symm.trans g=aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)):=by
     rw[dd,c9,af,he,h7,hk];exact bk (by ring) (by norm_num;push_cast;ring)
    have:=qca (fun f:H ≃ᵢ H => f (gL w)) h9
    simpa[trans_apply] using this.symm
   ·set q:=k/2;have hk:k=2*q+1:=by omega
    refine ⟨aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)) '' tileP,⟨m+1,q,rfl⟩,
     gR w,h2 (fun x hx => Or.inr hx) (l8 ▸ ⟨w,h1 h,rfl⟩),?_⟩
    have h9:gR.symm.trans g=aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)):=by
     rw[dp,c9,af,he,h7,hk];exact bk (by ring) (by norm_num;push_cast;ring)
    have:=qca (fun f:H ≃ᵢ H => f (gR w)) h9
    simpa[trans_apply] using this.symm
  ·by_cases hev : k % 2=0
   ·set q:=k/2;have hk:k=2*q:=by omega
    refine ⟨aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)) '' tileP,⟨m+1,q,rfl⟩,
     gR w,h2 (fun x hx => Or.inr hx) (l8 ▸ ⟨w,h1 h,rfl⟩),?_⟩
    have h9:gR.symm.trans g=aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)):=by
     rw[dp,c9,af,he,h7,hk];exact bk (by ring) (by norm_num;push_cast;ring)
    have:=qca (fun f:H ≃ᵢ H => f (gR w)) h9
    simpa[trans_apply] using this.symm
   ·set q:=k/2+1;have hk:k=2*q-1:=by omega
    refine ⟨aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)) '' tileP,⟨m+1,q,rfl⟩,
     gL w,h2 (fun x hx => Or.inl (Or.inr hx)) (l7 ▸ ⟨w,h1 h,rfl⟩),?_⟩
    have h9:gL.symm.trans g=aa (m+1) (s (m+1)+(q:J)*(2:J)^(m+1)):=by
     rw[dd,c9,af,he,h7,hk];exact bk (by ring) (by norm_num;push_cast;ring)
    have:=qca (fun f:H ≃ᵢ H => f (gL w)) h9
    simpa[trans_apply] using this.symm
 ·obtain ⟨k',hk'⟩:=h5 (Or.inl rfl)
  refine ⟨aa (m-1) (s (m-1)+(k':J)*(2:J)^(m-1)) '' tileP,⟨m-1,k',rfl⟩,
   gL.symm w,h2 (fun x hx => Or.inl (Or.inl (Or.inr hx))) (by
    have h8:w ∈ gL '' g6:=by rw[k3];exact h1 h
    obtain ⟨u,hu,rfl⟩:=h8;simpa using hu),?_⟩
  have:=qca (fun f:H ≃ᵢ H => f (gL.symm w)) hk'
  simpa[trans_apply] using this.symm
 ·obtain ⟨k',hk'⟩:=h5 (Or.inr rfl)
  refine ⟨aa (m-1) (s (m-1)+(k':J)*(2:J)^(m-1)) '' tileP,⟨m-1,k',rfl⟩,
   gR.symm w,h2 (fun x hx => Or.inl (Or.inl (Or.inr hx))) (by
    have h8:w ∈ gR '' g6:=by rw[k4];exact h1 h
    obtain ⟨u,hu,rfl⟩:=h8;simpa using hu),?_⟩
  have:=qca (fun f:H ≃ᵢ H => f (gR.symm w)) hk'
  simpa[trans_apply] using this.symm
set_option maxHeartbeats 400000 in
lemma k0:a8 ⊆ closure (interior a8):=by
 intro u hu;rw[Metric.mem_closure_iff];intro ε hε
 have h6:Continuous (fun w:H => w.re):=qcr
 have h7:Continuous (fun w:H => w.im):=qci
 have h8:∀ c xc:J,Continuous (fun w:H => c-(w.re-xc)^2):=
  fun c xc => qkc.sub ((h6.sub qkc).pow 2)
 have h9:Continuous (fun w:H => w.im^2):=h7.pow 2
 have hf:∀ w:H,0 < w.re->w.re < 1->w.im^2 < 1/2-(w.re-1/2)^2->
   1/8-(w.re-1/4)^2 < w.im^2->1/8-(w.re-3/4)^2 < w.im^2->
   w ∈ interior a8:=fun w h1 h2 h3 h4 h5 =>
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
   (((isOpen_lt qkc h6).inter ((isOpen_lt h6 qkc).inter
    ((isOpen_lt h9 (h8 (1/2) (1/2))).inter
     ((isOpen_lt (h8 (1/8) (1/4)) h9).inter (isOpen_lt (h8 (1/8) (3/4)) h9))))).mem_nhds
    ⟨h1,h2,h3,h4,h5⟩)
   (fun v hv => ⟨hv.1.le,hv.2.1.le,hv.2.2.1.le,fun _ => hv.2.2.2.1.le,fun _ => hv.2.2.2.2.le⟩))
 have hg:∀ {x:J},0<=x->1+x^2/4<=cosh x:=fun {x} hx => by
  have h1:=sum_le_exp_of_nonneg hx 3;simp[Finset.sum_range_succ,Nat.factorial] at h1;have h2:=add_one_le_exp (-x);rw[cosh_eq];linarith
 have hh:1/16<=u.im^2:=by
  by_cases h : u.re<=1/2
  ·nlinarith[hu.2.2.2.1 h,hu.1]
  ·nlinarith[hu.2.2.2.2 (le_of_not_ge h),hu.2.1]
 have hj:1/4<=u.im:=by nlinarith[u.im_pos]
 by_cases htop : u.im^2=1/2-(u.re-1/2)^2
 ·set t:=min ε 1/16
  have hk:0 < t:=(by positivity);have hl:t<=1/16:=(by dsimp[t];linarith[qmr ε 1]);have hm:t < ε:=(by dsimp[t];linarith[qml ε 1]);set wx:=(1-t)*u.re+t*(1/2);set wy:=(1-t)*u.im+t*(1/2);have ho:0 < wy:=(by dsimp[wy];nlinarith[hj])
  have j5:wy^2 < 1/2-(wx-1/2)^2:=by
   have:(wx-1/2)^2+wy^2=(1-t)^2*((u.re-1/2)^2+u.im^2)+
     2*t*(1-t)*(u.im*(1/2))+t^2*(1/4):=by dsimp[wx,wy];ring
   have:u.im^2<=1/2:=(by linarith[sq_nonneg (u.re-1/2)]);nlinarith[htop,hj,sq_nonneg (u.im-1/2)]
  have u0:1/2<=u.im:=by
   have u1:(u.re-1/2)^2<=1/4:=(by nlinarith[hu.1,hu.2.1]);nlinarith[htop,u.im_pos]
  have u2:1/8-(wx-1/4)^2 < wy^2:=by
   have u3:1/2<=wy:=(by dsimp[wy];nlinarith[hk,hl,u0]);nlinarith[sq_nonneg (wx-1/4)]
  have u4:1/8-(wx-3/4)^2 < wy^2:=by
   have u3:1/2<=wy:=(by dsimp[wy];nlinarith[hk,hl,u0]);nlinarith[sq_nonneg (wx-3/4)]
  refine ⟨mkH wx wy ho,hf _ (by dsimp[wx];nlinarith[hu.1]) (by dsimp[wx];nlinarith[hu.2.1]) j5 u2 u4,?_⟩
  have u5:cosh (dist u (mkH wx wy ho))=1+t^2*((u.re-1/2)^2+(u.im-1/2)^2)/(2*u.im*wy):=by
   rw[an];simp only [mkH_re,mkH_im];dsimp[wx,wy];field_simp [u.im_pos.ne',ho.ne'];ring
  have u6:|dist u (mkH wx wy ho)| < |ε|:=by
   have h1:=hg hε.le;have u7:(u.re-1/2)^2+(u.im-1/2)^2<=1/2:=(by linarith only [htop,hj])
   have u8:1/8<=2*u.im*wy:=by
    have u9:1/4<=wy:=by
     have ua:(1-t)*(1/2)<=(1-t)*u.im:=mul_le_mul_of_nonneg_left u0 (by linarith only [hl]);dsimp[wy];linarith only [hk,hl,ua]
    have:=mul_le_mul hj u9 (by norm_num) (by linarith only [hj]);linarith only [this]
   have ub:t^2*((u.re-1/2)^2+(u.im-1/2)^2)/(2*u.im*wy) < ε^2/4:=by
    rw[div_lt_div_iff₀ (mul_pos (mul_pos two_pos u.im_pos) ho) (by norm_num)];have uc:t<=ε/16:=(by dsimp[t];linarith only [qml ε 1])
    have ud:t^2<=ε^2/256:=by
     have:=mul_le_mul uc uc hk.le (by linarith only [hε]);linarith only [this]
    have ue:t^2*((u.re-1/2)^2+(u.im-1/2)^2)<=(ε^2/256)*(1/2):=
     mul_le_mul ud u7 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith only [sq_nonneg ε])
    have uf:0 < ε^2:=sq_pos_of_pos hε
    have hR:ε^2/8<=ε^2*(2*u.im*wy):=by
     calc ε^2/8=ε^2*(1/8):=by ring
          _<=ε^2*(2*u.im*wy):=mul_le_mul_of_nonneg_left u8 uf.le
    have hL:t^2*((u.re-1/2)^2+(u.im-1/2)^2)*4<=ε^2/128:=by
     have:=mul_le_mul_of_nonneg_right ue (by norm_num:(0:J)<=4);linarith only [this]
    linarith only [hL,hR,uf]
   exact cosh_lt_cosh.mp (by rw[u5];linarith only [h1,ub])
  rwa[abs_of_nonneg dist_nonneg,abs_of_pos hε] at u6
 ·have ug:0 < 1/2-(u.re-1/2)^2-u.im^2:=by linarith[lt_of_le_of_ne hu.2.2.1 htop]
  set gval:J:=1/2-(u.re-1/2)^2-u.im^2;set δ:J:=min (min ε 1) gval/32;have uh:0 < δ:=(by positivity [ug]);have ui:δ<=1/32:=(by dsimp[δ];linarith only [qmr ε 1,qml (min ε 1) gval]);have uj:δ<=gval/32:=(by dsimp[δ];linarith only [qmr (min ε 1) gval]);have uk:δ<=ε/32:=(by dsimp[δ];linarith only [qml ε 1,qml (min ε 1) gval]);set wx:=u.re+δ^2*(1/2-u.re);set wy:=u.im+δ;have ho:0 < wy:=(by linarith[u.im_pos])
  have ul:δ^2<=δ:=by
   have:=mul_le_mul_of_nonneg_right ui uh.le;rw[sq];linarith only [this,uh]
  have um:|wx-u.re|<=δ^2/2:=by
   rw[show wx-u.re=δ^2*(1/2-u.re) by ring,abs_mul,abs_of_nonneg (sq_nonneg δ)]
   have un:|1/2-u.re|<=1/2:=abs_le.mpr ⟨by linarith only [hu.2.1],by linarith only [hu.1]⟩
   have:=mul_le_mul_of_nonneg_left un (sq_nonneg δ);linarith only [this]
  have j5:wy^2 < 1/2-(wx-1/2)^2:=by
   have uo:u.im<=1:=by
    have up:u.im^2<=1/2:=by linarith only [hu.2.2.1,sq_nonneg (u.re-1/2)]
    by_contra hgt;push_neg at hgt
    have:=mul_lt_mul hgt hgt.le zero_lt_one (by linarith only [hgt]);rw[sq] at up;linarith only [this,up]
   have h1:(wx-1/2)^2<=(u.re-1/2)^2:=by
    have uq:wx-1/2=(1 - δ^2)*(u.re-1/2):=by dsimp[wx];ring
    have ur:(1 - δ^2)^2<=1:=by
     have:0<=1 - δ^2:=(by linarith only [ul,ui]);have:1 - δ^2<=1:=(by linarith only [sq_nonneg δ]);have:=mul_le_mul this this (by linarith only [ul,ui]) zero_le_one;linarith only [this]
    rw[uq,mul_pow];have:=mul_le_mul_of_nonneg_right ur (sq_nonneg (u.re-1/2));linarith only [this]
   have us:wy^2-u.im^2<=3*δ:=by
    have ut:wy^2-u.im^2=2*u.im*δ+δ^2:=by dsimp[wy];ring
    have uu:2*u.im*δ<=2*δ:=by
     have:=mul_le_mul_of_nonneg_right (by linarith only [uo]:2*u.im<=2) uh.le;linarith only [this]
    linarith only [ut,uu,ul]
   have uv:gval=1/2-(u.re-1/2)^2-u.im^2:=rfl;linarith only [h1,us,uj,ug,uv]
  have uw:u.im^2+δ/2 < wy^2:=by
   have:wy^2-u.im^2=2*u.im*δ+δ^2:=by dsimp[wy];ring
   have uu:δ/2<=2*u.im*δ:=by
    have:=mul_le_mul_of_nonneg_right (by linarith only [hj]:(1/2:J)<=2*u.im) uh.le;linarith only [this]
   linarith only [this,uu,sq_pos_of_pos uh]
  have ux:δ^2/2 < δ/2:=by
   have:=mul_le_mul_of_nonneg_right ui uh.le;linarith only [this,uh,sq_nonneg δ]
  have uy:u.re - δ^2/2<=wx:=(by linarith only [(abs_le.mp um).1]);have uz:wx<=u.re+δ^2/2:=(by linarith only [(abs_le.mp um).2])
  have u2:1/8-(wx-1/4)^2 < wy^2:=by
   by_cases hx : u.re<=1/2
   ·have h0:=hu.2.2.2.1 hx
    have v0:|(u.re-1/4)+(wx-1/4)|<=1:=abs_le.mpr
     ⟨by linarith only [hu.1,uy,ul,ui],by linarith only [hx,uz,ul,ui]⟩
    have v1:(wx-1/4)^2-(u.re-1/4)^2=(wx-u.re)*((u.re-1/4)+(wx-1/4)):=by ring
    have v2:|(wx-1/4)^2-(u.re-1/4)^2|<=δ^2/2:=by
     rw[v1,abs_mul]
     calc |wx-u.re| * |(u.re-1/4)+(wx-1/4)|
          <=(δ^2/2)*1:=mul_le_mul um v0 (abs_nonneg _) (by linarith only [sq_nonneg δ])
         _=δ^2/2:=mul_one _
    linarith only [h0,uw,ux,(abs_le.mp v2).1]
   ·have h0:=hu.2.2.2.2 (le_of_not_ge hx)
    have v3:1/2<=wx:=by
     have:wx-1/2=(1 - δ^2)*(u.re-1/2):=(by dsimp[wx];ring);have:0<=(1 - δ^2)*(u.re-1/2):=mul_nonneg (by linarith only [ul,ui]) (by linarith only [hx]);linarith only [this,‹wx-1/2=_›]
    have v4:|u.re-3/4|<=wx-1/4:=abs_le.mpr
     ⟨by linarith only [hx,v3],by linarith only [hu.2.1,v3]⟩
    have v5:(u.re-3/4)^2<=(wx-1/4)^2:=by
     rw[<- sq_abs (u.re-3/4),sq,sq];exact mul_le_mul v4 v4 (abs_nonneg _) (by linarith only [v3])
    linarith only [h0,v5,uw,uh]
  have u4:1/8-(wx-3/4)^2 < wy^2:=by
   by_cases hx : 1/2<=u.re
   ·have h0:=hu.2.2.2.2 hx
    have v0:|(u.re-3/4)+(wx-3/4)|<=1:=abs_le.mpr
     ⟨by linarith only [hx,uy,ul,ui],by linarith only [hu.2.1,uz,ul,ui]⟩
    have v1:(wx-3/4)^2-(u.re-3/4)^2=(wx-u.re)*((u.re-3/4)+(wx-3/4)):=by ring
    have v2:|(wx-3/4)^2-(u.re-3/4)^2|<=δ^2/2:=by
     rw[v1,abs_mul]
     calc |wx-u.re| * |(u.re-3/4)+(wx-3/4)|
          <=(δ^2/2)*1:=mul_le_mul um v0 (abs_nonneg _) (by linarith only [sq_nonneg δ])
         _=δ^2/2:=mul_one _
    linarith only [h0,uw,ux,(abs_le.mp v2).1]
   ·have h0:=hu.2.2.2.1 (le_of_not_ge hx)
    have v6:wx<=1/2:=by
     have:1/2-wx=(1 - δ^2)*(1/2-u.re):=(by dsimp[wx];ring);have:0<=(1 - δ^2)*(1/2-u.re):=mul_nonneg (by linarith only [ul,ui]) (by linarith only [hx]);linarith only [this,‹1/2-wx=_›]
    have v4:|u.re-1/4|<=3/4-wx:=abs_le.mpr
     ⟨by linarith only [hu.1,v6],by linarith only [hx,v6]⟩
    have v5:(u.re-1/4)^2<=(wx-3/4)^2:=by
     have:(wx-3/4)^2=(3/4-wx)^2:=(by ring);rw[this,<- sq_abs (u.re-1/4),sq,sq];exact mul_le_mul v4 v4 (abs_nonneg _) (by linarith only [v6])
    linarith only [h0,v5,uw,uh]
  have v7:0 < wx:=by
   have:0 < δ^2*(1/2-u.re)\/1/2<=u.re:=by
    by_cases h : u.re < 1/2
    ·left;exact mul_pos (sq_pos_of_pos uh) (by linarith only [h])
    ·right;linarith only [h]
   rcases this with hp | hge
   ·dsimp[wx];linarith only [hu.1,hp]
   ·dsimp[wx];have:=mul_le_mul_of_nonneg_left (by linarith only [hu.2.1]:-1/2<=1/2-u.re) (sq_nonneg δ);linarith only [hge,ul,ui,this]
  have v8:wx < 1:=by
   have:δ^2*(1/2-u.re) < 0\/u.re<=1/2:=by
    by_cases h : 1/2 < u.re
    ·left;exact mul_neg_of_pos_of_neg (sq_pos_of_pos uh) (by linarith only [h])
    ·right;linarith only [h]
   rcases this with hn | hle
   ·dsimp[wx];linarith only [hu.2.1,hn]
   ·dsimp[wx];have:=mul_le_mul_of_nonneg_left (by linarith only [hu.1]:1/2-u.re<=1/2) (sq_nonneg δ);linarith only [hle,ul,ui,this]
  refine ⟨mkH wx wy ho,hf _ v7 v8 j5 u2 u4,?_⟩
  have u5:cosh (dist u (mkH wx wy ho))=1+((u.re-wx)^2+δ^2)/(2*u.im*wy):=by
   rw[an];simp only [mkH_re,mkH_im];dsimp[wy];field_simp [u.im_pos.ne',ho.ne'];ring
  have u6:|dist u (mkH wx wy ho)| < |ε|:=by
   have h1:=hg hε.le
   have u7:(u.re-wx)^2+δ^2<=2*δ^2:=by
    have u1:(u.re-wx)^2<=(δ^2/2)^2:=by
     have ha:|u.re-wx|<=δ^2/2:=by rwa[abs_sub_comm]
     rw[<- sq_abs (u.re-wx),sq,sq];exact mul_le_mul ha ha (abs_nonneg _) (by linarith only [sq_nonneg δ])
    have h4:(δ^2/2)^2<=δ^2:=by
     have v9:(δ^2)^2<=δ^2:=by
      have:=mul_le_mul_of_nonneg_right (by linarith only [ul,ui]:δ^2<=1) (sq_nonneg δ);linarith only [this]
     linarith only [v9,sq_nonneg (δ^2)]
    linarith only [u1,h4]
   have u8:1/8<=2*u.im*wy:=by
    have:=mul_le_mul hj (by dsimp[wy];linarith only [hj,uh]:1/4<=wy) (by norm_num) u.im_pos.le;linarith only [this]
   have ub:((u.re-wx)^2+δ^2)/(2*u.im*wy) < ε^2/4:=by
    rw[div_lt_div_iff₀ (mul_pos (mul_pos two_pos u.im_pos) ho) (by norm_num)]
    have va:δ^2<=ε^2/1024:=by
     have:=mul_le_mul uk uk uh.le (by linarith only [hε]);linarith only [this]
    have uf:0 < ε^2:=sq_pos_of_pos hε
    have hR:ε^2/8<=ε^2*(2*u.im*wy):=by
     have:=mul_le_mul_of_nonneg_left u8 uf.le;linarith only [this]
    linarith only [u7,va,hR,uf]
   exact cosh_lt_cosh.mp (by rw[u5];linarith only [h1,ub])
  rwa[abs_of_nonneg dist_nonneg,abs_of_pos hε] at u6
set_option maxHeartbeats 400000 in
lemma m0 (t:a3):t.pw ⊆ closure (interior t.pw):=by
 intro u hu;rw[Metric.mem_closure_iff];intro ε hε
 have h0:Continuous (fun w:H => w.re):=qcr
 have h7:Continuous (fun w:H => w.im):=qci
 have h8:∀ w:H,w.re < 0->1 < w.re^2+w.im^2->(w.re-t.xc)^2+w.im^2 < t.Rt^2->
   w ∈ interior t.pw:=fun w h1 h2 h3 =>
  interior_maximal (fun v hv => (t.pj v).mpr
   ⟨hv.1.le,((ag 0 1 one_pos v).mpr (by simpa using hv.2.1)).le,
    ((ah t.xc t.Rt t.ot v).mpr hv.2.2).le⟩)
   ((isOpen_lt h0 qkc).inter ((isOpen_lt qkc ((h0.pow 2).add (h7.pow 2))).inter
     (isOpen_lt (((h0.sub qkc).pow 2).add (h7.pow 2)) qkc)))
   ⟨h1,h2,h3⟩
 have ⟨hr,hb,hh⟩:=(t.pj u).mp hu
 have h9:1<=u.re^2+u.im^2:=by
  rcases hb.eq_or_lt with e | l
  ·linarith[(a2 0 1 one_pos u).mp e]
  ·linarith[(ag 0 1 one_pos u).mp l]
 have hf:(u.re-t.xc)^2+u.im^2<=t.Rt^2:=by
  rcases hh.eq_or_lt with e | g
  ·linarith[(a2 t.xc t.Rt t.ot u).mp e.symm]
  ·linarith[(ah t.xc t.Rt t.ot u).mp g]
 have hj:∀ {x:J},0<=x->1+x^2/4<=cosh x:=fun {x} hx => by
  have h1:=sum_le_exp_of_nonneg hx 3;simp[Finset.sum_range_succ,Nat.factorial] at h1;have h2:=add_one_le_exp (-x);rw[cosh_eq];linarith
 have hk:=t.px hu;have hl:0 < t.pf:=t.pg;have hm:t.pf<=u.im:=hk.2.2.1
 by_cases hre0 : u.re=0
 ·by_cases htop : u.im < (1+t.eB)/2
  ·set δ:=min (min (t.pf*ε) (t.pf)) (min ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1))/8
   have hn:0 < δ:=by positivity [hl,t.q8,t.p8,(show 0 < t.eB-1 by linarith[t.pm])]
   have ho:δ<=t.pf*ε/8:=(by dsimp[δ];linarith[qml (t.pf*ε) t.pf,qml (min (t.pf*ε) t.pf) (min ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1))]);have j5:δ<=t.pf/8:=(by dsimp[δ];linarith[qmr (t.pf*ε) t.pf,qml (min (t.pf*ε) t.pf) (min ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1))]);have u0:δ<=(t.eB-1)/8:=(by dsimp[δ];linarith[qmr ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1),qmr (min (t.pf*ε) t.pf) (min ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1))])
   have u1:δ*(1+t.xc+t.eB)<=(t.eB-1)/8:=by
     have h1:δ<=(t.eB-1)/(1+t.xc+t.eB)/8:=(by dsimp[δ];linarith[qml ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1),qmr (min (t.pf*ε) t.pf) (min ((t.eB-1)/(1+t.xc+t.eB)) (t.eB-1))]);have u2:0 < 1+t.xc+t.eB:=(by positivity [t.q8,t.p8])
     calc δ*(1+t.xc+t.eB)<=((t.eB-1)/(1+t.xc+t.eB)/8)*(1+t.xc+t.eB):=
           mul_le_mul_of_nonneg_right h1 u2.le
          _=((t.eB-1)/(1+t.xc+t.eB)*(1+t.xc+t.eB))/8:=by ring
          _=(t.eB-1)/8:=by rw[div_mul_cancel₀ _ u2.ne']
   set wy:=u.im+δ;have u3:0 < wy:=(by linarith[u.im_pos])
   have u4:(-δ - t.xc)^2+wy^2 < t.Rt^2:=by
     have u5:wy<=(1+t.eB)/2+(t.eB-1)/8:=(by linarith);have h1:3*(t.eB-1)/8<=t.eB-wy:=(by linarith)
     have h2:3*(t.eB-1)/8*t.eB<=t.eB^2-wy^2:=by
      have:t.eB<=t.eB+wy:=by linarith
      calc 3*(t.eB-1)/8*t.eB<=(t.eB-wy)*(t.eB+wy):=
            mul_le_mul h1 this t.p8.le (by linarith)
           _=t.eB^2-wy^2:=by ring
     have h3:δ<=1:=by
      have u6:δ*(1+t.eB)<=t.eB-1:=by
       have:0<=δ*t.xc:=mul_nonneg hn.le t.q8.le;linarith[u1,t.pm]
      by_contra hg;push_neg at hg
      have:1+t.eB < δ*(1+t.eB):=(by linarith[mul_lt_mul_of_pos_right hg (by linarith[t.p8]:0 < 1+t.eB)]);linarith
     have h4:δ*(δ+2*t.xc)<=2*δ*(1+t.xc+t.eB):=by
      have:δ+2*t.xc<=2*(1+t.xc+t.eB):=(by linarith[h3,t.p8]);have:=mul_le_mul_of_nonneg_left this hn.le;linarith
     have h5:2*δ*(1+t.xc+t.eB)<=(t.eB-1)/4:=by linarith[u1]
     have h6:(t.eB-1)/4 < 3*(t.eB-1)/8*t.eB:=by
      have u7:0 < t.eB-1:=(by linarith[t.pm]);have:=mul_lt_mul_of_pos_left t.pm u7;linarith
     have:(-δ - t.xc)^2+wy^2=t.xc^2+wy^2+δ*(δ+2*t.xc):=(by ring);linarith[t.ou]
   have u8:1 < (-δ)^2+wy^2:=by
     have h1:1<=u.im^2:=(by rw[hre0] at h9;norm_num at h9;nlinarith[u.im_pos,abs_of_pos u.im_pos]);have h2:u.im^2 < wy^2:=(by dsimp[wy];nlinarith[u.im_pos,hn]);nlinarith[sq_nonneg δ]
   refine ⟨mkH (-δ) wy u3,h8 _ (by rw[mkH_re];linarith) (by rw[mkH_re,mkH_im];exact u8) (by rw[mkH_re,mkH_im];exact u4),?_⟩
   have u9:cosh (dist u (mkH (-δ) wy u3))=1+(2*δ^2)/(2*u.im*wy):=by
     rw[an];simp only [mkH_re,mkH_im,hre0];dsimp[wy];field_simp [u.im_pos.ne',u3.ne'];ring
   have ua:=cosh_lt_cosh.mp (by
     have h1:=hj hε.le
     have ub:2*δ^2/(2*u.im*wy) < ε^2/4:=by
      rw[div_lt_div_iff₀ (by positivity) (by norm_num)]
      have uc:δ^2<=(t.pf*ε)^2/64:=by
       have:=mul_le_mul ho ho hn.le (by positivity);linarith
      have ud:t.pf^2<=u.im*wy:=by
       rw[sq];exact mul_le_mul hm (by dsimp[wy];linarith) hl.le u.im_pos.le
      have hR:(t.pf*ε)^2/2<=ε^2*(2*u.im*wy)/4:=by
       have:=mul_le_mul_of_nonneg_left ud (sq_nonneg ε);linarith
      have ue:0 < (t.pf*ε)^2:=sq_pos_of_pos (mul_pos hl hε);linarith
     have uf:cosh (dist u (mkH (-δ) wy u3)) < cosh ε:=by
      rw[u9];linarith only [h1,ub]
     exact uf)
   rwa[abs_of_nonneg dist_nonneg,abs_of_pos hε] at ua
  ·push_neg at htop
   set vy:J:=t.xc/u.im+1;have ug:0 < vy:=(by positivity [t.q8,u.im_pos]);set M:J:=1+vy;have uh:0 < M:=(by linarith);set δ:=min (min (t.pf*ε) (u.im)) (min ((u.im^2-1)/(4*u.im*vy)) (u.im/(1+vy^2)))/(8*M);have ui:1 < u.im:=(by linarith[t.pm])
   have hn:0 < δ:=by positivity [hl,u.im_pos,(show 0 < u.im^2-1 by nlinarith)]
   have ho:M*δ<=t.pf*ε/8:=by
     have h1:δ<=(t.pf*ε)/(8*M):=div_le_div_of_nonneg_right
      ((qml _ _).trans (qml _ _)) (by positivity)
     calc M*δ<=M*((t.pf*ε)/(8*M)):=mul_le_mul_of_nonneg_left h1 uh.le
          _=t.pf*ε/8:=by field_simp [uh.ne']
   have uj:M*δ<=u.im/8:=by
     have h1:δ<=u.im/(8*M):=div_le_div_of_nonneg_right
      ((qml _ _).trans (qmr _ _)) (by positivity)
     calc M*δ<=M*(u.im/(8*M)):=mul_le_mul_of_nonneg_left h1 uh.le
          _=u.im/8:=by field_simp [uh.ne']
   have uk:4*u.im*vy*δ<=(u.im^2-1)/8:=by
     have h1:δ<=(u.im^2-1)/(4*u.im*vy)/8:=by
      dsimp[δ];exact (div_le_div_of_nonneg_right (qmr _ _) (by positivity)).trans
       ((div_le_div_of_nonneg_right (qml _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity [show 0 < u.im^2-1 by nlinarith]) (by norm_num) (by linarith)))
     have:=mul_le_mul_of_nonneg_left h1 (by positivity:0<=4*u.im*vy)
     field_simp [show 4*u.im*vy≠0 by positivity] at this ⊢;linarith
   have ul:(1+vy^2)*δ<=u.im/8:=by
     have h1:δ<=u.im/(1+vy^2)/8:=by
      dsimp[δ];exact (div_le_div_of_nonneg_right (qmr _ _) (by positivity)).trans
       ((div_le_div_of_nonneg_right (qmr _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity [u.im_pos]) (by norm_num) (by linarith)))
     have:=mul_le_mul_of_nonneg_left h1 (by positivity:0<=1+vy^2)
     field_simp [show 1+vy^2≠0 by positivity] at this ⊢;linarith
   set wy:=u.im-vy*δ;have u3:0 < wy:=(by dsimp[wy];nlinarith[uj,ug])
   have um:1 < (-δ)^2+wy^2:=by
     have:(-δ)^2+wy^2=u.im^2-2*u.im*vy*δ+(1+vy^2)*δ^2:=(by dsimp[wy];ring);nlinarith[uk,sq_nonneg δ]
   have u4:(-δ - t.xc)^2+wy^2 < t.Rt^2:=by
     have un:u.im*vy=t.xc+u.im:=by dsimp[vy];field_simp [u.im_pos.ne']
     have uo:(-δ - t.xc)^2+wy^2-(t.xc^2+u.im^2)=δ*(-2*u.im+(1+vy^2)*δ):=by
      have h1:(-δ - t.xc)^2+wy^2-(t.xc^2+u.im^2)=
        δ^2+2*δ*(t.xc-u.im*vy)+vy^2*δ^2:=by dsimp[wy];ring
      rw[h1,un];ring
     have up:δ*(-2*u.im+(1+vy^2)*δ) < 0:=
      mul_neg_of_pos_of_neg hn (by linarith only [ul,u.im_pos])
     have uq:t.xc^2+u.im^2<=t.Rt^2:=by
      rw[hre0] at hf;simpa using hf
     linarith only [uo,up,uq]
   refine ⟨mkH (-δ) wy u3,h8 _ (by rw[mkH_re];linarith only [hn]) (by rw[mkH_re,mkH_im];exact um) (by rw[mkH_re,mkH_im];exact u4),?_⟩
   have u9:cosh (dist u (mkH (-δ) wy u3))=1+(δ^2+(vy*δ)^2)/(2*u.im*wy):=by
     rw[an];simp only [mkH_re,mkH_im,hre0];dsimp[wy];field_simp [u.im_pos.ne',u3.ne'];ring
   have ua:=cosh_lt_cosh.mp (by
     have h1:=hj hε.le
     have ur:δ^2+(vy*δ)^2<=(M*δ)^2:=by
      have:(M*δ)^2-(δ^2+(vy*δ)^2)=2*vy*δ^2:=(by dsimp[M];ring);linarith only [this,mul_nonneg (by linarith only [ug]:0<=2*vy) (sq_nonneg δ)]
     have ud:t.pf^2/2<=u.im*wy:=by
      have us:u.im/2<=wy:=by
       have:vy*δ<=M*δ:=mul_le_mul_of_nonneg_right (by dsimp[M];linarith only []) hn.le;dsimp[wy];linarith only [this,uj,u.im_pos]
      calc t.pf^2/2=t.pf*(t.pf/2):=by ring
           _<=u.im*(u.im/2):=mul_le_mul hm (by linarith only [hm]) (by linarith only [hl]) u.im_pos.le
           _<=u.im*wy:=mul_le_mul_of_nonneg_left us u.im_pos.le
     have ub:(δ^2+(vy*δ)^2)/(2*u.im*wy) < ε^2/4:=by
      rw[div_lt_div_iff₀ (by positivity) (by norm_num)]
      have uc:(M*δ)^2<=(t.pf*ε)^2/64:=by
       have:=mul_le_mul ho ho (mul_nonneg uh.le hn.le) (by positivity);linarith only [this]
      have hR:(t.pf*ε)^2/4<=ε^2*(2*u.im*wy)/4:=by
       have:=mul_le_mul_of_nonneg_left ud (sq_nonneg ε);linarith only [this]
      have ue:0 < (t.pf*ε)^2:=sq_pos_of_pos (mul_pos hl hε);linarith only [ur,uc,hR,ue]
     have uf:cosh (dist u (mkH (-δ) wy u3)) < cosh ε:=by
      rw[u9];linarith only [h1,ub]
     exact uf)
   rwa[abs_of_nonneg dist_nonneg,abs_of_pos hε] at ua
 ·have ut:u.re < 0:=lt_of_le_of_ne hr hre0
  set vy:J:=(t.xc/2-u.re)/u.im;have ug:0 < vy:=div_pos (by linarith[t.q8]) u.im_pos;set M:J:=1+vy;have uh:0 < M:=(by linarith);set δ:=min (min (t.pf*ε) (-u.re)) (t.xc/(2*(1+vy^2)))/(8*M)
  have hn:0 < δ:=by positivity [hl,show 0 < -u.re by linarith,t.q8]
  have ho:M*δ<=t.pf*ε/8:=by
   have h1:δ<=t.pf*ε/(8*M):=
     div_le_div_of_nonneg_right ((qml _ _).trans (qml _ _)) (by positivity)
   calc M*δ<=M*(t.pf*ε/(8*M)):=mul_le_mul_of_nonneg_left h1 uh.le
        _=t.pf*ε/8:=by field_simp [uh.ne']
  have uu:δ<=-u.re/8:=by
   have h1:δ<=(-u.re)/(8*M):=
     div_le_div_of_nonneg_right ((qml _ _).trans (qmr _ _)) (by positivity)
   have h2:(-u.re)/(8*M)<=(-u.re)/8:=
     div_le_div_of_nonneg_left (by linarith only [ut]) (by norm_num) (by linarith only [ug])
   exact h1.trans h2
  have uv:(1+vy^2)*δ < t.xc:=by
   have h1:δ<=t.xc/(2*(1+vy^2))/8:=by
     dsimp[δ];exact div_le_div_of_nonneg_left (by positivity [t.q8]) (by norm_num) (by linarith only [ug]) |>.trans'
      (div_le_div_of_nonneg_right (qmr _ _) (by positivity))
   have h2:(1+vy^2)*(t.xc/(2*(1+vy^2))/8)=t.xc/16:=by field_simp [show 1+vy^2≠0 by positivity];ring
   calc (1+vy^2)*δ<=(1+vy^2)*(t.xc/(2*(1+vy^2))/8):=mul_le_mul_of_nonneg_left h1 (by positivity)
        _=t.xc/16:=h2
        _ < t.xc:=by linarith only [t.q8]
  set wx:=u.re+δ;set wy:=u.im+vy*δ;have u3:0 < wy:=add_pos u.im_pos (mul_pos ug hn);have un:u.im*vy=t.xc/2-u.re:=mul_div_cancel₀ _ u.im_pos.ne'
  have u8:1 < wx^2+wy^2:=by
   have h1:wx^2+wy^2-(u.re^2+u.im^2)=δ^2+2*δ*(u.re+u.im*vy)+vy^2*δ^2:=by
     dsimp[wx,wy];ring
   rw[un] at h1
   have uw:0 < δ*(t.xc+(1+vy^2)*δ):=
     mul_pos hn (add_pos t.q8 (mul_pos (by linarith only [sq_nonneg vy]) hn))
   linarith only [h1,h9,uw]
  have ux:(wx-t.xc)^2+wy^2 < t.Rt^2:=by
   have h1:(wx-t.xc)^2+wy^2-((u.re-t.xc)^2+u.im^2)=δ^2+2*δ*(u.re-t.xc+u.im*vy)+vy^2*δ^2:=by
     dsimp[wx,wy];ring
   rw[un] at h1
   have up:δ*(-t.xc+(1+vy^2)*δ) < 0:=
     mul_neg_of_pos_of_neg hn (by linarith only [uv])
   linarith only [h1,hf,up]
  refine ⟨mkH wx wy u3,h8 _ (by dsimp[wx];linarith) u8 ux,?_⟩
  have u9:cosh (dist u (mkH wx wy u3))=1+(δ^2+(vy*δ)^2)/(2*u.im*wy):=by
   rw[an];simp only [mkH_re,mkH_im];dsimp[wx,wy];field_simp [u.im_pos.ne',u3.ne'];ring
  have ua:|dist u (mkH wx wy u3)| < |ε|:=by
   have h1:=hj hε.le
   have ur:δ^2+(vy*δ)^2<=(M*δ)^2:=by
     have:(M*δ)^2-(δ^2+(vy*δ)^2)=2*vy*δ^2:=(by dsimp[M];ring);linarith only [this,mul_nonneg (by linarith only [ug]:0<=2*vy) (sq_nonneg δ)]
   have ud:t.pf^2<=u.im*wy:=by
     rw[sq];exact mul_le_mul hm (by dsimp[wy];linarith only [hm,mul_pos ug hn]) hl.le u.im_pos.le
   have ub:(δ^2+(vy*δ)^2)/(2*u.im*wy) < ε^2/4:=by
     rw[div_lt_div_iff₀ (mul_pos (mul_pos two_pos u.im_pos) u3) (by norm_num)]
     have uc:(M*δ)^2<=(t.pf*ε)^2/64:=by
      have:=mul_le_mul ho ho (mul_nonneg uh.le hn.le) (by positivity [hl,hε]);linarith only [this]
     have hR:(t.pf*ε)^2/2<=ε^2*(2*u.im*wy)/4:=by
      have:=mul_le_mul_of_nonneg_left ud (sq_nonneg ε);linarith only [this]
     have ue:0 < (t.pf*ε)^2:=sq_pos_of_pos (mul_pos hl hε);linarith only [ur,uc,hR,ue]
   exact cosh_lt_cosh.mp (by rw[u9];linarith only [h1,ub])
  rwa[abs_of_nonneg dist_nonneg,abs_of_pos hε] at ua
lemma k1 {m₁ m₂ k₁ k₂:ℤ} {s:ℤ->J} (hs:fk s) (hne:(m₁,k₁)≠(m₂,k₂)):Disjoint (interior (aa m₁ (s m₁+(k₁:J)*(2:J)^m₁) '' a8)) (interior (aa m₂ (s m₂+(k₂:J)*(2:J)^m₂) '' a8)):=by
 have h0:∀ j:ℤ,(0:J) < (2:J)^j:=fun j => by positivity
 rw[al,al,disjoint_left];rintro z ⟨u₁,hu₁,rfl⟩ ⟨u₂,hu₂,heq⟩
 have h5:∀ {u:H},u ∈ interior a8->
   0 < u.re/\u.re < 1/\u.im^2 < 1/2-(u.re-1/2)^2/\
   (u.re<=1/2->1/8-(u.re-1/4)^2 < u.im^2)/\
   (1/2<=u.re->1/8-(u.re-3/4)^2 < u.im^2):=fun {u} hu => by
  obtain ⟨ε,hε,hsub⟩:=isOpen_iff.mp isOpen_interior u hu
  set δ:=min (u.im*ε/4) (u.im/4);have hδ:0 < δ:=by positivity [u.im_pos]
  have h6:∀ (dx dy:J),|dx|<=δ->|dy|<=δ->
    (hy_pos:0 < u.im+dy)->mkH (u.re+dx) (u.im+dy) hy_pos ∈ a8:=by
   intro dx dy hdx hdy hy_pos
   refine interior_subset (hsub ?_);rw[mem_ball]
   have h7:cosh (dist (mkH (u.re+dx) (u.im+dy) hy_pos) u)=
     1+(dx^2+dy^2)/(2*(u.im+dy)*u.im):=by
    rw[an];simp only [mkH_re,mkH_im];field_simp [hy_pos.ne',u.im_pos.ne'];ring
   have h8:1+ε^2/4<=cosh ε:=by
    have h1:=sum_le_exp_of_nonneg hε.le 3;simp[Finset.sum_range_succ,Nat.factorial] at h1;have h2:=add_one_le_exp (-ε);rw[cosh_eq];linarith
   have h9:(dx^2+dy^2)/(2*(u.im+dy)*u.im) < ε^2/4:=by
    rw[div_lt_div_iff₀ (by positivity) (by norm_num)];have h1:dx^2<=δ^2:=(by nlinarith[sq_abs dx,abs_nonneg dx]);have h2:dy^2<=δ^2:=(by nlinarith[sq_abs dy,abs_nonneg dy]);have h3:δ<=u.im*ε/4:=qml _ _;have h4:u.im/2<=u.im+dy:=(by linarith[(abs_le.mp hdy).1,qmr (u.im*ε/4) (u.im/4)]);have hf:δ^2<=(u.im*ε)^2/16:=(by nlinarith[hδ,h3])
    have hg:u.im^2/2<=(u.im+dy)*u.im:=by
     have:=mul_le_mul_of_nonneg_right h4 u.im_pos.le;linarith
    have hh:0 < u.im^2:=sq_pos_of_pos u.im_pos;have hl:0 < ε^2:=sq_pos_of_pos hε;have hm:(dx^2+dy^2)*4<=(u.im*ε)^2/2:=(by linarith[h1,h2,hf])
    have hn:(u.im*ε)^2<=ε^2*(2*(u.im+dy)*u.im):=by
     calc (u.im*ε)^2=ε^2*(2*(u.im^2/2)):=by ring
          _<=ε^2*(2*((u.im+dy)*u.im)):=
           mul_le_mul_of_nonneg_left (by linarith[hg]) hl.le
          _=ε^2*(2*(u.im+dy)*u.im):=by ring
    have ho:0 < (u.im*ε)^2:=sq_pos_of_pos (mul_pos u.im_pos hε);linarith
   have j5:|dist (mkH (u.re+dx) (u.im+dy) hy_pos) u| < |ε|:=
    cosh_lt_cosh.mp (by rw[h7];linarith only [h8,h9])
   rwa[abs_of_nonneg dist_nonneg,abs_of_pos hε] at j5
  have u0:0 < u.im+(-δ):=(by have:=qmr (u.im*ε/4) (u.im/4);linarith[u.im_pos]);have u1:0 < u.im+δ:=(by linarith[u.im_pos])
  have u2:|-δ|<=δ:=by rw[abs_neg,abs_of_pos hδ]
  have u3:|δ|<=δ:=by rw[abs_of_pos hδ]
  have u4:|(0:J)|<=δ:=by rw[abs_zero];exact hδ.le
  refine ⟨by have h:=(h6 (-δ) 0 u2 u4 (by linarith[u.im_pos])).1;rw[mkH_re] at h;linarith,
   by have h:=(h6 δ 0 u3 u4 (by linarith[u.im_pos])).2.1;rw[mkH_re] at h;linarith,
   by have h:=(h6 0 δ u4 u3 u1).2.2.1;rw[mkH_re,mkH_im,add_zero] at h;nlinarith[u.im_pos],
   fun hle => by have h:=(h6 0 (-δ) u4 u2 u0).2.2.2.1 (by rw[mkH_re,add_zero];exact hle);rw[mkH_re,mkH_im,add_zero] at h;nlinarith[u.im_pos],
   fun h8 => by have h:=(h6 0 (-δ) u4 u2 u0).2.2.2.2 (by rw[mkH_re,add_zero];exact h8);rw[mkH_re,mkH_im,add_zero] at h;nlinarith[u.im_pos]⟩
 have h1:=h5 hu₁;have h2:=h5 hu₂
 have hr:(2:J)^m₁*u₁.re+(s m₁+(k₁:J)*(2:J)^m₁)=
   (2:J)^m₂*u₂.re+(s m₂+(k₂:J)*(2:J)^m₂):=by
  have:=qca UpperHalfPlane.re heq;simpa[d7] using this.symm
 have hi:(2:J)^m₁*u₁.im=(2:J)^m₂*u₂.im:=by
  have:=qca UpperHalfPlane.im heq;simpa[cg] using this.symm
 have u5:1/4 < u₁.im/\u₁.im^2 < 1/2:=
  ⟨by by_cases hx : u₁.re<=1/2 <;> [nlinarith[h1.2.2.2.1 hx,u₁.im_pos];nlinarith[h1.2.2.2.2 (le_of_not_ge hx),u₁.im_pos]],by nlinarith[h1.2.2.1]⟩
 have u6:1/4 < u₂.im/\u₂.im^2 < 1/2:=
  ⟨by by_cases hx : u₂.re<=1/2 <;> [nlinarith[h2.2.2.2.1 hx,u₂.im_pos];nlinarith[h2.2.2.2.2 (le_of_not_ge hx),u₂.im_pos]],by nlinarith[h2.2.2.1]⟩
 have u7:∀ {a b:ℤ} {ua ub:H},a+2<=b->
   1/4 < ub.im->ua.im^2 < 1/2->(2:J)^a*ua.im=(2:J)^b*ub.im->False:=by
  intro a b ua ub hab hb ha he
  have u8:4*(2:J)^a<=(2:J)^b:=by
   have:=zpow_le_zpow_right₀ (by norm_num:(1:J)<=2) hab;rw[zpow_add₀ (by norm_num:(2:J)≠0)] at this;norm_num at this;linarith
  have:ua.im < 1:=(by nlinarith[ua.im_pos]);nlinarith[h0 a,ua.im_pos,ub.im_pos]
 by_cases hmeq : m₁=m₂
 ·subst hmeq
  have:(k₁:J) < (k₂:J)+1/\(k₂:J) < (k₁:J)+1:=by
   constructor <;> nlinarith[h0 m₁,h1.1,h1.2.1,h2.1,h2.2.1]
  have hk:k₁=k₂:=by
   have l1:k₁ < k₂+1:=(by exact_mod_cast this.1);have l2:k₂ < k₁+1:=(by exact_mod_cast this.2);omega
  rw[hk] at hne;exact hne rfl
 by_cases h12 : m₁+1=m₂
 ·rw[<- h12] at hr hi
  have u9:=hs m₁;have uc:(2:J)^(m₁+1)=2*(2:J)^m₁:=(by rw[zpow_add₀ (by norm_num:(2:J)≠0)];ring);rw[uc] at hr hi
  have ud:u₂.im=u₁.im/2:=by
   have:=mul_left_cancel₀ (h0 m₁).ne' (by linarith only [hi]:(2:J)^m₁*u₁.im=(2:J)^m₁*(2*u₂.im));linarith only [this]
  set j:ℤ:=(if s (m₁+1)=s m₁ then 0 else -1)+(2*k₂ - k₁)
  have hj:u₁.re=2*u₂.re+(j:J):=by
   dsimp[j];push_cast
   rcases u9 with he | he
   ·rw[if_pos he]
    have:=mul_left_cancel₀ (h0 m₁).ne' (by linarith only [hr,he]:(2:J)^m₁*u₁.re=(2:J)^m₁*(2*u₂.re+(0+(2*(k₂:J)-(k₁:J)))));linarith only [this]
   ·rw[if_neg (by linarith only [he,h0 m₁]:s (m₁+1)≠s m₁)]
    have:=mul_left_cancel₀ (h0 m₁).ne' (by linarith only [hr,he]:(2:J)^m₁*u₁.re=(2:J)^m₁*(2*u₂.re+(-1+(2*(k₂:J)-(k₁:J)))));linarith only [this]
  have ue:j=0\/j=-1:=by
   have l1:(-2:ℤ) < j:=(by exact_mod_cast (by linarith only [hj,h1.1,h2.2.1]:(-2:J) < j));have l2:j < (1:ℤ):=(by exact_mod_cast (by linarith only [hj,h1.2.1,h2.1]:(j:J) < 1));omega
  rcases ue with hj0 | hj1
  ·rw[hj0] at hj;push_cast at hj
   have uf:=h2.2.2.2.1 (by linarith only [hj,h1.2.1]);have ug:u₂.im^2=u₁.im^2/4:=(by rw[ud];ring)
   have uh:(u₂.re-1/4)^2=(u₁.re-1/2)^2/4:=by rw[show u₂.re=u₁.re/2 by linarith only [hj]];ring
   linarith only [uf,h1.2.2.1,ug,uh]
  ·rw[hj1] at hj;push_cast at hj
   have uf:=h2.2.2.2.2 (by linarith only [hj,h1.1]);have ug:u₂.im^2=u₁.im^2/4:=(by rw[ud];ring)
   have uh:(u₂.re-3/4)^2=(u₁.re-1/2)^2/4:=by rw[show u₂.re=(u₁.re+1)/2 by linarith only [hj]];ring
   linarith only [uf,h1.2.2.1,ug,uh]
 by_cases h21 : m₂+1=m₁
 ·rw[<- h21] at hr hi
  have u9:=hs m₂;have uc:(2:J)^(m₂+1)=2*(2:J)^m₂:=(by rw[zpow_add₀ (by norm_num:(2:J)≠0)];ring);rw[uc] at hr hi
  have ud:u₁.im=u₂.im/2:=by
   have:=mul_left_cancel₀ (h0 m₂).ne' (by linarith only [hi]:(2:J)^m₂*(2*u₁.im)=(2:J)^m₂*u₂.im);linarith only [this]
  set j:ℤ:=(if s (m₂+1)=s m₂ then 0 else -1)+(2*k₁ - k₂)
  have hj:u₂.re=2*u₁.re+(j:J):=by
   dsimp[j];push_cast
   rcases u9 with he | he
   ·rw[if_pos he]
    have:=mul_left_cancel₀ (h0 m₂).ne' (by linarith only [hr,he]:(2:J)^m₂*(2*u₁.re+(0+(2*(k₁:J)-(k₂:J))))=(2:J)^m₂*u₂.re);linarith only [this]
   ·rw[if_neg (by linarith only [he,h0 m₂]:s (m₂+1)≠s m₂)]
    have:=mul_left_cancel₀ (h0 m₂).ne' (by linarith only [hr,he]:(2:J)^m₂*(2*u₁.re+(-1+(2*(k₁:J)-(k₂:J))))=(2:J)^m₂*u₂.re);linarith only [this]
  have ue:j=0\/j=-1:=by
   have l1:(-2:ℤ) < j:=(by exact_mod_cast (by linarith only [hj,h1.2.1,h2.1]:(-2:J) < j));have l2:j < (1:ℤ):=(by exact_mod_cast (by linarith only [hj,h1.1,h2.2.1]:(j:J) < 1));omega
  rcases ue with hj0 | hj1
  ·rw[hj0] at hj;push_cast at hj
   have uf:=h1.2.2.2.1 (by linarith only [hj,h2.2.1]);have ug:u₁.im^2=u₂.im^2/4:=(by rw[ud];ring)
   have uh:(u₁.re-1/4)^2=(u₂.re-1/2)^2/4:=by rw[show u₁.re=u₂.re/2 by linarith only [hj]];ring
   linarith only [uf,h2.2.2.1,ug,uh]
  ·rw[hj1] at hj;push_cast at hj
   have uf:=h1.2.2.2.2 (by linarith only [hj,h2.1]);have ug:u₁.im^2=u₂.im^2/4:=(by rw[ud];ring)
   have uh:(u₁.re-3/4)^2=(u₂.re-1/2)^2/4:=by rw[show u₁.re=(u₂.re+1)/2 by linarith only [hj]];ring
   linarith only [uf,h2.2.2.1,ug,uh]
 ·by_cases j5 : m₁+2<=m₂
  ·exact u7 j5 u6.1 u5.2 hi
  ·exact u7 (by omega:m₂+2<=m₁) u5.1 u6.2 hi.symm
lemma ip {z:H} (hz:z ∈ tileP):z ∉ interior jj/\z ∉ interior jn/\z ∉ interior iv/\z ∉ interior fw/\z ∉ interior g7:=by
 have h0:∀ (D:Set H),
   (∀ w ∈ D,w ∉ ib/\w ∉ it/\w ∉ g6/\w ∉ f8/\w ∉ ff)->
   (D ⊆ ar co e9∪ar cs ec∪ar bp dj∪ar bm ca∪ar bm cb)->
   z ∉ D:=fun D hdisj hsub hD => by
  have h1:=hdisj z hD
  rcases hz with ⟨_,hnd⟩ | ((((h|h)|h)|h)|h)
  ·exact hnd (hsub hD)
  ·exact h1.1 h
  ·exact h1.2.1 h
  ·exact h1.2.2.1 h
  ·exact h1.2.2.2.1 h
  ·exact h1.2.2.2.2 h
 refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
 ·exact h0 _ (fun w hw => have bw:=cd (interior_subset hw);⟨fun x => by linarith[(bx x).2.2.2],fun x => by linarith[(c4 x).1],fun x => by linarith[(a9 x).1],fun x => by linarith[(bn x).1],fun x => by linarith[(br x).1]⟩) (fun w hw => by dsimp[jj] at hw;rw[al] at hw;obtain ⟨u,hu,rfl⟩:=hw;exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u,bz co hu,rfl⟩)))) h
 ·exact h0 _ (fun w hw => have bw:=cf (interior_subset hw);⟨fun x => by linarith[(bx x).2.1],fun x => by linarith[(c4 x).2.2.1],fun x => by linarith[(a9 x).2.1],fun x => by linarith[(bn x).2.1],fun x => by linarith[(br x).2.1]⟩) (fun w hw => by dsimp[jn] at hw;rw[al] at hw;obtain ⟨u,hu,rfl⟩:=hw;exact Or.inl (Or.inl (Or.inl (Or.inr ⟨u,bz cs hu,rfl⟩)))) h
 ·exact h0 _ (fun w hw => have bw:=ab (interior_subset hw);⟨fun x => by linarith[(bx x).2.1],fun x => by linarith[(c4 x).1],fun x => by linarith[(a9 x).2.1],fun x => by linarith[(bn x).2.2.2],fun x => by linarith[(br x).2.2.2]⟩) (fun w hw => by dsimp[iv] at hw;rw[al] at hw;obtain ⟨u,hu,rfl⟩:=hw;exact Or.inl (Or.inl (Or.inr ⟨u,bz bp hu,rfl⟩))) h
 ·exact h0 _ (fun w hw => have bw:=bu (interior_subset hw);⟨fun x => by linarith[(bx x).2.1],fun x => by linarith[(c4 x).1],fun x => by linarith[(a9 x).2.2.1],fun x => by linarith[(bn x).1],fun x => by linarith[(br x).1]⟩) (fun w hw => by dsimp[fw] at hw;rw[al] at hw;obtain ⟨u,hu,rfl⟩:=hw;exact Or.inl (Or.inr ⟨u,bz bm hu,rfl⟩)) h
 ·exact h0 _ (fun w hw => have bw:=c3 (interior_subset hw);⟨fun x => by linarith[(bx x).2.1],fun x => by linarith[(c4 x).1],fun x => by linarith[(a9 x).2.2.1],fun x => by linarith[(bn x).2.1],fun x => by linarith[(br x).1]⟩) (fun w hw => by dsimp[g7] at hw;rw[al] at hw;obtain ⟨u,hu,rfl⟩:=hw;exact Or.inr ⟨u,bz bm hu,rfl⟩) h
lemma ld {s:ℤ->J} (hs:fk s) {A B:Set H} (hA:A ∈ cz s) (hB:B ∈ cz s) (hne:A≠B):Disjoint (interior A) (interior B):=by
 obtain ⟨m₁,k₁,rfl⟩:=hA;obtain ⟨m₂,k₂,rfl⟩:=hB
 let tileIso:=fun m k:ℤ => aa m (s m+(k:J)*(2:J)^m)
 let dentSet:Fin 5->Set H
  | 0 => jj | 1 => jn | 2 => iv | 3 => fw | _ => g7
 let owner:ℤ->ℤ->Fin 5->ℤ × ℤ:=fun m' k' i =>
  match i with
  | 0 => (m',k'-1)
  | 1 => (m',k'+1)
  | 2 => if s m'=s (m'+1) then (m'+1,k'/2)
       else if k' % 2=0 then (m'+1,k'/2) else (m'+1,k'/2+1)
  | 3 => if s (m'-1)=s m' then (m'-1,2*k') else (m'-1,2*k'-1)
  | _ => if s (m'-1)=s m' then (m'-1,2*k'+1) else (m'-1,2*k')
 have h0:∀ {i j:Fin 5} {x:H},x ∈ dentSet i->x ∈ dentSet j->i=j:=by
  intro i j x hi hj
  have hb:∀ k:Fin 5,x ∈ dentSet k->
    match k with
    | 0 => 0<=x.re/\x.re < 3/100/\37/100 < x.im/\x.im < 40/100
    | 1 => 98/100 < x.re/\x.re<=1/\30/100 < x.im/\x.im < 33/100
    | 2 => 70/100 < x.re/\x.re < 85/100/\56/100 < x.im/\x.im < 78/100
    | 3 => 7/100 < x.re/\x.re < 15/100/\27/100 < x.im/\x.im < 40/100
    | _ => 57/100 < x.re/\x.re < 65/100/\27/100 < x.im/\x.im < 40/100:=fun k hk => by
   fin_cases k
   ·exact cd hk
   ·exact cf hk
   ·exact ab hk
   ·exact bu hk
   ·exact c3 hk
  have h1:=hb i hi;have h2:=hb j hj
  fin_cases i <;> fin_cases j <;> (first | rfl | (
   dsimp only at h1 h2;rcases h1 with ⟨_,_,_,_⟩;rcases h2 with ⟨_,_,_,_⟩
   linarith))
 have h3:∀ {U:Set H} {m k:ℤ},IsOpen U->U.Nonempty->U ⊆ tileIso m k '' tileP->
   ∃ (m' k':ℤ) (V:Set H),IsOpen V/\V.Nonempty/\V ⊆ U/\
    V ⊆ interior (tileIso m' k' '' a8)/\
    ((m'=m/\k'=k)\/
     ∃ i:Fin 5,V ⊆ interior (tileIso m' k' '' dentSet i)/\(m,k)=owner m' k' i):=by
  intro U m k hUo ⟨x,hxU⟩ hsubU;have h4:=hsubU hxU;obtain ⟨u,hu,rfl⟩:=h4;let g:=tileIso m k
  have h5:∀ {S:Set H},u ∈ S->S ⊆ closure (interior S)->
    (∃ w ∈ U,w ∈ g '' interior S):=fun hS_mem hcl => by
   have h6:g.symm '' U ∈ 𝓝 u:=(g.symm.toHomeomorph.isOpen_image.mpr hUo).mem_nhds ⟨g u,hxU,g.symm_apply_apply u⟩;obtain ⟨v,hv1,hv2⟩:=(mem_closure_iff_nhds.mp (hcl hS_mem)) _ h6;obtain ⟨w,hwU,hwv⟩:=hv1;exact ⟨w,hwU,v,hv2,by rw[<- hwv,g.apply_symm_apply]⟩
  have h7:aw.symm.trans g=tileIso m (k-1):=by
   dsimp[g,tileIso];rw[e4,c9,af];exact bk (by ring) (by norm_num;push_cast;ring)
  have h8:aw.trans g=tileIso m (k+1):=by
   dsimp[g,tileIso];rw[e4,af];exact bk (by ring) (by norm_num;push_cast;ring)
  have h9:∀ {b:H ≃ᵢ H},(b=gL\/b=gR)->
    ∃ k':ℤ,b.trans g=tileIso (m-1) k'/\(m,k)=owner (m-1) k' 2:=fun {b} hb => by
   have hf:=hs (m-1);rw[show m-1+1=m by ring] at hf
   have hg:(2:J)^m=2*(2:J)^(m-1):=by
    rw[show m=(m-1)+1 by ring,zpow_add₀ (by norm_num:(2:J)≠0)];ring
   rcases hb with rfl | rfl <;> rcases hf with he | he
   ·refine ⟨2*k,by dsimp[g,tileIso];rw[dd,af,he,hg];exact bk (by ring) (by push_cast;ring),?_⟩
    simp only [owner,show m-1+1=m by ring,if_pos he.symm];exact Prod.ext rfl (by omega)
   ·refine ⟨2*k-1,by dsimp[g,tileIso];rw[dd,af,he,hg];exact bk (by ring) (by push_cast;ring),?_⟩
    have hh:s (m-1)≠s m:=by rw[he];linarith[show (0:J) < (2:J)^(m-1) by positivity]
    simp only [owner,show m-1+1=m by ring,if_neg hh,if_neg (by omega:¬ (2*k-1) % 2=0)]
    exact Prod.ext rfl (by omega)
   ·refine ⟨2*k+1,by dsimp[g,tileIso];rw[dp,af,he,hg];exact bk (by ring) (by push_cast;ring),?_⟩
    simp only [owner,show m-1+1=m by ring,if_pos he.symm];exact Prod.ext rfl (by omega)
   ·refine ⟨2*k,by dsimp[g,tileIso];rw[dp,af,he,hg];exact bk (by ring) (by push_cast;ring),?_⟩
    have hh:s (m-1)≠s m:=by rw[he];linarith[show (0:J) < (2:J)^(m-1) by positivity]
    simp only [owner,show m-1+1=m by ring,if_neg hh,if_pos (by omega:(2*k) % 2=0)]
    exact Prod.ext rfl (by omega)
  have hl:∀ {t:a3} {M:H ≃ᵢ H},M '' t.pw ⊆ closure (interior (M '' t.pw)):=fun {t} {M} => by
   intro x ⟨a,ha,hax⟩;rw[<- hax,al];change M a ∈ closure (M.toHomeomorph '' interior t.pw);rw[<- M.toHomeomorph.image_closure];exact ⟨a,m0 t ha,rfl⟩
  have hn:∀ {B:Set H} {idx:Fin 5} {adj:H ≃ᵢ H} {m' k':ℤ},
    u ∈ B->B ⊆ closure (interior B)->adj.trans g=tileIso m' k'->adj.symm '' B=dentSet idx->dentSet idx ⊆ a8->
    (m,k)=owner m' k' idx->
    ∃ (m'' k'':ℤ) (V:Set H),IsOpen V/\V.Nonempty/\V ⊆ U/\
      V ⊆ interior (tileIso m'' k'' '' a8)/\
      ((m''=m/\k''=k)\/
       ∃ i:Fin 5,V ⊆ interior (tileIso m'' k'' '' dentSet i)/\(m,k)=owner m'' k'' i):=by
   intro B idx adj m' k' huB hcl hmap u1 hDb hown;obtain ⟨w,hwU,v,hvB,hgv⟩:=h5 huB hcl;have ho:adj.symm v ∈ interior (dentSet idx):=(by rw[<- u1,al];exact ⟨v,hvB,rfl⟩)
   have j5:(tileIso m' k').symm w=adj.symm v:=by
    rw[<- hgv,<- hmap];simp[trans_apply]
   exact ⟨m',k',U∩interior (tileIso m' k' '' dentSet idx),
    hUo.inter isOpen_interior,
    ⟨w,hwU,by rw[al];exact ⟨adj.symm v,ho,by rw[<- j5,(tileIso m' k').apply_symm_apply]⟩⟩,
    inter_subset_left,
    inter_subset_right.trans (interior_mono (image_mono hDb)),
    Or.inr ⟨idx,inter_subset_right,hown⟩⟩
  rcases hu with ⟨hbp,_⟩ | ((((hb | hb) | hb) | hb) | hb)
  ·obtain ⟨w,hwU,v,hv,hgv⟩:=h5 hbp k0
   exact ⟨m,k,U∩interior (g '' a8),hUo.inter isOpen_interior,
    ⟨w,hwU,by rw[al];exact ⟨v,hv,hgv⟩⟩,
    inter_subset_left,inter_subset_right,Or.inl ⟨rfl,rfl⟩⟩
  ·
   exact hn (idx:=1) hb hl h7 (by
    ext x;simp only [dentSet,mem_image];constructor
    ·rintro ⟨y,hy,rfl⟩;simp only [symm_symm];rw[<- jk];exact ⟨y,hy,rfl⟩
    ·
      intro hx;have hm:x ∈ aw '' ib:=by rw[jk];exact hx
      obtain ⟨y,hy,rfl⟩:=hm;exact ⟨y,hy,by simp⟩)
    lg (by simp only [owner];exact Prod.ext rfl (by omega))
  ·
   exact hn (idx:=0) hb hl h8 (by
    ext x;simp only [dentSet,mem_image];constructor
    ·
      rintro ⟨y,hy,rfl⟩;have hm:y ∈ aw '' jj:=by rw[jl];exact hy
      obtain ⟨u',hu',hgu'⟩:=hm;rw[<- hgu',aw.symm_apply_apply];exact hu'
    ·intro hx;exact ⟨aw x,by rw[<- jl];exact ⟨x,hx,rfl⟩,by simp⟩)
    lf (by simp only [owner];exact Prod.ext rfl (by omega))
  ·have hg:(2:J)^(m+1)=2*(2:J)^m:=by rw[zpow_add₀ (by norm_num:(2:J)≠0)];ring
   rcases hs m with he | he
   ·by_cases hev : k % 2=0
    ·
      set q:=k/2;have hk:k=2*q:=by omega
      exact hn (idx:=3) (adj:=gL.symm) (m':=m+1) (k':=q) hb hl (by dsimp[g,tileIso];rw[dd,c9,af];exact bk (by ring) (by rw[he,hg,hk];push_cast;norm_num;ring))
        (by
         ext x;simp only [dentSet,mem_image];constructor
         ·rintro ⟨y,hy,rfl⟩;simp only [symm_symm];rw[<- k3];exact ⟨y,hy,rfl⟩
         ·intro hx;have u0:x ∈ gL '' g6:=by rw[k3];exact hx
          obtain ⟨y,hy,rfl⟩:=u0;exact ⟨y,hy,by simp⟩)
        go (by simp only [owner,show m+1-1=m by ring,if_pos he.symm];exact Prod.ext rfl (by omega))
    ·
      set q:=k/2;have hk:k=2*q+1:=by omega
      exact hn (idx:=4) (adj:=gR.symm) (m':=m+1) (k':=q) hb hl (by dsimp[g,tileIso];rw[dp,c9,af];exact bk (by ring) (by rw[he,hg,hk];push_cast;norm_num;ring))
        (by
         ext x;simp only [dentSet,mem_image];constructor
         ·rintro ⟨y,hy,rfl⟩;simp only [symm_symm];rw[<- k4];exact ⟨y,hy,rfl⟩
         ·intro hx;have u0:x ∈ gR '' g6:=by rw[k4];exact hx
          obtain ⟨y,hy,rfl⟩:=u0;exact ⟨y,hy,by simp⟩)
        j2 (by simp only [owner,show m+1-1=m by ring,if_pos he.symm];exact Prod.ext rfl (by omega))
   ·have hh:s m≠s (m+1):=by rw[he];linarith[show (0:J) < (2:J)^m by positivity]
    by_cases hev : k % 2=0
    ·
      set q:=k/2;have hk:k=2*q:=by omega
      exact hn (idx:=4) (adj:=gR.symm) (m':=m+1) (k':=q) hb hl (by dsimp[g,tileIso];rw[dp,c9,af];exact bk (by ring) (by rw[he,hg,hk];push_cast;norm_num;ring))
        (by
         ext x;simp only [dentSet,mem_image];constructor
         ·rintro ⟨y,hy,rfl⟩;simp only [symm_symm];rw[<- k4];exact ⟨y,hy,rfl⟩
         ·intro hx;have u0:x ∈ gR '' g6:=by rw[k4];exact hx
          obtain ⟨y,hy,rfl⟩:=u0;exact ⟨y,hy,by simp⟩)
        j2 (by simp only [owner,show m+1-1=m by ring,if_neg hh];exact Prod.ext rfl (by omega))
    ·
      set q:=k/2+1;have hk:k=2*q-1:=by omega
      exact hn (idx:=3) (adj:=gL.symm) (m':=m+1) (k':=q) hb hl (by dsimp[g,tileIso];rw[dd,c9,af];exact bk (by ring) (by rw[he,hg,hk];push_cast;norm_num;ring))
        (by
         ext x;simp only [dentSet,mem_image];constructor
         ·rintro ⟨y,hy,rfl⟩;simp only [symm_symm];rw[<- k3];exact ⟨y,hy,rfl⟩
         ·intro hx;have u0:x ∈ gL '' g6:=by rw[k3];exact hx
          obtain ⟨y,hy,rfl⟩:=u0;exact ⟨y,hy,by simp⟩)
        go (by simp only [owner,show m+1-1=m by ring,if_neg hh];exact Prod.ext rfl (by omega))
  ·obtain ⟨k',hk',hown⟩:=h9 (Or.inl rfl)
   have u1:gL.symm '' f8=dentSet 2:=by
    ext x;simp only [dentSet,mem_image];constructor
    ·
      rintro ⟨y,hy,rfl⟩;have hm:y ∈ gL '' iv:=by rw[l7];exact hy
      obtain ⟨u',hu',hgu'⟩:=hm;rw[<- hgu',gL.symm_apply_apply];exact hu'
    ·intro hx;exact ⟨gL x,by rw[<- l7];exact ⟨x,hx,rfl⟩,by simp⟩
   exact hn (idx:=2) hb hl hk' u1 jo hown
  ·obtain ⟨k',hk',hown⟩:=h9 (Or.inr rfl)
   have u1:gR.symm '' ff=dentSet 2:=by
    ext x;simp only [dentSet,mem_image];constructor
    ·
      rintro ⟨y,hy,rfl⟩;have hm:y ∈ gR '' iv:=by rw[l8];exact hy
      obtain ⟨u',hu',hgu'⟩:=hm;rw[<- hgu',gR.symm_apply_apply];exact hu'
    ·intro hx;exact ⟨gR x,by rw[<- l8];exact ⟨x,hx,rfl⟩,by simp⟩
   exact hn (idx:=2) hb hl hk' u1 jo hown
 rw[Set.disjoint_iff];intro z hz
 obtain ⟨m₁',k₁',V₁,hV1o,hV1n,hV1s,hV1b,hV1c⟩:=
  h3 (isOpen_interior.inter isOpen_interior) ⟨z,hz⟩ (inter_subset_left.trans interior_subset)
 obtain ⟨m₂',k₂',V₂,hV2o,⟨w,hwV2⟩,hV2s,hV2b,hV2c⟩:=
  h3 hV1o hV1n (hV1s.trans (inter_subset_right.trans interior_subset))
 have u2:(m₁',k₁')=(m₂',k₂'):=by
  by_contra hd
  exact disjoint_left.mp (k1 hs hd) (hV1b (hV2s hwV2)) (hV2b hwV2)
 have u3:m₁'=m₂'/\k₁'=k₂':=Prod.mk.inj u2
 rcases hV1c with ⟨rfl,rfl⟩ | ⟨i₁,hD1,ho1⟩
 ·rcases hV2c with ⟨e1,e2⟩ | ⟨i₂,hD2,_⟩
  ·exact hne (by rw[u3.1.trans e1,u3.2.trans e2])
  ·obtain ⟨y,hy,hye⟩:=interior_subset (hV1s (hV2s hwV2)).1
   have u4:=ip hy;have u5:=hD2 hwV2;rw[al,<- u3.1,<- u3.2,<- hye] at u5;obtain ⟨u,hu,u9⟩:=u5;have u6:u=y:=(tileIso m₁' k₁').injective u9;rw[u6] at hu
   fin_cases i₂ <;> dsimp[dentSet] at hu <;> [exact u4.1 hu;exact u4.2.1 hu;exact u4.2.2.1 hu;exact u4.2.2.2.1 hu;exact u4.2.2.2.2 hu]
 ·rcases hV2c with ⟨e1,e2⟩ | ⟨i₂,hD2,ho2⟩
  ·obtain ⟨y,hy,hye⟩:=interior_subset (hV1s (hV2s hwV2)).2
   have u4:=ip hy;have u5:=hD1 (hV2s hwV2);rw[al,u3.1,u3.2,e1,e2,<- hye] at u5;obtain ⟨u,hu,u9⟩:=u5;have u6:u=y:=(tileIso m₂ k₂).injective u9;rw[u6] at hu
   fin_cases i₁ <;> dsimp[dentSet] at hu <;> [exact u4.1 hu;exact u4.2.1 hu;exact u4.2.2.1 hu;exact u4.2.2.2.1 hu;exact u4.2.2.2.2 hu]
  ·have u7:=interior_subset (hD1 (hV2s hwV2))
   have u8:=interior_subset (hD2 hwV2);rw[u3.1,u3.2] at u7;obtain ⟨u₁,hu₁,he₁⟩:=u7;obtain ⟨u₂,hu₂,he₂⟩:=u8;have u9:u₁=u₂:=(tileIso m₂' k₂').injective (he₁.trans he₂.symm);have ua:i₁=i₂:=h0 (u9 ▸ hu₁) hu₂;have ub:(m₁,k₁)=(m₂,k₂):=(by rw[ho1,u3.1,u3.2,ua,<- ho2]);obtain ⟨rfl,rfl⟩:=Prod.mk.inj ub;exact hne rfl
theorem lu:e3 tileP nn:=by
 have h0:fk (fun _ => 0):=fun _ => Or.inl rfl
 refine ⟨fun A ⟨m,k,hA⟩ => ⟨aa m (0+(k:J)*(2:J)^m),hA⟩,
  jz h0,
  fun A hA B hB hne => ld h0 hA hB hne,?_⟩
 intro K hK
 have h3:∃ y_lo y_hi:J,0 < y_lo/\∀ z ∈ K,y_lo<=z.im/\z.im<=y_hi/\|z.re|<=y_hi:=by
  by_cases hne : K.Nonempty
  ·have h4:Continuous (fun z:H => |z.re|):=(qcr).abs
   have h5:Continuous (fun z:H => z.im):=qci
   obtain ⟨z₀,_,hmin⟩:=hK.exists_isMinOn hne h5.continuousOn;obtain ⟨z₁,_,hmax⟩:=hK.exists_isMaxOn hne h5.continuousOn;obtain ⟨z₂,_,hmaxr⟩:=hK.exists_isMaxOn hne h4.continuousOn
   exact ⟨z₀.im,max z₁.im |z₂.re|,z₀.im_pos,fun z hz =>
    ⟨hmin hz,(hmax hz).trans (le_max_left _ _),(hmaxr hz).trans (le_max_right _ _)⟩⟩
  ·exact ⟨1,1,one_pos,fun z hz => absurd ⟨z,hz⟩ hne⟩
 obtain ⟨y_lo,y_hi,hy_lo,hKb⟩:=h3;let m_lo:ℤ:=⌊logb 2 y_lo⌋;let m_hi:ℤ:=⌈logb 2 (10*y_hi)⌉
 let F:Set (Set H):=⋃ m ∈ Finset.Icc m_lo m_hi,
  (fun k:ℤ => aa m (0+(k:J)*(2:J)^m) '' tileP) ''
   (Finset.Icc (⌊-y_hi/(2:J)^m-2⌋) (⌈y_hi/(2:J)^m+2⌉):Set ℤ)
 have h6:F.Finite:=
  (Finset.finite_toSet (Finset.Icc m_lo m_hi)).biUnion fun m _ =>
   (Finset.finite_toSet (Finset.Icc (⌊-y_hi/(2:J)^m-2⌋) (⌈y_hi/(2:J)^m+2⌉))).image _
 refine h6.subset ?_
 rintro A ⟨⟨m,k,rfl⟩,z,⟨w,hw,rfl⟩,hzK⟩;obtain ⟨hxr,hxr',hyr,hyr'⟩:=nd hw;obtain ⟨hlo,hhi,hre⟩:=hKb _ hzK;have h7:(0:J) < (2:J)^m:=(by positivity)
 have h8:m_lo<=m:=by
  have h1:logb 2 y_lo<=(m:J):=
   (logb_le_iff_le_rpow (by norm_num:(1:J) < 2) hy_lo).mpr
    (by
     rw[rpow_intCast];have h9:y_lo<=(2:J)^m*w.im:=(by rw[cg] at hlo;exact hlo);have:=mul_le_mul_of_nonneg_left hyr' h7.le
     linarith only [h9,this])
  exact_mod_cast (Int.floor_le (logb 2 y_lo)).trans h1
 have hf:m<=m_hi:=by
  have h1:(m:J)<=logb 2 (10*y_hi):=
   (le_logb_iff_rpow_le (by norm_num:(1:J) < 2) (by linarith only [hy_lo,hlo,hhi])).mpr
    (by
     rw[rpow_intCast];have hg:(2:J)^m*w.im<=y_hi:=(by rw[cg] at hhi;exact hhi);have:=mul_le_mul_of_nonneg_left hyr h7.le
     linarith only [hg,this])
  exact_mod_cast h1.trans (Int.le_ceil (logb 2 (10*y_hi)))
 have hh:⌊-y_hi/(2:J)^m-2⌋<=k:=by
  have h1:=(abs_le.mp hre).1;rw[d7,zero_add] at h1
  have h2:-y_hi/(2:J)^m-2<=(k:J):=by
   rw[sub_le_iff_le_add,div_le_iff₀ h7];have:=mul_le_mul_of_nonneg_left hxr' h7.le;linarith only [h1,this,h7]
  exact_mod_cast (Int.floor_le (-y_hi/(2:J)^m-2)).trans h2
 have hj:k<=⌈y_hi/(2:J)^m+2⌉:=by
  have h1:=(abs_le.mp hre).2;rw[d7,zero_add] at h1
  have h2:(k:J)<=y_hi/(2:J)^m+2:=by
   rw[<- sub_le_iff_le_add,le_div_iff₀ h7];have:=mul_le_mul_of_nonneg_left hxr h7.le;linarith only [h1,this,h7]
  exact_mod_cast h2.trans (Int.le_ceil (y_hi/(2:J)^m+2))
 exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨h8,hf⟩)
  ⟨k,Finset.mem_Icc.mpr ⟨hh,hj⟩,rfl⟩
lemma k2 {S:Set H} {p:H} {α β:J} (hα:ao S p α) (hβ:ao S p β) (hα0:0 < α) (hα2:α < 2*π) (hβ0:0 < β) (hβ2:β < 2*π):α=β:=by
 have h0:∀ {a b:J},ao S p a->ao S p b->
   0 < a->a < 2*π->0 < b->b < 2*π->b<=a:=by
  intro a b ha hb ha0 ha2 hb0 _
  by_contra hlt;push_neg at hlt
  obtain ⟨M,hMp,_,⟨r1,hr1,hr1_lt,hav⟩⟩:=ha;obtain ⟨θ₀,⟨r2,hr2,hr2_lt,hcov⟩,_⟩:=f0 hb M hMp;let k:ℤ:=⌊θ₀/(2*π)⌋;set φ:J:=θ₀ - 2*π*k;have h3:0 < 2*π:=(by linarith[pi_pos])
  have h4:0<=φ:=by
   have:=Int.floor_le (θ₀/(2*π));have:=(le_div_iff₀ h3).mp this;dsimp[φ];linarith
  have h5:φ < 2*π:=by
   have:=Int.lt_floor_add_one (θ₀/(2*π));have:=(div_lt_iff₀ h3).mp this;dsimp[φ];linarith
  have h6:max φ a < min (φ+b) (2*π):=
   lt_min (max_lt (by linarith) (by linarith)) (max_lt h5 ha2)
  set θ:J:=(max φ a+min (φ+b) (2*π))/2
  have h7:θ ∈ Ioo a (2*π):=
   ⟨lt_of_le_of_lt (le_max_right φ a) (by dsimp[θ];linarith[h6]),
    lt_of_lt_of_le (by dsimp[θ];linarith[h6]) (qmr (φ+b) (2*π))⟩
  have h8:θ+2*π*k ∈ Ioo θ₀ (θ₀+b):=by
   have h1:φ < θ:=lt_of_le_of_lt (le_max_left φ a) (by dsimp[θ];linarith[h6]);have h2:θ < φ+b:=lt_of_lt_of_le (by dsimp[θ];linarith[h6]) (qml (φ+b) (2*π));dsimp[φ] at h1 h2;exact ⟨by linarith,by linarith⟩
  set ρ:J:=min r1 r2/2;have h9:0 < ρ:=(by positivity);have hf:ρ < r1:=(by dsimp[ρ];linarith[qml r1 r2]);have hg:ρ < r2:=(by dsimp[ρ];linarith[qmr r1 r2])
  have hh:a7 ρ θ ∈ M '' S:=by
   have hp:a7 ρ (θ+2*π*k)=a7 ρ θ:=
     (dc h9 (lt_trans hg hr2_lt)).mpr ⟨k,by ring⟩
   exact hp ▸ interior_subset (hcov ρ ⟨h9,hg⟩ (θ+2*π*k) h8)
  exact hav ρ ⟨h9,hf⟩ θ h7 hh
 exact le_antisymm (h0 hβ hα hβ0 hβ2 hα0 hα2) (h0 hα hβ hα0 hα2 hβ0 hβ2)
lemma g3 {t:a3} {mB:H ≃ᵢ H} (hloc:∀ {x:H},x ∈ mB '' t.pw->∃ ε:J,0 < ε/\∀ w ∈ ball x ε,w ∈ tileP↔0<=(mB.symm w).re\/w ∈ mB '' t.pw) (hγ_pos:0 < t.γ) (hγ_pi:t.γ < π):ao tileP (mB t.q3) t.γ:=by
 obtain ⟨M_B,ε₁,hε₁,hMB_B,_,_,hlocB⟩:=gp t;obtain ⟨ε₂,hε₂,hP⟩:=hloc ⟨t.q3,(cq t).2.1,rfl⟩
 have h0:Continuous (fun z:H => (mB.symm z).re):=
  qcr0.comp (qcc.comp mB.symm.continuous)
 have h3:(mB.symm (mB t.q3)).re < 0:=by
  rw[mB.symm_apply_apply];simp[a3.q3];exact t.q0
 obtain ⟨ε₃,hε₃,hneg⟩:=isOpen_iff.mp (isOpen_lt h0 qkc) (mB t.q3) h3;let M:H ≃ᵢ H:=mB.symm.trans M_B;have h4:M (mB t.q3)=ptI:=(by simp[M,trans_apply,hMB_B]);let ε:=min ε₁ (min ε₂ ε₃);have hε:0 < ε:=lt_min hε₁ (lt_min hε₂ hε₃)
 have h5:(M '' tileP)∩ball ptI ε=
   ({w:H | w.re<=0}∩c8 (t.γ - π))∩ball ptI ε:=by
  ext w;constructor
  ·rintro ⟨⟨x,hxP,rfl⟩,hw⟩
   have hd:dist x (mB t.q3) < min ε₂ ε₃:=by
    have h6:dist (M x) ptI=dist x (mB t.q3):=(by rw[<- h4,M.dist_eq]);rw[<- h6];exact lt_of_lt_of_le (mem_ball.mp hw) (qmr _ _)
   rcases (hP x (lt_of_lt_of_le hd (qml _ _))).mp hxP with hre | htri
   ·exact absurd hre (not_le_of_gt (hneg (lt_of_lt_of_le hd (qmr _ _))))
   ·obtain ⟨u,hu,rfl⟩:=htri
    have h7:M (mB u)=M_B u:=by simp[M,trans_apply]
    have h8:M_B u ∈ (M_B '' t.pw)∩ball ptI ε₁:=
     ⟨⟨u,hu,rfl⟩,mem_ball.mpr (lt_of_lt_of_le (h7 ▸ mem_ball.mp hw) (qml _ _))⟩
    rw[hlocB] at h8;exact ⟨h7 ▸ h8.1,hw⟩
  ·rintro ⟨hwW,hw⟩
   have h8:w ∈ ({w:H | w.re<=0}∩c8 (t.γ - π))∩ball ptI ε₁:=
    ⟨hwW,mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (qml _ _))⟩
   rw[<- hlocB] at h8;obtain ⟨u,hu,rfl⟩:=h8.1
   have hd:dist (mB u) (mB t.q3) < ε₂:=by
    have h6:dist (M (mB u)) ptI=dist (mB u) (mB t.q3):=(by rw[<- h4,M.dist_eq]);have h7:M (mB u)=M_B u:=(by simp[M,trans_apply]);rw[<- h6,h7];exact lt_of_lt_of_le (mem_ball.mp hw) ((qmr _ _).trans (qml _ _))
   exact ⟨⟨mB u,(hP (mB u) hd).mpr (Or.inr ⟨u,hu,rfl⟩),by simp[M,trans_apply]⟩,hw⟩
 have h9:ba ({w:H | w.re<=0}∩c8 (t.γ - π)) 0 t.γ:=
  ir
   (cu f4 le_rfl hγ_pi.le)
   (cu (eo (t.γ - π)) (by linarith) (by linarith))
 have hf:bd ({w:H | w.re<=0}∩c8 (t.γ - π)) t.γ (2*π):=by
  obtain ⟨r1,hr1,hr1_lt,h1⟩:=gz (S₁:={w:H | w.re<=0}) (fm (t.γ - π))
  obtain ⟨r2,hr2,hr2_lt,h2⟩:=ko (S₂:=c8 (t.γ - π)) gm
  refine ⟨min r1 r2,lt_min hr1 hr2,lt_of_le_of_lt (qml _ _) hr1_lt,fun ρ hρ θ hθ => ?_⟩
  by_cases hlt : θ < t.γ+π
  ·exact h1 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qml _ _)⟩ θ ⟨by linarith only [hθ.1],by linarith only [hlt]⟩
  ·exact h2 ρ ⟨hρ.1,lt_of_lt_of_le hρ.2 (qmr _ _)⟩ θ ⟨by linarith only [hlt,t.hγ],hθ.2⟩
 exact ⟨M,h4,bg hε h5.symm h9,bo hε h5.symm hf⟩
theorem gx {h:H ≃ᵢ H} (hh:h '' tileP=tileP):h=qir H:=by
 have h0:∀ {i:Fin 35},ao tileP (a5 i) (a6 i)->
   ∃ j:Fin 35,h (a5 i)=a5 j/\a6 j=a6 i:=by
  intro i hci;have h3:ao tileP (h (a5 i)) (a6 i):=hh ▸ en h hci
  have h4:a6 i≠π:=by
   fin_cases i <;> simp[a6,cs,co,bm,bp,bc] <;> linarith[pi_pos]
  have h6:a5 i ∈ tileP:=by
   have hs:a5 i ∈ ⋃ j,ai j:=mem_iUnion.mpr ⟨i,by
    change dist (a5 i) (a5 i)+dist (a5 i) (a5 (au i))=dist (a5 i) (a5 (au i));simp⟩
   have hf:a5 i ∈ frontier tileP:=(by rw[kz];exact hs);exact ei.closure_eq ▸ hf.1
  have h7:h (a5 i) ∈ tileP:=hh ▸ ⟨a5 i,h6,rfl⟩
  by_cases hs : h (a5 i) ∈ ⋃ j,ai j
  ·rcases (du (h (a5 i))).1 hs with ⟨j,hj,hcj⟩ | hcpi
   ·
    refine ⟨j,hj,k2 (hj ▸ hcj) h3
     (by linarith[ef j,pi_pos]) (cr j)
     (by linarith[ef i,pi_pos]) (cr i)⟩
   ·
    exact absurd (k2 h3 hcpi
     (by linarith[ef i,pi_pos]) (cr i)
     pi_pos (by linarith[pi_pos])) h4
  ·exfalso
   obtain ⟨ε,hε,hball⟩:=isOpen_iff.mp isOpen_interior _ ((du _).2 h7 hs);obtain ⟨M,hMp,_,⟨r,hr,hr_lt,hav⟩⟩:=h3;set ρ:=min r (tanh (ε/2))/2;have h8:0 < ρ:=(by positivity [nm (half_pos hε)]);have h9:ρ < r:=(by dsimp[ρ];linarith[qml r (tanh (ε/2))])
   have hg:ρ < tanh (ε/2):=by
    have hk:0 < tanh (ε/2):=nm (half_pos hε);dsimp[ρ];linarith[qmr r (tanh (ε/2))]
   set θ:=(a6 i+2*π)/2
   have hθ:θ ∈ Ioo (a6 i) (2*π):=
    ⟨by dsimp[θ];linarith[cr i],by dsimp[θ];linarith[cr i]⟩
   have hd:dist (M.symm (a7 ρ θ)) (h (a5 i)) < ε:=by
    have hl:=M.dist_eq (M.symm (a7 ρ θ)) (h (a5 i));rw[M.apply_symm_apply,hMp,dist_comm] at hl;rw[<- hl];exact bq h8 (lt_trans h9 hr_lt) hε hg
   have hm:a7 ρ θ ∈ M '' tileP:=
    ⟨M.symm (a7 ρ θ),interior_subset (hball hd),M.apply_symm_apply _⟩
   exact hav ρ ⟨h8,h9⟩ θ hθ hm
 have hn:ao tileP (a5 33) (a6 33):=by
  have:a6 33=cs.γ:=(ej 33).mpr rfl;rw[this];exact g3 jw cs.hγ (by simp[cs];linarith[pi_pos])
 have ho:ao tileP (a5 19) (a6 19):=by
  have:a6 19=co.γ:=(ek 19).mpr rfl;rw[this];exact g3 jx co.hγ (by simp[co];linarith[pi_pos])
 have u0:ao tileP (a5 5) (a6 5):=by
  have:a6 5=bp.γ:=(ep 5).mpr (Or.inl rfl);rw[this];exact g3 ja bp.hγ (by simp[bp];linarith[pi_pos])
 obtain ⟨j33,hj33,ha33⟩:=h0 hn
 have u1:h (a5 33)=a5 33:=by
  rw[hj33,(ej j33).mp (ha33.trans ((ej 33).mpr rfl))]
 obtain ⟨j19,hj19,ha19⟩:=h0 ho
 have u2:h (a5 19)=a5 19:=by
  rw[hj19,(ek j19).mp (ha19.trans ((ek 19).mpr rfl))]
 obtain ⟨j5,hj5,ha5⟩:=h0 u0
 have h5:h (a5 5)=a5 5\/h (a5 5)=a5 12:=by
  rcases (ep j5).mp (ha5.trans ((ep 5).mpr (Or.inl rfl))) with rfl | rfl
  ·exact Or.inl hj5
  ·exact Or.inr hj5
 set a:H:=a5 33;set b:H:=a5 19
 have u3:-2/100 < a.re/\a.re<=0/\30/100 < a.im/\a.im < 33/100:=
  bx ⟨cs.q3,(cq cs).2.1,rfl⟩
 have u4:1<=b.re/\b.re < 103/100/\37/100 < b.im/\b.im < 40/100:=
  c4 ⟨co.q3,(cq co).2.1,rfl⟩
 have u5:0 < b.re-a.re:=(by linarith);set xc:J:=(b.re^2-a.re^2+b.im^2-a.im^2)/(2*(b.re-a.re));set Rsq:J:=(a.re-xc)^2+a.im^2;have u6:0 < sqrt Rsq:=sqrt_pos.mpr (by positivity [a.im_pos]);have u7:(sqrt Rsq)^2=Rsq:=sq_sqrt (by positivity [a.im_pos]);let S:H ≃ᵢ H:=(az xc (sqrt Rsq) u6).symm;have u8:(S a).re=0:=(a2 xc (sqrt Rsq) u6 a).mpr (by rw[u7])
 have u9:(S b).re=0:=(a2 xc (sqrt Rsq) u6 b).mpr (by
  rw[u7];dsimp[Rsq,xc];field_simp [u5.ne'];ring)
 have ua:a≠b:=fun e => by have:=qca UpperHalfPlane.re e;linarith
 have ub:(S a).im≠(S b).im:=fun e => ua (S.injective (am (u8.trans u9.symm) e))
 have uc:∀ (p:H),35/100 < p.re->p.re < 93/100->p.im < 40/100->0 < (S p).re:=by
  intro p hp1 hp2 hp3
  refine (ah xc (sqrt Rsq) u6 p).mpr ?_
  rw[u7];set t:J:=(p.re-a.re)/(b.re-a.re);have ud:p.re=(1-t)*a.re+t*b.re:=(by dsimp[t];field_simp [u5.ne'];ring)
  have ue:Rsq-((p.re-xc)^2+p.im^2)=
    (1-t)*a.im^2+t*b.im^2+t*(1-t)*(b.re-a.re)^2-p.im^2:=by
   have uf:(b.re-xc)^2+b.im^2=Rsq:=by dsimp[Rsq,xc];field_simp [u5.ne'];ring
   have:Rsq=(1-t)*((a.re-xc)^2+a.im^2)+t*((b.re-xc)^2+b.im^2):=by
    rw[uf];dsimp[Rsq];ring
   rw[this,ud];ring
  have ug:33/100 < t:=(by dsimp[t];rw[lt_div_iff₀ u5];linarith);have uh:t < 95/100:=(by dsimp[t];rw[div_lt_iff₀ u5];linarith)
  have ui:0 < (1-t)*a.im^2+t*b.im^2+t*(1-t)*(b.re-a.re)^2-p.im^2:=by
   have uj:9/100 < a.im^2:=by
    have:=mul_lt_mul u3.2.2.1 u3.2.2.1.le (by norm_num) (by linarith only [u3.2.2.1]);linarith only [this]
   have uk:1369/10000 < b.im^2:=by
    have:=mul_lt_mul u4.2.2.1 u4.2.2.1.le (by norm_num) (by linarith only [u4.2.2.1]);linarith only [this]
   have h4:p.im^2 < 16/100:=by
    have:=mul_lt_mul hp3 hp3.le p.im_pos (by norm_num);linarith only [this]
   have ul:1<=(b.re-a.re)^2:=by
    have h1:1<=b.re-a.re:=(by linarith);simpa[sq] using mul_le_mul h1 h1 zero_le_one (by linarith)
   have um:0 < 1-t:=(by linarith);have un:0 < t:=(by linarith)
   have uo:9/100+469/10000*t < (1-t)*a.im^2+t*b.im^2:=by
    have h1:=mul_lt_mul_of_pos_left uj um;have h2:=mul_lt_mul_of_pos_left uk un;linarith only [h1,h2]
   have up:t*(1-t)<=t*(1-t)*(b.re-a.re)^2:=
    le_mul_of_one_le_right (mul_nonneg un.le um.le) ul
   have uq:16/100 < 9/100+469/10000*t+t*(1-t):=by
    by_cases hmid : t<=6/10
    ·have hp:0<=(t-33/100)*(6/10-t):=mul_nonneg (by linarith only [ug]) (by linarith only [hmid])
     have ur:9/100+469/10000*t+t*(1-t)-16/100=
      (t-33/100)*(6/10-t)+1169/10000*t+128/1000:=by ring
     linarith only [hp,ur,ug]
    ·have hp:0<=(t-6/10)*(95/100-t):=mul_nonneg (by linarith only [hmid]) (by linarith only [uh])
     have ur:9/100+469/10000*t+t*(1-t)-16/100=
      (t-6/10)*(95/100-t)+(1/2-5031/10000*t):=by ring
     linarith only [hp,ur,uh]
   linarith only [uo,up,uq,h4]
  linarith
 have us:0 < (S (a5 5)).re:=by
  have ut:35/100 < (a5 5).re/\(a5 5).re < 43/100/\27/100 < (a5 5).im/\(a5 5).im < 40/100:=
   bn ⟨bp.q3,(cq bp).2.1,rfl⟩
  exact uc _ ut.1 (by linarith only [ut.2.1]) ut.2.2.2
 have uu:0 < (S (a5 12)).re:=by
  have uv:85/100 < (a5 12).re/\(a5 12).re < 93/100/\27/100 < (a5 12).im/\(a5 12).im < 40/100:=
   br ⟨bp.q3,(cq bp).2.1,rfl⟩
  exact uc _ (by linarith only [uv.1]) uv.2.1 uv.2.2.2
 let k_fix:H ≃ᵢ H->H ≃ᵢ H:=fun f => f.symm.trans (h.trans f)
 have uq:∀ {p q:H} (hp:(S p).re=0) (hq:(S q).re=0) (hlt:(S p).im < (S q).im)
   (hfp:h p=p) (hfq:h q=q),h=qir H:=by
  intro p q hp hq hlt hfp hfq;let sc:H ≃ᵢ H:=ak (1/(S p).im) (one_div_pos.mpr (S p).im_pos) 0;let F:H ≃ᵢ H:=S.trans sc
  have uw:F p=ptI:=am (by simp[F,trans_apply,sc,a4,hp,ptI,mkH_re])
   (by simp[F,trans_apply,sc,ac,ptI,mkH_im,(S p).im_pos.ne'])
  set y:J:=(S q).im/(S p).im;have hy:1 < y:=(one_lt_div (S p).im_pos).mpr hlt
  have ux:F q=mkH 0 y (by linarith):=am
   (by simp[F,trans_apply,sc,a4,hq])
   (by simp[F,trans_apply,sc,ac,y,div_eq_inv_mul])
  have uy:(k_fix F) ptI=ptI:=by
   change F (h (F.symm ptI))=ptI;rw[F.symm_apply_eq.mpr uw.symm,hfp,uw]
  have uz:(k_fix F) (mkH 0 y (by linarith))=mkH 0 y (by linarith):=by
   change F (h (F.symm (mkH 0 y _)))=mkH 0 y _;rw[F.symm_apply_eq.mpr ux.symm,hfq,ux]
  rcases d8 (k_fix F) y hy uy uz with ur | hrefl
  ·apply IsometryEquiv.ext;intro z
   have hz:=qca (fun f:H ≃ᵢ H => f (F z)) ur
   change F (h (F.symm (F z)))=F z at hz;rw[F.symm_apply_apply] at hz;exact F.injective hz
  ·exfalso
   have v0:(k_fix F (F (a5 5))).re=-(F (a5 5)).re:=by
    rw[hrefl,reflIso_re]
   have v1:0 < (k_fix F (F (a5 5))).re:=by
    change 0 < (F (h (F.symm (F (a5 5))))).re;rw[F.symm_apply_apply]
    rcases h5 with e | e <;> rw[e] <;> simp only [F,trans_apply,sc,a4,add_zero]
    ·exact mul_pos (one_div_pos.mpr (S p).im_pos) us
    ·exact mul_pos (one_div_pos.mpr (S p).im_pos) uu
   have v2:0 < (F (a5 5)).re:=by
    simp only [F,trans_apply,sc,a4,add_zero];exact mul_pos (one_div_pos.mpr (S p).im_pos) us
   linarith
 rcases lt_or_gt_of_ne ub with hlt | hgt
 ·exact uq u8 u9 hlt u1 u2
 ·exact uq u9 u8 hgt u2 u1
lemma l4 {P:Set H} {T:Set (Set H)} (hT:e3 P T) (g:H ≃ᵢ H):e3 P ((fun A => g '' A) '' T):=by
 refine ⟨?_,?_,?_,?_⟩
 ·rintro _ ⟨A,hA,rfl⟩;obtain ⟨f,rfl⟩:=hT.1 A hA
  exact ⟨f.trans g,by ext z;simp[mem_image,trans_apply]⟩
 ·ext z;simp only [mem_sUnion,mem_image,mem_univ,iff_true]
  obtain ⟨A,hA,hz⟩:g.symm z ∈ ⋃₀ T:=by rw[hT.2.1];trivial
  exact ⟨g '' A,⟨A,hA,rfl⟩,g.symm z,hz,g.apply_symm_apply z⟩
 ·rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ hne
  have h0:A≠B:=fun e => hne (qca _ e)
  rw[al,al,disjoint_left];rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩;exact disjoint_left.mp (hT.2.2.1 A hA B hB h0) hx (g.injective he ▸ hy)
 ·intro K hK
  have h1:=hT.2.2.2 (g.symm '' K) (hK.image g.symm.continuous)
  refine (h1.image (fun A => g '' A)).subset ?_
  rintro _ ⟨⟨A,hA,rfl⟩,z,⟨x,hxA,rfl⟩,hzK⟩;exact ⟨A,⟨hA,x,hxA,g x,hzK,g.symm_apply_apply x⟩,rfl⟩
lemma jr {T:Set (Set H)} {g:H ≃ᵢ H} (hT:e3 tileP T) (hg:g '' tileP ∈ T):(aw.symm.trans g) '' tileP ∈ T/\(aw.trans g) '' tileP ∈ T/\(gL.trans g) '' tileP ∈ T/\(gR.trans g) '' tileP ∈ T/\((gL.symm.trans g) '' tileP ∈ T\/(gR.symm.trans g) '' tileP ∈ T):=by
 have h0:=l4 hT g.symm
 have h1:tileP ∈ (fun A => g.symm '' A) '' T:=
  ⟨g '' tileP,hg,by ext z;simp[mem_image]⟩
 have h2:∀ (f:H ≃ᵢ H),f '' tileP ∈ (fun A => g.symm '' A) '' T->(f.trans g) '' tileP ∈ T:=by
  rintro f ⟨A,hA,he⟩
  have:(f.trans g) '' tileP=A:=by
   ext z;constructor
   ·rintro ⟨w,hw,rfl⟩
    have h3:f w ∈ g.symm '' A:=by change f w ∈ (fun A => g.symm '' A) A;rw[he];exact ⟨w,hw,rfl⟩
    obtain ⟨u,hu,huw⟩:=h3;have:g (f w)=u:=(by rw[<- huw,g.apply_symm_apply]);exact this ▸ hu
   ·intro hz
    have h4:g.symm z ∈ f '' tileP:=(by rw[<- he];exact ⟨z,hz,rfl⟩);obtain ⟨w,hw,h3⟩:=h4;exact ⟨w,hw,by change g (f w)=z;rw[h3,g.apply_symm_apply]⟩
  rwa[this]
 exact ⟨h2 _ (o2 h0 h1),h2 _ (nx h0 h1),
  h2 _ (od h0 h1),h2 _ (oe h0 h1),
  (og h0 h1).elim (fun h => Or.inl (h2 _ h)) (fun h => Or.inr (h2 _ h))⟩
lemma mo {T:Set (Set H)} {m:ℤ} {x:J} (hT:e3 tileP T) (h0:aa m x '' tileP ∈ T):∀ k:ℤ,aa m (x+(k:J)*(2:J)^m) '' tileP ∈ T:=by
 have h1:∀ k:ℤ,aa m (x+(k:J)*(2:J)^m) '' tileP ∈ T->
   aa m (x+((k+1:ℤ):J)*(2:J)^m) '' tileP ∈ T/\
   aa m (x+((k-1:ℤ):J)*(2:J)^m) '' tileP ∈ T:=fun k hk => by
  obtain ⟨hl,hr,_,_,_⟩:=jr hT hk
  have hR:aw.trans (aa m (x+(k:J)*(2:J)^m))=
    aa m (x+((k+1:ℤ):J)*(2:J)^m):=by
   rw[e4,af];exact bk (by ring) (by norm_num;push_cast;ring)
  have hL:aw.symm.trans (aa m (x+(k:J)*(2:J)^m))=
    aa m (x+((k-1:ℤ):J)*(2:J)^m):=by
   rw[e4,c9,af];exact bk (by ring) (by norm_num;push_cast;ring)
  rw[hR] at hr;rw[hL] at hl;exact ⟨hr,hl⟩
 intro k
 induction k using Int.induction_on with
 | zero => simpa using h0
 | succ n ih => exact (h1 n ih).1
 | pred n ih => exact (h1 (-n) ih).2
lemma gy {T:Set (Set H)} (hT:e3 tileP T):∃ (g₀:H ≃ᵢ H) (S:ℤ->ℤ),(∀ m:ℤ,m<=0->S m=0)/\(∀ m:ℤ,S (m+1)=S m\/S (m+1)=S m-2^m.toNat)/\(fun A => g₀.symm '' A) '' T=cz (fun m => (S m:J)):=by
 obtain ⟨A₀,hA₀,_⟩:ptI ∈ ⋃₀ T:=by rw[hT.2.1];trivial
 obtain ⟨g₀,rfl⟩:=hT.1 A₀ hA₀
 let T₀:=(fun A => g₀.symm '' A) '' T
 have hT₀:e3 tileP T₀:=l4 hT g₀.symm
 have h3:aa 0 0 '' tileP ∈ T₀:=by
  rw[ll]
  refine ⟨g₀ '' tileP,hA₀,?_⟩
  ext z;constructor
  ·rintro ⟨_,⟨u,hu,rfl⟩,he⟩
   change g₀.symm (g₀ u)=z at he;rw[g₀.symm_apply_apply] at he;subst he;exact ⟨u,hu,rfl⟩
  ·rintro ⟨u,hu,he⟩
   change u=z at he;subst he;exact ⟨g₀ u,⟨u,hu,rfl⟩,g₀.symm_apply_apply u⟩
 let seqPos:∀ n:ℕ,{t:ℤ // aa (n:ℤ) (t:J) '' tileP ∈ T₀}:=fun n =>
  Nat.rec ⟨0,by simpa using h3⟩ (fun n prev =>
   have h4:=(jr hT₀ prev.2).2.2.2.2
   have h5:aa ((n+1:ℕ):ℤ) (prev.1:J) '' tileP ∈ T₀\/
     aa ((n+1:ℕ):ℤ) ((prev.1-2^n:ℤ):J) '' tileP ∈ T₀:=by
    rcases h4 with hl | hr
    ·left
     have he:gL.symm.trans (aa (n:ℤ) (prev.1:J))=aa ((n+1:ℕ):ℤ) (prev.1:J):=by
      rw[dd,c9,af];exact bk (by push_cast;ring) (by norm_num)
     exact he ▸ hl
    ·right
     have he:gR.symm.trans (aa (n:ℤ) (prev.1:J))=
       aa ((n+1:ℕ):ℤ) ((prev.1-2^n:ℤ):J):=by
      rw[dp,c9,af];exact bk (by push_cast;ring) (by norm_num;push_cast;ring)
     exact he ▸ hr
   by
    classical
    exact if h:aa ((n+1:ℕ):ℤ) (prev.1:J) '' tileP ∈ T₀
    then ⟨prev.1,h⟩
    else ⟨prev.1-2^n,h5.resolve_left h⟩) n
 let S:ℤ->ℤ:=fun m => if m<=0 then 0 else (seqPos m.toNat).1
 have h6:∀ m:ℤ,m<=0->S m=0:=fun m hm => if_pos hm
 have h7:∀ m:ℤ,S (m+1)=S m\/S (m+1)=S m-2^m.toNat:=fun m => by
  by_cases hm : m < 0
  ·left;rw[h6 (m+1) (by omega),h6 m (by omega)]
  ·have h8:0<=m:=le_of_not_gt hm
   have h1:S (m+1)=(seqPos (m.toNat+1)).1:=by
    dsimp[S];rw[if_neg (by omega),show (m+1).toNat=m.toNat+1 by omega]
   have h0:S m=(seqPos m.toNat).1:=by
    by_cases he : m=0
    ·subst he;simp[S,seqPos]
    ·dsimp[S];rw[if_neg (by omega)]
   rw[h1,h0];dsimp only [seqPos]
   split_ifs <;> [exact Or.inl rfl;exact Or.inr rfl]
 have h9:fk (fun m => (S m:J)):=fun m => by
  rcases h7 m with h | h
  ·left;dsimp only;exact qca Int.cast h
  ·by_cases h0 : 0<=m
   ·right;dsimp only;rw[h];push_cast;rw[<- zpow_natCast,Int.toNat_of_nonneg h0]
   ·exfalso;have h1:=h6 (m+1) (by omega);have h2:=h6 m (by omega)
    have:(1:ℤ)<=(2:ℤ)^m.toNat:=one_le_pow₀ (by norm_num);omega
 have hg:∀ n:ℕ,aa (-(n:ℤ)) 0 '' tileP ∈ T₀:=fun n => by
  induction n with
  | zero => simpa using h3
  | succ n ih =>
   have hl:=(jr hT₀ ih).2.2.1
   have he:gL.trans (aa (-(n:ℤ)) 0)=aa (-((n+1:ℕ):ℤ)) 0:=by
    rw[dd,af];exact bk (by push_cast;ring) (by norm_num)
   exact he ▸ hl
 have hh:cz (fun m => (S m:J)) ⊆ T₀:=by
  rintro _ ⟨m,k,rfl⟩
  refine mo hT₀ ?_ k
  by_cases hm : m<=0
  ·dsimp only;rw[h6 m hm];push_cast
   have:m=-((-m).toNat:ℤ):=(by omega);rw[this];exact hg (-m).toNat
  ·dsimp only;have:m=(m.toNat:ℤ):=by omega
   have hj:S m=(seqPos m.toNat).1:=(by dsimp[S];rw[if_neg (by omega)]);rw[hj,this];exact (seqPos m.toNat).2
 refine ⟨g₀,S,h6,h7,Subset.antisymm ?_ hh⟩
 intro A hA;obtain ⟨g,rfl⟩:=hT₀.1 A hA;obtain ⟨x,hx⟩:=gi;have hk:g x ∈ interior (g '' tileP):=(by rw[al];exact ⟨x,hx,rfl⟩)
 obtain ⟨B,hB,hgxB⟩:g x ∈ ⋃₀ cz (fun m => (S m:J)):=by
  rw[jz h9];trivial
 obtain ⟨f,hf⟩:∃ f:H ≃ᵢ H,B=f '' tileP:=by
  obtain ⟨m,k,hBm⟩:=hB;exact ⟨_,hBm⟩
 have hn:g x ∈ closure (interior B):=by
  rw[hf,al];change g x ∈ closure (f.toHomeomorph '' interior tileP);rw[<- f.toHomeomorph.image_closure,<- fz];exact hf ▸ hgxB
 obtain ⟨w,hwA,hwB⟩:=(mem_closure_iff_nhds.mp hn) _ (isOpen_interior.mem_nhds hk)
 by_contra hnot
 have ho:g '' tileP≠B:=fun e => hnot (e ▸ hB)
 exact disjoint_left.mp (hT₀.2.2.1 _ hA _ (hh hB) ho) hwA hwB
lemma iy {S:ℤ->ℤ} (hS_neg:∀ m:ℤ,m<=0->S m=0) (hS_step:∀ m:ℤ,S (m+1)=S m\/S (m+1)=S m-2^m.toNat):¬ fs (cz (fun m => (S m:J))):=by
 let s:ℤ->J:=fun m => (S m:J)
 let T:=cz s
 have h0:∀ (M m:ℕ),((2:ℤ)^M) ∣ S ((M+m:ℕ):ℤ)-S (M:ℤ):=by
  intro M m;induction m with
  | zero => simp
  | succ m ih =>
   have h3:=hS_step ((M+m:ℕ):ℤ)
   rw[show ((M+m:ℕ):ℤ)+1=((M+(m+1):ℕ):ℤ) by push_cast;ring,Int.toNat_natCast] at h3
   rcases h3 with e | e
   ·rwa[e]
   ·
    rw[e,show S ((M+m:ℕ):ℤ)-2^(M+m)-S (M:ℤ)=
     (S ((M+m:ℕ):ℤ)-S (M:ℤ))-(2:ℤ)^M*(2:ℤ)^m by rw[pow_add];ring]
    exact dvd_sub ih (dvd_mul_right _ _)
 have h4:∀ (g:H ≃ᵢ H),eg T g->
   ∃ (m:ℤ) (x:J),g=aa m x/\
    (0<=m->∃ r:ℤ,x=(r:J)/\∀ M:ℕ,(2:ℤ)^M ∣ r-(1-(2:ℤ)^m.toNat)*S (M:ℤ)):=by
  intro g hg
  have h5:tileP ∈ T:=⟨0,0,by
   have:aa 0 (s 0+((0:ℤ):J)*(2:J)^(0:ℤ))=qir H:=by
    simpa[s,hS_neg 0 le_rfl] using ll
   rw[this];ext z;constructor
   ·intro hz;exact ⟨z,hz,rfl⟩
   ·rintro ⟨u,hu,he⟩;change u=z at he;rwa[<- he]⟩
  obtain ⟨m,k,hgm⟩:=(hg tileP).mp h5;set x:J:=s m+(k:J)*(2:J)^m
  have h6:g=aa m x:=by
   have h7:(g.trans (aa m x).symm) '' tileP=tileP:=by
    ext z;constructor
    ·rintro ⟨w,hw,rfl⟩
     have h8:g w ∈ aa m x '' tileP:=hgm ▸ ⟨w,hw,rfl⟩;obtain ⟨u,hu,huw⟩:=h8;change (aa m x).symm (g w) ∈ tileP;rw[<- huw,(aa m x).symm_apply_apply];exact hu
    ·intro hz
     have h9:aa m x z ∈ g '' tileP:=hgm.symm ▸ ⟨z,hz,rfl⟩;obtain ⟨w,hw,h8⟩:=h9;exact ⟨w,hw,by change (aa m x).symm (g w)=z;rw[h8,(aa m x).symm_apply_apply]⟩
   have hf:=gx h7;apply IsometryEquiv.ext;intro z
   have hz:=qca (fun f:H ≃ᵢ H => aa m x (f z)) hf
   change aa m x ((aa m x).symm (g z))=aa m x z at hz;rwa[(aa m x).apply_symm_apply] at hz
  refine ⟨m,x,h6,fun uh => ?_⟩
  have hh:∃ r:ℤ,x=(r:J):=by
   refine ⟨S m+k*(2:ℤ)^m.toNat,?_⟩
   dsimp[x,s];push_cast;rw[<- zpow_natCast,Int.toNat_of_nonneg uh]
  obtain ⟨r,hr⟩:=hh
  refine ⟨r,hr,fun M => ?_⟩
  have hj:aa (M:ℤ) (s (M:ℤ)) '' tileP ∈ T:=⟨M,0,by simp⟩;obtain ⟨m',k',hM_eq⟩:=(hg _).mp hj;set x':J:=s m'+(k':J)*(2:J)^m'
  have hk:aa ((M:ℤ)+m) ((2:J)^m*s (M:ℤ)+x)=aa m' x':=by
   have h7:(((aa (M:ℤ) (s (M:ℤ))).trans g).trans (aa m' x').symm) '' tileP=tileP:=by
    ext z;constructor
    ·rintro ⟨w,hw,rfl⟩
     have hl:g (aa (M:ℤ) (s (M:ℤ)) w) ∈ aa m' x' '' tileP:=
      hM_eq ▸ ⟨aa (M:ℤ) (s (M:ℤ)) w,⟨w,hw,rfl⟩,rfl⟩
     obtain ⟨u,hu,huw⟩:=hl;change (aa m' x').symm (g (aa (M:ℤ) (s (M:ℤ)) w)) ∈ tileP;rw[<- huw,(aa m' x').symm_apply_apply];exact hu
    ·intro hz
     have h9:aa m' x' z ∈ g '' (aa (M:ℤ) (s (M:ℤ)) '' tileP):=
      hM_eq.symm ▸ ⟨z,hz,rfl⟩
     obtain ⟨_,⟨w,hw,rfl⟩,h8⟩:=h9;exact ⟨w,hw,by change (aa m' x').symm (g (aa (M:ℤ) (s (M:ℤ)) w))=z;rw[h8,(aa m' x').symm_apply_apply]⟩
   have hf:=gx h7;rw[h6,af] at hf;apply IsometryEquiv.ext;intro z
   have hz:=qca (fun f:H ≃ᵢ H => aa m' x' (f z)) hf
   change aa m' x' ((aa m' x').symm (aa ((M:ℤ)+m) ((2:J)^m*s (M:ℤ)+x) z))=aa m' x' z at hz;rwa[(aa m' x').apply_symm_apply] at hz
  have hn:m'=(M:ℤ)+m:=by
   have:=qca (fun f:H ≃ᵢ H => (f ptI).im) hk
   simp only [cg,ptI,mkH_im,mul_one] at this;have h:=zpow_right_injective₀ (by norm_num:(0:J) < 2) (by norm_num:(2:J)≠1) this;exact h.symm
  have ho:(2:J)^m*s (M:ℤ)+x=s ((M:ℤ)+m)+(k':J)*(2:J)^((M:ℤ)+m):=by
   have:=qca (fun f:H ≃ᵢ H => (f ptI).re) hk
   simpa[d7,ptI,x',hn] using this
  have j5:(2:ℤ)^m.toNat*S (M:ℤ)+r=
    S ((M+m.toNat:ℕ):ℤ)+k'*(2:ℤ)^(M+m.toNat):=by
   have:(m:ℤ)=(m.toNat:ℤ):=(Int.toNat_of_nonneg uh).symm;rw[hr,this] at ho
   exact_mod_cast (by simpa[s,<- zpow_natCast,Int.cast_add,Nat.cast_add] using ho:
    ((2:ℤ)^m.toNat*S (M:ℤ)+r:J)=(S ((M+m.toNat:ℕ):ℤ)+k'*(2:ℤ)^(M+m.toNat):J))
  have u0:r-(1-(2:ℤ)^m.toNat)*S (M:ℤ)=
    (S ((M+m.toNat:ℕ):ℤ)-S (M:ℤ))+k'*(2:ℤ)^M*(2:ℤ)^m.toNat:=by
   rw[pow_add] at j5;linarith
  rw[u0];exact dvd_add (h0 M m.toNat) ⟨k'*(2:ℤ)^m.toNat,by ring⟩
 have u1:∀ z:ℤ,(∀ M:ℕ,(2:ℤ)^M ∣ z)->z=0:=fun z hz => by
  by_contra hne
  have u2:(2:ℤ)^z.natAbs ∣ |z|:=by
   rcases abs_choice z with h | h <;> rw[h]
   ·exact hz z.natAbs
   ·exact dvd_neg.mpr (hz z.natAbs)
  have h1:=Int.le_of_dvd (abs_pos.mpr hne) u2
  have h2:|z| < (2:ℤ)^z.natAbs:=by
   have:z.natAbs < 2^z.natAbs:=Nat.lt_two_pow_self;rw[Int.abs_eq_natAbs];exact_mod_cast this
  omega
 rintro ⟨K,hK,hcov⟩
 have u3:∃ C:J,1<=C/\∀ z ∈ K,z.im<=C/\(1/C)<=z.im/\|z.re|<=C:=by
  by_cases hne : K.Nonempty
  ·have u4:Continuous (fun z:H => |z.re|):=(qcr).abs
   have u5:Continuous (fun z:H => z.im):=qci
   obtain ⟨z₀,_,hmin⟩:=hK.exists_isMinOn hne u5.continuousOn;obtain ⟨z₁,_,hmax⟩:=hK.exists_isMaxOn hne u5.continuousOn;obtain ⟨z₂,_,hmaxr⟩:=hK.exists_isMaxOn hne u4.continuousOn
   refine ⟨max 1 (max (max z₁.im |z₂.re|) (1/z₀.im)),le_max_left _ _,fun z hz => ?_⟩
   refine ⟨(hmax hz).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),?_,
    (hmaxr hz).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
   have h1:1/z₀.im<=max 1 (max (max z₁.im |z₂.re|) (1/z₀.im)):=
    (le_max_right _ _).trans (le_max_right _ _)
   have:1/max 1 (max (max z₁.im |z₂.re|) (1/z₀.im))<=z₀.im:=by
    rw[div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _))];have:=(div_le_iff₀ z₀.im_pos).mp h1;linarith
   exact this.trans (hmin hz)
  ·exact ⟨1,le_rfl,fun z hz => absurd ⟨z,hz⟩ hne⟩
 obtain ⟨C,hC1,hKb⟩:=u3
 by_cases hnonz : ∃ g:H ≃ᵢ H,eg T g/\∃ m x,g=aa m x/\m≠0
 ·obtain ⟨g₁,hg₁,m₁,x₁,h6₁,hm₁⟩:=hnonz
  have u6:∃ (m₀:ℤ) (r₀:ℤ),0 < m₀/\
    ∀ M:ℕ,(2:ℤ)^M ∣ r₀ - (1-(2:ℤ)^m₀.toNat)*S (M:ℤ):=by
   rcases lt_or_gt_of_ne hm₁ with hneg | hpos
   ·
    have u7:eg T g₁.symm:=fun A => by
     have:=hg₁ (g₁.symm '' A)
     rw[show g₁ '' (g₁.symm '' A)=A by ext z;simp[mem_image]] at this;exact this.symm
    obtain ⟨m',x',he',hpos'⟩:=h4 g₁.symm u7
    have hn:m'=-m₁:=by
     rw[h6₁,c9] at he'
     have:=qca (fun f:H ≃ᵢ H => (f ptI).im) he'
     simp only [cg,ptI,mkH_im,mul_one] at this;exact (zpow_right_injective₀ (by norm_num:(0:J) < 2) (by norm_num:(2:J)≠1) this).symm
    obtain ⟨r',_,hd'⟩:=hpos' (by omega);exact ⟨m',r',by omega,hd'⟩
   ·obtain ⟨m',x',he',hpos'⟩:=h4 g₁ hg₁
    have hn:m'=m₁:=by
     rw[h6₁] at he'
     have:=qca (fun f:H ≃ᵢ H => (f ptI).im) he'
     simp only [cg,ptI,mkH_im,mul_one] at this;exact (zpow_right_injective₀ (by norm_num:(0:J) < 2) (by norm_num:(2:J)≠1) this).symm
    obtain ⟨r',_,hd'⟩:=hpos' (by omega);exact ⟨m',r',by omega,hd'⟩
  obtain ⟨m₀,r₀,hm₀,hd₀⟩:=u6
  have u8:(1:J)-(2:J)^m₀.toNat≠0:=by
   have:1 < (2:J)^m₀.toNat:=one_lt_pow₀ (by norm_num:(1:J) < 2) (by omega);linarith
  set x_star:J:=(r₀:J)/(1-(2:J)^m₀.toNat)
  have u9:∀ {g:H ≃ᵢ H} {m:ℤ} {x:J},eg T g->g=aa m x->0<=m->
    ∀ z:H,|(g z).re-x_star|/(g z).im=|z.re-x_star|/z.im:=by
   intro g m x hg h6 uh z;obtain ⟨m',x',he',hpos'⟩:=h4 g hg
   have hn:m'=m:=by
    rw[h6] at he';have:=qca (fun f:H ≃ᵢ H => (f ptI).im) he'
    simp only [cg,ptI,mkH_im,mul_one] at this;exact (zpow_right_injective₀ (by norm_num:(0:J) < 2) (by norm_num:(2:J)≠1) this).symm
   obtain ⟨r,hr,hd⟩:=hpos' (by omega)
   have ho:x=x':=by
    rw[h6] at he';have:=qca (fun f:H ≃ᵢ H => (f ptI).re) he'
    simpa[d7,ptI,hn] using this
   have ua:(1-(2:ℤ)^m₀.toNat)*r-(1-(2:ℤ)^m'.toNat)*r₀=0:=
    u1 _ fun M => by
     have:(1-(2:ℤ)^m₀.toNat)*r-(1-(2:ℤ)^m'.toNat)*r₀=
       (1-(2:ℤ)^m₀.toNat)*(r-(1-(2:ℤ)^m'.toNat)*S (M:ℤ)) -
       (1-(2:ℤ)^m'.toNat)*(r₀ - (1-(2:ℤ)^m₀.toNat)*S (M:ℤ)):=by ring
     rw[this];exact dvd_sub (dvd_mul_of_dvd_right (hd M) _) (dvd_mul_of_dvd_right (hd₀ M) _)
   have ub:x=x_star*(1-(2:J)^m):=by
    have uc:(2:J)^m=(2:J)^m'.toNat:=by
     rw[hn,<- zpow_natCast,Int.toNat_of_nonneg uh]
    rw[ho,hr,uc];dsimp[x_star];field_simp [u8]
    have ud:((1-(2:J)^m₀.toNat)*(r:J):J)=(1-(2:J)^m'.toNat)*(r₀:J):=by
     exact_mod_cast (sub_eq_zero.mp ua)
    linarith
   rw[h6,d7,cg,ub,
    show (2:J)^m*z.re+x_star*(1-(2:J)^m)-x_star=(2:J)^m*(z.re-x_star) by ring,
    abs_mul,abs_of_pos (by positivity:(0:J) < (2:J)^m)]
   field_simp [(show (0:J) < (2:J)^m by positivity).ne',z.im_pos.ne']
  set D:J:=(C+|x_star|)*C
  obtain ⟨g,hg,z,hzK,hgz⟩:=hcov (mkH (x_star+D+1) 1 one_pos);obtain ⟨m,x,h6,_⟩:=h4 g hg
  have ue:|(g z).re-x_star|/(g z).im=|z.re-x_star|/z.im:=by
   by_cases uh : 0<=m
   ·exact u9 hg h6 uh z
   ·
    have u7:eg T g.symm:=fun A => by
     have:=hg (g.symm '' A)
     rw[show g '' (g.symm '' A)=A by ext w;simp[mem_image]] at this;exact this.symm
    have:=u9 u7 (by rw[h6,c9]) (by omega) (g z);rw[g.symm_apply_apply] at this;exact this.symm
  rw[hgz,mkH_re,mkH_im,div_one,show x_star+D+1-x_star=D+1 by ring,
   abs_of_pos (by positivity [hC1]:0 < D+1)] at ue
  obtain ⟨_,hzim,hzre⟩:=hKb z hzK
  have uf:|z.re-x_star|/z.im<=D:=by
   rw[div_le_iff₀ z.im_pos]
   have ug:|z.re-x_star|<=C+|x_star|:=
    (abs_sub z.re x_star).trans (add_le_add_left hzre |x_star|)
   have:1<=C*z.im:=(by have:=(div_le_iff₀ (by linarith:0 < C)).mp hzim;linarith);dsimp[D];nlinarith[abs_nonneg x_star]
  linarith
 ·push_neg at hnonz
  obtain ⟨g,hg,z,hzK,hgz⟩:=hcov (mkH 0 (C+1) (by linarith));obtain ⟨m,x,h6,hpos⟩:=h4 g hg;have uh:m=0:=hnonz g hg m x h6;subst uh;have ui:(g z).im=z.im:=(by rw[h6,cg];simp);rw[hgz,mkH_im] at ui;linarith[(hKb z hzK).1]
theorem isAperiodicMonotile_tileP:l3 tileP:=by
 refine ⟨⟨nn,lu⟩,fun T hT hc => ?_⟩
 obtain ⟨g₀,S,hS_neg,hS_step,heq⟩:=gy hT
 refine iy hS_neg hS_step ?_
 obtain ⟨K,hK,hcov⟩:=hc
 refine ⟨g₀.symm '' K,hK.image g₀.symm.continuous,fun x => ?_⟩
 obtain ⟨g,hg,hx⟩:=hcov (g₀ x);let g':H ≃ᵢ H:=g₀.trans (g.trans g₀.symm)
 refine ⟨g',fun A => ?_,?_⟩
 ·rw[<- heq]
  constructor
  ·rintro ⟨B,hB,rfl⟩
   exact ⟨g '' B,(hg B).mp hB,by ext z;simp[g',mem_image,trans_apply]⟩
  ·rintro ⟨B,hB,hBe⟩
   refine ⟨g.symm '' B,?_,?_⟩
   ·have:g '' (g.symm '' B) ∈ T:=by simpa[image_image] using hB
    exact (hg _).mpr this
   ·change g₀.symm '' (g.symm '' B)=A
    have h1:g' '' (g₀.symm '' (g.symm '' B))=g₀.symm '' B:=by
     ext z;constructor
     ·rintro ⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
      exact ⟨u,hu,by simp[g',trans_apply]⟩
     ·rintro ⟨u,hu,rfl⟩
      exact ⟨g₀.symm (g.symm u),⟨g.symm u,⟨u,hu,rfl⟩,rfl⟩,by simp[g',trans_apply]⟩
    have h0:g₀.symm '' B=g' '' A:=hBe;ext z;constructor
    ·intro hz
     have:g' z ∈ g' '' A:=(by rw[<- h0,<- h1];exact ⟨z,hz,rfl⟩);obtain ⟨w,hw,hwe⟩:=this;exact g'.injective hwe ▸ hw
    ·intro hz
     have:g' z ∈ g' '' (g₀.symm '' (g.symm '' B)):=(by rw[h1,h0];exact ⟨z,hz,rfl⟩);obtain ⟨w,hw,hwe⟩:=this;exact g'.injective hwe ▸ hw
 ·obtain ⟨y,hyK,hy⟩:=hx
  exact ⟨g₀.symm y,⟨y,hyK,rfl⟩,by simp[g',trans_apply,hy]⟩
end MO335492
theorem OMA.solution : type_of% @OMA.S_mo_335492.main := by
 refine ⟨⟨35,MO335492.a5,MO335492.tileP,MO335492.tileP_isPolygon,MO335492.isAperiodicMonotile_tileP,⟨1/2,?_⟩⟩,⟨35,MO335492.a5,MO335492.tileP,MO335492.tileP_isPolygon,MO335492.isAperiodicMonotile_tileP,MO335492.tileSmallerAngle_rational⟩⟩
 rw [MeasureTheory.Measure.real_def,MO335492.volume_tileP,ENNReal.toReal_ofReal (by positivity [Real.pi_pos])];push_cast;ring
