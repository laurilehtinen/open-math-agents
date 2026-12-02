import OMAReductions.R_oeis_a227864_R1_H2_R2
import Mathlib

namespace A227864

open OMA.S_oeis_a227864

theorem reverse_two_digits {b a d : ℕ} (hb : 1 < b) (ha : 0 < a)
    (hab : a < b) (hd : d < b) :
    reversal b (d + b * a) = a + b * d := by
  rw [reversal, Nat.digits_add b hb d a hd (Or.inr ha.ne'),
    Nat.digits_of_lt b a ha.ne' hab]
  simp [Nat.ofDigits_cons]

theorem reverse_partition {x y : ℕ} (hx : 1 < x) (hy : y < x) :
    reversal x (x + y) = x * y + 1 := by
  simpa [Nat.add_comm] using reverse_two_digits (a := 1) hx (by decide) hx hy

end A227864

namespace A227864

open OMA.S_oeis_a227864

/-- A factorization of the square minus its desired units digit supplies a base. -/
theorem divisor_base {p b a d : ℕ} (hb : p < b) (ha : 0 < a) (hp : 1 ≤ p)
    (hd : d < b) (eq : p^2 = d + b*a) : reversal b (p^2) = a + b*d := by
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    nlinarith [Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)]
  rw [eq, reverse_two_digits (by omega) ha hab hd]

theorem two_digit_value {p b : ℕ} (hp : 1 ≤ p) (hb : p < b) (hi : b ≤ p^2) :
    reversal b (p^2) = p^2/b + b * (p^2%b) :=
  divisor_base hb (Nat.div_pos hi (by omega)) hp (Nat.mod_lt _ (by omega))
    (Nat.mod_add_div _ _).symm

end A227864

namespace A227864.UpperSimpleGcd

open OMA.S_oeis_a227864

private def f (n a B:ℤ) := a+n*B-a*B^2

private theorem parity_table : ∀ a x:ZMod 2, ¬(1*0=a+1^2*x-a*x^2 ∧
    1*0=a+1^2*(x+1)-a*(x+1)^2) := by decide

private theorem triple {p q a B u v w : ℕ} (hp:p.Prime) (oddp:Odd p) (pq:q.Prime) (oddq:Odd q)
    (ap:0<a) (pa:a<p) (simple:(p:ZMod q)^2≠2*a*B)
    (i0:(q:ℤ)*u=f (p^2) a B) (i1:(q:ℤ)*v=f (p^2) a (B+q))
    (i2:(q:ℤ)*w=f (p^2) a (B+2*q)) : u.gcd (v.gcd w)=1 := by
  have qp:(q:ℤ)≠0:=by exact_mod_cast pq.ne_zero
  unfold f at i0 i1 i2
  have one:(v:ℤ)=u+p^2-2*a*B-a*q:=by
    apply mul_left_cancel₀ qp
    linear_combination i1-i0
  have two:(w:ℤ)+u+2*a*q=2*v:=by
    apply mul_left_cancel₀ qp
    linear_combination i2+i0-2*i1
  by_contra bad
  obtain ⟨r,pr,d⟩:=Nat.exists_prime_and_dvd bad
  let _ : Fact r.Prime:=⟨pr⟩
  have dz:=d.trans (Nat.gcd_dvd_right ..)
  have zu: (u:ZMod r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (d.trans (Nat.gcd_dvd_left ..))
  have zv: (v:ZMod r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dz.trans (Nat.gcd_dvd_left ..))
  have zw: (w:ZMod r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dz.trans (Nat.gcd_dvd_right ..))
  have van:=congrArg (fun x:ℤ=>(x:ZMod r)) two
  have eq0:=congrArg (fun x:ℤ=>(x:ZMod r)) i0
  have eq1:=congrArg (fun x:ℤ=>(x:ZMod r)) i1
  push_cast at van eq0 eq1
  rw [zu] at eq0
  rw [zv] at eq1
  rw [zu,zv,zw] at van
  have zero : (2:ZMod r)*a*q=0:=by simpa using van
  have different : r≠q :=by
    rintro rfl
    have rel:=congrArg (fun x:ℤ=>(x:ZMod r)) one
    push_cast at rel
    rw [zu,zv,ZMod.natCast_self] at rel
    apply simple
    linear_combination -rel
  rcases mul_eq_zero.mp zero with h|qz
  · rcases mul_eq_zero.mp h with h2|az
    · have rd:r∣2:=(ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
      obtain rfl:=(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp rd
      have po:(p:ZMod 2)=1:=(ZMod.natCast_eq_natCast_iff p 1 2).mpr (Nat.odd_iff.mp oddp)
      have qo:(q:ZMod 2)=1:=(ZMod.natCast_eq_natCast_iff q 1 2).mpr (Nat.odd_iff.mp oddq)
      rw [po,qo] at eq0 eq1
      exact parity_table a B ⟨eq0,eq1⟩
    · have ra:r∣a:=(ZMod.natCast_eq_zero_iff ..).mp az
      have small:=Nat.le_of_dvd ap ra
      have free:(p:ZMod r)≠0:=by
        intro zero
        have same:=(Nat.prime_dvd_prime_iff_eq pr hp).mp ((ZMod.natCast_eq_zero_iff ..).mp zero)
        omega
      have p0:=pow_ne_zero 2 free
      simp only [az,zero_add,zero_mul,sub_zero,mul_zero] at eq0 eq1
      have B0:= (mul_eq_zero.mp eq0.symm).resolve_left p0
      rw [B0,zero_add] at eq1
      have rz:=(mul_eq_zero.mp eq1.symm).resolve_left p0
      exact different ((Nat.prime_dvd_prime_iff_eq pr pq).mp ((ZMod.natCast_eq_zero_iff ..).mp rz))
  · exact different ((Nat.prime_dvd_prime_iff_eq pr pq).mp ((ZMod.natCast_eq_zero_iff ..).mp qz))

private theorem row {p C a : ℕ} (hp:p.Prime) (above:p<C) (below:C≤p^2) (lead:p^2/C=a) :
    (reversal C (p^2):ℤ)=f (p^2) a C :=by
  have v:=two_digit_value hp.one_le above below
  have m:=Nat.div_add_mod' (p^2) C
  rw [lead] at v m
  zify at v m
  unfold f
  linear_combination v+(C:ℤ)*m

theorem recovered {p a q B : ℕ} (hp:p.Prime) (po:Odd p) (pq:q.Prime) (qo:Odd q)
    (ap:0<a) (pa:a<p) (above:p<B) (below:B+2*q≤p^2)
    (l0:p^2/B=a) (l1:p^2/(B+q)=a) (l2:p^2/(B+2*q)=a)
    (zero:(a:ZMod q)+p^2*B-a*B^2=0) (simple:(p:ZMod q)^2≠2*a*B) :
    (reversal B (p^2)).gcd ((reversal (B+q) (p^2)).gcd (reversal (B+2*q) (p^2)))=q :=by
  have r0:=row hp above (by omega) l0
  have r1:=row hp (by omega) (by omega) l1
  have r2:=row hp (by omega) below l2
  have d0:q∣reversal B (p^2) :=by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have z:=congrArg (fun x:ℤ=>(x:ZMod q)) r0
    unfold f at z;push_cast at z;exact z.trans zero
  have d1:q∣reversal (B+q) (p^2) :=by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have z:=congrArg (fun x:ℤ=>(x:ZMod q)) r1
    unfold f at z;push_cast at z;simpa using z.trans (by simpa using zero)
  have d2:q∣reversal (B+2*q) (p^2) :=by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    have z:=congrArg (fun x:ℤ=>(x:ZMod q)) r2
    unfold f at z;push_cast at z;simpa using z.trans (by simpa using zero)
  obtain ⟨u,hu⟩:=d0
  obtain ⟨v,hv⟩:=d1
  obtain ⟨w,hw⟩:=d2
  rw [hu] at r0
  rw [hv] at r1
  rw [hw] at r2
  push_cast at r0 r1 r2
  have gd:=triple hp po pq qo ap pa simple r0 (by simpa using r1) (by simpa using r2)
  rw [hu,hv,hw,Nat.gcd_mul_left,Nat.gcd_mul_left,gd,mul_one]

end A227864.UpperSimpleGcd

namespace A227864.UpperSimpleGcd

open OMA.S_oeis_a227864

theorem from_residue {p a q : ℕ} (hp:p.Prime) (po:Odd p) (pq:q.Prime) (qo:Odd q)
    (ap:0<a) (pa:a<p) (room:3*q*a*(a+1)≤p^2)
    (x:ZMod q) (van:(a:ZMod q)+p^2*x-a*x^2=0) (simple:(p:ZMod q)^2≠2*a*x) :
    ∃ B:ℕ, p<B ∧ B+2*q≤p^2 ∧ p^2/B=a ∧ p^2/(B+q)=a ∧ p^2/(B+2*q)=a ∧
      (reversal B (p^2)).gcd ((reversal (B+q) (p^2)).gcd (reversal (B+2*q) (p^2)))=q := by
  let _ : Fact q.Prime:=⟨pq⟩
  let v:=p^2/(a+1)
  let i:=(x-(v+1:ℕ)).val
  let B:=v+1+i
  have il : i<q:=ZMod.val_lt _
  have pv : p≤v := (Nat.le_div_iff_mul_le (by omega : 0<a+1)).mpr
    (by nlinarith only [Nat.mul_le_mul_left p (show a+1≤p by omega)])
  have vr : 3*q*a≤v := (Nat.le_div_iff_mul_le (by omega : 0<a+1)).mpr room
  have span {C:ℕ} (lc:v<C) (uc:C≤v+3*q) : C≤p^2 ∧ p^2/C=a := by
    have trunc:=Nat.mul_div_le (p^2) (a+1)
    change (a+1)*v≤p^2 at trunc
    have bottom : C*a≤p^2 := by nlinarith only [Nat.mul_le_mul_right a uc,trunc,vr]
    have rem:=Nat.mod_add_div (p^2) (a+1)
    have cap:=Nat.mod_lt (p^2) (show 0<a+1 by omega)
    change p^2%(a+1)+(a+1)*v=p^2 at rem
    have top : p^2<(a+1)*C := by nlinarith only [rem,cap,Nat.mul_le_mul_left (a+1) (show v+1≤C by omega)]
    refine ⟨(Nat.le_mul_of_pos_right C ap).trans bottom,le_antisymm ?_ ?_⟩
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<C)).mpr top)
    · exact (Nat.le_div_iff_mul_le (by omega : 0<C)).mpr (by simpa [Nat.mul_comm] using bottom)
  have lo : v<B :=by dsimp [B];omega
  have hi : B≤v+q :=by dsimp [B];omega
  obtain ⟨_,l0⟩:=span lo (by omega)
  obtain ⟨_,l1⟩:=span (C:=B+q) (by omega) (by omega)
  obtain ⟨cap,l2⟩:=span (C:=B+2*q) (by omega) (by omega)
  have bx : (B:ZMod q)=x :=by
    dsimp [B,i]; push_cast; simp
  exact ⟨B,by omega,cap,l0,l1,l2,recovered hp po pq qo ap pa (by omega) cap l0 l1 l2
    (by rwa [bx]) (by rwa [bx])⟩

theorem source {p a q : ℕ} (hp:p.Prime) (po:Odd p) (pq:q.Prime) (qo:Odd q)
    (ap:0<a) (aq:a<q) (pa:a<p) (room:3*q*a*(a+1)≤p^2)
    {z:ZMod q} (root:z^2=(p:ZMod q)^4+4*a^2) (nz:z≠0) :
    ∃ B:ℕ, p<B ∧ B+2*q≤p^2 ∧ p^2/B=a ∧ p^2/(B+q)=a ∧ p^2/(B+2*q)=a ∧
      (reversal B (p^2)).gcd ((reversal (B+q) (p^2)).gcd (reversal (B+2*q) (p^2)))=q := by
  let _ : Fact q.Prime:=⟨pq⟩
  have qt : 2<q := by have :=pq.two_le; obtain ⟨i,hi⟩:=qo; omega
  have az : (a:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff a q).not.mpr (Nat.not_dvd_of_pos_of_lt ap aq)
  have tz : (2:ZMod q)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) qt)
  let x:=((p:ZMod q)^2+z)/(2*a)
  have clears : 2*(a:ZMod q)*x=(p:ZMod q)^2+z := by dsimp [x];field_simp
  have van : (a:ZMod q)+p^2*x-a*x^2=0 :=by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero tz tz) az)
    have eq : (2*(a:ZMod q)*x-(p:ZMod q)^2)^2=z^2 := by rw [clears];ring
    linear_combination -eq-root
  have simple : (p:ZMod q)^2≠2*a*x  :=by rw [clears];exact fun h=>nz (by linear_combination -h)
  exact from_residue hp po pq qo ap pa room x van simple

end A227864.UpperSimpleGcd

namespace A227864.HalfPowerPell

open OMA.S_oeis_a227864
open Pell Pell.Solution₁

def pellUnit : Solution₁ 2 := .mk 3 2 (by decide)

theorem fundamental : IsFundamental pellUnit := by
  refine ⟨by decide,by decide,?_⟩
  intro b hb
  change 3≤b.x
  by_contra! lt
  have eq : b.x=2 := by omega
  have h := b.prop
  rw [eq] at h
  omega

private theorem real_increases : StrictMono (fun n : ℕ => (pellUnit^n).x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have px := x_pow_pos (a:=pellUnit) (by decide) n
  have py : 0≤(pellUnit^n).y := by
    cases n with
    | zero => simp
    | succ m => exact (y_pow_succ_pos (a:=pellUnit) (by decide) (by decide) m).le
  rw [pow_succ,x_mul]
  change (pellUnit^n).x < (pellUnit^n).x*3+2*((pellUnit^n).y*2)
  omega

private theorem real_dvd_odd (a : Solution₁ 2) (j : ℕ) : a.x∣(a^(2*j+1)).x := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,pow_two,x_mul,y_mul,hk]
    exact ⟨k*(a*a).x+4*(a^(2*j+1)).y*a.y,by ring⟩

/-- A prime real coordinate of a nontrivial positive Pell solution has dyadic index. -/
theorem prime_square_index {q x : ℕ} (qp : q.Prime) (eq : q^2=2*x^2+1) :
    ∃ j : ℕ, (pellUnit^(2^j)).x=q ∧ (pellUnit^(2^j)).y=x := by
  let point : Solution₁ 2 := .mk q x (by
    have h : (q:ℤ)^2=2*(x:ℤ)^2+1 := by exact_mod_cast eq
    linarith)
  obtain ⟨n,hn⟩ := fundamental.eq_pow_of_nonneg (a:=point) (by change 0 < (q:ℤ); exact_mod_cast qp.pos)
    (by change 0≤(x:ℤ); positivity)
  have hx : (pellUnit^n).x=(q:ℤ) := by rw [←hn]; rfl
  have hy : (pellUnit^n).y=(x:ℤ) := by rw [←hn]; rfl
  have nz : n≠0 := by
    intro zero
    rw [zero,pow_zero,x_one] at hx
    have := qp.two_le
    omega
  obtain ⟨j,m,om,fact⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have val : m=1 := by
    obtain ⟨k,hk⟩ := om
    let a := pellUnit^(2^j)
    have d : a.x ∣ (q:ℤ) := by
      rw [←hx,fact,hk,pow_mul]
      exact real_dvd_odd _ _
    have av : 1<a.x := by
      have h := real_increases (show 0<2^j by positivity)
      simpa [a] using h
    lift a.x to ℕ using (by omega : 0≤a.x) with t ht
    have td : t∣q := by exact_mod_cast d
    have eqv : t=q := (qp.eq_one_or_self_of_dvd t td).resolve_left (by omega)
    by_contra! diff
    have lt : 2^j<n := by
      rw [fact]
      have two : 1 < m := by omega
      simpa using Nat.mul_lt_mul_of_pos_left two (show 0<2^j by positivity)
    have mono := real_increases lt
    change a.x<(pellUnit^n).x at mono
    rw [hx] at mono
    omega
  have same : n=2^j := by simpa [val] using fact
  exact ⟨j,same ▸ hx,same ▸ hy⟩

end A227864.HalfPowerPell

namespace A227864.PellPrimeSource

open OMA.S_oeis_a227864

theorem source {A b : ℕ} (norm:A^2=2*b^2+1) (high:2<b)
    (pp:(4*A*b+1).Prime) (qp:(4*b^2+1).Prime) :
    let p:=4*A*b+1
    let q:=4*b^2+1
    let a:=3*b-2*A
    ∃ C:ℕ, p<C ∧ C+2*q≤p^2 ∧ p^2/C=a ∧ p^2/(C+q)=a ∧ p^2/(C+2*q)=a ∧
      (reversal C (p^2)).gcd ((reversal (C+q) (p^2)).gcd (reversal (C+2*q) (p^2)))=q := by
  intro p q a
  have bl:b<A := by
    by_contra! no
    have h:=Nat.pow_le_pow_left no 2
    omega
  have close:2*A<3*b :=by
    by_contra! no
    have h:=Nat.pow_le_pow_left no 2
    have sq:=Nat.pow_le_pow_left high 2
    nlinarith only [h,sq,norm]
  have ap:0<a :=by dsimp [a];omega
  have ab:a+1≤b :=by dsimp [a];omega
  have bb:=Nat.mul_le_mul_left b (show 1≤b by omega)
  have aq:a<q :=by dsimp [q];nlinarith only [ab,bb,high]
  have bp:b<p :=by
    dsimp [p]
    have h:=Nat.mul_le_mul_left b (show 1≤A by omega)
    nlinarith only [h,Nat.zero_le (A*b)]
  have room:3*q*a*(a+1)≤p^2 :=by
    have prod:=Nat.mul_le_mul (show a≤b by omega) ab
    have left:=Nat.mul_le_mul_left (3*q) prod
    dsimp [p,q] at left ⊢
    have grow:=Nat.mul_le_mul_left (b^2) (show 1≤b^2 from one_le_pow₀ (by omega : 1≤b))
    nlinarith only [left,grow,congrArg (fun k:ℕ => k*(16*b^2)) norm,Nat.zero_le (A*b)]
  let z:=4*(2*b-A)
  have zp:0<z :=by dsimp [z];omega
  have zq:z<q :=by dsimp [z,q];nlinarith only [bb,show 2*b-A≤b by omega]
  have ni:(A:ℤ)^2=2*(b:ℤ)^2+1:=by exact_mod_cast norm
  have first:(p:ℤ)^2+1=2*(q:ℤ)^2+8*(A:ℤ)*b :=by
    dsimp [p,q];linear_combination 16*(b:ℤ)^2*ni
  have second:(8*(A:ℤ)*b-1)^2+4*(a:ℤ)^2-(z:ℤ)^2=(q:ℤ)*(32*(b:ℤ)^2+1) :=by
    dsimp [a,z,q]
    push_cast [show 2*A≤3*b by omega,show A≤2*b by omega]
    linear_combination 64*(b:ℤ)^2*ni
  have f:=congrArg (fun k:ℤ=>(k:ZMod q)) first
  have s:=congrArg (fun k:ℤ=>(k:ZMod q)) second
  push_cast at f s
  simp only [ZMod.natCast_self,zero_pow (by decide : 2≠0),mul_zero,zero_add,zero_mul] at f s
  have pv:(p:ZMod q)^2=8*(A:ZMod q)*b-1:=by linear_combination f
  have actual:(z:ZMod q)^2=(p:ZMod q)^4+4*a^2:=by rw [show (p:ZMod q)^4=(p^2)^2 by ring,pv];linear_combination -s
  exact UpperSimpleGcd.source pp (show Odd p from ⟨2*A*b,by dsimp [p];ring⟩)
    qp (show Odd q from ⟨2*b^2,by dsimp [q];ring⟩) ap aq (by omega) room actual
    ((ZMod.natCast_eq_zero_iff z q).not.mpr (Nat.not_dvd_of_pos_of_lt zp zq))

end A227864.PellPrimeSource

namespace A227864.PellPrimeSource

open HalfPowerPell OMA.S_oeis_a227864 Pell Pell.Solution₁

theorem at_square {p q x : ℕ} (big:2000<p) (pp:p.Prime) (root:p=2*x+1)
    (qp:q.Prime) (sq:q^2=2*x^2+1) :
    ∃ a C:ℕ, p<C ∧ C+2*q≤p^2 ∧ p^2/C=a ∧ p^2/(C+q)=a ∧ p^2/(C+2*q)=a ∧
      (reversal C (p^2)).gcd ((reversal (C+q) (p^2)).gcd (reversal (C+2*q) (p^2)))=q := by
  obtain ⟨j,real,imag⟩:=prime_square_index qp sq
  have nonzero:j≠0:=by
    rintro rfl
    have y : (pellUnit^(2^0)).y=2 := by decide
    omega
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero nonzero
  let t:=pellUnit^(2^k)
  let A:=t.x.toNat
  let b:=t.y.toNat
  have ax : (A:ℤ)=t.x := Int.toNat_of_nonneg (x_pow_pos (a:=pellUnit) (by decide) _).le
  have bx : (b:ℤ)=t.y := by
    apply Int.toNat_of_nonneg
    obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^k≠0)
    dsimp [t];rw [hm];exact (y_pow_succ_pos (a:=pellUnit) (by decide) (by decide) m).le
  have norm : (A:ℤ)^2=2*(b:ℤ)^2+1 :=by rw [ax,bx];linear_combination t.prop
  have db : pellUnit^(2^(k+1))=t*t :=by dsimp [t]; rw [pow_succ 2,pow_mul,pow_two]
  rw [db,x_mul] at real
  rw [db,y_mul] at imag
  have qf : q=4*b^2+1 :=by
    have h : (q:ℤ)=4*(b:ℤ)^2+1 :=by rw [←ax,←bx] at real;linear_combination norm-real
    exact_mod_cast h
  have pf : p=4*A*b+1 :=by
    have h : (p:ℤ)=4*(A:ℤ)*b+1 :=by rw [root,ax,bx];push_cast;linear_combination -2*imag
    exact_mod_cast h
  have nn : A^2=2*b^2+1 :=by exact_mod_cast norm
  have hi : 2<b :=by
    by_contra! small
    have s:=Nat.pow_le_pow_left small 2
    have u : A≤3 :=by nlinarith only [nn,s,sq_nonneg ((A:ℤ)-3)]
    have m:=Nat.mul_le_mul u small
    nlinarith only [pf,m,big]
  obtain ⟨C,sol⟩:=source nn hi (pf ▸ pp) (qf ▸ qp)
  exact ⟨3*b-2*A,C,by simpa only [pf,qf] using sol⟩

end A227864.PellPrimeSource

namespace A227864.HalfRow

def half (x : ℕ) := 2*x^2+1

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

def intact (p H : ℕ) : Prop := ∀ C:ℕ, p<C → C≤p^2 →
    H.gcd (reversal C (p^2))=1 ∨ H∣reversal C (p^2)

theorem exposed {p H r C : ℕ} (rp:1<r) (small:r<H) (factor:r∣H)
    (lo:p<C) (hi:C+2*r≤p^2)
    (gcd:(reversal C (p^2)).gcd ((reversal (C+r) (p^2)).gcd (reversal (C+2*r) (p^2)))=r) :
    ¬intact p H :=by
  intro all
  have d:r∣(reversal C (p^2)).gcd ((reversal (C+r) (p^2)).gcd (reversal (C+2*r) (p^2))):=by rw [gcd]
  have e:=d.trans (Nat.gcd_dvd_right ..)
  have get {B:ℕ} (bl:p<B) (bh:B≤p^2) (hit:r∣reversal B (p^2)) : H∣reversal B (p^2) :=by
    rcases all B bl bh with unit|full
    · have both:=Nat.dvd_gcd factor hit
      rw [unit] at both
      exact ((by omega : r≠1) (Nat.dvd_one.mp both)).elim
    · exact full
  have div:H∣r:=gcd ▸ Nat.dvd_gcd (get lo (by omega) (d.trans (Nat.gcd_dvd_left ..)))
    (Nat.dvd_gcd (get (by omega) (by omega) (e.trans (Nat.gcd_dvd_left ..)))
      (get (by omega) hi (e.trans (Nat.gcd_dvd_right ..))))
  have :=Nat.le_of_dvd (by omega : 0<r) div
  omega

theorem small_source {p x r : ℕ} (big:2000<p) (pp:p.Prime) (form:p=2*x+1)
    (pr:r.Prime) (factor:r∣half x) (size:r^3≤half x) : ¬intact p (half x) :=by
  let H:=half x
  have hp:0<p:=pp.pos
  have oddp:=pp.odd_iff.mpr (by omega)
  have cap : 2*H≤p^2 :=by dsimp [H,half];rw [form];nlinarith only [big,form]
  have rh:r<H:=by
    have high:=Nat.mul_le_mul (show 2≤r from pr.two_le) (show 2≤r from pr.two_le)
    have grow:=Nat.mul_le_mul_right r high
    change r^3≤H at size
    nlinarith only [grow,size,pr.two_le]
  have ro:Odd r:=by
    apply pr.odd_iff.mpr
    by_contra! small
    have eq:r=2:=by have :=pr.two_le;omega
    subst r
    dsimp [half] at factor;omega
  have rlt:r<p:=by
    by_contra! no
    have b:=Nat.pow_le_pow_left no 2
    have c:=Nat.pow_le_pow_right pr.pos (by decide : 2≤3)
    change r^3≤H at size
    nlinarith only [b,c,size,cap,pr.two_le]
  by_cases eq:r=3
  · subst r
    have nz:(p:ZMod 3)≠0:=by
      intro zero
      have hd:=(ZMod.natCast_eq_zero_iff p 3).mp zero
      have same:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hd
      omega
    have room : 3*3*3*(3+1)≤p^2 :=by have t:=Nat.mul_le_mul_left p (show 2000≤p by omega);nlinarith
    obtain ⟨C,bl,bh,_,_,_,cert⟩:=UpperSimpleGcd.from_residue pp oddp Nat.prime_three ro
      (by decide : 0<3) (by omega : 3<p) room 0 (by simp;decide) (by simpa using pow_ne_zero 2 nz)
    exact exposed (by decide) rh factor bl bh cert
  · let a:=(r-3)/2
    have ar:2*a+3=r :=by dsimp [a]; obtain ⟨k,hk⟩:=ro;have :=pr.two_le;omega
    have ar2 : a+1≤r :=by omega
    have a0:0<a:=by have :=pr.two_le;omega
    have twice:2*(a+1)≤r :=by omega
    have room : 3*r*a*(a+1)≤p^2 :=by
      have mul:=Nat.mul_le_mul (show 2*a≤r by omega) twice
      have bound:=Nat.mul_le_mul_left r mul
      change r^3≤H at size
      nlinarith only [bound,size,cap,Nat.zero_le (r*a*(a+1))]
    let _ : Fact r.Prime:=⟨pr⟩
    have hn:=(ZMod.natCast_eq_zero_iff _ r).mpr factor
    dsimp [half] at hn
    push_cast at hn
    have aa:=congrArg (fun k:ℕ=>(k:ZMod r)) ar
    push_cast at aa
    rw [ZMod.natCast_self] at aa
    let z:ZMod r:=2-2*x
    have pv : (p:ZMod r)^2=4*x-1 :=by rw [form];push_cast;linear_combination 2*hn
    have disc:z^2=(p:ZMod r)^4+4*a^2 :=by
      rw [show (p:ZMod r)^4=(p^2)^2 by ring,pv]
      dsimp [z]
      linear_combination -(2*(a:ZMod r)-3)*aa-6*hn
    have zn:z≠0 :=by
      intro zero
      have two:(2:ZMod r)≠0:=by
        exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).not.mpr
          (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<r))
      have xx : (x:ZMod r)=1 :=by
        apply mul_left_cancel₀ two
        dsimp [z] at zero;linear_combination -zero
      rw [xx] at hn
      have three : (3:ZMod r)=0:=by linear_combination hn
      have dd:=(ZMod.natCast_eq_zero_iff 3 r).mp three
      exact eq ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp dd)
    obtain ⟨C,bl,bh,_,_,_,cert⟩:=UpperSimpleGcd.source pp oddp pr ro a0 (by omega)
      (by omega) room disc zn
    exact exposed pr.one_lt rh factor bl bh cert

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

theorem two_factors_or_small {H:ℕ} (high:1<H) (fail:¬H.Prime) :
    (∃ r:ℕ, r.Prime ∧ r∣H ∧ r^3≤H) ∨ ∃ r s:ℕ, r.Prime ∧ s.Prime ∧ H=r*s :=by
  let r:=H.minFac
  let s:=H/r
  have pr:r.Prime:=Nat.minFac_prime (by omega)
  have rd:r∣H:=Nat.minFac_dvd H
  have form:r*s=H:=Nat.mul_div_cancel' rd
  have sz:r≤ s:=Nat.minFac_le_div (by omega) fail
  by_cases ps:s.Prime
  · exact Or.inr ⟨r,s,pr,ps,form.symm⟩
  · have sp:0<s:=by have :=pr.two_le;omega
    have dv:s.minFac∣H:=(Nat.minFac_dvd s).trans (form ▸ dvd_mul_left s r)
    have t0 : 2≤ s.minFac:=(Nat.minFac_prime (by have :=pr.two_le;omega : s≠1)).two_le
    have rs:r≤ s.minFac:=Nat.minFac_le_of_dvd t0 dv
    have rr: r^2≤ s :=(Nat.pow_le_pow_left rs 2).trans (Nat.minFac_sq_le_self sp ps)
    exact Or.inl ⟨r,pr,rd,by nlinarith only [Nat.mul_le_mul_left r rr,form]⟩

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

theorem split_semiprime {p x r s : ℕ} (big : 2000 < p) (form : p = 2*x+1)
    (pr : r.Prime) (ps : s.Prime) (ne : r ≠ s) (prod : half x = r*s)
    (split : IsSquare ((p : ZMod r)^4 + 4)) : ¬intact p (half x) := by
  let _ : Fact r.Prime := ⟨pr⟩
  let _ : Fact s.Prime := ⟨ps⟩
  have rd : r ∣ half x := prod ▸ dvd_mul_right r s
  have sd : s ∣ half x := prod ▸ dvd_mul_left s r
  have odd : r ≠ 2 := by rintro rfl; unfold half at rd; omega
  have two : (2 : ZMod r) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := pr.two_le; omega : 2 < r))
  obtain ⟨z, hz⟩ := split
  let v : ZMod r := ((p : ZMod r)^2 + z)/2
  have zero : ((p : ZMod r)^2-v)*v+1 = 0 := by
    dsimp [v]
    field_simp
    linear_combination hz
  have cop := (Nat.coprime_primes pr ps).mpr ne
  let w := Nat.chineseRemainder cop v.val 0
  let k := w.val
  have kr : (k : ZMod r) = v := by
    simpa using (ZMod.natCast_eq_natCast_iff k v.val r).mpr w.property.1
  have ks : (k : ZMod s) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff k 0 s).mpr w.property.2
  have bound : k < half x := prod ▸ Nat.chineseRemainder_lt_mul cop v.val 0 pr.ne_zero ps.ne_zero
  have cap : 2 * half x + p ≤ p^2 := by
    rw [form]; unfold half; nlinarith only [big, form]
  let B := p^2-k
  have kb : k ≤ p^2 := by omega
  have lo : p < B := by dsimp [B]; omega
  have hi : B ≤ p^2 := Nat.sub_le .. 
  have digits := reverse_partition (x := B) (y := k) (by omega) (by dsimp [B]; omega)
  rw [show B+k=p^2 from Nat.sub_add_cancel kb] at digits
  have hit : r ∣ reversal B (p^2) := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [digits]; dsimp [B]; push_cast [Nat.cast_sub kb]; rwa [kr]
  have miss : ¬s ∣ reversal B (p^2) := by
    intro h
    have hn := (ZMod.natCast_eq_zero_iff _ s).mpr h
    rw [digits] at hn; push_cast at hn; simp [ks] at hn
  intro all
  rcases all B lo hi with unit | full
  · have both := Nat.dvd_gcd rd hit
    rw [unit] at both
    exact pr.ne_one (Nat.dvd_one.mp both)
  · exact miss (sd.trans full)

end A227864.HalfRow

namespace A227864.HalfRow

open OMA.S_oeis_a227864

theorem upper_obstruction {p x : ℕ} (big : 2000 < p) (pp : p.Prime) (form : p=2*x+1)
    (fail : ¬(half x).Prime) :
    (∃ B : ℕ, p<B ∧ B≤p^2 ∧ 1<(half x).gcd (reversal B (p^2)) ∧
      (half x).gcd (reversal B (p^2))<half x) ∨
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ half x=r*s ∧ half x<r^3 ∧ half x<s^3 ∧
      ¬IsSquare ((p:ZMod r)^4+4) ∧ ¬IsSquare ((p:ZMod s)^4+4) := by
  classical
  by_cases hit : ∃ B : ℕ, p<B ∧ B≤p^2 ∧ 1<(half x).gcd (reversal B (p^2)) ∧
    (half x).gcd (reversal B (p^2))<half x
  · exact Or.inl hit
  right
  have large : 1 < half x := by
    unfold half; nlinarith only [Nat.pow_le_pow_left (show 1≤x by omega) 2]
  have all : intact p (half x) := by
    intro B lo hi
    let U := reversal B (p^2)
    have pos := Nat.gcd_pos_of_pos_left U (show 0 < half x by omega)
    by_cases one : (half x).gcd U = 1
    · exact Or.inl one
    right
    have bound := Nat.gcd_le_left U (show 0 < half x by omega)
    have eq : (half x).gcd U = half x := by
      by_contra h
      exact hit ⟨B,lo,hi,by change 1<(half x).gcd U; omega,by change (half x).gcd U<half x; omega⟩
    exact eq ▸ Nat.gcd_dvd_right (half x) U
  have large_cube {r : ℕ} (pr : r.Prime) (rd : r ∣ half x) : half x < r^3 := by
    by_contra! small
    exact small_source big pp form pr rd small all
  rcases two_factors_or_small large fail with ⟨r,pr,rd,small⟩ | ⟨r,s,pr,ps,prod⟩
  · exact (Nat.not_le_of_gt (large_cube pr rd) small).elim
  have rd : r ∣ half x := prod ▸ dvd_mul_right r s
  have sd : s ∣ half x := prod ▸ dvd_mul_left s r
  have ne : r ≠ s := by
    rintro rfl
    have sq : r^2 = 2*x^2+1 := by simpa [half,pow_two] using prod.symm
    obtain ⟨_,C,lo,cap,_,_,_,cert⟩ := PellPrimeSource.at_square big pp form pr sq
    have less : r < half x := by
      rw [prod]; simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt pr.pos
    exact exposed pr.one_lt less rd lo cap cert all
  exact ⟨r,s,pr,ps,ne,prod,large_cube pr rd,large_cube ps sd,
    fun q => split_semiprime big form pr ps ne prod q all,
    fun q => split_semiprime big form ps pr ne.symm (prod.trans (Nat.mul_comm ..)) q all⟩

end A227864.HalfRow

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R2.H1 := by
  intro x
  dsimp only
  intro big prime composite
  exact A227864.HalfRow.upper_obstruction big prime rfl composite
