import OMAReductions.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree partitions the 1,005-module (~6.95 MB stripped)
proof of the Extended Riemann Hypothesis into 15 reductions and 16 leaf proofs,
each <= 460 KB. All `scl`, `pulse_bound`, and `generic_point` calls were replaced
with direct pure Mathlib proofs, and all disallowed `set_option`, `attribute`,
`notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
public def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
public def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z
section
variable {k l : ℤ} {x y : ℝ}
theorem Below.mono (h : Below k x) (e : k ≤ l) : Below l x :=
  le_trans h (zpow_le_zpow_right₀ (by norm_num) e)
theorem Below.zero (k) : Below k 0 := by unfold Below; rw [abs_zero]; exact zpow_nonneg (by norm_num) _
theorem Below.pow (k) : Below k ((2:ℝ)^k) :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le
theorem Below.int {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below, zpow_natCast]
  exact_mod_cast h
theorem Below.neg (h : Below k x) : Below k (-x) := by rwa [Below,abs_neg]
theorem Below.add (h : Below k x) (j : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add h j)
theorem Below.sub (h : Below k x) (j : Below k y) : Below (k+1) (x-y) := h.add j.neg
theorem Below.mul (h : Below k x) (j : Below l y) : Below (k+l) (x*y) := by
  rw [Below, abs_mul, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul h j (abs_nonneg _) (zpow_nonneg (by norm_num) _)
theorem Below.sum {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, Below k (f i)) {n : ℕ} (hc : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast]
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℝ)^k) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)
theorem Above.zero (k) : Above k 0 := ⟨0, by simp⟩
theorem Above.pow (k) : Above k ((2:ℝ)^k) := ⟨1, by simp⟩
theorem Above.int (z : ℤ) : Above 0 z := ⟨z, by simp⟩
theorem Above.mono (h : Above k x) (e : l ≤ k) : Above l x := by
  obtain ⟨z,rfl⟩ := h
  let n := (k-l).toNat
  refine ⟨2^n*z, ?_⟩
  conv => lhs; rw [show k = l + n by omega]
  simp [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]
theorem Above.add (h : Above k x) (j : Above k y) : Above k (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a+b, by rw [Int.cast_add,mul_add]⟩
theorem Above.sub (h : Above k x) (j : Above k y) : Above k (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a-b, by rw [Int.cast_sub,mul_sub]⟩
theorem Above.mul (h : Above k x) (j : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a*b, by rw [Int.cast_mul, mul_mul_mul_comm,
    zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]⟩
theorem Above.sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Above k (f i)) :
    Above k (∑ i, f i) := by
  choose z e using h
  exact ⟨∑ i, z i, by simp [e,Finset.mul_sum]⟩
theorem strip (h : Above k x) {n : ℕ} (b : Below (k+n) x) :
    ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : 0 < (2:ℝ)^k := zpow_pos (by norm_num) _
  rw [Below, abs_mul, abs_of_pos p, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num),
    zpow_natCast] at b
  exact_mod_cast le_of_mul_le_mul_left b p
end
public def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)
namespace Almost
variable {m n : ℕ} {x y : ℝ}
theorem refl (m x) : Almost m x x :=
  ⟨0, Above.zero _, by rw [sub_self, sub_zero]; exact Below.zero _⟩
theorem mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a.mono (by omega),b.mono (by omega)⟩
theorem trans {z} (h : Almost (m+1) x y) (j : Almost (m+1) y z) :
    Almost m x z := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := j
  refine ⟨u+v,(a.add c).mono (by omega),?_⟩
  rw [show x-z-(u+v) = (x-y-u)+(y-z-v) by ring]
  exact (b.add d).mono (by omega)
theorem scale (h : Almost m x y) {z : ℝ} {k : ℕ}
    (a : Above (-(k:ℤ)) z) (b : Below k z) (e : k+n ≤ m) :
    Almost n (z*x) (z*y) := by
  obtain ⟨u,c,d⟩ := h
  refine ⟨z*u,(a.mul c).mono (by omega),?_⟩
  rw [← mul_sub, ← mul_sub]
  exact (b.mul d).mono (by omega)
theorem sum {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, Almost m (f i) (g i))
    {k : ℕ} (hc : Fintype.card I ≤ 2^k) (e : k+n ≤ m) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z a b using h
  refine ⟨∑ i, z i, (Above.sum a).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Below.sum b hc).mono (by omega)
end Almost
open Filter
theorem tendsto_div_const (D : ℕ) (hD : 0 < D) :
    Tendsto (fun w : ℕ => w/D) atTop atTop :=
  tendsto_atTop.2 fun n =>
    (eventually_ge_atTop (n*D)).mono (fun _ h => (Nat.le_div_iff_mul_le hD).mpr h)
theorem eventually_exp (a b D : ℕ) (hD : 0 < D) :
    ∀ᶠ w : ℕ in atTop, a*w+b ≤ 2^(w/D) := by
  let d := D*2
  have hd : 0 < d := Nat.mul_pos hD (by decide)
  filter_upwards [(tendsto_div_const d hd).eventually
    (eventually_ge_atTop (a*d+b))] with w h
  let n := w/d
  change a*d+b ≤ n at h
  have hw : w ≤ d*(n+1) := by
    rw [mul_comm,add_mul,one_mul]
    exact (Nat.lt_div_mul_add hd).le
  calc
    a*w+b ≤ a*(d*(n+1))+b*(n+1) :=
      add_le_add (Nat.mul_le_mul_left _ hw) (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ 2^n * 2^n := by
      rw [← mul_assoc, ← add_mul]
      exact Nat.mul_le_mul (h.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
    _ ≤ _ := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by decide) ?_
      have : n = w/D/2 := (Nat.div_div_eq_div_mul ..).symm
      omega
theorem div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) :
    w ≤ (2*D)*(w/D) := by
  rw [mul_assoc,mul_comm D]
  have h : D ≤ w/D*D := Nat.le_mul_of_pos_left _ (Nat.div_pos hw hD)
  have := Nat.lt_div_mul_add (a := w) hD
  omega
namespace Polygon
open Crossing
variable {N w s k C B : ℕ}
public def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)
variable {P : Polygon N w s}
theorem Approx.of_thin {n d : ℕ} (h : Thin P.eval (100*w) (List.ofFn id))
    (hP : P.Small C) (hd : 2*C*w+1 ≤ 2^d) :
    P.Approx n d := by
  obtain ⟨t,ht,_,eq⟩ := h.expand 0 _ hP.eval_bound
  simp only [zpow_zero,one_mul] at eq
  exact ⟨_, inferInstance, t, by simpa, fun i => (ht i).mono (by omega),
    fun x => by rw [← eq]; exact Almost.refl ..⟩
theorem Approx.combine {n m d d₁ d₂ r cap : ℕ}
    (e : Fin r → ℤ) (he : ∀ i, |e i| ≤ cap)
    (Q : Fin r → Polygon N w s) (ha : ∀ i, (Q i).Approx m d₂)
    (hp : ∀ x, Almost (n+1) (P.eval x)
      (∑ i, (2:ℝ)^(e i) * ((Q i).eval x : ℝ)))
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d) (hm : cap + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose I fin t hc ht ha using ha
  let u (p : Sigma I) : Piece s :=
    { t p.1 p.2 with e := e p.1 + (t p.1 p.2).e }
  refine ⟨_, inferInstance, u, ?_, fun p => ht p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · apply (hp x).trans
    rw [Fintype.sum_sigma]
    refine Almost.sum (fun i => ?_) (k := d₁) (by simpa) le_rfl
    have eq (j) : (u ⟨i,j⟩).term x = (2:ℝ)^(e i) * (t i j).term x := by
      change (2:ℝ)^(e i + (t i j).e) * ((t i j).eval _ : ℝ) = _
      rw [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]
      rfl
    simp only [eq, ← Finset.mul_sum]
    have hb := abs_le.mp (he i)
    exact (ha i x).scale ((Above.pow _).mono hb.1) ((Below.pow _).mono hb.2) hm
theorem Spot.approx (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + k ≤ P.energy → Q.Approx m d₂)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ he eq using fun i => spot.child (t i) hk hP (ht i)
  refine Approx.combine (fun i => (t i).e) (fun i => (ht i).1) Q
    (fun i => ih _ (hQ i) (he i)) ?_ hr hd hm
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp
private theorem depth_lemma (cross : CrossingRule) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C A D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        P.Approx (A*w) (w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A D hD
    let R := (C+C+A+1) * (2*J)
    obtain ⟨B,hcross⟩ := cross R (D*2) (by omega)
    have hchild := ih (C+4*B+4) (B+A+2) (D*2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop J, eventually_exp (2*C+100) 2 D hD] with w hw child ge grows
    intro s hs hsN P hP hen
    let k := w/J
    have hk : k ≤ w := Nat.div_le_self ..
    have hwpos : 0 < w := hJ.trans_le ge
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le ..)
      rw [add_mul] at grows
      have gd : w/D ≤ w := Nat.div_le_self ..
      have save := grows.trans (Nat.pow_le_pow_right (by decide)
        (show w/D ≤ 35*w by omega))
      exact Approx.of_thin (hP.thin hkN hs hsN save plan) hP (by omega)
    obtain ⟨S⟩ := spot plan
    obtain ⟨r,t,hr,ht,test⟩ := hw
    have kd : k/(D*2) ≤ w/(D*2) := Nat.div_le_div_right hk
    refine S.approx hP hk (prec := R*k) (m := (B+A+2)*w) (d₂ := w/(D*2))
      t ht ?_ ?_ hr ?_ ?_ ?_
    · intro z
      obtain ⟨v,hv⟩ := test (S.a z) (S.b z) (S.c z) (S.d z)
      refine ⟨(2:ℝ)^((R*k : ℕ) : ℤ) * v, ⟨v,rfl⟩, ?_⟩
      rw [Below,zpow_neg,zpow_natCast,Spot.test]
      push_cast
      exact hv
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k/(D*2)+_ ≤ _
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega
    · calc
        _ ≤ (C+C+A+1)*w := by rw [add_mul,add_mul,add_mul]; omega
        _ ≤ R*k := by
          rw [show R*k = (C+C+A+1)*(2*J*k) from mul_assoc ..]
          exact Nat.mul_le_mul_left _ (div_lower w J hJ ge)
    · change _ + (k/(D*2) + _) ≤ _
      rw [add_mul,add_mul]
      have := Nat.mul_le_mul_left B hk
      have := (Nat.div_le_self k (D*2)).trans hk
      omega
theorem straighten (cross : CrossingRule) (N C A : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let J := N*N+1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N*N) * (32 * (N*N))
  filter_upwards [depth_lemma cross N J hJ (Nat.le_succ _) (cap*(2*J)+1)
    C A 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap*(2*J)+1) * (w/J) := calc
    _ ≤ (N*N) * (32*w*(N*N)) := energy_le P.web hP.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J) * (w/J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he
end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch
theorem clip {I : Type} [Fintype I]
    (x : ℤ) (e : I → ℤ) (f : I → ℝ) {b w : ℕ}
    (hx : |x| ≤ 2^b) (ha : ∀ i, Above (e i) (f i)) (hb : ∀ i, Below (e i+b) (f i))
    (hc : Fintype.card I ≤ 2^w)
    (l h m : ℕ) (hm : b+w+2 ≤ m)
    (approx : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x : ℝ) =
        (∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i) +
        ((2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z) := by
  let mid := ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i
  let low (i) := if e i < -(l:ℤ) then f i else 0
  let high (i) := if (h:ℤ) < e i then f i else 0
  have sum_eq : ∑ i, f i = mid + (∑ i, low i) + ∑ i, high i := by
    have eq : mid = ∑ i, if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0 :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun i hi => if_neg (fun z => hi ⟨⟨_,z⟩,rfl⟩))
        (fun i => (if_pos i.property).symm)
    rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold low high
    split_ifs <;> first | omega | simp
  have ma : Above (-(l:ℤ)) mid := Above.sum (fun i => (ha i).mono i.property.1)
  have mb : Below ((w:ℤ)+((h:ℤ)+b)) mid :=
    Below.sum (fun (i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}) => (hb i).mono (add_le_add i.property.2 le_rfl))
      ((Fintype.card_subtype_le _).trans hc)
  rw [sum_eq] at approx
  obtain ⟨u,ua,ub⟩ := approx
  let hi := u + ∑ i, high i
  let lo := (x:ℝ) - mid - hi
  have hia : Above (h:ℤ) hi := (ua.mono (by omega)).add (Above.sum (fun i => by
    unfold high
    split
    · exact (ha i).mono (by omega)
    · exact Above.zero _))
  have loa : Above (-(l:ℤ)) lo :=
    (((Above.int x).mono (by omega)).sub ma).sub (hia.mono (by omega))
  have lob : Below ((w:ℤ)+(-(l:ℤ)+b)+1) lo := by
    rw [show lo = ((x:ℝ)-(mid + (∑ i, low i) + ∑ i, high i)-u) + ∑ i, low i
        by unfold lo hi; ring]
    refine Below.add (ub.mono (by omega)) (Below.sum (fun i => ?_) hc)
    unfold low
    split
    · exact (hb i).mono (by omega)
    · exact Below.zero _
  have hib : Below ((w:ℤ)+((h:ℤ)+b)+1+1) hi := by
    rw [show hi = ((x:ℝ)-mid)-lo by unfold lo; ring]
    exact (((Below.int hx).mono (by omega)).sub mb).sub (lob.mono (by omega))
  obtain ⟨y,by',ey⟩ := strip (n := m) loa (lob.mono (by omega))
  obtain ⟨z,bz,ez⟩ := strip (n := m) hia (hib.mono (by omega))
  refine ⟨y,z,by',bz,?_⟩
  change _ = mid + _
  rw [← ey, ← ez]
  unfold lo
  ring
variable {K M L H w s : ℕ}
theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := (thin_wide τ hs).expand e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ?_,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, (tw i).mono widen, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, add_mul, neg_mul]
    intro h₁ h₂
    exfalso
    omega
theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx ((L+H)*w) w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  rw [add_mul] at ha
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i)).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  choose y z hy hz dec using fun x =>
    clip (P.eval x) (fun i => (t i).e) (fun i => (t i).term x) (hx x)
      (fun i => ⟨_,rfl⟩) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm (eq x)
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds ..
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, (ht i).mono ?_, fun _ _ => ht i⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H M)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)
public def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)
open Classical in
public def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }
theorem mask_small (v : V) {d : ℕ} (h : (r v).Small d) :
    (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  · simp
theorem mask_id (h : ∀ v, (r v).Small w) :
    mask w r leg = r := by
  have key (v a) : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p, (h v).snd a p⟩
  funext v
  simp [mask,key]
public def Legal (x : Fin s → ℕ × ℕ) : Prop := ∀ i, Fits w (x i)
theorem to_bdy (x : Fin s → ℕ × ℕ) (hx : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(hx i).1⟩, ⟨_,(hx i).2⟩), rfl⟩
open Classical in
theorem partition_mask [Finite V] (G : Map V) (x : Fin s → ℕ × ℕ) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  change (∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r a)
    then ∏ᶠ v, (mask w r leg v).wt (a v)
    else 0) = _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  by_cases hx : Legal w x
  · rw [if_pos hx, Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    split
    next ha =>
      refine Finset.prod_congr rfl (fun v _ => if_pos ?_)
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi, ha.leg]
      exact hx i
    next => rfl
  · rw [if_neg hx]
    obtain ⟨i,hi⟩ := not_forall.mp hx
    apply Finset.sum_eq_zero
    intro a _
    split
    next ha =>
      refine Finset.prod_eq_zero (Finset.mem_univ (leg i).1) (if_neg ?_)
      intro h
      apply hi
      rw [← ha.leg]
      exact h (leg i).2 ⟨i,rfl⟩
    next => rfl
public def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }
theorem Piece.Bounds.masked {t : Piece s} (h : t.Bounds K M L H w) :
    (t.masked w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ _ (h.wide v),
   fun a b v => mask_small _ _ _ _ (h.narrow a b v)⟩
end mask
end Patch
open Patch Filter
theorem CrossingImpliesPatch.assemblyStep : CrossingImpliesPatch := by
  classical
  intro cross K
  let M := 12000*K + 3
  refine ⟨M, by omega, fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (4*K) K (L+H), eventually_ge_atTop 1,
    eventually_exp (2*M) 2 1 (by decide)] with w straighten hw grow
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => (u (σ i)).masked w, hc.trans ?_, fun i => (hu _).masked w, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [Expands]
    conv => lhs; rw [← mask_id w r leg hr]
    simp only [Piece.masked, Piece.eval, partition_mask]
    by_cases hx : Legal w x
    · simp only [if_pos hx]
      obtain ⟨y,rfl⟩ := to_bdy w x hx
      rw [← pe, eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    · simp [hx]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public noncomputable def peak : ℕ :=
  Classical.choose (⟨10 ^ 1000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 1000)
public noncomputable def gap : ℕ :=
  Classical.choose (⟨10 ^ 900, rfl⟩ : ∃ x : ℕ, x = 10 ^ 900)
public noncomputable def horizon : ℕ :=
  Classical.choose (⟨10 ^ 5000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 5000)
theorem peak_eq : peak = 10 ^ 1000 :=
  Classical.choose_spec (⟨10 ^ 1000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 1000)
theorem gap_eq : gap = 10 ^ 900 :=
  Classical.choose_spec (⟨10 ^ 900, rfl⟩ : ∃ x : ℕ, x = 10 ^ 900)
theorem horizon_eq : horizon = 10 ^ 5000 :=
  Classical.choose_spec (⟨10 ^ 5000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 5000)
theorem ten_pow_le {a b : ℕ} (h : a ≤ b) : (10 : ℕ) ^ a ≤ 10 ^ b :=
  Nat.pow_le_pow_right (by decide) h
theorem ten_pow_lt {a b : ℕ} (h : a < b) : (10 : ℕ) ^ a < 10 ^ b :=
  Nat.pow_lt_pow_right (by decide) h
theorem ten_pow_pos (a : ℕ) : 0 < (10 : ℕ) ^ a :=
  Nat.pow_pos (by decide)
theorem mul_ten_pow_le {c a b : ℕ} (hab : a ≤ b) (hc : c ≤ 10 ^ (b - a)) :
    c * 10 ^ a ≤ 10 ^ b := by
  calc
    c * 10 ^ a ≤ 10 ^ (b - a) * 10 ^ a := Nat.mul_le_mul_right _ hc
    _ = 10 ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
theorem add_ten_pow_le {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (10 : ℕ) ^ a + 10 ^ b ≤ 10 ^ c := by
  have h2 : 2 * 10 ^ (c - 1) ≤ 10 ^ c := by
    calc
      2 * 10 ^ (c - 1) ≤ 10 * 10 ^ (c - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ c := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1 := ten_pow_le (show a ≤ c - 1 by omega)
  have h3 := ten_pow_le (show b ≤ c - 1 by omega)
  omega
theorem div_ten_pow_le {a b c : ℕ} (h : a ≤ b + c) :
    (10 : ℕ) ^ a / 10 ^ b ≤ 10 ^ c :=
  Nat.div_le_of_le_mul (by rw [← pow_add]; exact ten_pow_le h)
theorem ten_pow_le_div {a b c : ℕ} (h : b + c ≤ a) :
    (10 : ℕ) ^ c ≤ 10 ^ a / 10 ^ b :=
  (Nat.le_div_iff_mul_le (ten_pow_pos b)).mpr (by rw [← pow_add, add_comm]; exact ten_pow_le h)
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b
theorem peak_pos : 0 < peak := peak_eq ▸ ten_pow_pos _
theorem gap_pos : 0 < gap := gap_eq ▸ ten_pow_pos _
theorem horizon_pos : 0 < horizon := horizon_eq ▸ ten_pow_pos _
theorem gap_le_peak : gap ≤ peak := by
  rw [gap_eq, peak_eq]; exact ten_pow_le (by decide)
theorem peak_le_horizon : peak ≤ horizon := by
  rw [peak_eq, horizon_eq]; exact ten_pow_le (by decide)
theorem ten_pow_le_peak {a : ℕ} (h : a ≤ 1000) : 10 ^ a ≤ peak := by
  rw [peak_eq]; exact ten_pow_le h
theorem ten_pow_le_gap {a : ℕ} (h : a ≤ 900) : 10 ^ a ≤ gap := by
  rw [gap_eq]; exact ten_pow_le h
theorem ten_pow_le_horizon {a : ℕ} (h : a ≤ 5000) : 10 ^ a ≤ horizon := by
  rw [horizon_eq]; exact ten_pow_le h
public structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1
namespace Scale
variable (s : Scale)
public noncomputable abbrev n := s.B peak
public abbrev L := s.B 1000000
public def N := 2 ^ s.L
public abbrev pid := Fin s.L → Bool
public abbrev Input := s.pid → Bool
public abbrev D := s.N ^ 2
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]
theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large
theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large
theorem two_le_T : 2 ≤ s.T := by
  have h : 2 ≤ horizon := by rw [horizon_eq]; exact (by decide : 2 ≤ 10 ^ 1) |>.trans (ten_pow_le (by decide))
  exact h.trans s.horizon_lt_T.le
theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]
theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]
theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)
theorem two_le_B {i : ℕ} (hi : 1 ≤ i) : 2 ≤ s.B i := by
  have h : 2 ^ 1 ≤ 2 ^ (i * s.T) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_pos hi s.T_pos)
  simpa [s.B_eq] using h
theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]
theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]
theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)
theorem B_mono : Monotone s.B := s.B_strictMono.monotone
theorem L_pos : 0 < s.L := s.B_pos _
theorem n_pos : 0 < s.n := s.B_pos _
theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)
theorem T_lt_B1 : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
theorem T_le_B {i : ℕ} (hi : 1 ≤ i) : s.T ≤ s.B i :=
  s.T_lt_B1.le.trans (s.B_mono hi)
theorem T_pow_lt_B1 {d : ℕ} (hd : d ≤ horizon) : s.T ^ d < s.B 1 :=
  (Nat.pow_le_pow_right s.T_pos (hd.trans s.far_large)).trans_lt s.T_small
theorem lit_le_T {c : ℕ} (hc : c ≤ horizon) : c ≤ s.T :=
  hc.trans s.horizon_lt_T.le
theorem lit_le_B {c i : ℕ} (hc : c ≤ horizon) (hi : 1 ≤ i) : c ≤ s.B i :=
  (s.lit_le_T hc).trans (s.T_le_B hi)
theorem B_mul_le {i j k : ℕ} (h : i + j ≤ k) : s.B i * s.B j ≤ s.B k :=
  s.B_add i j ▸ s.B_mono h
theorem B_add_le {i j k : ℕ} (hi : i + 1 ≤ k) (hj : j + 1 ≤ k) :
    s.B i + s.B j ≤ s.B k := by
  have h1 : s.B i ≤ s.B (k - 1) := s.B_mono (by omega)
  have h2 : s.B j ≤ s.B (k - 1) := s.B_mono (by omega)
  calc
    s.B i + s.B j ≤ 2 * s.B (k - 1) := by omega
    _ ≤ s.B 1 * s.B (k - 1) := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
    _ = s.B k := by rw [← s.B_add, show 1 + (k - 1) = k by omega]
theorem mul_B_le {c i k : ℕ} (hc : c ≤ s.B (k - i)) (hik : i ≤ k) :
    c * s.B i ≤ s.B k := by
  calc
    c * s.B i ≤ s.B (k - i) * s.B i := Nat.mul_le_mul_right _ hc
    _ = s.B k := by rw [← s.B_add, Nat.sub_add_cancel hik]
theorem B_pow_le {i d k : ℕ} (h : i * d ≤ k) : s.B i ^ d ≤ s.B k :=
  s.B_mul i d ▸ s.B_mono h
theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)
theorem B_le_N {i : ℕ} (hi : i ≤ horizon) : s.B i ≤ s.N :=
  (s.B_mono (hi.trans s.far_large)).trans s.B_far_lt_N.le
theorem two_pow_le_B {a i : ℕ} (h : a ≤ i * s.T) : 2 ^ a ≤ s.B i :=
  s.B_eq i ▸ Nat.pow_le_pow_right (by decide) h
theorem two_pow_mul_le_B {a i : ℕ} (h : a ≤ i) : 2 ^ a ≤ s.B i :=
  s.two_pow_le_B (h.trans (Nat.le_mul_of_pos_right i s.T_pos))
theorem B_le_two_pow_B {i : ℕ} : s.B i ≤ 2 ^ s.B i :=
  Nat.le_of_lt Nat.lt_two_pow_self
theorem L_le_B_mul_T {i : ℕ} (hi : 1000000 ≤ i) : s.L ≤ s.B i :=
  s.B_mono hi
theorem mul_T_le_B {c i : ℕ} (hc : c ≤ horizon) (hi : 2 ≤ i) : c * s.T ≤ s.B i :=
  calc
    c * s.T ≤ s.B 1 * s.B 1 := Nat.mul_le_mul (s.lit_le_B hc le_rfl) s.T_lt_B1.le
    _ = s.B 2 := (s.B_add 1 1).symm
    _ ≤ s.B i := s.B_mono hi
theorem N_eq_two_pow_L : s.N = 2 ^ s.L := rfl
theorem D_eq_two_pow : s.D = 2 ^ (2 * s.L) := by
  rw [D, N, ← pow_mul, Nat.mul_comm]
theorem D_le_B_pow : s.D ≤ s.N ^ 2 := le_rfl
theorem mul_N_le_two_pow {c k : ℕ} (hc : c ≤ s.B 1000000) (hk : 2 * s.L ≤ k) :
    c * s.N ≤ 2 ^ k := by
  have : c ≤ 2 ^ s.L := hc.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    c * s.N ≤ 2 ^ s.L * 2 ^ s.L := Nat.mul_le_mul_right _ this
    _ = 2 ^ (2 * s.L) := by rw [← pow_add, ← Nat.two_mul]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
theorem pow_two_B_le_pow_two_B {i j : ℕ} (h : i ≤ j) : 2 ^ s.B i ≤ 2 ^ s.B j :=
  Nat.pow_le_pow_right (by decide) (s.B_mono h)
theorem B_add_B_le_ten {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    s.B (10 ^ a) + s.B (10 ^ b) ≤ s.B (10 ^ c) :=
  s.B_add_le
    (le_trans (by have := ten_pow_pos a; omega : 10 ^ a + 1 ≤ 10 ^ a + 10 ^ a)
      (add_ten_pow_le (by omega) (by omega)))
    (le_trans (by have := ten_pow_pos b; omega : 10 ^ b + 1 ≤ 10 ^ b + 10 ^ b)
      (add_ten_pow_le (by omega) (by omega)))
theorem B_mul_B_le_ten {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    s.B (10 ^ a) * s.B (10 ^ b) ≤ s.B (10 ^ c) :=
  s.B_mul_le (add_ten_pow_le ha hb)
theorem B_mul_B_add_one_le_ten {a b c : ℕ} (ha : a + 2 ≤ c) (hb : b + 2 ≤ c) :
    s.B (10 ^ a) * s.B (10 ^ b) + 1 ≤ s.B (10 ^ c) := by
  rw [← s.B_add]
  have h1 : 1 ≤ s.B (10 ^ a + 10 ^ b) := s.B_pos _
  have h2 : s.B (10 ^ a + 10 ^ b) + 1 ≤ s.B (10 ^ a + 10 ^ b + 1) :=
    (Nat.add_le_add_left h1 _).trans (s.B_add_le le_rfl (by omega))
  refine h2.trans (s.B_mono ?_)
  have h3 : 10 ^ a + 10 ^ b ≤ 10 ^ (c - 1) := add_ten_pow_le (by omega) (by omega)
  have h4 : 1 ≤ 10 ^ (c - 1) := ten_pow_pos _
  have h5 : 10 ^ a + 10 ^ b + 1 ≤ 10 ^ (c - 1) + 10 ^ (c - 1) := Nat.add_le_add h3 h4
  have h6 : 10 ^ (c - 1) + 10 ^ (c - 1) ≤ 10 ^ c :=
    add_ten_pow_le (by omega) (by omega)
  exact h5.trans h6
theorem mul_B_le_ten {m a c : ℕ} (hm : m ≤ horizon) (ha : a + 1 ≤ c) :
    m * s.B (10 ^ a) ≤ s.B (10 ^ c) :=
  calc
    m * s.B (10 ^ a) ≤ s.B 1 * s.B (10 ^ a) := Nat.mul_le_mul_right _ (s.lit_le_B hm le_rfl)
    _ = s.B (1 + 10 ^ a) := (s.B_add 1 _).symm
    _ ≤ s.B (10 ^ c) := s.B_mono (le_trans
      (by have := ten_pow_pos a; omega : 1 + 10 ^ a ≤ 10 ^ a + 10 ^ a)
      (add_ten_pow_le ha ha))
theorem B_add_lit_le {i m k : ℕ} (hm : m ≤ horizon) (hi : i + 1 ≤ k) :
    s.B i + m ≤ s.B k := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [s.B_zero]
    have : 1 + m ≤ s.T := by have := s.horizon_lt_T; omega
    exact (this.trans s.T_lt_B1.le).trans (s.B_mono hi)
  · exact (Nat.add_le_add_left (s.lit_le_B hm le_rfl) _).trans (s.B_add_le hi (by omega))
theorem L_le_B_ten {c : ℕ} (hc : 7 ≤ c) : s.L ≤ s.B (10 ^ c) :=
  s.B_mono (le_trans (by decide : 1000000 ≤ 10 ^ 7) (ten_pow_le hc))
theorem two_pow_B_mul_le_two_pow_B {i j k : ℕ} (hi : i + 1 ≤ k) (hj : j + 1 ≤ k) :
    2 ^ s.B i * 2 ^ s.B j ≤ 2 ^ s.B k := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (s.B_add_le hi hj)
theorem mul_two_pow_B_le {m i k : ℕ} (hm : m ≤ s.B i) (hik : i + 1 ≤ k) :
    m * 2 ^ s.B i ≤ 2 ^ s.B k :=
  calc
    m * 2 ^ s.B i ≤ 2 ^ s.B i * 2 ^ s.B i :=
      Nat.mul_le_mul_right _ (hm.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (s.B i + s.B i) := (pow_add ..).symm
    _ ≤ 2 ^ s.B k := Nat.pow_le_pow_right (by decide) (s.B_add_le hik hik)
theorem B_pow_T_le {i d k : ℕ} (hd : d ≤ horizon) (h : i + 1 ≤ k) :
    s.B i * s.T ^ d ≤ s.B k :=
  calc
    s.B i * s.T ^ d ≤ s.B i * s.B 1 := Nat.mul_le_mul_left _ (s.T_pow_lt_B1 hd).le
    _ = s.B (i + 1) := (s.B_add i 1).symm
    _ ≤ s.B k := s.B_mono h
theorem peak_sub_gap_gap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b < a) (hab_ub : a * b ≤ 10 ^ 20) :
    gap / a + 10 ^ 800 ≤ gap / b := by
  have hdiff : gap / b - gap / a ≥ 10 ^ 880 := by
    have hmul : a * b * 10 ^ 880 ≤ gap := by
      rw [gap_eq]
      exact mul_ten_pow_le (by decide) hab_ub
    have h1 : (gap / a) * (a * b) ≤ gap * b := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self gap a)
    have h2 : gap * a < (gap / b + 1) * (a * b) := by
      have hdiv : gap = (gap / b) * b + gap % b := by rw [mul_comm]; exact (Nat.div_add_mod gap b).symm
      have hmod : gap % b < b := Nat.mod_lt _ (by omega)
      have hlt : gap < (gap / b + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      calc
        gap * a < ((gap / b + 1) * b) * a := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        _ = (gap / b + 1) * (a * b) := by rw [mul_assoc, mul_comm b a]
    have h3 : gap * (a - b) + gap * b = gap * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hab.le]
    have h4 : gap ≤ gap * (a - b) := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : gap / a + 10 ^ 880 < gap / b + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := a * b)
      rw [Nat.add_mul]
      calc
        gap / a * (a * b) + 10 ^ 880 * (a * b)
            ≤ gap * b + gap := Nat.add_le_add h1 ((Nat.mul_comm (10 ^ 880) (a * b)).le.trans hmul)
        _ ≤ gap * b + gap * (a - b) := Nat.add_le_add_left h4 _
        _ = gap * a := by rw [Nat.add_comm, h3]
        _ < (gap / b + 1) * (a * b) := h2
    omega
  have hle : gap / a ≤ gap / b := Nat.div_le_div_left hab.le (by omega)
  have h800 : 10 ^ 800 ≤ 10 ^ 880 := ten_pow_le (by decide)
  omega
theorem peak_sub_gap_add_le {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b < a)
    (hab_ub : a * b ≤ 10 ^ 20) (hk : k ≤ 10 ^ 800) :
    peak - gap / b + k ≤ peak - gap / a := by
  have h1 := peak_sub_gap_gap ha hb hab hab_ub
  have h2 : gap / b ≤ peak := (Nat.div_le_self _ _).trans gap_le_peak
  omega
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
public noncomputable instance _inst_2243_finite_1 : ∀ {b : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab b), Finite.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
public structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w
theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩
open Classical in
public def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0
end Slab
namespace Grammar
public structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height
public structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        (cash j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
public noncomputable instance _inst_2243_finite_2 : ∀ {flavor : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor} [inst : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Working flavor] {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : (a : A) → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab (b a)} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression s z t S), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.finite
end Grammar
public def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)
public def PatchImpliesCompression : Prop := PatchRule → HasCompression
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLGrid ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
namespace LoomGrid
variable {n m b : ℕ}
public abbrev V (n m : ℕ) := Fin (n+1) × Fin (m+1)
public def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j
@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]
@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]
@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]
@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]
@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]
@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]
@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]
@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]
public def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp
@[simp] theorem flip : (grid n m).flip = turn := rfl
theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => exact .refl _
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')
section
open Map
theorem cell_glue (u r d l : Map.Plane) (closed : u + r + d + l = 0)
    (X : List Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]
theorem row_sweep (u r d l : Fin (m+1) → Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs
theorem area_prefix {t : ℕ} (f : Fin t → Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp
public def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)
theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt
end
public def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none
theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]
theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb
variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)
public abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}
public def name {X : Type} [Finite X] (x : X) : ℕ := Finite.equivFin X x
theorem name_lt {X : Type} [Finite X] (x : X) : name x < Nat.card X :=
  (Finite.equivFin X x).isLt
theorem name_inj {X : Type} [Finite X] : Function.Injective (name (X:=X)) :=
  Fin.val_injective.comp (Finite.equivFin X).injective
public def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1
public def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1
public def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2
public def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩
theorem run_inj : Function.Injective (run L) := by
  intro a b h
  apply L.inj
  funext i
  exact congrArg (fun s => s.val.1) (congrFun h (i,0))
public def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)
theorem valid_run (a : α) : valid L (run L a) := by
  rintro ⟨⟨i,j⟩,p⟩
  rw [flip]
  fin_cases p
  · cases i using Fin.cases <;> simp only [Fin.reduceFinMk, turn_up, turn_up_end] <;> rfl
  · cases j using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_right, turn_right_end] <;> rfl
  · cases i using Fin.lastCases <;> simp only [Fin.reduceFinMk, turn_down, turn_down_end] <;> rfl
  · cases j using Fin.cases <;> simp only [Fin.reduceFinMk, turn_left, turn_left_end] <;> rfl
theorem range_of_valid {u : ∀ v, State L v} (h : valid L u) :
    u ∈ Set.range (run L) := by
  let x i := (u (i,0)).val.1
  let y j := (u (0,j)).val.2
  have hx (i j) : (u (i,j)).val.1 = x i := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i,j.castSucc),1)
      rw [flip, turn_right] at he
      exact congrArg Prod.fst he
  have hy (i j) : (u (i,j)).val.2 = y j := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      apply name_inj
      have he := h ((i.castSucc,j),2)
      rw [flip, turn_down] at he
      exact congrArg Prod.fst he
  obtain ⟨a,hx',hy'⟩ := L.onto x y (by
    intro i j
    rw [← hx i j, ← hy i j]
    exact (u (i,j)).property)
  exact ⟨a, funext (fun (i,j) => Subtype.ext (Prod.ext
    ((congrFun hx' i).trans (hx i j).symm)
    ((congrFun hy' j).trans (hy i j).symm)))⟩
theorem term_run (x : Fin b → Bool) (a : α) :
    (∀ v k, (slab L).terminal v = some k → (slab L).bit v (run L a v) = x k)
    ↔ lab a = x := by
  change (∀ v : V n m, ∀ k, terminal b v = some k → L.bit (L.col a v.2) = x k) ↔ _
  simp_rw [terminal_iff L.le]
  exact ⟨fun h => funext (fun k => (L.bit_col a k).symm.trans (h _ k rfl)),
    by rintro rfl v k rfl; exact L.bit_col a k⟩
theorem weight_run (a : α) :
    ∏ᶠ v, ((slab L).rule v).wt (run L a v) = wt a := by
  change ∏ᶠ v : V n m, (if v = (0,0) then L.score (L.col a v.2) else 1) = _
  rw [finprod_eq_single _ (0,0) (fun _ hv => if_neg hv), if_pos rfl]
  exact L.score_col a _
theorem push_sum {X Y : Type} {f : X → ℤ} {g : Y → ℤ}
    {e : Y → X} (he : Function.Injective e)
    (hz : ∀ x, x ∉ Set.range e → f x = 0)
    (hv : ∀ y, f (e y) = g y) :
    ∑ᶠ x, f x = ∑ᶠ y, g y := by
  rw [← funext hv, ← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr (fun x => ?_)
  by_cases h : x ∈ Set.range e <;> simp [h, hz]
theorem value (x : Fin b → Bool) :
    (slab L).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  rw [Slab.value]
  apply push_sum (run_inj L)
  · exact fun u hu => if_neg (fun h => hu (range_of_valid L h.1))
  · intro a
    rw [term_run L x a, weight_run L a]
    simp only [show (slab L).G.Match (LocalRule.messages (slab L).rule (run L a)) from valid_run L a,
      true_and]
theorem small {w : ℕ} (h : Nat.card L.Word ≤ 2^w) :
    (slab L).Small ((n+1)*(m+1)) (w+1) where
  size := by
    change Nat.card (V n m) ≤ _
    simp [V]
  small (v : V n m) := by
    have hl (s : State L v) (p : Port) : label L s p < 2^(w+1) := by
      unfold label
      split
      · exact (name_lt _).trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (name_lt _).trans_le (by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w+1 by omega)
          simpa [Nat.card_eq_fintype_card] using this)
    refine ⟨?_, hl, hl, ?_⟩
    · calc
        Nat.card (State L v) ≤ Nat.card (Bool × L.Word) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        _ = 2 * Nat.card L.Word := by rw [Nat.card_prod]; simp [Nat.card_eq_fintype_card]
        _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
    · intro (s : State L v)
      change |if v = (0,0) then L.score s.val.2 else 1| ≤ 1
      split
      · have := L.small s.val.2
        rw [abs_le]
        omega
      · simp
end LoomGrid
open LoomGrid in
theorem Codec.Fast.slab {α : Type} {c : Codec α} {w k b : ℕ} (h : c.Fast w k)
    {lab : α → Fin b → Bool} (hl : (Codec.word (Fin b)).Easy w c.src k lab)
    {wt : α → ℤ} (hw : Digits w c.src k wt) (hs : ∀ a, |wt a| ≤ 1) :
    ∃ s : Slab b, s.Small ((b+k+6)^4) (w+10) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  have hs' (a) : (wt a).natAbs ≤ 1 := by
    have := abs_le.mp (hs a)
    omega
  let m := (2+b+1)*(k+1)
  have hb : b ≤ m+1 := by unfold m; rw [Nat.mul_succ]; omega
  have hm : k + (2+b)*k ≤ m+1 := by unfold m; rw [Nat.mul_succ, Nat.succ_mul (2+b)]; omega
  obtain ⟨L,hL⟩ := h.loom hl hw hs' hb hm
  refine ⟨_, (small L hL).mono ?_ (by omega), value L⟩
  have hn : 2+c.len+m+1 ≤ (b+k+6)^2 :=
    calc
      _ ≤ (2+b+2)*(k+2) := by
        have := h.len_le
        unfold m
        rw [Nat.mul_succ _ (k+1), Nat.succ_mul (2+b+1)]
        omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [show 4 = 2+2 from rfl, pow_add]
  exact Nat.mul_le_mul hn (by omega)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorGraded ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
public structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big (n : ℕ) : 4096 ≤ fuel n
  pow (n : ℕ) : fuel n ^ 32 ≤ fuel (n+1)
public structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ
variable {σ α β I : Type}
public structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)
public structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.fuel n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x
public structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P
public structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.fuel n
  digits : Digits S.b.w S.inputs (S.b.fuel n) (fun s => (x s : ℤ))
namespace Budget
variable (b : Budget) {n m : ℕ}
theorem pow' (n : ℕ) {k} (hk : k ≤ 32) : b.fuel n ^ k ≤ b.fuel (n+1) :=
  le_trans (Nat.pow_le_pow_right (by have := b.big n; omega) hk) (b.pow n)
theorem jump (n) : 4096 * b.fuel n ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (b.big n)
  _ ≤ _ := b.pow' n (by decide)
theorem mono : Monotone b.fuel :=
  monotone_nat_of_le_succ fun n => by have := b.jump n; omega
theorem base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)
theorem left (n m) : b.fuel n ≤ b.fuel (max n m) := b.mono (le_max_left ..)
theorem right (n m) : b.fuel m ≤ b.fuel (max n m) := b.mono (le_max_right ..)
theorem add_two (n m) :
    b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m + 1) := by
  have := b.jump (max n m)
  have := b.left n m
  have := b.right n m
  have := b.big n
  omega
theorem add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l) + 1) := by
  have := b.jump (max n (max m l))
  have := b.left n (max m l)
  have := b.right n (max m l)
  have := b.left m l
  have := b.right m l
  have := b.big n
  omega
theorem square (n) : 4096 * b.fuel n ≤ b.fuel n ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (b.big n)
theorem repeat_cost {n k l} (hk : k ≤ b.fuel n) (hl : l ≤ b.fuel n ^ 2) :
    k * l ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ (2+1) := by rw [pow_succ, mul_comm _ (b.fuel n)]; exact Nat.mul_le_mul hk hl
  _ ≤ _ := b.pow' n (by decide)
theorem repeats (n) {k} (hk : k ≤ b.fuel 0) :
    k * (b.fuel n + 1) ≤ b.fuel (n+1) :=
  b.repeat_cost (hk.trans (b.base n)) (by have := b.big n; have := b.square n; omega)
end Budget
variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}
namespace Recognize
theorem mono (h : Recognize b n c) (le : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono le)⟩
theorem prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) :=
  ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩
theorem array [Finite I] (h : Recognize b n c) (hI : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats _ hI)⟩
end Recognize
variable {P Q : σ → Prop}
namespace Query
theorem const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩
theorem mono (h : Query S n P) (le : n ≤ m) : Query S m P :=
  ⟨h.test.mono (S.b.mono le)⟩
theorem congr (h : Query S n P) (he : ∀ s, P s ↔ Q s) : Query S n Q :=
  ⟨h.test.congr he⟩
theorem not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩
theorem and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩
theorem or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩
theorem imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp g.test).mono (S.b.add_two ..)⟩
variable [Finite I] {R : I → σ → Prop}
theorem all (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∀ i, R i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
theorem ex (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∃ i, R i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩
end Query
namespace Access
variable {x y : σ → α}
theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.mono le), h.easy.mono (S.b.mono le)⟩
theorem prod {z : σ → β} (h : Access S n c x) (g : Access S m d z) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s, z s)) := by
  have add := S.b.add_two n m
  exact ⟨by rw [Codec.len_prod]; exact (Nat.add_le_add h.len g.len).trans (by omega),
    (h.easy.mono (by omega)).prod (g.easy.mono (by omega))⟩
theorem fst {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n c (fun s => (z s).1) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.fst⟩
theorem snd {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n d (fun s => (z s).2) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.snd⟩
theorem get [Finite I] {z : σ → I → α}
    (h : Access S n (Codec.pi fun _ : I => c) z) (i : I) :
    Access S n c (fun s => z s i) := by
  refine ⟨le_trans ?_ h.len, h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i, j⟩) (fun _ _ he => congrArg (fun z => z.2) he)
theorem eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  refine ⟨(h.easy.eq g.easy).mono (S.b.repeat_cost (h.len.trans (S.b.left n m)) ?_)⟩
  have := S.b.left n m
  have := S.b.right n m
  have := S.b.big n
  have := S.b.square (max n m)
  omega
theorem eq_const (h : Access S n c x) (a : α) :
    Query S (n+1) (fun s => x s = a) := by
  refine ⟨(h.easy.eq_const a).mono (S.b.repeat_cost h.len ?_)⟩
  have := S.b.big n
  have := S.b.square n
  omega
theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.mono (by omega)), (Codec.Easy.ite h.test g.easy f.easy).mono (S.b.add_three ..)⟩
end Access
namespace Amount
variable {x y : σ → ℕ}
theorem const (k : ℕ) (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S 0 (fun _ => k) :=
  ⟨fun _ => hk, .const _⟩
theorem tiny (k : ℕ) (hk : k ≤ 4096 := by decide) : Amount S 0 (fun _ => k) :=
  const k ((hk.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)
theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.mono le)),
    h.digits.mono (S.b.mono le)⟩
theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (max n (max m l) + 1) (fun s => if P s then x s else y s) := by
  refine ⟨fun s => ?_, ?_⟩
  · split
    · exact (g.mono (by omega)).bound s
    · exact (f.mono (by omega)).bound s
  · exact ((Digits.ite h.test g.digits f.digits).mono (S.b.add_three ..)).congr
      (fun s => by cases Decidable.em (P s) <;> simp [*])
end Amount
public class Numeric : Prop where
  fin (b : Budget) (k : ℕ) (hk : k ≤ 2 ^ b.fuel 0) :
    Recognize b 1 (Codec.fin k)
  val {σ : Type} {S : Source σ} {n k : ℕ} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val)
  add {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s)
  scale {σ : Type} {S : Source σ} {n : ℕ} {x : σ → ℕ} (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s)
  lt {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s < y s)
  le {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s ≤ y s)
  eq {σ : Type} {S : Source σ} {n : ℕ} {x y : σ → ℕ} (h : Amount S n x) (g : Amount S n y) :
    Query S (n+1) (fun s => x s = y s)
variable [Numeric]
theorem Access.val {k} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) :=
  Numeric.val h
namespace Amount
variable {x y : σ → ℕ}
theorem scale (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) :=
  Numeric.scale h hk
theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) :=
  Numeric.add (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) :=
  Numeric.lt (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) :=
  Numeric.le (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
theorem eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s = y s) :=
  Numeric.eq (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
end Amount
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Graded
theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)
theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits
theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩
  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
namespace Map
variable {I V : Type}
open Classical in
public def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2
@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]
public def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)
public def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}
theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  · exact (Nat.card_le_card_of_surjective (Set.rangeFactorization p)
      Set.rangeFactorization_surjective).trans (by simp)
  let x : V := Classical.arbitrary V
  let f (d : Option {d : Dart V // p d.1 ≠ p (G.flip d).1}) : Set.range p :=
    Set.rangeFactorization p (d.elim x fun d => d.val.1)
  have sur : Surjective f := by
    rintro ⟨_, y, rfl⟩
    apply (h x y).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    · exact ⟨d, hd.trans (Subtype.ext hc)⟩
    · exact ⟨some ⟨G.flip (v, i), by simpa using Ne.symm hc⟩, rfl⟩
  simpa [cross] using Nat.card_le_card_of_surjective f sur
end Map
public structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k
public structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K
public noncomputable instance _inst_b559_finite_1 : ∀ {M a K : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme M a K), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.finite
public class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e
public structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true
public noncomputable instance _inst_b559_finite_2 : ∀ {M : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme M), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.finite
public structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u
public noncomputable instance _inst_b559_finite_3 : ∀ {M B : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme M B), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.finite
public class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
public class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited
public structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0
public noncomputable instance _inst_083c_finite_1 : ∀ {M b : ℕ} [inst : NeZero.{0} b] (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert M b), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.finite
public class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Map Map.Euler Function
namespace PanelChecker
open scoped Classical
variable {M b : ℕ} {V : Type}
public def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none
public def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩
public def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega
section Criterion
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    ((runs G t name hi)).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]
theorem each_iff (i : Fin b) :
    (∃! d, ((runs G t name hi)).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]
public def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1
theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs (runs G t name hi) rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩
end Criterion
public def count (P : Port → Prop) := Nat.card (Subtype P)
theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))
theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
public abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
public abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b
public def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2
public def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)
public def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)
public def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1
public def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)
public def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))
section Data
variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)
public def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v
variable (hi : Injective name)
include hi
theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate ((view G t name) c v)) ↔ c = fun v p => ((runs G t name hi)).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun (((runs G t name hi)).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact ((runs G t name hi)).valid (v,p)
theorem gen_unique : ∃! c, ∀ v, Generate ((view G t name) c v) := by
  simp [generate_iff G t name hi]
theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate ((view G t name) c v)) :
    G.Panel t ↔
      (∀ v, Verify ((view G t name) c v)) ∧
      ∑ v, left ((view G t name) c v) = ∑ v, right ((view G t name) c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := (view G t name) (fun v p => ((runs G t name hi)).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ ((runs G t name hi)).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => ((runs G t name hi)).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg ((runs G t name hi)).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G (runs G t name hi) := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => ((runs G t name hi)).root (v,p) = (v,p)) + 1 := by
      simp_rw [← ((runs G t name hi)).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto
end Data
variable (N : NameScheme M) (S : SumScheme M 5)
public abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)
variable [NeZero b]
public def root (t : Option (Fin b)) := decide (t = some 0)
public def project (e : (Env (Option (Fin b) × alphabet N S b))) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)
public structure Fill (e : (Env (Option (Fin b) × alphabet N S b))) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))
public def Accept (e : (Env (Option (Fin b) × alphabet N S b))) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1
section Proof
variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)
public def loc (c : V → alphabet N S b) (v : V) : (Env (Option (Fin b) × alphabet N S b)) :=
  G.env (fun x => (t x,c x)) v
include hr
omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr
theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S ((loc N S G t) c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']
theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S ((loc N S G t) c v)) :
    (G.Panel t ↔ ∀ v, Accept N S ((loc N S G t) c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl
end Proof
public def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this
end PanelChecker
theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨fun M _ _ => ⟨PanelChecker.cert (HasNames.names M).some (HasNames.sums M 5).some⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type} {G : Map V}
public abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)
theorem Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ}
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  · intro d hd
    simp [Map.pair, hx.neg d hd, hy.neg d hd]
theorem list_sum_pair {α : Type} (l : List α) (x y : α → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum, (l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
public structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d
  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))
private theorem exists_assign {α : Type} {l : List α} (hl : l.Nodup)
    (u : List Plane) (hu : u.length = l.length) : ∃ f, l.map f = u := by
  classical
  induction l generalizing u with
  | nil => cases u <;> simp_all
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    cases u with
    | nil => simp at hu
    | cons p u =>
      obtain ⟨f,rfl⟩ := ih hl u (by simpa using hu)
      refine ⟨fun b => if b = a then p else f b, ?_⟩
      rw [List.map_cons, if_pos rfl]
      exact congrArg _ (List.map_congr_left fun b hb => if_neg (by rintro rfl; contradiction))
theorem Routing.openLift {l : List (Dart V)} (r : G.Routing l) (hl : l.Nodup) :
    G.OpenLift l := by
  intro u hu hb
  obtain ⟨f,rfl⟩ := exists_assign hl u hu
  let x d := (f d).1
  let y d := (f d).2
  change (l.map (pair x y)).sum = 0 at hb
  rw [list_sum_pair] at hb
  have hx : (l.map x).sum = 0 := congrArg Prod.fst hb
  have hy : (l.map y).sum = 0 := congrArg Prod.snd hb
  exact ⟨_, (r.flow x hx).pair (r.flow y hy),
    List.map_congr_left fun d hd => Prod.ext (r.agree x d hd) (r.agree y d hd),
    r.area_eq _ _ hx hy⟩
namespace Route
public abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
public structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))
private theorem partial_empty (G : Map V) : Partial G ∅ [] .id where
  nodup := by simp
  inside := by simp
  used := by simp
  agree _ _ _ := rfl
  neg _ _ h := h
  sum := by simp
  areas := by simp
private theorem partial_singleton (G : Map V) (v : V) :
    Partial G {v} (List.ofFn fun p => (v,p)) .id where
  nodup := List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd
  inside := by
    intro d hd
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hd
    exact Finset.mem_singleton_self _
  used := by
    rintro ⟨u,p⟩ h hp
    have : u = v := Finset.mem_singleton.mp h
    subst u
    exact (hp (List.mem_ofFn.mpr ⟨p,rfl⟩)).elim
  agree _ _ _ := rfl
  neg _ _ h := h
  sum x hx := by
    rw [List.map_ofFn, List.sum_ofFn] at hx
    simpa using hx
  areas x y _ _ := by rw [Finset.sum_singleton]; rfl
variable {s : Finset V} {R : Endo V}
private theorem Partial.rotate {l k : List (Dart V)}
    (h : Partial G s (l ++ k) R) : Partial G s (k ++ l) R := by
  have p : (k ++ l).Perm (l ++ k) := List.perm_append_comm
  refine ⟨p.symm.nodup h.nodup, fun d hd => h.inside d (p.mem_iff.mp hd),
    fun d i o => h.used d i (mt p.mem_iff.mpr o),
    fun x d hd => h.agree x d (hd.imp_right p.mem_iff.mp),
    h.neg, fun x hx => h.sum x ((p.map x).sum_eq.symm.trans hx), ?_⟩
  intro x y hx hy
  replace hx := (p.map x).sum_eq.symm.trans hx
  replace hy := (p.map y).sum_eq.symm.trans hy
  rw [h.areas x y hx hy, List.map_append, List.map_append]
  apply area_cycle
  rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
  rfl
private theorem Partial.front {l : List (Dart V)} (h : Partial G s l R)
    (d : Dart V) (hs : d.1 ∈ s) (hcross : (G.flip d).1 ∉ s) :
    ∃ k, Partial G s (d::k) R := by
  have hd : d ∈ l := by
    by_contra hnot
    exact hcross (h.used d hs hnot).1
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hd
  exact ⟨_, h.rotate⟩
section Merge
variable [DecidableEq V]
private def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl
private theorem Partial.insert (d e : Dart V) (hflip : G.flip d = e)
    (hout : e.1 ∉ s)
    (l k : List (Dart V))
    (hs : Partial G s (d::l) R)
    (he : Partial G {e.1} (e::k) .id) :
    Partial G (insert e.1 s) (l ++ k) (R.comp (setEdge d e l)) := by
  have hd : d.1 ∈ s := hs.inside d (by simp)
  have hne : e ≠ d := by rintro rfl; contradiction
  have hflip' : G.flip e = d := by rw [← hflip, flip_flip]
  obtain ⟨hdl,hnl⟩ := List.nodup_cons.mp hs.nodup
  obtain ⟨hek,hnk⟩ := List.nodup_cons.mp he.nodup
  have lin (a) (ha : a ∈ l) := hs.inside a (List.mem_cons_of_mem _ ha)
  have kin (a) (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (he.inside a (List.mem_cons_of_mem _ ha))
  have kout (a) (ha : a ∈ k) : a.1 ∉ s := by rwa [kin a ha]
  let z := setEdge d e l
  have ze x a : z x a =
      if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a := rfl
  have zl x a (ha : a ∈ l) : z x a = x a := by
    rw [ze, if_neg (by rintro rfl; contradiction), if_neg]
    rintro rfl
    exact hout (lin _ ha)
  have zk x a (ha : a ∈ k) : z x a = x a := by
    rw [ze, if_neg (by rintro rfl; exact kout _ ha hd), if_neg (by rintro rfl; contradiction)]
  let u := R.comp z
  have zld x : ((d::l).map (z x)).sum = 0 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left (zl x), ze,
      if_pos rfl, neg_add_cancel]
  have uk x a (ha : a ∈ k) : u x a = x a :=
    (hs.agree _ _ (.inl (kout _ ha))).trans (zk _ _ ha)
  have uke x (hb : ((l++k).map x).sum = 0) : ((e::k).map (u x)).sum = 0 := by
    have ue : u x e = (l.map x).sum :=
      (hs.agree (z x) e (.inl hout)).trans (by rw [ze, if_neg hne, if_pos rfl])
    simpa [List.map_congr_left (uk x), ue] using hb
  constructor
  · exact List.nodup_append.mpr ⟨hnl,hnk,fun a ha b hb eq => kout a (eq ▸ hb) (lin a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hk
    · exact Finset.mem_insert_of_mem (lin _ hl)
    · simp [kin _ hk]
  · intro a ha hm
    by_cases had : a = d
    · subst a
      simpa [hflip] using hne
    by_cases hae : a = e
    · subst a
      exact ⟨by rw [hflip']; exact Finset.mem_insert_of_mem hd, hflip'.symm ▸ hne.symm⟩
    simp only [List.mem_append, not_or] at hm
    rcases Finset.mem_insert.mp ha with ha|ha
    · obtain ⟨i,j⟩ := he.used a (Finset.mem_singleton.mpr ha) (by simp [hae, hm.2])
      exact ⟨by simp [Finset.mem_singleton.mp i], j⟩
    · obtain ⟨i,j⟩ := hs.used a ha (by simp [had, hm.1])
      exact ⟨Finset.mem_insert_of_mem i, j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert, not_or] at ha
      exact (hs.agree (z x) a (.inl ha.2)).trans
        (by rw [ze, if_neg (by rintro rfl; exact ha.2 hd), if_neg (by rintro rfl; exact ha.1 rfl)])
    · rcases List.mem_append.mp ha with hl|hk
      · exact (hs.agree _ _ (.inr (by simp [hl]))).trans (zl _ _ hl)
      · exact uk _ _ hk
  · intro x a hx
    refine hs.neg (z x) a ?_
    rw [ze, ze]
    by_cases had : a = d
    · subst a
      simp [hflip,hne]
    by_cases hae : a = e
    · subst a
      simp [hflip',hne]
    have nd : G.flip a ≠ d := fun h => hae (G.involutive.injective (h.trans hflip'.symm))
    have ne : G.flip a ≠ e := fun h => had (G.involutive.injective (h.trans hflip.symm))
    simp [had,hae,nd,ne,hx]
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact he.sum _ (uke _ hx) _ (Finset.mem_singleton_self _)
    · exact hs.sum _ (zld _) _ h
  · intro x y hx hy
    rw [Finset.sum_insert hout, add_comm]
    have al := hs.areas _ _ (zld x) (zld y)
    have ak := he.areas _ _ (uke x hx) (uke y hy)
    have drop {p : Dart V} {L : List (Dart V)} {X Y : Dart V → ℚ}
        (hX : ((p::L).map X).sum = 0) (hY : ((p::L).map Y).sum = 0)
        (eX : ∀ a ∈ L, X a = x a) (eY : ∀ a ∈ L, Y a = y a) :
        area ((p::L).map (pair X Y)) = area (L.map (pair x y)) := by
      have h : ((p::L).map (pair X Y)).sum = 0 := by rw [list_sum_pair,hX,hY]; rfl
      rw [List.map_cons,List.sum_cons] at h
      rw [List.map_cons, area_cons_closed _ _ h,
        List.map_congr_left (g := pair x y) (fun a ha => Prod.ext (eX a ha) (eY a ha))]
    rw [drop (zld x) (zld y) (zl x) (zl y)] at al
    rw [drop (uke x hx) (uke y hy) (uk x) (uk y), Finset.sum_singleton] at ak
    rw [List.map_append, area_append_closed]
    · exact congrArg₂ _ al ak
    · rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
      rfl
end Merge
private theorem partial_univ [Fintype V] (conn : G.Preconn) :
    ∃ l R, Partial G Finset.univ l R := by
  classical
  cases isEmpty_or_nonempty V
  · rw [Finset.univ_eq_empty]
    exact ⟨_,_,partial_empty G⟩
  let v : V := Classical.ofNonempty
  let T := Finset.univ.filter fun s => v ∈ s ∧ ∃ l R, Partial G s l R
  have ne : T.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, _,_,partial_singleton G v⟩⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image Finset.card ne
  obtain ⟨hv,l,R,hp⟩ := (Finset.mem_filter.mp hs).2
  have all : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    refine (conn v w).induct (P := (· ∈ s)) hv ?_
    intro u i hu
    by_contra hout
    let d := (u,i)
    let e := G.flip d
    obtain ⟨l, hl⟩ := hp.front d hu hout
    have hx : (G.flip e).1 ∉ ({e.1} : Finset V) := by
      rw [show G.flip e = d from G.flip_flip d, Finset.mem_singleton]
      exact fun h => hout (h ▸ hu)
    obtain ⟨k,hk⟩ := (partial_singleton G e.1).front e (Finset.mem_singleton_self _) hx
    have h := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_insert_of_mem hv, _,_, Partial.insert d e rfl hout l k hl hk⟩)
    rw [Finset.card_insert_of_notMem hout] at h
    omega
  exact ⟨l,R,all ▸ hp⟩
end Route
theorem sum_map_ite_filter {α M : Type} [AddMonoid M]
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem area_map_ite_filter {α : Type}
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]
namespace Route
private def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]
end Route
theorem exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.partial_univ conn
  let l' := l.filter (p ·)
  have mem d : d ∈ l' ↔ p d := by
    simp only [l', List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun pd => ⟨?_, pd⟩⟩
    by_contra hd
    exact (h.used d (Finset.mem_univ _) hd).2 (fixed d pd)
  let Z := Route.wipe p
  have Z_def x d : Z x d = if p d then x d else 0 := rfl
  have sumZ x : (l.map (Z x)).sum = (l'.map x).sum := sum_map_ite_filter p l x
  refine ⟨l', h.nodup.filter _, mem, ⟨R.comp Z, ?_, ?_, ?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (if_pos ((mem d).mp hd))
  · intro x hb
    constructor
    · intro v
      exact h.sum (Z x) ((sumZ x).trans hb) _ (Finset.mem_univ _)
    · intro d hd
      have ne := mt (mem d).mpr hd
      have nf : ¬p (G.flip d) := by
        intro hf
        have : d = G.flip d := (G.flip_flip d).symm.trans (fixed _ hf)
        exact ne (by rwa [this])
      exact h.neg _ _ (by rw [Z_def, Z_def, if_neg ne, if_neg nf, neg_zero])
  · intro x y hx hy
    rw [totalArea_eq]
    refine (h.areas _ _ ((sumZ x).trans hx) ((sumZ y).trans hy)).trans ?_
    rw [show pair (Z x) (Z y) = (fun d => if p d then pair x y d else 0) by
      funext d
      unfold pair
      rw [Z_def,Z_def]
      split <;> rfl]
    exact area_map_ite_filter p l _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem HasOpenLift.assemblyStep : HasOpenLift where
  order G h S fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h S fixed
    refine ⟨l.length, l.get, hl.injective_get, ?_, ?_⟩
    · intro d
      rw [← mem]
      exact (List.mem_iff_get).symm
    · rw [List.ofFn_get]
      exact r.openLift hl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {V I : Type}
public def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
public def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0
public def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0
private theorem representatives [Finite V] (G : Map V) (p : V → I) (s : Finset I) :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i, j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  classical
  let := Fintype.ofFinite (Dart V)
  let f := Fintype.equivFin (Finset (Dart V))
  let cost (d : Dart V) := f {d,G.flip d}
  have sym d : cost (G.flip d) = cost d := by simp [cost, Finset.pair_comm]
  let src (d : Dart V) := p d.1
  let tgt (d : Dart V) := src (G.flip d)
  refine ⟨fun d => (src d,tgt d) ∈ G.arcs p s ∧
    ∀ e, src e = src d → tgt e = tgt d → cost d ≤ cost e,
    fun _ h => h.1, ?_, ?_⟩
  · rintro d ⟨ha,hm⟩
    constructor
    · obtain ⟨i,j,n,_⟩ := (mem_arcs ..).mp ha
      rw [show tgt (G.flip d) = src d by simp [tgt]]
      exact (mem_arcs ..).mpr ⟨j,i,n.symm,G.flip d,rfl,by simp [src]⟩
    · intro e h₁ h₂
      rw [sym, ← sym e]
      exact hm _ (by simpa [tgt] using h₂) (by simpa [tgt] using h₁)
  · intro i j hij
    obtain ⟨_,_,nne,h⟩ := (mem_arcs ..).mp hij
    change i ≠ j at nne
    obtain ⟨d,hd,hm⟩ :=
      (Finset.univ.filter (fun d => src d = i ∧ tgt d = j)).exists_min_image cost
        (by simpa [Finset.Nonempty, src, tgt] using h)
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hd
    have hm' e (a : src e = src d) (b : tgt e = tgt d) :=
      hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
    refine ⟨d, ⟨⟨hij,hm'⟩,rfl,rfl⟩, ?_⟩
    rintro e ⟨⟨_,he⟩,a,b⟩
    have eq := f.injective (le_antisymm (hm' _ a b) (he _ a.symm b.symm))
    have : e ∈ ({d,G.flip d} : Finset (Dart V)) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_right fun he => nne (a.symm.trans (congrArg src he))
theorem contraction [Finite V] [Fintype I] {G : Map V} {k : ℕ} (hg : G.Limited k)
    (p : V → I) (hp : G.Part p) (s : Finset I) :
    ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨use,hu,hflip,he⟩ := representatives G p s
  let W i := {v // p v = i}
  let H i : Map (W i) := G.induce (p · = i)
  let emb (i) : Dart (W i) → Dart V := onDart Subtype.val
  let tgt (i) (d : Dart (W i)) := p (G.flip (emb i d)).1
  have src (i) (d) : p (emb i d).1 = i := d.1.property
  have arc (i d) (hd : use (emb i d)) : (i, tgt i d) ∈ G.arcs p s := by
    have := hu _ hd
    rwa [src] at this
  have ne (i d) (hd : use (emb i d)) : tgt i d ≠ i :=
    ((mem_arcs ..).mp (arc _ _ hd)).2.2.1.symm
  have fixed (i d) (nd : tgt i d ≠ i) : (H i).flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using fun i =>
    exists_routing (hp i) (fun d => use (emb i d)) (fun d hd => fixed i d (ne i d hd))
  let l i := (b i).map (tgt i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    apply (nod i).map_on
    intro d hd e he' eq
    have de := (mem i d).mp hd
    have same := (he _ _ (arc i d de)).unique
      (show use (emb i d) ∧ _ from ⟨de,src i d,rfl⟩)
      (show use (emb i e) ∧ _ from ⟨(mem i e).mp he',src i e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart V => d.2) same)
  · intro i j
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact arc _ _ ((mem _ _).mp hd)
    · intro h
      obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
      exact List.mem_map.mpr ⟨(⟨d.1,eq⟩, d.2), (mem _ _).mpr hd, eq'⟩
  let r (i) : (H i).Routing (b i) := (routing i).some
  let inpt (i) (x : I → I → ℚ) (d) := x i (tgt i d)
  let piece (i) : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ := {
    toFun := fun x => (r i).route (inpt i x)
    map_add' := fun x y => (r i).route.map_add (inpt i x) (inpt i y)
    map_smul' := fun c x => (r i).route.map_smul c (inpt i x)
  }
  let mk (d : Dart V) : Dart (W (p d.1)) := (⟨_,rfl⟩,d.2)
  let liftX : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ := {
    toFun := fun x d => piece _ x (mk d)
    map_add' := fun x y => funext fun d => congrFun ((piece _).map_add x y) (mk d)
    map_smul' := fun c x => funext fun d => congrFun ((piece _).map_smul c x) (mk d)
  }
  have restrict x i d : liftX x (emb i d) = piece i x d := by
    obtain ⟨⟨v,hv⟩,q⟩ := d
    subst i
    rfl
  have bal (x) (hx : Balanced l x) (i) : ((b i).map (inpt i x)).sum = 0 := by
    simpa only [l,List.map_map,Function.comp_def,inpt] using hx i
  have flow (x) (sk : Skew x) (hx : Balanced l x) : G.Flow [] (liftX x) := by
    have localFlow i : (H i).Flow (b i) (piece i x) := (r i).flow _ (bal _ hx _)
    have value d (hd : use d) : liftX x d = x (p d.1) (p (G.flip d).1) :=
      (r _).agree (inpt _ x) (mk d) ((mem _ _).mpr hd)
    have zer d (hd : ¬use d) (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
      (localFlow _).zero (mk d) (mt (mem _ _).mp hd) (fixed _ _ cut)
    constructor
    · exact fun v => (localFlow _).sum ⟨v,rfl⟩
    · intro d _
      by_cases hd : use d
      · rw [value _ (hflip d hd), value d hd, flip_flip]
        exact sk _ _
      by_cases cut : p (G.flip d).1 ≠ p d.1
      · have hf : ¬use (G.flip d) := fun h => hd (by simpa using hflip _ h)
        rw [zer _ hf (by simpa using cut.symm), zer _ hd cut, neg_zero]
      have eq : emb _ ((H _).flip (mk d)) = G.flip d := by
        unfold H
        rw [G.induce_flip_of_pos _ _ (not_not.mp cut)]
      rw [← eq, restrict]
      exact (localFlow _).neg (mk d) (mt (mem _ _).mp hd)
  obtain ⟨test,htest⟩ := hg
  refine ⟨test.comp liftX, ?_⟩
  intro x y sx sy hx hy ker
  rw [← htest _ ((flow x sx hx).pair (flow y sy hy)) ker, totalArea_eq,
    ← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (piece i x) (piece i y)) := by
      rw [show l i = (b i).map (tgt i) from rfl, List.map_map]
      exact ((r i).area_eq _ _ (bal _ hx i) (bal _ hy i)).symm
    _ = totalArea ((pair (liftX x) (liftX y)) ∘ emb i) := by
      congr 1
      funext d
      simp [pair,restrict]
    _ = _ := totalArea_eq _
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
variable {I : Type}
private def slots (c : I → Fin 3) (i : I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l =>
    slots c i l + if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0
private theorem slots_vanish (c : I → Fin 3) (i : I) (h : c i ≠ 0) :
    ∀ l, slots c i l = 0
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [slots, h, slots_vanish c i h l]
section
variable [Fintype I] [DecidableEq I]
open Finset
private theorem colors_count (i a b : I) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Fintype.card (I → Fin 3) ≤
      27 * (∑ c : I → Fin 3, if c i = 0 ∧ c a = 1 ∧ c b = 2 then 1 else 0) := by
  let success (c : I → Fin 3) := c i = 0 ∧ c a = 1 ∧ c b = 2
  let force (c : I → Fin 3) (j : I) :=
    if j = i then 0 else if j = a then 1 else if j = b then 2 else c j
  have forced c : success (force c) := by
    simp [success,force,ia.symm,ib.symm,ab.symm]
  let f (c : I → Fin 3) : (Fin 3 × Fin 3 × Fin 3) × Subtype success :=
    ((c i,c a,c b),⟨force c, forced c⟩)
  have inj : Function.Injective f := by
    intro c d h
    obtain ⟨⟨hi,ha,hb⟩,he⟩ :
        (c i = d i ∧ c a = d a ∧ c b = d b) ∧ force c = force d := by
      simpa [f] using h
    funext j
    by_cases ji : j = i
    · rwa [ji]
    by_cases ja : j = a
    · rwa [ja]
    by_cases jb : j = b
    · rwa [jb]
    simpa [force,ji,ja,jb] using congrFun he j
  simpa [Fintype.card_subtype, success] using Fintype.card_le_of_injective f inj
private theorem slots_many (i : I) : ∀ l : List I, l.Nodup → i ∉ l →
    Fintype.card (I → Fin 3) * l.length ≤
      54 * (∑ c : I → Fin 3, slots c i l) + Fintype.card (I → Fin 3)
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, nod, hi => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at nod hi
    have prev := slots_many i l nod.2.2 hi.2.2
    simp only [List.length_cons, slots, sum_add_distrib]
    linarith [colors_count i a b hi.1 hi.2.1 nod.1.1]
end
private structure RowOk (c : I → Fin 3) (l : List I) {n : ℕ}
    (r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)) : Prop where
  green t j : c j ≠ 1 → (r t j).1 = 0
  blue t j : c j ≠ 2 → (r t j).2 = 0
  outside t j : j ∉ l → r t j = 0
  diagonal t : (l.map (r t)).sum.1 = (l.map (r t)).sum.2
  area_sq t : area (l.map (r t)) = ∑ k, t k ^ 2
private theorem RowOk.skip {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a : I) (ha : a ∉ l) : RowOk c (a::l) r where
  green := h.green
  blue := h.blue
  outside t j hj := h.outside t j (fun h' => hj (.tail a h'))
  diagonal t := by simpa [h.outside t a ha] using h.diagonal t
  area_sq t := by simpa [h.outside t a ha] using h.area_sq t
private theorem row_push {c : I → Fin 3} {l : List I} {n : ℕ}
    {r : (Fin n → ℚ) →ₗ[ℚ] (I → Plane)}
    (h : RowOk c l r) (a b : I) (ha : a ∉ l) (hb : b ∉ l)
    (g : c a = 1) (bl : c b = 2) :
    ∃ r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c (a::b::l) r' := by
  classical
  have ab : a ≠ b := by rintro rfl; simp [g] at bl
  let tail : (Fin (n+1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    ⟨⟨fun t k => t k.succ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let r' : (Fin (n+1) → ℚ) →ₗ[ℚ] (I → Plane) := {
    toFun := fun t j =>
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j
    map_add' := by
      intro t u
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,ab.symm,Prod.mk_add_mk]
    map_smul' := by
      intro z t
      funext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp [ja,jb,Prod.smul_mk]
  }
  have at_j t j : r' t j =
      if j = a then (t 0,0) else if j = b then (0,t 0) else r (tail t) j := rfl
  have map_eq t : (a::b::l).map (r' t) = (t 0,0) :: (0,t 0) :: l.map (r (tail t)) := by
    have : l.map (r' t) = l.map (r (tail t)) :=
      List.map_congr_left fun j hj => by
        rw [at_j, if_neg (by rintro rfl; contradiction), if_neg (by rintro rfl; contradiction)]
    simp [at_j,ab.symm,this]
  refine ⟨r', ?_, ?_, ?_, ?_, ?_⟩
  · intro t j hj
    rw [at_j, if_neg (by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.green _ _ hj
  · intro t j hj
    rw [at_j, if_neg (show j ≠ b by rintro rfl; contradiction)]
    split
    · rfl
    · exact h.blue _ _ hj
  · intro t j hj
    simp only [List.mem_cons, not_or] at hj
    simp [at_j,hj.1,hj.2.1,h.outside _ _ hj.2.2]
  · intro t
    rw [map_eq]
    simp [h.diagonal]
  · intro t
    rw [map_eq, area_cons, area_cons, h.area_sq, Fin.sum_univ_succ]
    have : ∀ j, t (Fin.succ j) = tail t j := fun _ => rfl
    simp [this, wedge, h.diagonal]
    ring
private theorem rows (c : I → Fin 3) (i : I) : ∀ l : List I, l.Nodup →
    ∃ r : (Fin (slots c i l) → ℚ) →ₗ[ℚ] (I → Plane), RowOk c l r
  | [], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | [_], _ => by
    rw [slots]
    exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | a::b::l, nod => by
    obtain ⟨ha,hb,nod⟩ : a ∉ b::l ∧ b ∉ l ∧ l.Nodup :=
      ⟨(List.nodup_cons.mp nod).1,List.nodup_cons.mp (List.nodup_cons.mp nod).2⟩
    obtain ⟨r,h⟩ := rows c i l nod
    rw [slots]
    by_cases success : c i = 0 ∧ c a = 1 ∧ c b = 2
    · rw [if_pos success]
      exact row_push h _ _ (fun h => ha (.tail _ h)) hb success.2.1 success.2.2
    · rw [if_neg success]
      exact ⟨r,(h.skip b hb).skip a ha⟩
private theorem area_axis {x y : I → ℚ} (l : List I) (h : x = 0 ∨ y = 0) :
    area (l.map (pair x y)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, list_sum_pair]
    rcases h with rfl|rfl <;> simp [wedge,Pi.zero_def]
private def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..
variable [Fintype I]
private theorem slot_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) (c : I → Fin 3) :
    ∑ i, slots c i (l i) ≤ s.card + s.card + k := by
  classical
  obtain ⟨test,htest⟩ := low
  choose r hr using fun i => rows c i (l i) (hn i)
  let D := (i : I) → Fin (slots c i (l i)) → ℚ
  let w (i j : I) : D →ₗ[ℚ] Plane :=
    (LinearMap.proj j).comp ((r i).comp (LinearMap.proj i))
  let X : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.fst ..).comp (w i j - w j i)
  let Y : D →ₗ[ℚ] (I → I → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => (LinearMap.snd ..).comp (w i j - w j i)
  let check := (((checks s l).comp X).prod ((checks s l).comp Y)).prod (test.comp X)
  suffices inj : Function.Injective check by
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at this
    unfold D at this
    rw [Module.finrank_pi_fintype] at this
    simpa using this
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro t ht
  have bal x (h : checks s l x = 0) : Balanced l x := by
    intro i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i,hi⟩
    · rw [off i hi]; rfl
  have xij i j : X t i j = (r i (t i) j).1 - (r j (t j) i).1 := rfl
  have yij i j : Y t i j = (r i (t i) j).2 - (r j (t j) i).2 := rfl
  change ((checks s l (X t), checks s l (Y t)), test (X t)) = ((0,0),0) at ht
  simp only [Prod.mk.injEq] at ht
  have he := htest (X t) (Y t)
    (fun i j => by simp [xij]) (fun i j => by simp [yij])
    (bal _ ht.1.1) (bal _ ht.1.2) ht.2
  have ar i : area ((l i).map (pair (X t i) (Y t i))) = ∑ j, t i j ^ 2 := by
    by_cases hi : c i = 0
    · have eq : pair (X t i) (Y t i) = r i (t i) := by
        funext j
        unfold pair
        rw [xij,yij,(hr j).green _ _ (by simp [hi]),(hr j).blue _ _ (by simp [hi])]
        simp
      rw [eq, (hr i).area_sq]
    · have ti : t i = 0 := by
        funext j
        have := j.isLt
        have := slots_vanish c i hi (l i)
        omega
      rw [area_axis]
      · simp [ti]
      · by_cases g : c i = 1
        · right
          funext j
          simp [yij, ti, (hr j).blue _ _ (show c i ≠ 2 by simp [g])]
        · left
          funext j
          simp [xij, ti, (hr j).green _ _ g]
  simp_rw [ar] at he
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp he i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ _))
open Finset
theorem length_bound (s : Finset I) (l : I → List I) (hn : ∀ i, (l i).Nodup)
    (hloop : ∀ i, i ∉ l i)
    (off : ∀ i ∉ s, l i = []) (k : ℕ) (low : LowRank l k) :
    ∑ i, (l i).length ≤ 200*(s.card + k) := by
  classical
  rw [← sum_subset (s.subset_univ) (f := fun i => (l i).length)
    (fun i _ hi => by simp [off i hi])]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → Fin 3))
  have lo := sum_le_sum (s := s) fun i _ => slots_many i _ (hn i) (hloop i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm, sum_const, smul_eq_mul] at lo
  have hi := sum_le_sum (s := univ) fun c _ =>
    (sum_le_sum_of_subset s.subset_univ).trans (slot_bound s l hn off k low c)
  rw [sum_const, card_univ, smul_eq_mul] at hi
  linarith [Nat.zero_le (Fintype.card (I → Fin 3) * k),
    Nat.zero_le (Fintype.card (I → Fin 3) * s.card)]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Finset Map
theorem SparseGenus.assemblyStep : SparseGenus where
  sparse := by
    intro V _ G k hg I _ p hp s
    classical
    let := Fintype.ofFinite I
    obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
    have hloop i : i ∉ l i := by simp [mem]
    have off i (hi : i ∉ s) : l i = [] := by
      simp [List.eq_nil_iff_forall_not_mem, mem, hi]
    apply le_trans _ (Minor.length_bound s l nod hloop off k low)
    apply le_of_eq
    calc
      _ = ∑ x : I × I, if x ∈ G.arcs p s then 1 else 0 := by rw [sum_ite_mem]; simp
      _ = ∑ i : I, (l i).length := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_boole, show univ.filter (fun j => (i,j) ∈ G.arcs p s) = (l i).toFinset by
            ext j; simpa only [mem_filter, mem_univ, true_and, List.mem_toFinset] using (mem i j).symm,
          List.toFinset_card_of_nodup (nod i), Nat.cast_id]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReplace ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
open Function Window
public structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap
namespace CutDeck
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)
public def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2
theorem outer_iff {V : Type} {G : Map V} {f : V → L.R} (hm : G.Match (onPorts L.sock f))
    (d : Dart V) :
    L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  have : (onPorts L.sock f d).2 = (onPorts L.sock f (G.flip d)).1 :=
    congrArg Prod.fst (hm d).symm
  rw [outer, this, onPorts, onPorts, L.own, L.own]
public structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part (v : W.V) : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term (v : W.V) : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross (d : Dart W.V) : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k
public structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.ext_iff {b : ℕ} {D : Type} {rate cap : ℕ} {L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck b D rate cap} {x y : L.Desc} : Eq.{1} x y ↔ Eq.{1} x.rows y.rows := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Desc.ext {b : ℕ} {D : Type} {rate cap : ℕ} {L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck b D rate cap} {x y : L.Desc} : Eq.{1} x.rows y.rows → Eq.{1} x y := by cases x; cases y; intros; simp_all
variable {L}
namespace Desc
variable (d : L.Desc)
public def layout : L.Layout := d.spec.choose
public abbrev k := d.layout.k
public abbrev W : Window b d.k := d.layout.W
public abbrev row (v : d.W.V) : L.R := d.layout.row v
theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec
public def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)
public abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)
public abbrev size := d.rows.card
public abbrev terms := L.terms d.rows
public abbrev mass (q : ℕ) := L.mass q d.rows
public abbrev cost := L.cost d.rows
theorem card : Nat.card d.W.V = d.size := by
  rw [size, ← d.tab_row, Multiset.card_tab]
theorem small : d.size ≤ cap := d.card ▸ d.layout.small
theorem k_le : d.k ≤ 4 * d.size := by
  simpa [Nat.card_prod, d.card, mul_comm] using
    Nat.card_le_card_of_injective _ d.W.inj
theorem size_pos : 0 < d.size := d.card ▸ Nat.card_pos
theorem terms_zero : d.terms = 0 ↔ ∀ v, d.W.terminal v = none := by
  rw [terms, Knit.terms_zero, ← d.tab_row]
  simp [W, row, d.layout.term]
theorem k_pos (h : d.terms = 0) : 0 < d.k :=
  d.layout.pos (d.terms_zero.mp h)
end Desc
variable (L) in
theorem card_desc : Nat.card L.Desc ≤ (Nat.card L.R + 1)^cap :=
  (finite_card_soup (fun _ _ => Desc.ext) Desc.small).2
public instance : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1
theorem realize [HasOpenLift] {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id)
    (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hp := (hv.sound rfl hm).2
  have cut := (L.guarantee hv hm).2
  let p (v : V) := L.part (f v) = i
  let H := G.induce p
  have conn : H.Preconn := cut.part i
  let g (v : Subtype p) := f v.1
  let S (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have fixed (d) (hd : S d) : H.flip d = d := G.induce_flip_of_neg _ _ hd
  obtain ⟨k,stub,inj,range,lift⟩ := HasOpenLift.order H conn S fixed
  have sep (v : Subtype p) (ht : L.terminal (g v) ≠ none) :
      p (G.flip (v,0)).1 := by
    rw [hp.stub v.1 ht]
    exact v.2
  obtain ⟨v,hv⟩ := hi
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := H
    conn := conn
    stub := stub
    inj := inj
    fixed := fun s => fixed _ ((range _).mp ⟨_,rfl⟩)
    terminal := L.terminal ∘ g
    term_fixed := by
      intro u ht
      rw [show H = G.induce p from rfl, G.induce_flip_of_pos _ _ (sep u ht)]
      simp [hp.stub u.1 ht]
    sep := fun u ht h => (range _).mp h (sep u ht)
  }
  refine ⟨⟨Multiset.tab g, ⟨{
    k := k
    W := W
    row := g
    id := i
    part := fun u => u.2
    leader := ?_
    term := fun _ => rfl
    small := cut.small i
    cross := ?_
    inside := ?_
    lift := lift
    pos := ?_
  }, rfl⟩⟩, rfl⟩
  · obtain ⟨w,hw,hn⟩ := cut.leader v
    exact ⟨⟨w,hw.trans hv⟩, hn.trans hv⟩
  · rintro ⟨⟨u,hu⟩,j⟩
    refine (L.outer_iff hm (u,j)).trans (Iff.trans ?_ (range _).symm)
    change L.part (f u) ≠ _ ↔ L.part (f (G.flip (u,j)).1) ≠ i
    change L.part (f u) = i at hu
    rw [hu]
    exact ne_comm
  · rintro ⟨u,j⟩ hd
    have hn : p (G.flip (u.1,j)).1 := not_not.mp (fun h => hd ((range _).mpr h))
    dsimp only [W, H]
    rw [G.induce_flip_of_pos _ _ hn]
    exact hm (u.1,j)
  · intro he
    by_contra hk
    have all (w : V) : p w := (hp.preconn v w).induct hv (by
      intro u j hu
      by_contra hc
      obtain ⟨s,_⟩ := (range (⟨u,hu⟩,j)).mpr hc
      exact hk (Fin.pos s))
    obtain ⟨w,hw,_⟩ := hp.each ⟨0,L.pos⟩
    cases hw.symm.trans (he ⟨w,all w⟩)
public def flat (p : Multiset L.Desc) := p.bind Desc.rows
theorem cover [HasOpenLift] (c : L.Cfg x) :
    ∃ p : Multiset L.Desc, flat p = c.rows := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  let pid (v : V) := L.part (f v)
  let I := Set.range pid
  choose d hd using fun i : I => realize hv i i.2
  let e : ((i : I) × {v // pid v = i}) ≃ V := {
    toFun p := p.2.1
    invFun v := ⟨⟨pid v, v,rfl⟩,⟨v,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨v,h⟩⟩
      change pid v = i at h
      subst i
      rfl
    right_inv _ := rfl
  }
  have : Finite I := Set.finite_range pid
  refine ⟨Multiset.tab d, ?_⟩
  change _ = Multiset.tab f
  rw [flat, Multiset.bind, Multiset.map_tab, funext hd, ← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl
section
variable {I : Type} (d : I → L.Desc)
public abbrev arity (i : I) := (d i).k
public abbrev windows (i : I) : Window b (arity d i) := (d i).W
public abbrev present (v : Vert (windows d)) : L.R := (d v.1).row v.2
theorem tab_present [Finite I] :
    Multiset.tab (present d) = flat (Multiset.tab d) := by
  rw [Multiset.tab_sigma, flat, Multiset.bind, Multiset.map_tab,
      ← funext (fun i => (d i).tab_row)]
  rfl
theorem terminal_present :
    L.terminal ∘ present d = terminals (windows d) :=
  funext fun v => (Desc.layout (d v.1)).term v.2 |>.symm
public abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2
theorem cross (i : I) (p : Dart (windows d i).V) :
    L.outer (onPorts L.sock (present d) (Window.inc (windows d) i p)) ↔
      p ∈ Set.range (windows d i).stub :=
  (d i).layout.cross p
theorem glue_match {φ : Stubs (arity d) → Stubs (arity d)} (hinv : Involutive φ)
    (hφ : Fits φ (stubs d)) :
    (glue (windows d) φ hinv).Match (onPorts L.sock (present d)) :=
  (match_glue_iff ..).mpr ⟨fun i => (d i).layout.inside, hφ⟩
variable [Finite I]
theorem bal_flat :
    Bal L.sock (flat (Multiset.tab d)) ↔ InBal (Multiset.tab (stubs d)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    exact inBal_boundary (windows d) (s := onPorts L.sock (present d))
      L.outer (fun _ => ne_comm) (cross d) h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,glue_match d hinv hφ⟩
theorem id_injective (hv : L.Valid x (flat (Multiset.tab d))) :
    Injective (fun i => (d i).layout.id) := by
  rw [← tab_present] at hv
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  have hinj := (L.guarantee hv hm).1
  intro i j he
  obtain ⟨u,hu⟩ := (d i).layout.leader
  obtain ⟨v,hv⟩ := (d j).layout.leader
  have : (⟨i,u⟩ : Vert (windows d)) = ⟨j,v⟩ := hinj ((hu.trans he).trans hv.symm)
  exact congrArg Sigma.fst this
theorem desc_injective (hv : L.Valid x (flat (Multiset.tab d))) : Injective d :=
  fun _ _ h => id_injective d hv (congrArg (fun d => d.layout.id) h)
open Classical in
private theorem filter_flat (hv : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  symm
  refine Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective
    (fun v => ⟨⟨i,v⟩,(d i).layout.part v⟩) ?_, fun _ => rfl⟩
  constructor
  · intro v w h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨j,v⟩,he⟩
    have : j = i := id_injective d hv (((d j).layout.part v).symm.trans he)
    subst j
    exact ⟨v,rfl⟩
end
open Classical in
private theorem mem_flat {p : Multiset L.Desc} (hv : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d hv i
  · intro he
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp r.size_pos
    rw [← he, Multiset.mem_filter, ← tab_present, Multiset.mem_tab] at ha
    obtain ⟨⟨⟨i,v⟩,rfl⟩,ha⟩ := ha
    have : (d i).layout.id = r.layout.id := ((d i).layout.part v).symm.trans ha
    refine ⟨i,Desc.ext ?_⟩
    rw [← filter_flat d hv i, this, he]
theorem nodup {p : Multiset L.Desc} (hv : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d hv)
theorem unique {p q : Multiset L.Desc} (hv : L.Valid x (flat p))
    (he : flat p = flat q) : p = q := by
  have hq : L.Valid x (flat q) := he ▸ hv
  rw [Multiset.Nodup.ext (nodup hv) (nodup hq)]
  intro r
  rw [mem_flat hv, mem_flat hq, he]
public structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)
public noncomputable instance _inst_5783_finite_1 : {b : ℕ} → {D : Type} → {rate cap : ℕ} → {x : Fin b → Bool} → {L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck b D rate cap} → {c : L.Cfg x} → (self : L.Exhibit c) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.CutDeck.Exhibit.finite
theorem exhibit [HasOpenLift] (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨p,hp⟩ := cover c
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp (hp.symm ▸ c.valid.bal))
  exact ⟨⟨I,d,hp,φ,hinv,hφ⟩⟩
namespace Exhibit
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid
theorem inj : Injective P.d := desc_injective P.d P.valid
theorem tab : Multiset.tab (present P.d) = c.rows :=
  (tab_present _).trans P.rows
theorem tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d :=
  (unique P.valid (P.rows.trans hp.symm)).symm
public abbrev disk : Map (Vert (windows P.d)) := glue (windows P.d) P.φ P.inv
theorem realized : P.disk.Match (onPorts L.sock (present P.d)) :=
  glue_match P.d P.inv P.fits
theorem panel : P.disk.Panel (terminals (windows P.d)) := by
  rw [← terminal_present]
  exact (c.valid.sound P.tab P.realized).2
theorem stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))
theorem size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows, flat, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  rfl
theorem parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ (P.d i).size from (P.d i).size_pos)
theorem terms : ∑ i, (P.d i).terms = b := by
  refine Eq.trans ?_ c.valid.terms
  rw [← P.rows, flat, Knit.terms_bind, Multiset.map_tab, Multiset.sum_tab]
theorem mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows, flat, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
theorem cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows, flat, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
theorem bound [SparseGenus] : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let pid := L.part ∘ present P.d
  have hcut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have hb := hcut.bound 0 P.panel.sparse
  rw [mul_zero, add_zero] at hb
  rw [← P.tab, Multiset.card_tab]
  suffices (∑ i, (P.d i).k) = P.disk.cross pid by
    rw [this]; exact hb
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p := fun d => pid d.1 ≠ pid (P.disk.flip d).1)
    (fun i d => (L.outer_iff P.realized _).symm.trans (cross P.d i d))
  rw [Map.cross, ← Nat.card_congr e, Nat.card_sigma]
  simp [arity]
public abbrev Data (l : ℕ) := Boundary P.φ l
theorem data_card (l : ℕ) :
    Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..
end Exhibit
public def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule
theorem Exhibit.weight {c : L.Cfg x} (P : L.Exhibit c) {l : ℕ}
    (hs : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) L.toDeck P.inv c P.tab P.realized (fun v => hs (present P.d v))
public structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap (v : W.V) (s : (rule v).state) : |(rule v).wt s| ≤ 1
  e : ℤ
namespace Alt
variable {d : L.Desc} (a : Alt d)
public def size := Nat.card a.W.V
public def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum
public def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule
end Alt
public structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)
namespace Catalog
variable {E : Type} (C : L.Catalog E)
public abbrev J (d : L.Desc) := Fin (C.count d)
public abbrev Tag := (d : L.Desc) × C.J d
public abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W
public abbrev edge (t : C.Tag) := t.1.edge
public abbrev R := Vert C.win
public def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2
public def terminal (r : C.R) := (C.win r.1).terminal r.2
public abbrev sock := Zipper.sock C.win C.edge
public def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)
public def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)
public abbrev pack := Zipper.pack C.win
theorem bal_after (p : Multiset C.Tag) :
    Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [after, sock, Zipper.balanced, before, Multiset.map_tab, bal_flat]
theorem obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [after, observations_bind, before, flat, Knit.obs, observations_bind,
      Multiset.bind_map]
  congr 1
  funext t
  rw [Zipper.rows, observations_tab]
  exact (C.alt _ _).obs
theorem pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p :=
  Zipper.pack_flat ..
theorem after_pack {m : Multiset C.R} (h : Bal C.sock m) :
    C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h
private theorem sound_valid {V : Type} [Finite V] {G : Map V} {g : V → C.R}
    (hm : G.Match (onPorts C.sock g))
    {I : Type} [Fintype I] (f : I → C.Tag)
    (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  replace hv : L.Valid x (flat (Multiset.tab d)) := by
    rwa [before, Multiset.map_tab] at hv
  obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,hinv,hφ⟩
  have hf : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  rw [after, ← Zipper.tab_present] at he
  refine Map.Match.transfer
    (Zipper.matches_glue C.win C.edge f hinv hφ) hm he
    (Zipper.injective_sock C.win C.edge f hf P.stubs_inj) ?_
  change (glue (Zipper.windows C.win f) φ hinv).Panel (terminals _)
  exact glue_subs (W := windows d) (fun i => (C.alt _ _).subs) P.panel
theorem sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  have hb := bal_tab.mpr ⟨_,hm⟩
  obtain ⟨p,hp⟩ : ∃ p, C.after p = Multiset.tab g := ⟨_,C.after_pack hb⟩
  have hb' := (C.bal_after p).mp (hp.symm ▸ hb)
  have hr' : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs, ← C.obs_after p, hp, count_observations]
    exact hr
  have hn : C.before p ≠ 0 := by
    obtain ⟨v⟩ := hne
    have : g v ∈ C.after p := hp.symm ▸ Multiset.mem_tab.mpr ⟨_,rfl⟩
    obtain ⟨t,ht,_⟩ := Multiset.mem_bind.mp this
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
    have : a ∈ C.before p :=
      (Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,ht,rfl⟩,ha⟩)
    intro h
    rw [h] at this
    simp at this
  obtain ⟨x,hv,_⟩ := Knit.existsUnique_valid hb' hr' hn
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  exact C.sound_valid hm f hp hv
open Classical in
public def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = Classical.ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2
theorem valid_after (p : Multiset C.Tag) :
    C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have he : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  change C.output.toKnit.Valid x (C.after p) ↔ L.toDeck.toKnit.Valid x (C.before p)
  have hout := C.output.toKnit.valid_obs (x := x) (C.after p)
  have hin := L.toDeck.toKnit.valid_obs (x := x) (C.before p)
  refine hout.trans (Iff.trans ?_ hin.symm)
  exact and_congr (C.bal_after p) (he ▸ Iff.rfl)
public def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows), (C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩
section
variable {c : L.Cfg x} (P : L.Exhibit c)
public abbrev Choices := (i : P.I) → C.J (P.d i)
public abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩
public abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)
theorem before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before, tags, Multiset.map_tab]
  exact P.rows
public def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j), by
    rw [C.valid_after, C.before_tags]
    exact c.valid⟩
theorem back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  apply Knit.Cfg.ext
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after, C.before_tags]
private theorem lift_multiset {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X}
    (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : (i : I) → Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq h
  rw [← funext hg]
  exact ⟨fun i => (g i).2, rfl⟩
theorem surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have e : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,hj⟩ := lift_multiset e
  exact ⟨j,Knit.Cfg.ext _ ((congrArg C.after hj).trans (C.after_pack u.valid.bal))⟩
theorem injective : Injective (C.expand P) := by
  intro j k h
  have he : C.tags P j = C.tags P k := by
    rw [← C.pack_after (C.tags P j), ← C.pack_after (C.tags P k)]
    exact congrArg (fun u => C.pack u.rows) h
  have ht : C.tag P j = C.tag P k :=
    Multiset.tab_ext P.inj (p := Sigma.fst) (fun _ => rfl) (fun _ => rfl) he
  exact funext fun i => eq_of_heq (Sigma.mk.inj (congrFun ht i)).2
public def equiv : C.Choices P ≃ {u // C.back u = c} :=
  Equiv.ofBijective (fun j => ⟨C.expand P j,C.back_expand P j⟩) ⟨
    fun _ _ h => C.injective P (congrArg Subtype.val h),
    fun u => (C.surj P u.1 u.2).imp fun _ h => Subtype.ext h⟩
theorem equiv_apply (j : C.Choices P) : (C.equiv P j).1 = C.expand P j := rfl
end
theorem charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact .inl rfl
  · exact .inr rfl
theorem cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let := Fintype.ofFinite (C.win t).V
  erw [Knit.cost, Zipper.rows, Multiset.map_tab, Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single Classical.ofNonempty]
  · rw [if_pos rfl]
  · exact fun _ h => if_neg h
variable {c : L.Cfg x} (P : L.Exhibit c)
theorem size (j : C.Choices P) :
    (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after _).card = _
  rw [after, tags, Multiset.card_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, Zipper.rows, Multiset.card_tab]
  rfl
theorem mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after _) = _
  erw [after, tags, Knit.mass_bind, Multiset.map_tab, Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass, Zipper.rows, Multiset.map_tab]
  rfl
theorem cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after _) = _
  erw [after, tags, Knit.cost_bind, Multiset.map_tab, Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _
theorem weight {l : ℕ} (hs : ∀ d j v, ((C.alt d j).rule v).Small l)
    (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) C.output P.inv _
    (Zipper.tab_present ..)
    (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => hs (P.d v.1) (j v.1) v.2)
end Catalog
end CutDeck
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReset ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
public structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)
theorem Well.card {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  le_trans (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)) (h.records K)
public structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)
public def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K
theorem overhead_mono {e n' Z' d d' : ℕ}
    (hn : n ≤ n') (hZ : Z ≤ Z') (hd : d ≤ d') :
    overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega
section
variable [NeZero b] {U : Kit b D}
public structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)
namespace Reset
variable (p : Reset U rate K w Z n)
public abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))
public def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩)
public abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
public def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))
public abbrev Tile := {e // p.test e}
public abbrev data (r : p.Tile) : Profile b D K Z := r.1.self.1
public def terminal (r : p.Tile) := (p.data r).1
public def name (r : p.Tile) := p.cert.name r.1.self.2.1
public def part (r : p.Tile) := p.sep.key r.1.self.2.2
public abbrev sock (r : p.Tile) := r.1.sock
public def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
variable {V : Type}
theorem realize {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    (f v).1 = G.env (fun u => (f u).1.self) v :=
  (Map.match_env (e := fun u => (f u).1)).mp hm v
theorem pass {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    p.test (G.env (fun u => (f u).1.self) v) :=
  p.realize hm v ▸ (f v).2
theorem sound [Finite V] (hne : Nonempty V)
    {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f))
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).1.self.2.1
  have hc (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) :=
    (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc (Classical.choice hne)
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val (hr.1 ⟨u,hu⟩ ⟨v,hv⟩)⟩ c hc
  refine ⟨⟨?_,hp⟩,hi,
    p.sep.cut G (p.name ∘ f) hi (fun u => (f u).1.self.2.2) (fun u => (p.pass hm u).2),
    hs⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a => p.cert.name a.1.2.1) he))
    (congrArg (fun a : Dart p.Label => a.2) he)
theorem unique_lift [Finite V] {G : Map V} (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t (v : V) := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  have hi := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ hi
  let l (v : V) : p.Label := (a v,c v,s v)
  refine ⟨fun v => ⟨G.env l v,hc v,hcert v⟩,
    ⟨(fun _ => rfl), G.match_env_of l⟩, ?_⟩
  rintro f ⟨ha,hm⟩
  have he : (fun v => (f v).1.self.2.1) = c := uc _ (fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1)
  have he' : (fun v => (f v).1.self.2.2) = s := us _ (fun v => by
    rw [← he]
    exact (p.pass hm v).2)
  have : (fun v => (f v).1.self) = l :=
    funext fun v => Prod.ext (ha v).symm (Prod.ext (congrFun he v) (congrFun he' v))
  exact funext fun v => Subtype.ext ((p.realize hm v).trans (by rw [this]))
variable [Finite D]
public def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    exact ⟨hi,hc⟩
public def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2
theorem full_ext {r s : p.deck.full.R} (hrt : r.1 = s.1)
    (hs : p.proj.forget r = p.proj.forget s) : r = s := by
  obtain ⟨r,a⟩ := r
  obtain ⟨s,b⟩ := s
  change r = s at hrt
  subst s
  exact congrArg _ (Subtype.ext hs)
public def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    change (Multiset.tab f).card ≤ _ at hs
    rw [Multiset.card_tab] at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    refine ⟨(fun v => ⟨t v, f v, ha v⟩), ⟨(fun _ => rfl),
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩, ?_⟩
    rintro g ⟨hf,hg⟩
    have : (fun v => (g v).1) = t := hu _ ⟨
      (fun v => by rw [comp_apply, ← hf]; exact (g v).2.2),
      (p.deck.toDeck.match_full.mp hg).1⟩
    exact funext fun v => p.full_ext (congrFun this v) (hf v)
theorem deck_heat (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem states (r : p.deck.R) :
    Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r + 1)*w) := by
  refine le_trans ?_ (p.well.records _)
  exact Nat.card_le_card_of_injective (fun s => ⟨s.1, (p.proj.heat ⟨r,s⟩).le⟩)
    (fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e)
theorem footprint {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.deck.R + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  let maxLabel :=
    (n+1) * (2 * ((K+1) * (2*Z+1)^Nat.card D)) *
      ((n+n+2)^1000 * (n+2)^e)
  have c : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have lab : Nat.card p.Label ≤ maxLabel := by
    unfold Label Profile maxLabel
    simp only [Nat.card_prod, show Nat.card (Option (Fin b)) = b+1 by simp,
      Nat.card_fin, Nat.card_fun, c,
      show Nat.card Bool = 2 by simp]
    gcongr
    exact p.cert.card.trans (by gcongr)
  change _ ≤ (maxLabel * (maxLabel * 4)^4 + 2)^K
  have r : Nat.card p.deck.R ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at r
  gcongr
  exact r.trans (by gcongr)
theorem ready {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound (hv.nonempty rfl) hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).2)
  vocabulary := (p.footprint hb hsep).trans hc
  states := p.states
  small r := {
    card := (p.states r).trans (by
      have := p.deck_heat r
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega)))
    fst s i := (le_max_left ..).trans_lt (p.max_send s.1 i)
    snd s i := (le_max_right ..).trans_lt (p.max_send s.1 i)
    wt := p.deck.cheap r
  }
  clean r h := {
    card := (p.states r).trans (by
      rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega))
    fst s i := (le_max_left ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    snd s i := (le_max_right ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    wt := p.deck.cheap r
  }
end Reset
end
theorem reset [Finite D] [HasPanelCert] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  have : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  let p : Reset U rate K w Z n := {
    well := h
    cert := cert
    sep := sep
    send := send
    same := hs
    max_send := by
      intro r i
      refine (h₁ r i).trans_le ((Nat.mul_le_mul_right _ h.card).trans ?_)
      rw [show 16 = 2^4 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [two_mul, mul_add]
      have : w ≤ (K+1)*w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    max_clean := by
      intro r hr i
      refine (h₂ r hr.le i).trans_le ((Nat.mul_le_mul_right _ (h.records 0)).trans ?_)
      rw [show 8 = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  }
  exact ⟨p.deck, ⟨p.refines⟩, p.ready hb hsep hc⟩
theorem card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (hm : Nat.card X ≤ m) (hn : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m * n := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _i : X, n := Finset.sum_le_sum fun i _ => hn i
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n hm
namespace Init
variable (S : Slab b)
public def socket (v : S.V) (i : Port) : Socket (Dart S.V) :=
  ((v,i), S.G.flip (v,i))
theorem socket_match : S.G.Match (onPorts (socket S) id) := by
  intro d
  simp [socket, onPorts]
theorem socket_inj : Injective (onPorts (socket S) id) :=
  fun _ _ h => congrArg Prod.fst h
theorem uniform [DecidableEq S.V] {m : Multiset S.V}
    (hm : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have h1 {x : S.V} {i : Port} (y j) (e : socket S y j = socket S x i) :
      y = x ∧ j = i :=
    Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    (fun d => hm.count_eq h1 h1 (socket_match S d))
theorem canonical (r : Fin b) {m : Multiset S.V} (hne : m ≠ 0)
    (hm : Bal (socket S) m) (hr : (m.map S.terminal).count (some r) ≤ 1) :
    m = Multiset.tab id := by
  classical
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  have hup : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    have h := le_trans (Multiset.count_le_card v _) hr
    simpa [Multiset.count_filter, hv] using h
  rw [Multiset.ext]
  intro u
  have : m.count u = 1 := le_antisymm
    (le_trans (uniform S hm u v).le hup)
    (le_trans (Multiset.count_pos.mpr hw) (uniform S hm w u).le)
  rw [this, Multiset.count_tab]
  simp
public abbrev R := (v : S.V) × (S.rule v).state
public def sock (r : R S) (i : Port) :=
  Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)
variable {V : Type}
theorem canonical_of [Finite V] (hne : Nonempty V) (r : Fin b)
    {G : Map V} {f : V → R S}
    (hm : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun r => S.terminal r.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne, ← Multiset.card_eq_zero, Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G, fun d => (Socket.pair_swap.mp (hm d)).1⟩
  · simpa using hr
variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)
public def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne ⟨0,hb⟩ hm hr
    rw [Multiset.map_tab] at h
    have pm : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := (socket_match S).transfer pm h.symm (terminal := S.terminal)
      (socket_inj S) S.panel
    refine ⟨fun _ _ e => hi ?_,hp⟩
    exact congrArg (fun p : Socket (Dart S.V × ℕ) => (p.1.1,p.2.1)) e
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2
theorem rows_map {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  exact canonical_of S (hv.nonempty rfl) ⟨0,hb⟩ hm hv.roots.le
public abbrev Assignment := (v : S.V) → (S.rule v).state
public abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
public def Good (x : Fin b → Bool) (a : Assignment S) : Prop :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i
theorem good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨hm,hx⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,hm d⟩⟩,
      ?_, Knit.exposes_tab.mpr hx⟩
    exact Knit.roots_eq_of_panel (G := S.G) S.panel
  · intro hv
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    have pm : G.Match (onPorts (socket S) id) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain rfl := pm.unique (socket_match S) (socket_inj S)
    exact ⟨fun d => (Socket.pair_swap.mp (hm d)).2, Knit.exposes_tab.mp hv.exposes⟩
private theorem tile_exists {m : Multiset (R S)}
    (he : m.map Sigma.fst = Multiset.tab id) :
    ∃ a, Multiset.tab (tile S a) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq he
  have h (v : S.V) : ∃ s, (⟨v,s⟩ : R S) = g v :=
    (show ∀ (r : R S), r.1 = v → ∃ s, (⟨v,s⟩ : R S) = r from
      by rintro ⟨_,s⟩ rfl; exact ⟨s,rfl⟩) _ (hg v)
  choose a ha using h
  exact ⟨a,congrArg _ (funext ha)⟩
theorem value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite (Assignment S)
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S,
      if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun a _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good S x) _ (by simp)]
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x :=
    ⟨_, (good_iff S hb hs ..).mp a.2⟩
  have hf : Bijective f := by
    constructor
    · intro a c h
      have he : tile S a = tile S c :=
        Multiset.tab_ext injective_id (p := Sigma.fst)
          (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows h)
      exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun he v)).2)
    · intro c
      obtain ⟨a,ha⟩ := tile_exists S (rows_map S hb hs c)
      exact ⟨⟨a,(good_iff S hb hs ..).mpr (ha.symm ▸ c.valid)⟩, Knit.Cfg.ext _ ha⟩
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun a => ?_
  change _ = (kit S hb hs).weight (Multiset.tab _)
  erw [Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
theorem size {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map S hb hs, Multiset.card_tab]
  exact hs.size
theorem mass {x : Fin b → Bool} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  refine le_trans ?_ (size S hb hs c)
  simp [Knit.mass, kit]
theorem well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card (kit S hb hs).R :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * 2^u := card_semidirect hs.size (fun v => (hs.small v).card)
      _ ≤ 2^w := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
theorem cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost, kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, zero_add, ih]
public def gate : CostGate Unit := ⟨fun _ => 1, fun _ => 0, ()⟩
end Init
variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
public def volume {L : ∀ i, Knit (b i) D} (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) : ℕ :=
  ∑ i, (L i).mass q (c i).rows
public def bill {L : ∀ i, Knit (b i) D} (c : ∀ i, (L i).Cfg (x i)) : D → ℤ :=
  ∑ i, (L i).cost (c i).rows
theorem size_le_volume {L : ∀ i, Knit (b i) D} {q : ℕ} (hq : 0 < q)
    (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c :=
  Finset.sum_le_sum fun _ _ => Knit.card_le_mass _ hq _
section
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
theorem volume_proj (q : ℕ) (u : ∀ i, (U i).Cfg (x i)) :
    volume q (fun i => (p i).cfg (u i)) = volume q u := by simp [volume]
theorem bill_proj (u : ∀ i, (U i).Cfg (x i)) :
    bill (fun i => (p i).cfg (u i)) = bill u := by simp [bill]
end
public def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}
theorem Budgeted.of_proj {U L : ∀ i, Kit (b i) D}
    (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) :
    Budgeted U G x j q N P := by
  intro u
  rw [← volume_proj p, ← bill_proj p]
  exact h _
theorem Budgeted.on_deck {L : ∀ i, Deck (b i) D}
    (h : Budgeted (fun i => (L i).full) G x j q N P) (c : ∀ i, (L i).Cfg (x i))
    (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) :
    volume q c ≤ N := by
  rw [Finset.prod_ne_zero_iff] at hw
  choose u hu using fun i => (L i).lift_weight (hw i (Finset.mem_univ _))
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact (h u hc).1
theorem card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ b i from hb i)
namespace Init
variable {u : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)
theorem bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      cash j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  classical
  have ha : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue, cost, Finset.sum_const_zero, ha, ↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  simp [CostGate.exponent]
theorem budgeted (h : (∑ i, b i) * n ≤ N) (hP : ∀ e, P e) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  intro c _
  refine ⟨le_trans ?_ h,hP _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))
end Init
theorem Ready.count {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n)
    (hq : 0 < q) (hK : 0 < K) (hw : 0 < w) (hN : (∑ i, b i) ≤ N)
    (A : Finset (∀ i, (L i).Cfg (x i))) (hA : ∀ c ∈ A, volume q c ≤ N) :
    A.card ≤ 2^(2*w*N) := by
  have hc (i) : Nat.card (L i).R ≤ 2^w - 2 := by
    exact Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  have count := card_soups hc
    (f := fun c : A => fun i => (c.1 i).rows)
    (fun _ _ e => Subtype.ext (funext fun i => Knit.Cfg.ext _ (congrFun e i)))
    (fun c => (size_le_volume hq c.1).trans (hA _ c.2))
  have hI := (card_le_terms fun i => (L i).pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _), ← pow_mul] at count
  refine count.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_comm 2 w, mul_assoc, two_mul]
  gcongr
theorem Well.tiny_trim {b : ℕ} {U : Kit b D} (h : Well U K w Z n)
    {width height : ℕ} (hr : (K+1)*w + 3 ≤ width) (hz : Z ≤ 2^height) :
    Tiny U.trim width height where
  records := h.card.trans (Nat.pow_le_pow_right (by decide) (by omega))
  finiteKey := inferInstance
  alphabet := by
    calc
      _ ≤ Nat.card U.R * 8 := U.card_trim_key
      _ ≤ 2^((K+1)*w + 3) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h.card
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  charge r d := (h.charge r d).trans (by exact_mod_cast hz)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarExpand ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
open CutDeck
public structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K
public def patchBits (w : ℕ) := 2*w
namespace Params
variable (p : Params)
public def rate := 12*p.a
public def q := 4*p.a*(p.K+1)
public def damage := 48*p.a*p.K * p.q^p.K
public def B := 2*p.damage
public def F := 1000*(p.K+1)
public def C := p.F*(12*p.K) + 2*p.F + 4
public def L := max (8*p.B*(p.C+2)) (2*p.M+1)
public def H := 2*p.B*p.L
public def bits (w : ℕ) := p.F * patchBits w
theorem qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) (Nat.succ_pos _)
theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))
theorem rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos
theorem ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)
theorem lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML
theorem LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)
public def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0
public def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0
theorem low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> simp
end Params
variable {D : Type}
public structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0
theorem GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (ha : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ
public inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq
public instance : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩
public abbrev Extended (D : Type) := D ⊕ Field4
theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Field4),
    show Fintype.card Field4 = 4 from by decide]
public def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e
theorem four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hn : |n| ≤ A) (hl : |l| ≤ A) (he : |e| ≤ A) :
    ∀ d, |four old v n l e d| ≤ A := by
  rintro (d|f)
  · exact h d
  · cases f <;> assumption
namespace Params
variable (p : Params)
public def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent
public def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)
public def depth (w N : ℕ) := 2*p.L * patchBits w * N
theorem gate_ok {w N S : ℕ} {G : CostGate D}
    (h : GateOK G S) (hw : 0 < w) (hd : p.depth w N ≤ S) :
    GateOK (p.gate w N G) S := by
  have hL : p.L * patchBits w * N ≤ S :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))) hd
  have hN : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans hL
  refine ⟨four_bound h.slope (by simp) (by simp) (by simp) (by simp),
    four_bound h.limit (by simpa) ?_ (by simpa) (by simp), rfl, rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hL
section
variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)
theorem exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, gate, tariff, four, Finset.sum_add_distrib, add_assoc]
theorem sum_low : ∑ i, p.low w (e i) =
    Finset.card {i | 2*e i ≤ -(p.L:ℤ) * patchBits w} := by simp [low]
theorem sum_high : ∑ i, p.high w (e i) =
    Finset.card {i | 2*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by simp [high]
private theorem forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔
      (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun d => h _,h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨h,_,_,_,_⟩ (d|f)
  · exact h d
  · cases f <;> assumption
theorem accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
    G.Accept j (∑ i, old i) ∧ (∑ i, m i) ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept, forall_fields]
  simp only [Finset.sum_apply, gate, tariff, four, zero_mul, add_zero, one_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    CostGate.Accept, Clip, CostGate.exponent, ← sum_low]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  apply and_congr Iff.rfl
  omega
end
variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}
public def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)
public structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e
theorem wide (h : Ready U w Z n) (r : U.R) :
    (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))
private def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0
private theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : p.q * (cooled p d).mass p.q ≤ d.mass p.q + p.q * p.K := by
    change p.q * (Multiset.tab fun v => p.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (p.q ^ g v + p.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [q, mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : p.q ≤ d.mass p.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => p.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega
private theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    omega
  shrink := (cooled_shrink p d hf).trans (by unfold allowance; omega)
section
variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))
private def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e
private theorem mild {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ) * patchBits w := by
  have he := h
  simp [low, high] at he
  constructor
  · have hL : 2*(p.M:ℤ) * patchBits w ≤ (p.L:ℤ)*patchBits w := by
      exact_mod_cast Nat.mul_le_mul_right (patchBits w) p.ML.le
    linarith
  · unfold H
    push_cast
    omega
private theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤
      2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      have : 4*p.a*(3*d.k) = p.rate*d.k := by unfold rate; ring
      omega
    · rename_i he
      have : t.n ≤ 12*p.K := by
        have := t.size
        have := d.k_le
        have := d.small
        omega
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      exact le_of_eq (by unfold damage; ring)
end
public def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)
private theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, Expands (d.value y) (fun i => (a i).e) (fun i => (a i).value y) := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change Expands (d.value y) (fun _i : Fin 1 => 0) (fun _ => d.value y)
    cases flavor <;> simp [Expands]
  push Not at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (by have := hf.2 v; omega)
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc,
    fun i => fresh_bounds p d hd (t i) (ht i), he⟩
public structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    Expands (d.value y) (fun i => (A.alt d i).e) (fun i => (A.alt d i).value y)
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e
theorem catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using alternatives p h patch
  exact ⟨⟨c,a, fun d i => p.tariff w G d.cost (d.mass p.q) (a d i).e⟩,
    h,hc,ha,he,fun _ _ => rfl⟩
public def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w
namespace Correct
variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h
theorem size [HasOpenLift] {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size :=
      Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)
theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)
omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let e : {r // L.full.heat r ≤ t} ≃
      ((r : {r // L.heat r ≤ t}) × (L.rule r.1).state) := {
    toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)
theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; ring_nf; omega)
theorem desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, p.q^p.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right p.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small
theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small
theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    constructor
    · refine le_trans ?_ (h.alt d i).lower
      rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
        (p.LH.trans (Nat.le_add_right _ p.M))).trans (show (p.H+p.M)*patchBits w ≤ Z by omega)
    · refine (h.alt d i).upper.trans ?_
      exact_mod_cast (show (p.H+p.M)*patchBits w ≤ Z by omega)
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  refine four_bound (fun f => (h.desc_cost d f).trans (by omega)) ?_ ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have := h.desc_mass d
    omega
  · rw [abs_neg]
    exact (h.desc_cost ..).trans (by omega)
  · rw [abs_of_nonneg (by positivity)]
    have : (p.B:ℤ) * p.low w (A.alt d i).e ≤ p.B := by
      exact_mod_cast Nat.mul_le_mul_left p.B (p.low_le_one w (A.alt d i).e) |>.trans
        (Nat.mul_one _).le
    omega
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans (by omega)))
theorem well [HasOpenLift] (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw
omit h in
private theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left p.F hc).trans (by unfold C; omega))
theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (by omega)) y
theorem factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y
theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))
end Correct
variable {I : Type} [Fintype I]
    {N S : ℕ} {G : CostGate D} {j : ℤ}
theorem joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N)
    (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(2 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, Expands (x y i) (e i) (v y i)) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j
        (∑ i, p.tariff w G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  classical
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits w * N)
    (k := 2 * p.bits w * N) ?_ (by simpa using hy) ?_
  · intro y _
    have h := expands_prod p.B p.C p.L (patchBits w) N _ e (v y)
      (x y) p.bpos (Nat.mul_pos (by decide) hw) (le_max_left ..)
      (hg.nonpos ha) hc hj (hx y) (hv y) (hex y)
    rw [Finset.sum_filter] at h
    simp only [CostGate.coeff, accept_sum, exponent_sum,
      ha, hm, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Int.cast_prod]
    exact h
  · unfold C bits
    ring_nf
    omega
theorem joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N)
    (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N)
    (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (hclip : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ) * patchBits w ≤ e i)
    (hlocal : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  constructor
  · have lo := hclip.2.1
    have hi := hclip.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
    rw [← sum_low, B, mul_assoc] at lo
    rw [← sum_high] at hi
    change (2*p.damage) * (∑ i, p.high w (e i)) ≤ N at hi
    rw [mul_assoc] at hi
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [mul_add p.damage, mul_assoc] at h
    omega
  · have h := hclip.lower he hc
    unfold depth
    push_cast
    simpa only [neg_mul] using h
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
namespace Step
open Classical CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}
public abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}
variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))
public abbrev Parts := (i : I) × (P i).I
public abbrev desc (s : Parts P) := (P s.1).d s.2
public abbrev J (s : Parts P) := (A s.1).J (desc P s)
public abbrev Choices := ∀ s, J A P s
public abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t
public def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))
public abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)
public abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)
theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q
theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms
theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost
theorem arity [SparseGenus] : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)
theorem data_count [SparseGenus] (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(2 * p.bits w * N) := by
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (P i).data_card (p.bits w))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have h := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans hv)
  rwa [Fintype.sum_sigma] at h
theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h
theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)
theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]
theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]
theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]
include P in
theorem fiber [SparseGenus] (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw hg (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)
theorem bound_next [SparseGenus] (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨-,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans hv) (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) hclip
    (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)
variable [HasOpenLift]
theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩
variable [SparseGenus]
theorem bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hw ht z ha
theorem budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩
omit h [HasOpenLift] [SparseGenus] in
private theorem sum_near {X : Type} [Fintype X] {f g : X → ℝ}
    {n m k : ℕ} (B : Finset X) (hf : ∀ x, x ∉ B → f x = 0)
    (hg : ∀ x, x ∉ B → g x = 0)
    (hb : ∀ x ∈ B, Near (err n) (f x) (g x))
    (hc : B.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ x, f x) (∑ x, g x) := by
  rw [← Finset.sum_subset (B.subset_univ) (fun x _ => hf x),
    ← Finset.sum_subset (B.subset_univ) (fun x _ => hg x)]
  exact Near.sum_budget hb hc hm
theorem near {P : ℤ → Prop}
    (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err (2*N))
      (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  refine sum_near (n := 4 * patchBits w * N) (k := 2*w*N) B ?_ ?_ ?_ ?_ ?_
  · intro c hc
    unfold CostGate.coeff
    split
    · rename_i ha
      have hz : ∏ i, (L i).weight (c i) = 0 := by
        by_contra hz
        exact hc ((hB c).mpr ⟨ha,hb.on_deck c ha hz⟩)
      rw [hz, Int.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro c hc
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    · rename_i ha
      exact False.elim (hc ((hB c).mpr (descend h u ha)))
    · rw [zero_mul]
  · intro c hc
    obtain ⟨ha,hv⟩ := (hB c).mp hc
    exact fiber (fun i => Classical.choice (exhibit (c i))) h hw hg ha hv
  · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
      (fun c hc => ((hB c).mp hc).2)
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)
end Step
namespace Params
variable (p : Params)
public def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m
public def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)
public def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)
public def dim (r : ℕ) := 1 + 4*r
public def terminals (z : ℕ) (s : Scale) := s.N * s.B z
public def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)
public structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (w : ℕ) : s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)
variable (m z t : ℕ) (s : Scale)
theorem width_mono : Monotone (width t s) := by
  intro x y h
  unfold width
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
theorem start_width (r) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)
theorem area_mono : Monotone (area m s) := by
  intro x y h
  unfold area
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)
theorem cap_mono : Monotone (p.cap t s) := by
  intro x y h
  unfold cap
  gcongr
  omega
theorem dim_mono : Monotone dim := by intro x y h; unfold dim; omega
theorem quota_anti : Antitone (p.quota z s) := by
  intro x y h
  unfold quota
  gcongr
  exact p.apos
theorem quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos)
    (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
theorem quota_step {r} (hr : r < s.T) :
    p.quota z s r = p.a * p.quota z s (r+1) := by
  rw [quota, quota, show s.T-r = s.T-(r+1)+1 by omega, pow_succ', mul_assoc]
theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by
  simp [quota, terminals]
namespace Plan
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))
theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)
theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))
theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)
theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr
theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))
theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)
end Plan
variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))
public structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) (cash j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)
public noncomputable instance _inst_6ade_finite_1 : ∀ {flavor : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor} [inst : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Working flavor] {p : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params} {m z t : ℕ} {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {X : Type} {b : X → ℕ} {S : (x : X) → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab (b x)} {r : ℕ} (self : p.Stage m z t s S r), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.Stage.finite
namespace Plan
variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π
theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)
theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch _ (start_width _ _ _)) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [if_neg (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)
theorem finish (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z t S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim π.final_width π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [if_neg s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩
theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep (area m s r)
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)
end Plan
open Filter
public abbrev large : Filter Scale := comap Scale.T atTop
theorem large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ he => he.symm ▸ h)
theorem large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 := by
  filter_upwards [large_T i] with s h
  rw [s.B_one]
  exact h.trans Nat.lt_two_pow_self.le
public def Cost (d : ℕ) (x : Scale → ℕ) : Prop :=
  ∀ᶠ s in large, x s ≤ 2^(s.T^d)
namespace Cost
variable {d e : ℕ} {x y : Scale → ℕ}
theorem const (x : ℕ) : Cost 1 (fun _ => x) := by
  simpa [Cost, Scale.B_one] using large_B x
theorem B (i : ℕ) : Cost 2 (fun s => s.B i) := by
  filter_upwards [large_T i] with s h
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
private theorem budget (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => max (x s + y s) (x s * y s)) := by
  filter_upwards [hx,hy,large_T 2] with s h₁ h₂ hs
  let m := s.T^(d+e)
  have hm : 2 ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ m from Nat.pow_pos s.T_pos)
  have hx' : x s ≤ 2^m := h₁.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  have hy' : y s ≤ 2^m := h₂.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  calc
    _ ≤ 2^m * 2^m := by
      refine max_le ?_ (Nat.mul_le_mul hx' hy')
      refine (Nat.add_le_add hx' hy').trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hm
    _ ≤ _ := by
      rw [← pow_add, ← mul_two, pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
theorem add (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s + y s) :=
  (budget hx hy).mono fun _ h => (le_max_left ..).trans h
theorem mul (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s * y s) :=
  (budget hx hy).mono fun _ h => (le_max_right ..).trans h
theorem pow_aux (hx : Cost d x) (hy : ∀ᶠ s in large, y s ≤ s.T^e) :
    Cost (d+e) (fun s => x s ^ y s) := by
  filter_upwards [hx,hy] with s h₁ h₂
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h₂)
theorem pow (hx : Cost d x) (n : ℕ) : Cost (d+1) (fun s => x s ^ n) :=
  hx.pow_aux (by simpa using large_T n)
theorem powT (hx : Cost d x) : Cost (d+1) (fun s => x s ^ s.T) :=
  hx.pow_aux (by simp)
theorem below (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      ((show 10^3 ≤ horizon by
        rw [horizon_eq]
        exact Nat.pow_le_pow_right (by decide) (by decide)).trans s.far_large)))
    s.T_small
theorem close (hx : Cost d x) (h : d ≤ 1000) :
    ∀ᶠ s in large, x s ≤ 2^(s.B 1) :=
  hx.mono fun s h' => h'.trans (Nat.pow_le_pow_right (by decide) (below s h).le)
end Cost
theorem dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s h
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ h)
theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl
theorem width_slack (C Z : ℕ) :
    ∀ᶠ s in large, Z + C * width t s s.T ≤ s.B (t+14) := by
  filter_upwards [large_B (Z+C)] with s h
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _
theorem initial_slack :
    ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m] with s h
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _
theorem area_cost : Cost 5 (fun s => area m s s.T) :=
  (Cost.const 12).powT.mul (Cost.B m)
theorem cap_cost : Cost 5 (fun s => p.cap t s s.T) :=
  (Cost.const (p.K+2)).powT.mul (Cost.B (t+50))
theorem label_slack (e : ℕ) :
    ∀ᶠ s in large,
      overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have area := area_cost m
  have cap := cap_cost p t
  have one := Cost.const 1
  have two := Cost.const 2
  have profile :=
    (area.add one).mul (two.mul
      ((Cost.const (p.K+1)).mul (((two.mul cap).add one).pow_aux dim_bound)))
  have cert :=
    (((area.add area).add two).pow 1000).mul ((area.add two).pow e)
  have label := profile.mul cert
  exact (((label.mul ((label.mul (Cost.const 4)).pow 4)).add two).pow p.K).close (by decide)
theorem depth_slack :
    ∀ᶠ s in large,
      p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Cost.const (2*p.L)).mul ((Cost.const 2).mul (Cost.B (t+13)))
  have y := (Cost.const p.a).powT.mul ((Cost.B z).mul (Cost.B 1))
  filter_upwards [(x.mul y).close (by decide)] with s h
  have h' : 2^(s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by omega))
  rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
  exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans h'))
theorem plan (e : ℕ) (ha : p.a = 2^(m+1))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∃ T, ∀ s : Scale, T ≤ s.T → p.Plan m z t s e := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp patch
  suffices h : ∀ᶠ s in large, p.Plan m z t s e by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨T, fun s hs => hT s.T hs s rfl⟩
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, large_B w, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hw' hdim hwidth hcap
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · intro u hu
    exact hw _ (((hw'.trans hb).trans hu).trans (by unfold patchBits; omega))
  · rw [add_comm]
    exact hwidth.trans (s.B_mono (by omega))
end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
theorem PatchImpliesCompression.stepFlavor
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := by
  intro patch m z t _
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme (12 * 2^(m+1))
  obtain ⟨M, -, exp⟩ := patch K
  let p : Grammar.Params := ⟨2^(m+1), K, M, Nat.pow_pos (by decide), hK⟩
  obtain ⟨T,hT⟩ := p.plan m z t e rfl (exp p.L p.H p.ML (p.ML.trans_le p.LH))
  exact ⟨T, fun s hs _ _ _ => (hT s hs).compress sep⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := PatchImpliesCompression.stepFlavor
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Codec
public def port : Codec Port := Codec.fin 4
public def env {α : Type} (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv
variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}
@[simp] theorem len_port : port.len = 2 := by
  change Nat.card (Fin (Nat.clog 2 4)) = _
  rw [Nat.card_fin]
  decide
theorem fast_port : port.Fast w 3 := by
  simpa using Codec.fast_short (c := port) (w := w) (by rw [len_port]; omega)
theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl
theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1
theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i
theorem Fast.env (h : c.Fast w k) :
    c.env.Fast w (5*k+24) :=
  ((h.prod (.pi fun _ => h.prod fast_port)).equiv Env.equiv).mono (by rw [Nat.card_fin]; omega)
@[simp] theorem len_env : c.env.len = c.len + 4 * (c.len + 2) := by
  simp [env, len_pi]
end Codec
namespace Scale
public abbrev mesoNames (s : Scale) := 2 ^ s.B (10^20)
public abbrev mesoShrink (s : Scale) := s.B (2*gap)
public abbrev mesoSize (s : Scale) := s.B (10^950)
public abbrev mesoBudget (s : Scale) := s.B (10^100)
public abbrev mesoWidth (s : Scale) := s.B 1000
end Scale
public structure MesoScheme (s : Scale)
    extends SepScheme s.mesoNames s.mesoShrink s.mesoSize where
  codec : Codec alphabet
  fast : codec.Fast s.mesoWidth s.mesoBudget
  key_easy : (Codec.fin s.mesoNames).Easy s.mesoWidth codec.src s.mesoBudget key
  test_easy : Test s.mesoWidth (((Codec.fin s.mesoNames).prod codec).env.src) s.mesoBudget test
public class HasMeso : Prop where
  scheme (s : Scale) : Nonempty (MesoScheme s)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorProgress ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
variable {V I : Type}
public structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v
theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _
theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]
    exact .refl _
variable [DecidableEq I] [Fintype V]
public def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0
public def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0
variable {G : Map V} {n p : V → I}
theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩
theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => if_neg (not_exists.mp hn d)
  omega
variable [Fintype I]
public def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j
public def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i
public structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i
variable {f : I → I} {Q : ℕ}
theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi
theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y
    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩
theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [if_pos hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]
theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)
theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp
theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]
theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]
theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1
theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl
theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add
  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp
theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [if_pos ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [if_neg ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega
omit [DecidableEq I] in
private theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]
theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]
  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)
theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp
theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [if_neg e, add_zero]
    split <;> omega
theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [if_neg hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, if_neg hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le
  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega
private theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega
theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)
  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
variable {I V : Type}
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dif_pos hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)
namespace Parent
variable {M : ℕ}
public abbrev Label (M : ℕ) := Fin M × Port
public def depth (c : Label M) : ℕ := c.1.val
public def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)
public def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)
variable {G : Map V} {root : V → Bool} {p : V → Label M}
public inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)
theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl
theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e
theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩
theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm
theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)
theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)
theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)
theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))
  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩
public abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2
public def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2
public instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance
theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]
theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)
theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))
public def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0
public def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i
variable {s wt : V → ℕ}
theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl
theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)
theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, if_pos hc] at single
  exact single.trans (Nat.le_add_left ..)
theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v
public def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0
public def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i
theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (if_pos e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])
variable {n : V → ℕ}
theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v
theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega
theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, if_neg hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, if_pos hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega
theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er
  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt
public abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u
theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)
variable {t u : ℕ}
public def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
public def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i
public def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2
public def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)
theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩
theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2
theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))
public def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v
public def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩
end Parent
end Separator
theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorBlock ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
namespace Block
variable {M : ℕ} {V A : Type}
public def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩
theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]
variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩
section aggregate
variable {B : ℕ} (S : SumScheme M B)
public def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)
public def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)
theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩
variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i
theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate
public structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop
variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
public def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s
public def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0
public def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)
public abbrev Label (A St : Type) := A × (St → S.alphabet)
public def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))
public def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)
variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]
theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s
variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dif_pos e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dif_neg e]
    exact h₀ok i
variable (S)
theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v
end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorDecision ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
public abbrev Trial := Fin 1024
variable {M : ℕ}
public def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
section histogram
variable (w : Fin M → ℕ)
public def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0
theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega
theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega
theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => if_neg (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi
theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => if_pos (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega
public def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose
theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩
theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega
end histogram
public def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]
public abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)
theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
public def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
public def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j
public def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)
theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)
variable {G p Q} {f : Fin M → Fin M}
theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]
theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega
theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)
theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorRound ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Round
open Function Finset
variable {M : ℕ}
public abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
public def volOf (a : Header M) : ℕ := a.2.1.val
public def degOf (a : Header M) : ℕ := a.2.2.1.val
public def targetsOf (a : Header M) := a.2.2.2
public def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a
public abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)
public abbrev Stat := Option DartStat
public abbrev less (k : Trial) : DartStat := some (.inl k)
public abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
public abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))
public def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j
open Classical in
public def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0
public def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1
public def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)
public abbrev total := Block.tot (system M Q) G p (h ∘ p)
theorem totalVol (i) : total G p Q h i none = vol p i := rfl
open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl
theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]
theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl
theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [if_pos]; rfl
  · exact fun _ _ e => by rw [if_neg]; exact e
theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [if_neg]; exact fun e => hj e.1
theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl
theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
public abbrev sums (M : ℕ) := Parent.sumScheme M 4
public abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat
public def merge (r : Label M) : Fin M := r.1.1
public def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)
variable {G p}
public def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)
variable {n : V → Fin M}
theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)
theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩
theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]
public def expn := 1028 + 30 * 3074
theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)
end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
public abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}
public def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)
public def key (r : Label M t) := r.1 (Fin.last t)
variable {V : Type} [Fintype V]
public def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)
variable (G : Map V) (n : V → Fin M)
theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by
    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK
public def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2
theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)
end Separator
open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
public abbrev port := Codec.fin 4
public structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)
theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)
theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le
public abbrev label (M : ℕ) := (Codec.fin M).prod port
public abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)
public abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))
public abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
public abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))
public abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)
public abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)
variable [Numeric]
theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))
  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)
theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩
theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)
theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)
theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩
theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val
theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))
theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))
theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)
theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))
theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))
  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)
theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps
end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Graded
namespace Separator.Fast
variable [Numeric]
theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _
    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel
variable (s : Scale)
public abbrev base := (10:ℕ)^24
public def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    refine le_trans ?_ (s.B_mono this)
    exact s.lit_le_B ((by omega : 4096 ≤ 10^4).trans (ten_pow_le_horizon (by decide))) (ten_pow_pos 24)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]
omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]
public abbrev Q := s.B (10^902)
public abbrev depth := (10^905) * s.T
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by
    calc
      2 * s.B (2 * gap) ≤ s.B 1 * s.B (2 * gap) :=
        Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
      _ = s.B (1 + 2 * gap) := (s.B_add 1 _).symm
      _ ≤ s.B (10^902) := s.B_mono (by
        rw [gap_eq]
        have h1 : 2 * 10^900 ≤ 10^901 := mul_ten_pow_le (by decide) (by decide)
        have h2 : 1 ≤ 10^901 := ten_pow_pos _
        have h3 : 10^901 + 10^901 ≤ 10^902 := add_ten_pow_le (by decide) (by decide)
        omega)
  have hb : 4 * Q s ≤ 2 ^ depth s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Q, s.B_eq, ← pow_add, depth]
    exact Nat.pow_le_pow_right (by decide) (by
      have ht := s.two_le_T
      have h1 : 2 ≤ 10^902 * s.T := le_trans ht (Nat.le_mul_of_pos_left _ (ten_pow_pos 902))
      have h2 : 2 * 10^902 ≤ 10^905 := mul_ten_pow_le (by decide) (by decide)
      calc
        2 + 10^902 * s.T ≤ 2 * (10^902 * s.T) := by omega
        _ = (2 * 10^902) * s.T := (mul_assoc ..).symm
        _ ≤ 10^905 * s.T := Nat.mul_le_mul_right _ h2)
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by
    have h1025 : (1025 : ℕ) ≤ 2 ^ 11 := by decide
    have hpart1 : 1025 ^ (4096 * depth s) ≤ s.B (10^920) := by
      calc
        1025 ^ (4096 * depth s) ≤ (2 ^ 11) ^ (4096 * depth s) := Nat.pow_le_pow_left h1025 _
        _ = 2 ^ (11 * 4096 * 10^905 * s.T) := by
          rw [← pow_mul, depth, ← mul_assoc, ← mul_assoc]
        _ ≤ 2 ^ (10^920 * s.T) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
          (mul_ten_pow_le (by decide) (by decide)))
        _ = s.B (10^920) := (s.B_eq _).symm
    have hpart2 : Q s * 4 + 1 ≤ s.B (10^903) := by
      have hq : 1 ≤ Q s := s.B_pos _
      calc
        Q s * 4 + 1 ≤ 5 * Q s := by omega
        _ = 5 * s.B (10^902) := rfl
        _ ≤ s.B 1 * s.B (10^902) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (1 + 10^902) := (s.B_add 1 _).symm
        _ ≤ s.B (10^903) := s.B_mono (by
          have : 1 ≤ 10^902 := ten_pow_pos _
          have : 10^902 + 10^902 ≤ 10^903 := add_ten_pow_le (by decide) (by decide)
          omega)
    calc
      1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.B (10^920) * s.B (10^903) := Nat.mul_le_mul hpart1 hpart2
      _ = s.B (10^920 + 10^903) := (s.B_add _ _).symm
      _ ≤ s.B (10^950) := s.B_mono (add_ten_pow_le (by decide) (by decide))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ s.B (10^100)
    exact s.B_mono (by
      calc
        10^24 * 32^34 = 32^34 * 10^24 := mul_comm _ _
        _ ≤ 10^100 := mul_ten_pow_le (by decide) (by rw [show (32 : ℕ) = 2^5 by decide, ← pow_mul]; exact two_pow_le_ten_pow (by decide)))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by
    rw [fuel_low]
    have h1 : 1 ≤ 2 ^ s.B (10^20) := Nat.pow_pos (by decide)
    calc
      4 * 2 ^ s.B (10^20) + 1 ≤ 8 * 2 ^ s.B (10^20) := by omega
      _ = 2 ^ (s.B (10^20) + 3) := by rw [show (8:ℕ) = 2^3 by decide, ← pow_add, add_comm]
      _ ≤ 2 ^ s.B base := Nat.pow_le_pow_right (by decide)
        (s.B_add_lit_le ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          (le_trans (by have := ten_pow_pos 20; omega : 10^20 + 1 ≤ 10^20 + 10^20)
            (add_ten_pow_le (by decide) (by decide))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by
    rw [fuel_low, show (1024 : ℕ) = 2 ^ 10 by decide, Q, s.B_eq, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      have ht := s.T_pos
      have h10 : 10 ≤ 10^902 * s.T :=
        (ten_pow_le (a := 1) (b := 902) (by decide)).trans (Nat.le_mul_of_pos_right _ ht)
      calc
        10 + 10^902 * s.T ≤ 2 * (10^902 * s.T) := by omega
        _ ≤ 10^903 * s.T := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (mul_ten_pow_le (by decide) (by decide))
        _ ≤ s.B 1 * s.B 1 := Nat.mul_le_mul
          (s.lit_le_B (ten_pow_le_horizon (by decide)) le_rfl) s.T_lt_B1.le
        _ = s.B 2 := (s.B_add 1 1).symm
        _ ≤ s.B base := s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by
    rw [fuel_low]
    calc
      4096 * (10^905 * s.T) + 1 ≤ 4097 * (10^905 * s.T) := by
        have := Nat.mul_pos (ten_pow_pos 905) s.T_pos; omega
      _ ≤ 10^909 * s.T := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (mul_ten_pow_le (by decide) (by decide))
      _ ≤ s.B 1 * s.B 1 := Nat.mul_le_mul
        (s.lit_le_B (ten_pow_le_horizon (by decide)) le_rfl) s.T_lt_B1.le
      _ = s.B 2 := (s.B_add 1 1).symm
      _ ≤ s.B base := s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide)))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩
end Separator.Fast
theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup ===
section
section
noncomputable section
namespace Multiset
variable {α : Type*}
public def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]
variable [Finite α]
theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective
theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key
namespace Soup
public noncomputable instance _inst_edfd_row_fin_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Row := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.row_fin
public noncomputable instance _inst_edfd_coord_fin_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Coord := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_fin
public noncomputable instance _inst_edfd_coord_ne_3 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Nonempty.{1} self.Coord := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_ne
public noncomputable instance _inst_edfd_key_fin_4 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Key := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.key_fin
variable {s : Scale} (S : Soup s)
public def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
public def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
public def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod
public structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat
public abbrev Config (x : s.Input) := {m // S.Valid x m}
public instance (x : s.Input) : Finite (S.Config x) :=
  Multiset.finite_of_cardBound S.cap (fun _ h => h.size)
public def term (m : Multiset S.Row) : ℝ :=
  cash (S.exponent m) * S.weights m
public def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val
public def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0
open Classical in
public def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)
open Classical in
public def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})
public structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)
public def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)
theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), cash (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [if_pos hi, term, hi]
  · intro j _ hj
    rw [if_neg (by omega), Int.cast_zero, mul_zero]
end Soup
namespace Scale
variable (s : Scale)
public abbrev Pin := Fin (s.D+1)
public abbrev Cables := Fin s.L → Fin s.n → Bool
public def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j
theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]
public def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev
public abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}
end Scale
public abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ
namespace Host
variable {s : Scale} (F : Host s)
public def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)
public def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, cash (-(i.val : ℤ)) * F.pinCounts x i
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [if_neg (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]
end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskCable ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map
variable (s : Scale)
theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [if_pos rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])
theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q
public def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))
theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective
public def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]
variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))
public def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)
theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))
public def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive
theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩
theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd
theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩
theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this
private theorem blocks_aux (l : List (List Map.Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
private theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Map.Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i
private theorem area_rev_neg {n : ℕ} (f g : Fin n → Map.Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]
theorem joinCables_limited [∀ p, Finite (V p)] : (s.joinCables hp).Limited (s.N*s.L) := by
  let d (pi : s.pid × Fin s.L) (j : Fin s.n) :=
    embedDart (V := V) pi.1 (s.cableStub hp pi.1 (pi.2,j))
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by simp [pid,N])
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin (s.N*s.L) → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let cableArea p i := area (List.ofFn fun j => u (d (p,i) j))
  have tested pi : ∑ j, (u (d pi j)).1 = 0 := by
    have : ∑ j, (u (d (e.symm (e pi)) j)).1 = 0 := congrFun hk (e pi)
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea (s.neighbor p i) i = -cableArea p i := by
    apply area_rev_neg
    intro j
    convert hu.neg (d (p,i) j) (by simp) using 1
    simp [d,s.joinCables_flip_stub]
  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (s.cableStub hp p) := by
      refine (s.not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [s.joinCables_flip_other hp p port other]
    simp [port]
  have panelArea p : totalArea (row p) = ∑ i, cableArea p i := by
    rw [(hp p).disk, List.map_ofFn]
    · exact blocks (atTerm p) (pre p) (fun i => tested (p,i))
    · constructor
      · exact fun v => hu.sum ⟨p,v⟩
      · intro port hm
        have other : port ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨ij,rfl⟩
          exact hm (List.mem_ofFn.mpr ⟨s.cableTerm a ij.1 ij.2,rfl⟩)
        dsimp only [row,Function.comp_apply]
        rw [← s.joinCables_flip_other hp p port other]
        exact hu.neg _ (by simp)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let perm : Equiv.Perm s.pid := ⟨(s.neighbor · i),(s.neighbor · i),
    fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun p => (cancel p i).symm)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Jobs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section grouping
public def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
public def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp
variable (tag : Row → Key)
theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter
theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this
theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]
theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]
theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]
end grouping
public def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)
public abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val
public def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)
variable {State : Job → Type*}
public structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)
namespace Faithful
variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h
theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j
theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk
theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by
    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))
end Faithful
end Jobs
namespace Recut
public structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet
namespace Capsule
variable {Key Packet : Type*} {b : ℕ}
public abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)
public abbrev length (C : Capsule Key Packet b) := C.index.val+1
public abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length
public instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)
public def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}
theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]
theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]
theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h
end Capsule
variable {I α : Type*} [Fintype I]
public def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})
theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]
theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))
theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp
theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => simp [Jobs.total]
  | some a => change (Multiset.map f {a}).sum = f a; simp
theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v
theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))
variable [LinearOrder I] [LinearOrder (Option α)]
theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, if_neg (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, if_pos (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)
omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]
theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]
end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
public def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0
theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl
@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]
public def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}
namespace Codec
variable {C : Type} {σ : Type}
public structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)
public def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)
end Codec
namespace Soup
variable {s : Scale}
public def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool
public structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)
public def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)
public def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))
public def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))
end Soup
public def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)
namespace Codec
variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}
namespace Emissions
variable {I : Type} [Fintype I]
theorem emits (r : c.Emissions w S k q I) (h : Fintype.card I ≤ k) :
    c.Emits w S k q :=
  ⟨I, _, h, ⟨r⟩⟩
theorem apply (r : c.Emissions w S k q I) (x : σ) (b : C) :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  rw [Finset.sum_apply]
  rfl
theorem hit (r : c.Emissions w S k q I) {x : σ} {a : C} (ha : q x a ≠ 0) :
    ∃ i, a = r.dst i x := by
  by_contra hn
  apply ha
  exact (r.apply x a).trans (Finset.sum_eq_zero (fun i _ => if_neg (not_exists.mp hn i)))
public def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec
public def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp
public def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)
public def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm
end Emissions
namespace Emits
theorem congr (h : c.Emits w S k q) {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' := by
  have : q = q' := funext fun x => funext (he x)
  exact this ▸ h
theorem mono (h : c.Emits w S k q) {k'} (hk : k ≤ k') :
    c.Emits w S k' q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact (r.mono hk).emits (hI.trans hk)
theorem widen (h : c.Emits w S k q) {w'} (hw : w ≤ w') :
    c.Emits w' S k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).widen hw
    amount_easy i := (r.amount_easy i).widen hw
  }⟩⟩
theorem more (h : c.Emits w S k q) {S'} (hs : S ⊆ S') :
    c.Emits w S' k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).more hs
    amount_easy i := (r.amount_easy i).more hs
  }⟩⟩
theorem after (h : c.Emits w S k q) {S' t} (hs : Makes w S' t S) :
    c.Emits w S' (t+k) q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk := Nat.le_add_left k t
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount := r.amount
    dst_easy i := (r.dst_easy i).after hs
    amount_easy i := (r.amount_easy i).after hs
    small := (r.mono hk).small
    spec := r.spec
  }⟩⟩
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'
theorem zero : c.Emits w S k (fun _ => 0) :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩
theorem add (h : c.Emits w S k q) {q' k'} (h' : c.Emits w S k' q') :
    c.Emits w S (k+k') (fun x => q x + q' x) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  obtain ⟨J,_,hJ,⟨r'⟩⟩ := h'
  exact ((r.mono (Nat.le_add_right ..)).add (r'.mono (Nat.le_add_left ..))).emits
    (by simpa using Nat.add_le_add hI hJ)
theorem single {d : σ → C} {z : σ → ℤ} (hd : c.Easy w S k d)
    (hz : Digits w S k z) (hm : ∀ x, (z x).natAbs ≤ 2^k) (hk : 1 ≤ k) :
    c.Emits w S k (fun x => postAt (d x) (z x)) :=
  ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩
theorem finset_sum {I : Type*} (s : Finset I) {t : I → ℕ} {f : I → σ → C → ℤ}
    (h : ∀ i ∈ s, c.Emits w S (t i) (f i)) :
    c.Emits w S (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (c := c) (w := w) (S := S) (k := 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
theorem sum {I : Type*} [Fintype I] {f : I → σ → C → ℤ}
    (h : ∀ i, c.Emits w S k (f i)) :
    c.Emits w S (Fintype.card I * k) (fun x => ∑ i, f i x) := by
  simpa using finset_sum Finset.univ (fun i _ => h i)
theorem dense [Fintype C]
    (hq : ∀ b, Digits w S k (fun x => q x b))
    (hm : ∀ x b, (q x b).natAbs ≤ 2^k) (hs : Fintype.card C ≤ k) :
    c.Emits w S k q :=
  ⟨C,_,hs,⟨{
    dst b _ := b
    amount b x := q x b
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm x b
    spec x := by
      ext a
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩
variable {D : Type} {d : Codec D}
theorem embed (h : c.Emits w S k q)
    (send : σ → C → D) (h_inj : ∀ x, Function.Injective (send x))
    (h_easy : ∀ f : σ → C, c.Easy w S k f → d.Easy w S k (fun x => send x (f x)))
    (q' : σ → D → ℤ)
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) :
    d.Emits w S k q' := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  refine ⟨I,_,hI,⟨{
    dst i x := send x (r.dst i x)
    amount := r.amount
    dst_easy i := h_easy _ (r.dst_easy i)
    amount_easy := r.amount_easy
    small := r.small
    spec x := ?_
  }⟩⟩
  ext b
  simp only [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  · obtain ⟨a,rfl⟩ := hb
    simp only [(h_inj x).eq_iff, h_send]
    exact r.apply x a
  · rw [h_zero _ _ hb]
    symm
    exact Finset.sum_eq_zero fun _ _ => if_neg fun e => hb ⟨_,e.symm⟩
theorem inl (h : c.Emits w S k q) (d : Codec D) :
    (c.sum d).Emits w S k (fun x => Sum.elim (q x) 0) := by
  apply h.embed (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
  · intro f hf
    rintro ((_|i)|j)
    · exact Bit.const true
    · exact hf i
    · exact Bit.const (d.option.val none j)
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · exact (hy ⟨_,rfl⟩).elim
    · rfl
theorem inr (h : c.Emits w S k q) (d : Codec D) :
    (d.sum c).Emits w S k (fun x => Sum.elim 0 (q x)) := by
  apply h.embed (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
  · intro f hf
    rintro (j|(_|i))
    · exact Bit.const (d.option.val none j)
    · exact Bit.const true
    · exact hf i
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · rfl
    · exact (hy ⟨_,rfl⟩).elim
theorem sumElim {q' : σ → D → ℤ} {k' : ℕ}
    (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k+k') (fun x => Sum.elim (q x) (q' x)) := by
  apply ((h.inl d).add (h'.inr c)).congr
  rintro x (a|b) <;> simp
theorem tag (h : c.Emits w S k q) {u : σ → D} (hu : d.Easy w S k u) :
    (d.prod c).Emits w S k (fun x a => if a.1 = u x then q x a.2 else 0) := by
  apply h.embed (fun x a => (u x,a)) (fun _ _ _ he => congrArg Prod.snd he)
  · intro f hf
    rintro (i|j)
    · exact hu i
    · exact hf j
  · simp
  · rintro x ⟨a,b⟩ hne
    exact if_neg fun he => hne ⟨b,Prod.ext he.symm rfl⟩
theorem equiv (h : c.Emits w S k q) (e : D ≃ C) :
    (c.equiv e).Emits w S k (fun x a => q x (e a)) := by
  apply h.embed (fun _ => e.symm) (fun _ => e.symm.injective)
  · intro f hf i
    change Bit _ _ _ (fun x => c.val (e (e.symm (f x))) i)
    simpa using hf i
  · simp
  · exact fun _ b h => (h (e.symm.surjective b)).elim
theorem support_bound (h : c.Emits w S k q) (x : σ) :
    load (q x) ≤ k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  choose f hf using (fun a : {a // q x a ≠ 0} => r.hit a.property)
  refine (Nat.card_le_card_of_injective f ?_).trans (by simpa)
  intro a b he
  exact Subtype.ext (by rw [hf a, hf b, he])
theorem bound (h : c.Emits w S k q) (x : σ) (a : C) :
    (q x a).natAbs ≤ k * 2^k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  conv => lhs; rw [r.apply x a]
  exact (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2^k) (by
    intro i _
    split
    · exact r.small i x
    · exact Nat.zero_le _
    )).trans (by simpa using Nat.mul_le_mul_right (2^k) hI))
end Emits
end Codec
section support
variable {C D : Type*}
theorem load_eq_sum [Fintype C] (q : C → ℤ) :
    load q = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [load, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp
variable [Finite C]
theorem load_le_card (q : C → ℤ) : load q ≤ Nat.card C :=
  Nat.card_le_card_of_injective _ Subtype.val_injective
theorem load_pos_iff (q : C → ℤ) : 0 < load q ↔ ∃ a, q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨a,h⟩⟩,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨⟨⟨a,h⟩⟩,inferInstance⟩⟩
theorem load_zero : load (0 : C → ℤ) = 0 := by
  let := Fintype.ofFinite C
  simp [load_eq_sum]
theorem load_mono {q q' : C → ℤ} (h : ∀ a, q' a = 0 → q a = 0) :
    load q ≤ load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : q' a = 0
  · simp [ha, h a ha]
  · rw [if_pos ha]
    split <;> decide
theorem load_neg (q : C → ℤ) : load (-q) = load q :=
  le_antisymm (load_mono (by simp)) (load_mono (by simp))
theorem load_add_le (q q' : C → ℤ) : load (q+q') ≤ load q + load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.add_apply]
  split_ifs <;> omega
theorem load_finset_sum_le (s : Finset D) (q : D → C → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load (q i) := by
  induction s using Finset.induction_on with
  | empty => simp [load_zero]
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_postAt_le (a : C) (z : ℤ) : load (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  · intro b _ hb
    simp [postAt, hb]
theorem load_multiset_sum_le (m : Multiset D) (q : D → C → ℤ) :
    load (m.map q).sum ≤ (m.map (load <| q ·)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [load_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_sum_elim [Finite D] (q : C → ℤ) (q' : D → ℤ) :
    load (Sum.elim q q') = load q + load q' := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
theorem load_prod [Fintype D] (q : D × C → ℤ) :
    load q = ∑ i, load (fun a => q (i,a)) := by
  let := Fintype.ofFinite C
  simp [load_eq_sum, Fintype.sum_prod_type]
end support
namespace Soup.FastData
variable {s : Scale} {A : Soup s} {w k : ℕ}
public def mono (d : A.FastData w k) {w' k'} (hw : w ≤ w') (hk : k ≤ k') : A.FastData w' k' :=
  { row := d.row, coord := d.coord, key := d.key
    row_fast := (d.row_fast.widen hw).mono hk
    key_fast := (d.key_fast.widen hw).mono hk
    coord_fast := (d.coord_fast.widen hw).mono hk
    key_easy := (d.key_easy.widen hw).mono hk
    threshold_easy := (d.threshold_easy.widen hw).mono hk
    weight_easy := (d.weight_easy.widen hw).mono hk
    exp_small := fun r => (d.exp_small r).trans (Nat.pow_le_pow_right (by decide) hk)
    exp_easy := (d.exp_easy.widen hw).mono hk
    charge_emits := (d.charge_emits.widen hw).mono hk
    ext_emits := (d.ext_emits.widen hw).mono hk }
theorem load_charges (d : A.FastData w k) (m : Multiset A.Row) :
    load (A.charges m) ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, load_zero]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ k]
    exact (load_add_le _ _).trans (Nat.add_le_add (d.charge_emits.support_bound r) ih)
theorem charges_bound (d : A.FastData w k) (m : Multiset A.Row) (a : A.Coord) :
    (A.charges m a).natAbs ≤ m.card * (k * 2^k) := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (k * 2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.charge_emits.bound r a) ih)
theorem exponent_bound (d : A.FastData w k) (m : Multiset A.Row) :
    (A.exponent m).natAbs ≤ m.card * 2^k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.exponent]
  | cons r m ih =>
    rw [Soup.exponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.exp_small r) ih)
end Soup.FastData
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace Scale
open Codec
variable (s : Scale)
public abbrev Header := s.pid × Bool × s.Pin
public abbrev Invoc := s.Header × s.Cables
public abbrev pidCodec : Codec s.pid := word _
public abbrev pinCodec : Codec s.Pin := fin _
public abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
public abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
public abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec
end Scale
namespace Host
variable {s : Scale}
public def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c
public structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run
end Host
public def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
section
variable {flavor : Flavor} [Working flavor]
public def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)
public def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA
public def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB
theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this
end
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCodec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  refine (fast_fin _).mono ?_
  calc
    (Nat.clog 2 (s.D + 1) + 3) * 3 ≤ (2 * s.L + 1 + 3) * 3 := by omega
    _ = 6 * s.L + 12 := by ring
    _ ≤ 18 * s.L := by have := s.L_pos; omega
    _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul (s.lit_le_B (ten_pow_le_horizon (a := 2) (by decide) |>.trans' (by decide)) le_rfl) le_rfl
    _ ≤ s.B (1 + 1000000) := by rw [← s.B_add]
    _ ≤ s.B (10^8) := s.B_mono (by
      calc
        1 + 1000000 ≤ 2 * 1000000 := by omega
        _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
        _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
        _ ≤ 10^8 := ten_pow_le (by decide))
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos _
    calc
      s.L + (1 + s.B (10^8) + 1) + 1 ≤ 5 * s.B (10^8) := by omega
      _ ≤ s.B 1 * s.B (10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + 10^8) := (s.B_add 1 (10^8)).symm
      _ ≤ s.B (10^9) := s.B_mono (le_trans (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))) (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))))
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by
    simp only [Nat.card_fin]
    have hn : s.n + 1 ≤ s.B 1 * s.n := by
      have h2 := s.two_le_B (i := 1) le_rfl
      have hp := s.n_pos
      nlinarith
    calc
      s.L * (s.n + 1) ≤ s.B 1000000 * (s.B 1 * s.B peak) := Nat.mul_le_mul le_rfl hn
      _ = s.B (1000000 + (1 + peak)) := by rw [← s.B_add, ← s.B_add]
      _ ≤ s.B (peak + 10^8) := s.B_mono (by
        have h7 : 1000000 + 1 ≤ 10^8 := by
          calc
            1000000 + 1 ≤ 2 * 1000000 := by omega
            _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
            _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
            _ ≤ 10^8 := ten_pow_le (by decide)
        calc
          1000000 + (1 + peak) = peak + (1000000 + 1) := by omega
          _ ≤ peak + 10^8 := Nat.add_le_add le_rfl h7))
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by
    have h1 : s.B (10^9) ≤ s.B (peak + 10^8) :=
      s.B_mono ((ten_pow_le_peak (a := 9) (by decide)).trans (Nat.le_add_right _ _))
    have h2 : 1 ≤ s.B (peak + 10^8) := s.B_pos _
    calc
      s.B (10^9) + s.B (peak + 10^8) + 1 ≤ 3 * s.B (peak + 10^8) := by omega
      _ ≤ s.B 1 * s.B (peak + 10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 3 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + (peak + 10^8)) := (s.B_add 1 _).symm
      _ ≤ s.B (peak + 10^9) := s.B_mono (by
        have h9 : 1 + 10^8 ≤ 10^9 :=
          (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))).trans (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))
        rw [← Nat.add_assoc, Nat.add_comm 1 peak, Nat.add_assoc]
        exact Nat.add_le_add le_rfl h9))
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostNetwork ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}
public abbrev Pos (b : ℕ) := Fin (2 ^ b)
public abbrev Block (h : ℕ) (α : Type) := Pos h → α
public abbrev blockCodec (h : ℕ) (c : Codec α) : Codec (Block h α) :=
  pi fun _ => c
theorem testBit_hi (i : Pos b) {j : ℕ} (hj : b ≤ j) : i.val.testBit j = false :=
  Nat.testBit_lt_two_pow (i.isLt.trans_le <| Nat.pow_le_pow_right (by decide) hj)
theorem pos_ext {i i' : Pos b} (e : ∀ j, j < b → i.val.testBit j = i'.val.testBit j) : i = i' :=
  Fin.ext (Nat.eq_of_testBit_eq (fun j => (lt_or_ge j b).elim (e j)
    fun hj => by rw [testBit_hi i hj, testBit_hi i' hj]))
public def bitEquiv (b : ℕ) : Pos b ≃ (Fin b → Bool) :=
  Equiv.ofBijective (fun i j => i.val.testBit j.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pos_ext (fun j hj => congrFun e ⟨j, hj⟩), by simp [Pos]⟩)
public def site (s : Scale) : s.pid ≃ Pos s.L := (bitEquiv _).symm
theorem site_testBit (p : s.pid) (j : ℕ) (hj : j < s.L) :
    (site s p).val.testBit j = p ⟨j, hj⟩ :=
  congrFun ((site s).symm_apply_apply p) ⟨j, hj⟩
theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]
theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]
public def slot (s : Scale) (h : ℕ) : (s.pid × Pos h) ≃ Pos (s.L+h) :=
  (((site s).prodCongr (.refl _)).trans finProdFinEquiv).trans (finCongr (pow_add ..).symm)
theorem slot_val (p : s.pid) (i : Pos h) :
    (slot s h (p, i)).val = (site s p).val * 2^h + i.val := by
  rw [mul_comm, add_comm _ i.val]
  rfl
public def flatten (s : Scale) (h : ℕ) : (s.pid → Block h α) ≃ Block (s.L+h) α :=
  (Equiv.curry ..).symm.trans ((slot s h).arrowCongr (.refl _))
theorem flatten_slot (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    flatten s h x (slot s h (p, i)) = x p i :=
  congrFun (congrFun ((flatten s h).symm_apply_apply x) p) i
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_slot {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) (j : ℕ) :
    Bit w S k (fun x => (slot s h (p x, i)).val.testBit j) := by
  simp only [slot_val, mul_comm _ (2^h), Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases hj : j < h
  · simp only [if_pos hj]; exact Bit.const _
  · simp only [if_neg hj]
    by_cases hj' : j-h < s.L
    · simp only [site_testBit _ _ hj']
      exact hp _
    · simp only [testBit_hi _ (le_of_not_gt hj')]
      exact Bit.const _
public abbrev Dir (s : Scale) := Option (Fin s.L)
public def look (p : s.pid) : Dir s → s.pid := fun d => Option.elim d p (s.neighbor p)
theorem look_none (p : s.pid) : look p none = p := rfl
public abbrev star (x : s.pid → α) (p : s.pid) : Dir s → α := x ∘ look p
public def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)
theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)
theorem test_all_fin {n : ℕ} {R : Fin n → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (n*(k+1)) (fun x => ∀ i, R i x) := by
  simpa only [Nat.card_fin] using Test.all h
theorem fast_pi_fin {c : Codec α} (n : ℕ) (h : c.Fast w k) :
    (pi (fun _ : Fin n => c)).Fast w (n * (k+1)) := by
  simpa only [Nat.card_fin] using Fast.pi (fun _ : Fin n => h)
public structure Net (b : ℕ) (α : Type) where
  depth : ℕ
  dir : Fin depth → Fin b
  upd : Fin depth → Pos b → α → α → α
  run : Block b α → Fin (depth+1) → Block b α
  zero (x) : run x 0 = x
  succ (x) (t : Fin depth) (i : Pos b) :
    run x t.succ i = upd t i (run x t.castSucc i) (run x t.castSucc (xorBit (dir t) i))
namespace Net
public def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)
variable (N : Net (s.L+h) α)
public abbrev Trace := Fin (N.depth+1) → Block h α
public abbrev traceCodec (c : Codec α) : Codec N.Trace :=
  pi (fun _ => blockCodec h c)
public def trace (x : s.pid → Block h α) (p : s.pid) : N.Trace :=
  fun t i => N.run (flatten s h x) t (slot s h (p, i))
public def Check (p : s.pid) (x : Block h α) (v : Dir s → N.Trace) : Prop :=
  (∀ i, v none 0 i = x i) ∧
    ∀ (t : Fin N.depth) (i : Pos h),
      let a := partnerIndex s h (N.dir t) i
      v none t.succ i =
        N.upd t (slot s h (p, i)) (v none t.castSucc i) (v a.1 t.castSucc a.2)
theorem trace_check (x : s.pid → Block h α) (p : s.pid) :
    N.Check p (x p) (star (N.trace x) p) := by
  constructor
  · intro i
    change N.run _ 0 (slot s h (p, i)) = _
    rw [N.zero, flatten_slot]
  · intro t i
    dsimp only [star, Function.comp_apply, look_none, trace]
    rw [N.succ, xorBit_slot]
theorem check_iff (x : s.pid → Block h α) (v : s.pid → N.Trace) :
    (∀ p, N.Check p (x p) (star v p)) ↔ v = N.trace x := by
  refine ⟨fun hv => ?_, by rintro rfl; exact N.trace_check _⟩
  funext p t i
  induction t using Fin.induction generalizing p i with
  | zero =>
      exact ((hv p).1 i).trans ((N.trace_check x p).1 i).symm
  | succ t ih =>
      refine ((hv p).2 t i).trans (Eq.trans ?_ ((N.trace_check x p).2 t i).symm)
      exact congrArg₂ _ (ih _ _) (ih _ _)
public def last (v : N.Trace) : Block h α := v (Fin.last _)
theorem last_trace (x : s.pid → Block h α) (p : s.pid) (i : Pos h) :
    N.last (N.trace x p) i = N.output (flatten s h x) (slot s h (p, i)) := rfl
public def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1
variable {c : Codec α}
theorem fast_trace (hc : c.Fast w k) :
    (N.traceCodec c).Fast w ((N.depth+1) * (2^h * (k+1) + 1)) :=
  fast_pi_fin _ (fast_pi_fin _ hc)
public def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))
theorem test {p : σ → s.pid} {x : σ → Block h α} {v : σ → Dir s → N.Trace} {j : ℕ}
    (hu : N.Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, (N.traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S (N.testCost c k j) (fun a => N.Check (p a) (x a) (v a)) := by
  have he (d t i) : c.Easy w S k (fun a => v a d t i) := ((hv d).apply t).apply i
  exact (test_all_fin fun i => (he none 0 i).eq (hx.apply i)).and (test_all_fin fun t =>
    test_all_fin fun i => (he _ _ _).eq (hu t i _ _ (he _ _ _) (he _ _ _)))
end Net
public def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i
section
variable [LinearOrder α]
private theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x
theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _
theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..
theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq
theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))
theorem sorter_quick {p : σ → s.pid} {c : Codec α} {j : ℕ}
    (hp : s.pidCodec.Easy w S k p)
    (hle : ∀ (x y : σ → α), c.Easy w S k x → c.Easy w S k y →
      Test w S j (fun a => x a ≤ y a)) :
    (sorter (s.L+h) α).Quick c w S p k (4*k+j+3) := by
  intro t i f g hf hg
  let l := (layers (s.L+h)).get t
  have hm : Test w S (k+k+1) (fun a => l.minSel (slot s h (p a, i)) = true) :=
    ((bit_slot hp i l.j).eq (bit_slot hp i l.a)).congr (by simp [Layer.minSel])
  have ht := hm.iff (hle _ _ hf hg)
  classical
  refine ((Easy.ite ht hf hg).mono (by omega)).congr ?_
  intro a
  change _ = (if l.minSel _ then min _ _ else max _ _)
  by_cases hl : f a ≤ g a
  · simp [hl]
  · simp [hl, min_eq_right (not_le.mp hl).le, max_eq_left (not_le.mp hl).le]
    cases l.minSel _ <;> simp
public def CheckSorted (p : s.pid) (x : Block h α) (v : Dir s → (sorter (s.L+h) α).Trace) : Prop :=
  (sorter (s.L+h) α).Check p x v ∧ ∀ i, (sorter (s.L+h) α).last (v none) i = x i
theorem checkSorted_iff (x : s.pid → Block h α) (v : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star v p)) ↔
      v = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and, Net.check_iff, ← sorter_eq_iff]
  apply and_congr_right
  rintro rfl
  simp only [star, Function.comp_apply, look_none, Net.last_trace]
  constructor
  · intro h'
    funext j
    obtain ⟨⟨p, i⟩, rfl⟩ := (slot s h).surjective j
    rw [h', flatten_slot]
  · intro e p i
    rw [e, flatten_slot]
theorem test_sorted {p : σ → s.pid} {x : σ → Block h α}
    {v : σ → Dir s → (sorter (s.L+h) α).Trace} {c : Codec α} {j : ℕ}
    (hu : (sorter (s.L+h) α).Quick c w S p k j)
    (hx : (blockCodec h c).Easy w S k x)
    (hv : ∀ d, ((sorter (s.L+h) α).traceCodec c).Easy w S k (fun a => v a d)) :
    Test w S ((sorter (s.L+h) α).testCost c k j + 2^h * (c.len * (k+k+2)+1)+1)
      (fun a => CheckSorted (p a) (x a) (v a)) :=
  (Net.test _ hu hx hv).and (test_all_fin fun i =>
    (((hv none).apply (Fin.last _)).apply i).eq (hx.apply i))
end
public def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩
namespace Shift
open Classical
private def Owe (x j : ℕ) : Prop := ∀ t < j, x.testBit t = false
private theorem owe_succ (x j : ℕ) :
    Owe x (j+1) ↔ x % 2 = 0 ∧ Owe (x/2) j := by
  constructor
  · intro h
    have := h 0 (by omega)
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this
    exact ⟨by omega, fun t ht => by rw [← Nat.testBit_add_one]; exact h _ (by omega)⟩
  · rintro ⟨hx, h⟩ (_|t) ht
    · simp [Nat.testBit_zero, hx]
    · rw [Nat.testBit_add_one]
      exact h _ (by omega)
private theorem borrow {x : ℕ} (hx : 0 < x) (j : ℕ) :
    (x-1).testBit j = (x.testBit j ^^ decide (Owe x j)) := by
  induction j generalizing x with
  | zero =>
      by_cases e : x % 2 = 1
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 0 by omega]
      · simp [Owe, Nat.testBit_zero, e, show (x-1) % 2 = 1 by omega]
  | succ j ih =>
      simp only [owe_succ, Nat.testBit_add_one]
      by_cases e : x % 2 = 0
      · rw [show (x-1)/2 = x/2 - 1 by omega]
        simpa [e] using (ih (x := x/2) (by omega))
      · rw [show (x-1)/2 = x/2 by omega]
        simp [e]
private theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']
private def source (t : ℕ) (i : Pos b) : Pos b :=
  (bitEquiv b).symm fun j => i.val.testBit j.val ^^ decide (j.val < t ∧ Owe i j.val)
private theorem source_test (t : ℕ) (i : Pos b) {j : ℕ} (hj : j < b) :
    (source t i).val.testBit j = (i.val.testBit j ^^ decide (j < t ∧ Owe i j)) :=
  congrFun ((bitEquiv b).apply_symm_apply _) ⟨j, hj⟩
private theorem source_zero (i : Pos b) : source 0 i = i := by
  apply pos_ext; intro j hj
  simp [source_test _ _ hj]
private theorem source_last (i : Pos b) : source b i = prev i := by
  apply pos_ext
  intro j hj
  by_cases hi : i.val = 0
  · simp [source_test _ _ hj, hj, prev, hi, Owe, Nat.testBit_two_pow_sub_one]
  · simpa [source_test _ _ hj, hj, prev, hi] using (borrow (Nat.pos_of_ne_zero hi) j).symm
private theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]
end Shift
open Shift
open Classical in
public def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl
theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl
theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)
private theorem test_owe {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p)
    (i : Pos h) (t : ℕ) :
    Test w S (t*(k+2)) (fun a => Owe (slot s h (p a, i)) t) := by
  have hm (j : Fin t) := (bit_slot hp i j.val).eq (Bit.const (k := 0) false)
  apply (test_all_fin hm).congr
  intro a
  exact ⟨fun e j hj => e ⟨j, hj⟩, fun e j => e _ j.isLt⟩
theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf
theorem test_slot_zero {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (i : Pos h) :
    Test w S ((s.L+h)*(k+2)) (fun a => (slot s h (p a, i)).val = 0) := by
  refine (test_owe hp i _).congr (fun a => ⟨fun h' => congrArg Fin.val (pos_ext (i' := 0) ?_), ?_⟩)
  · intro j hj
    rw [h' j hj]
    exact (Nat.zero_testBit _).symm
  · intro e _ _
    rw [e, Nat.zero_testBit]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostCargo ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public def span := s.B (10^610)
public def ch := (peak-gap/20) * s.T
theorem pow_ch : 2 ^ ch s = s.B (peak-gap/20) := (s.B_eq _).symm
public abbrev Label := Fin (span s) → Bool
public abbrev labelCodec : Codec (Label s) := word _
public abbrev Box := Bool × Label s
public abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
public abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
public abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)
public abbrev Amt := Signed (span s)
public abbrev amtCodec : Codec (Amt s) := signed _
public structure Letter where
  addr : Addr s
  amt : Amt s
public def letterEquiv : Letter s ≃ Addr s × Amt s where
  toFun l := (l.addr, l.amt)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)
variable {s}
public def threshold : Addr s → Bool
  | .inl p => p.1
  | .inr _ => false
public def limit (d : Addr s) : ℤ := (threshold d).toNat
theorem limit_nonneg (d : Addr s) : 0 ≤ limit d := Int.natCast_nonneg _
theorem limit_small (d : Addr s) : (limit d).natAbs ≤ 1 := by
  unfold limit
  cases threshold d <;> decide
public def charge (l : Letter s) (d : Addr s) : ℤ :=
  postAt l.addr l.amt.val d
theorem charge_self (l : Letter s) : charge l l.addr = l.amt.val := by simp [charge, postAt_apply]
theorem charge_eq_zero (l : Letter s) {d} (h : d ≠ l.addr) : charge l d = 0 := if_neg h
public def Fits (x : s.pid → Block (ch s) (Letter s)) : Prop :=
  ∀ d, ∑ p, ∑ i, charge (x p i) d ≤ limit d
namespace Letter
public def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)
public instance : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))
private theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h
theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))
end Letter
public instance (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom
theorem prod_flatten {α M : Type} [CommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∏ i, f (flatten s h x i) = ∏ p, ∏ i, f (x p i) := by
  rw [← (slot s h).prod_comp, Fintype.prod_prod_type]
  simp only [flatten_slot]
theorem sum_flatten {α M : Type} [AddCommMonoid M] {h : ℕ} (x : s.pid → Block h α) (f : α → M) :
    ∑ i, f (flatten s h x i) = ∑ p, ∑ i, f (x p i) := by
  rw [← (slot s h).sum_comp, Fintype.sum_prod_type]
  simp only [flatten_slot]
namespace Cargo
public abbrev b (s : Scale) := s.L + ch s
public def accBits (s : Scale) := b s + span s
public abbrev Acc (s : Scale) := Signed (accBits s)
public abbrev accCodec (s : Scale) : Codec (Acc s) := signed _
public abbrev Bundle (s : Scale) := Letter s × Acc s
public abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)
public def Cut (i : Pos (b s)) (l m : Letter s) : Prop :=
  i.val = 0 ∨ l.addr ≠ m.addr
open Classical
public def Step (i : Pos (b s)) (curr before : Bundle s) : Prop :=
  curr.2.val = curr.1.amt.val + (if Cut i curr.1 before.1 then 0 else before.2.val) ∧
    (Cut i curr.1 before.1 → before.2.val ≤ limit before.1.addr)
section Running
variable (a : Block (b s) (Letter s))
public def running (i : Pos (b s)) : Acc s :=
  ⟨∑ j, if j ≤ i then charge (a j) (a i).addr else 0, by
    apply (Int.natAbs_sum_le ..).trans
    apply (Finset.sum_le_sum (g := fun _ => 2 ^ span s) _).trans
    · simp [Pos, accBits, pow_add]
    · intro j _
      rw [charge, postAt_apply]
      split_ifs
      · exact (a j).amt.property
      all_goals exact Nat.zero_le _⟩
private theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm
private theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := if_neg hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]
private theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := if_pos hi
    omega
  have hp : (prev i).val = i.val - 1 := if_neg hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm
private theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm
private theorem exists_cut {d} (hd : ∃ j, d = (a j).addr) :
    ∃ i, Cut i (a i) (a (prev i)) ∧ d = (a (prev i)).addr := by
  obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => d = (a j).addr).exists_max_image Fin.val
    (by simpa [Finset.Nonempty])
  have e := (Finset.mem_filter.mp hj).2
  by_cases hl : j.val + 1 < 2^(b s)
  · let i := (⟨_, hl⟩ : Pos (b s))
    have hp : prev i = j := Fin.ext (by simp [prev, i])
    refine ⟨i, ?_⟩
    rw [hp]
    exact ⟨Or.inr fun h => (Nat.not_succ_le_self j.val)
      (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.trans h.symm⟩)), e⟩
  · have hp : prev (0 : Pos (b s)) = j := Fin.ext (by simp [prev]; omega)
    exact ⟨0, Or.inl rfl, by rwa [hp]⟩
theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := if_neg hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩
end Running
public abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
public abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)
public abbrev CargoBlock (s : Scale) := Block (ch s) (Letter s)
public abbrev AccBlock (s : Scale) := Block (ch s) (Acc s)
public abbrev Cert (s : Scale) := (sortNet s).Trace × AccBlock s × (shiftNet s).Trace
public abbrev certCodec (s : Scale) : Codec (Cert s) :=
  ((sortNet s).traceCodec (letterCodec s)).prod <|
    (blockCodec _ (accCodec s)).prod ((shiftNet s).traceCodec (bundleCodec s))
public def bundle (t : (sortNet s).Trace) (z : AccBlock s) : Block (ch s) (Bundle s) :=
  fun i => ((sortNet s).last t i, z i)
public def Check (p : s.pid) (x : CargoBlock s) (v : Dir s → Cert s) : Prop :=
  let y := bundle (v none).1 (v none).2.1
  (sortNet s).Check p x (fun d => (v d).1) ∧
  (shiftNet s).Check p y (fun d => (v d).2.2) ∧
  ∀ i, Step (slot s _ (p, i)) (y i) ((shiftNet s).last (v none).2.2 i)
section
variable (x : s.pid → CargoBlock s)
public def sorted := (sortNet s).output (flatten s _ x)
public def totals := (flatten s _).symm (running (sorted x))
public def message (z : s.pid → AccBlock s) (p : s.pid) :=
  bundle ((sortNet s).trace x p) (z p)
public def cert (p : s.pid) : Cert s :=
  ((sortNet s).trace x p, totals x p, (shiftNet s).trace (message x (totals x)) p)
theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]
theorem flatten_message (z) (i) :
    flatten s _ (message x z) i = (sorted x i, flatten s _ z i) := by
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective i
  rw [flatten_slot, flatten_slot]
  rfl
theorem pass_iff (z : s.pid → AccBlock s) :
    (∀ p i, Step (slot s _ (p, i)) (message x z p i)
      ((shiftNet s).last ((shiftNet s).trace (message x z) p) i)) ↔
      z = totals x ∧ Fits x := by
  rw [totals, ← (flatten s _).injective.eq_iff, Equiv.apply_symm_apply, ← fits_sorted,
    ← steps_iff (sorted x) (sorter_monotone _)]
  conv => rhs; rw [← (slot s (ch s)).forall_congr_right, Prod.forall]
  refine forall_congr' fun p => forall_congr' fun i => ?_
  rw [Net.last_trace, shift_output, flatten_message, flatten_slot]
  rfl
theorem check_iff (v : s.pid → Cert s) :
    (∀ p, Check p (x p) (star v p)) ↔ v = cert x ∧ Fits x := by
  constructor
  · intro h
    have ht := ((sortNet s).check_iff x (fun p => (v p).1)).mp (fun p => (h p).1)
    let z p := (v p).2.1
    have ey p : bundle (star v p none).1 (star v p none).2.1 = message x z p :=
      congrArg (bundle · (z p)) (congrFun ht p)
    have hu := ((shiftNet s).check_iff (message x z) (fun p => (v p).2.2)).mp
      (fun p => ey p ▸ (h p).2.1)
    obtain ⟨ez, hf⟩ := (pass_iff x z).mp fun p i => by
      rw [← hu, ← ey]
      exact (h p).2.2 i
    rw [ez] at hu
    exact ⟨funext fun p => Prod.ext (congrFun ht p)
      (Prod.ext (congrFun ez p) (congrFun hu p)), hf⟩
  · rintro ⟨rfl, hf⟩ p
    exact ⟨(sortNet s).trace_check x p, (shiftNet s).trace_check (message x (totals x)) p,
      (pass_iff x _).mpr ⟨rfl, hf⟩ p⟩
end
end Cargo
theorem fast_word_fin (w n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (Fin n) (w := w)
section
variable (s) (w : ℕ)
theorem fast_label : (labelCodec s).Fast w (span s) :=
  fast_word_fin ..
theorem fast_box : (boxCodec s).Fast w (s.B (10^611)) :=
  (fast_bool.prod (fast_label s w)).mono (by
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 1 + s.B (10^610) + 1 ≤ s.B (10^611)
    calc
      1 + s.B (10^610) + 1 ≤ 3 * s.B (10^610) := by omega
      _ ≤ s.B (10^611) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    have hL : s.L ≤ s.B (10^611) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^611) := s.B_pos _
    calc
      3 * (s.B (10^611) + (3 * ((2 + 3) * 3 + s.L) + 5)) + 5 ≤ 200 * s.B (10^611) := by omega
      _ ≤ s.B (10^612) := s.mul_B_le_ten ((by omega : 200 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_amt : (amtCodec s).Fast w (s.B (10^612)) :=
  (fast_signed (span s)).mono (by
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 7 * s.B (10^610) + 37 ≤ s.B (10^612)
    calc
      7 * s.B (10^610) + 37 ≤ 44 * s.B (10^610) := by omega
      _ ≤ s.B (10^612) := s.mul_B_le_ten ((by decide : 44 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_letter : (letterCodec s).Fast w (s.B (10^613)) :=
  (((fast_addr s w).prod (fast_amt s w)).equiv _).mono (by
    have h1 : 1 ≤ s.B (10^612) := s.B_pos _
    calc
      s.B (10^612) + s.B (10^612) + 1 ≤ 3 * s.B (10^612) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
namespace Cargo
theorem fast_acc : (accCodec s).Fast w (s.B (10^613)) :=
  (fast_signed (accBits s)).mono (by
    have hch : ch s ≤ s.B 2 := by
      rw [ch]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hL : s.L ≤ s.B (10^610) := s.L_le_B_ten (by decide)
    have hch' : ch s ≤ s.B (10^610) := hch.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    change 7 * (s.L + ch s + s.B (10^610)) + 37 ≤ s.B (10^613)
    calc
      7 * (s.L + ch s + s.B (10^610)) + 37 ≤ 60 * s.B (10^610) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 60 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono (by
    have h1 : 1 ≤ s.B (10^613) := s.B_pos _
    calc
      s.B (10^613) + s.B (10^613) + 1 ≤ 3 * s.B (10^613) := by omega
      _ ≤ s.B (10^614) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le
theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      have hch : ch s ≤ s.B 2 := by
        rw [ch]
        exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
      have hb1 : b s ≤ s.B 1000001 := (Nat.add_le_add le_rfl hch).trans (s.B_add_le (by omega) (by omega))
      have hsd : (sortNet s).depth + 1 ≤ s.B 3000000 :=
        (Nat.add_le_add ((sort_depth s).trans ((Nat.pow_le_pow_left hb1 2).trans (s.B_pow_le (k := 2000002) (by omega)))) le_rfl).trans
          (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by omega))
      have hshd : (shiftNet s).depth + 1 ≤ s.B 3000000 :=
        (Nat.add_le_add ((sh_depth s).trans (hb1.trans (s.B_mono (by omega : 1000001 ≤ 2000002)))) le_rfl).trans
          (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by omega))
      have hmid : s.B (peak - gap / 20) * (s.B (10^614) + 1) + 1 ≤ s.B (peak - gap / 20 + 10^615) := by
        have h1 : s.B (10^614) + 1 ≤ s.B (10^614 + 1) :=
          s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
        have h2 : s.B (peak - gap / 20) * (s.B (10^614) + 1) ≤ s.B (peak - gap / 20 + 10^614 + 1) :=
          (Nat.mul_le_mul_left _ h1).trans (by rw [← s.B_add, Nat.add_assoc])
        exact (Nat.add_le_add h2 le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
          have h10 : 10^614 + 10^614 ≤ 10^615 := add_ten_pow_le (a := 614) (b := 614) (c := 615) (by decide) (by decide)
          have h2p : 2 ≤ 10^614 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
          exact (by rw [Nat.add_assoc, Nat.add_assoc] : peak - gap / 20 + 10^614 + 1 + 1 = peak - gap / 20 + (10^614 + 2)).le.trans
            (Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^614)) h2p).trans h10))))
      have htr1 : ((sortNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (10^613) + 1) + 1) ≤
          s.B (peak - gap / 20 + 10^616) := by
        have hle := s.B_mono (ten_pow_le (a := 613) (b := 614) (by decide))
        refine (Nat.mul_le_mul hsd ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hle le_rfl)) le_rfl).trans hmid)).trans
          (s.B_mul_le ?_)
        have : 3000000 ≤ 10^615 := (by omega : 3000000 ≤ 10^7).trans (ten_pow_le (by decide))
        have := add_ten_pow_le (a := 615) (b := 615) (c := 616) (by decide) (by decide)
        omega
      have htr2 : ((shiftNet s).depth + 1) * (s.B (peak - gap / 20) * (s.B (10^614) + 1) + 1) ≤
          s.B (peak - gap / 20 + 10^616) := by
        refine (Nat.mul_le_mul hshd hmid).trans (s.B_mul_le ?_)
        have : 3000000 ≤ 10^615 := (by omega : 3000000 ≤ 10^7).trans (ten_pow_le (by decide))
        have := add_ten_pow_le (a := 615) (b := 615) (c := 616) (by decide) (by decide)
        omega
      have hacc : s.B (peak - gap / 20) * (s.B (10^613) + 1) ≤ s.B (peak - gap / 20 + 10^616) :=
        le_trans (Nat.le_succ _) ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
          (s.B_mono (ten_pow_le (a := 613) (b := 614) (by decide))) le_rfl)) le_rfl).trans
          (hmid.trans (s.B_mono (by have := ten_pow_le (a := 615) (b := 616) (by decide); omega))))
      have hsub := Scale.peak_sub_gap_add_le (a := 30) (b := 20) (k := 10^617)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have h1 : 1 ≤ s.B (peak - gap / 20 + 10^616) := s.B_pos _
      calc
        _ ≤ 5 * s.B (peak - gap / 20 + 10^616) := by omega
        _ ≤ s.B 1 * s.B (peak - gap / 20 + 10^616) := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (peak - gap / 20 + 10^616 + 1) := by rw [← s.B_add, Nat.add_comm 1]
        _ ≤ s.B (peak - gap / 30) := s.B_mono (by
          have h17 := add_ten_pow_le (a := 616) (b := 616) (c := 617) (by decide) (by decide)
          have h1p : 1 ≤ 10^616 := ten_pow_pos _
          have : peak - gap / 20 + 10^616 + 1 ≤ peak - gap / 20 + 10^617 := by
            rw [Nat.add_assoc]; exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^616)) h1p).trans h17)
          exact this.trans hsub))
end Cargo
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl
theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)
theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff
namespace Cargo
theorem test_letter_le {f g : σ → Letter s}
    (hf : (letterCodec s).Easy w S 1 f) (hg : (letterCodec s).Easy w S 1 g) :
    Test w S (s.B (10^615)) (fun a => f a ≤ g a) := by
  obtain ⟨fx, fy⟩ := easy_letter_iff.mp hf
  obtain ⟨gx, gy⟩ := easy_letter_iff.mp hg
  refine (((fx.order_lt gx).or ((fx.eq gx).and (fy.order_le gy))).congr ?_).mono (by
    have ha : (addrCodec s).len ≤ s.B (10^612) := (fast_addr s w).len_le
    have hm : (amtCodec s).len ≤ s.B (10^612) := (fast_amt s w).len_le
    have h1 : 1 ≤ s.B (10^612) := s.B_pos (10^612)
    have h15 : s.B (10^613) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    calc
      ((addrCodec s).len + 3) * (1 + 1 + 3) +
          ((addrCodec s).len * (1 + 1 + 2) + (((amtCodec s).len + 3) * (1 + 1 + 3) + 1) + 1) + 1
          ≤ 112 * s.B (10^612) := by omega
      _ ≤ s.B (10^613) := s.mul_B_le_ten ((by decide : 112 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide)
      _ ≤ s.B (10^615) := h15)
  intro a
  change _ ↔ (f a).rank ≤ (g a).rank
  rw [Prod.Lex.le_iff]
  simp only [Letter.rank, ofLex_toLex, EmbeddingLike.apply_eq_iff_eq]
  rfl
variable {p : σ → s.pid}
open Classical
theorem test_step {x y : σ → Bundle s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (bundleCodec s).Easy w S 1 x)
    (hy : (bundleCodec s).Easy w S 1 y) (i : Pos (ch s)) :
    Test w S (s.B (10^620)) (fun a => Step (slot s _ (p a, i)) (x a) (y a)) := by
  obtain ⟨xd, xm⟩ := easy_letter_iff.mp hx.fst
  obtain ⟨yd, _⟩ := easy_letter_iff.mp hy.fst
  let C a := Cut (slot s _ (p a, i)) (x a).1 (y a).1
  have hc : Test w S (s.B (10^615)) C :=
    ((test_slot_zero hp i).or (xd.eq yd).not).mono (by
      have ha : (addrCodec s).len ≤ s.B (10^612) := (fast_addr s w).len_le
      have hL : s.L ≤ s.B (10^612) := s.L_le_B_ten (by decide)
      have hch : ch s ≤ s.B (10^612) := by
        rw [ch]
        exact ((Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le).trans
          (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
      have h1 : 1 ≤ s.B (10^612) := s.B_pos (10^612)
      calc
        (s.L + ch s) * (1 + 2) + ((addrCodec s).len * (1 + 1 + 2) + 1) + 1
            ≤ 20 * s.B (10^612) := by omega
        _ ≤ s.B (10^615) := s.mul_B_le_ten ((by decide : 20 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  have hd := Digits.ite hc (.const (k := 0) 0) hy.snd.signed_val
  have hbd a : ((x a).1.amt.val + (if C a then 0 else (y a).2.val)).natAbs ≤ 2^(accBits s + 1) := by
    apply (Int.natAbs_add_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · exact (x a).1.amt.property.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
    · split
      · exact Nat.zero_le _
      · exact (y a).2.property
  have he := hx.snd.signed_val.eq (xm.signed_val.add hd _ hbd) _
    (fun a => (x a).2.property.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) hbd
  have hl := hy.snd.signed_val.le (digits_limit yd) _ (fun a => (y a).2.property)
    (fun _ => (limit_small _).trans (Nat.one_le_two_pow))
  exact (he.and (hc.imp hl)).mono (by
    have hch : ch s ≤ s.B (10^610) := by
      rw [ch]
      exact ((Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le).trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
    have hL : s.L ≤ s.B (10^610) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^610) := s.B_pos _
    have hacc : accBits s ≤ s.B (10^611) := by
      change s.L + ch s + s.B (10^610) ≤ _
      calc
        _ ≤ 3 * s.B (10^610) := by omega
        _ ≤ s.B (10^611) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have h15 : s.B (10^615) ≤ s.B (10^615) := le_rfl
    have hacc' : accBits s ≤ s.B (10^615) := hacc.trans (s.B_mono (ten_pow_le (by decide)))
    have h2 : s.B (10^615) * s.B (10^615) ≤ s.B (10^616) :=
      s.B_mul_B_le_ten (a := 615) (b := 615) (c := 616) (by decide) (by decide)
    have h3 : s.B (10^616) ≤ s.B (10^620) := s.B_mono (ten_pow_le (by decide))
    have hacc1 : accBits s + 1 ≤ 2 * s.B (10^615) := by have := s.B_pos (10^615); omega
    have h15p : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    have h16p : 1 ≤ s.B (10^616) := s.B_pos (10^616)
    have h17p : 1 ≤ s.B (10^617) := s.B_pos (10^617)
    have h15_17 : s.B (10^615) ≤ s.B (10^617) := s.B_mono (ten_pow_le (by decide))
    have h16_17 : s.B (10^616) ≤ s.B (10^617) := s.B_mono (ten_pow_le (by decide))
    have h23 : s.B (10^616) * s.B (10^615) ≤ s.B (10^617) :=
      s.B_mul_B_le_ten (a := 616) (b := 615) (c := 617) (by decide) (by decide)
    have hA : (accBits s).succ + 2 ≤ 4 * s.B (10^615) := by omega
    have hB : accBits s + 1 + 2 ≤ 4 * s.B (10^615) := by omega
    have hC : 1 + (s.B (10^615) + 0 + 1 + 1) + 2 ≤ 6 * s.B (10^615) := by omega
    have hBC : (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) ≤ 24 * s.B (10^616) := by
      calc
        _ ≤ (4 * s.B (10^615)) * (6 * s.B (10^615)) := Nat.mul_le_mul hB hC
        _ = 24 * (s.B (10^615) * s.B (10^615)) := by ring
        _ ≤ 24 * s.B (10^616) := Nat.mul_le_mul_left 24 h2
    have hBC3 : 1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2 ≤ 27 * s.B (10^616) := by omega
    have hABC : ((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2) ≤ 108 * s.B (10^617) := by
      calc
        _ ≤ (4 * s.B (10^615)) * (27 * s.B (10^616)) := Nat.mul_le_mul hA hBC3
        _ = 108 * (s.B (10^616) * s.B (10^615)) := by ring
        _ ≤ 108 * s.B (10^617) := Nat.mul_le_mul_left 108 h23
    have htail : s.B (10^615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1 ≤ 30 * s.B (10^615) := by omega
    calc
      ((accBits s).succ + 2) * (1 + (accBits s + 1 + 2) * (1 + (s.B (10^615) + 0 + 1 + 1) + 2) + 2) +
          (s.B (10^615) + ((accBits s + 3) * (1 + (1 + 1) + 3) + 1) + 1) + 1
          ≤ 140 * s.B (10^617) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten (m := 140) (a := 617) (c := 620)
          ((by omega : 140 ≤ 10^3).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem test {x : σ → CargoBlock s} {v : σ → Dir s → Cert s}
    (hp : s.pidCodec.Easy w S 1 p)
    (hx : (blockCodec _ (letterCodec s)).Easy w S 1 x)
    (hv : ∀ d, (certCodec s).Easy w S 1 (fun a => v a d)) :
    Test w S (s.B (10^1020)) (fun a => Check (p a) (x a) (v a)) := by
  have hy : (blockCodec _ (bundleCodec s)).Easy w S 1
      (fun a => bundle (v a none).1 (v a none).2.1) :=
    easy_pi_iff.mpr fun i =>
      (((hv none).fst.apply (Fin.last _)).apply i).prod ((hv none).snd.fst.apply i)
  have hstep (i) := test_step hp (hy.apply i) (((hv none).snd.snd.apply (Fin.last _)).apply i) i
  have hsort := (sortNet s).test (v := fun a d => (v a d).1)
    (sorter_quick hp (fun _ _ => test_letter_le)) hx (fun d => (hv d).fst)
  have hshift := (shiftNet s).test (v := fun a d => (v a d).2.2)
    (shift_quick hp (bundleCodec s)) hy (fun d => (hv d).snd.snd)
  exact (hsort.and (hshift.and (test_all_fin hstep))).mono (by
    unfold Net.testCost
    rw [pow_ch]
    have hch : ch s ≤ s.B 2 := by
      rw [ch]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hb1 : b s ≤ s.B 1000001 := (Nat.add_le_add le_rfl hch).trans (s.B_add_le (by omega) (by omega))
    have hsd : (sortNet s).depth ≤ s.B (10^7) :=
      ((sort_depth s).trans ((Nat.pow_le_pow_left hb1 2).trans (s.B_pow_le (k := 2000002) (by omega)))).trans
        (s.B_mono (by omega : 2000002 ≤ 10^7))
    have hshd : (shiftNet s).depth ≤ s.B (10^7) :=
      ((sh_depth s).trans hb1).trans (s.B_mono (by omega : 1000001 ≤ 10^7))
    have hl : (letterCodec s).len ≤ s.B (10^613) := (fast_letter s w).len_le
    have hbu : (bundleCodec s).len ≤ s.B (10^614) := (fast_bundle s w).len_le
    have hbp : s.B (peak - gap / 20) ≤ s.B (10^1000) := s.B_mono ((Nat.sub_le _ _).trans peak_eq.le)
    have h614 : s.B (10^614) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h613 : s.B (10^613) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^615)
    have hmul : s.B (10^615) * (4 * s.B (10^615)) + 1 ≤ s.B (10^620) := by
      have : 4 * s.B (10^615) ≤ s.B (10^616) :=
        s.mul_B_le_ten ((by decide : 4 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ this) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
    have hsort1 : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (letterCodec s).len * (1 + 1 + 2) + 1 ≤ s.B (10^620) := by
        calc
          _ ≤ 5 * s.B (10^615) := by omega
          _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hsort2 : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1 ≤ s.B (10^620) := by
        have h10 : 1 + (4 * 1 + s.B (10^615) + 3) + 2 ≤ 11 * s.B (10^615) := by omega
        have h11 : 11 * s.B (10^615) ≤ s.B (10^616) :=
          s.mul_B_le_ten ((by decide : 11 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
        exact (Nat.add_le_add (Nat.mul_le_mul (hl.trans h613) (h10.trans h11)) le_rfl).trans
          (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hshift2 : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : (bundleCodec s).len * (1 + 1 + 2) + 1 ≤ s.B (10^620) := by
        calc
          _ ≤ 5 * s.B (10^615) := by omega
          _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hshift2' : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1 ≤ s.B (10^1010) := by
      have hch15 : ch s ≤ s.B (10^615) := hch.trans (s.B_mono (le_trans (by decide : 2 ≤ 10^1) (ten_pow_le (by decide))))
      have hL15 : s.L ≤ s.B (10^615) := s.L_le_B_ten (by decide)
      have ha : (bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1 ≤ s.B (10^620) := by
        have h12 : 1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2 ≤ 15 * s.B (10^615) := by omega
        have h15 : 15 * s.B (10^615) ≤ s.B (10^616) :=
          s.mul_B_le_ten ((by decide : 15 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
        exact (Nat.add_le_add (Nat.mul_le_mul (hbu.trans h614) (h12.trans h15)) le_rfl).trans
          (s.B_mul_B_add_one_le_ten (a := 615) (b := 616) (c := 620) (by decide) (by decide))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 620) (c := 1010) (by decide) (by decide))
    have hstep_c : s.B (peak - gap / 20) * (s.B (10^620) + 1) + 1 ≤ s.B (10^1010) := by
      have ha : s.B (10^620) + 1 ≤ s.B (10^621) :=
        s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          ((Nat.add_le_add (le_refl (10^620)) (ten_pow_pos 620)).trans
            (add_ten_pow_le (a := 620) (b := 620) (c := 621) (by decide) (by decide)))
      exact (Nat.add_le_add (Nat.mul_le_mul hbp ha) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 621) (c := 1010) (by decide) (by decide))
    have ht1 : (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1) ≤ s.B (10^1011) :=
      (Nat.mul_le_mul hsd hsort2).trans (s.B_mul_B_le_ten (a := 7) (b := 1010) (c := 1011) (by decide) (by decide))
    have ht2 : (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) ≤ s.B (10^1011) :=
      (Nat.mul_le_mul hshd hshift2').trans (s.B_mul_B_le_ten (a := 7) (b := 1010) (c := 1011) (by decide) (by decide))
    have h1010 : s.B (10^1010) ≤ s.B (10^1011) := s.B_mono (ten_pow_le (by decide))
    have hp11 : 1 ≤ s.B (10^1011) := s.B_pos (10^1011)
    have hsort1' : s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hsort1.trans h1010)
    have hshift1' : s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hshift2.trans h1010)
    have hstep' : s.B (peak - gap / 20) * (s.B (10^620) + 1) ≤ s.B (10^1011) :=
      (Nat.le_succ _).trans (hstep_c.trans h1010)
    calc
      (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + 1 + 2) + 1) +
        (sortNet s).depth * (s.B (peak - gap / 20) * ((letterCodec s).len * (1 + (4 * 1 + s.B (10^615) + 3) + 2) + 1) + 1) + 1) +
        ((s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + 1 + 2) + 1) +
          (shiftNet s).depth * (s.B (peak - gap / 20) * ((bundleCodec s).len * (1 + ((s.L + ch s) * (1 + 2) + 1 + 1 + 1) + 2) + 1) + 1) + 1) +
          s.B (peak - gap / 20) * (s.B (10^620) + 1) + 1) + 1
          ≤ 10 * s.B (10^1011) := by omega
      _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
end Cargo
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev Weight := Signed 0
theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega
public abbrev arity := s.B (10^600)
public abbrev Notes := Fin (arity s) → Box s × Amt s
public abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)
public structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s
public def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)
public abbrev Data := Option s.Header × Payload s
public abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)
public abbrev testBudget := s.B (10^700)
public abbrev arityGate := s.B 30000
public abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
public abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _
public structure Packet where
  body : Payload s
  script : Script s
public def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)
public instance : Finite (Packet s) := (packetCodec s).finite_dom
public instance : LinearOrder (Packet s) := (packetCodec s).order
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by
    have h1 := s.B_pos (10^612)
    have h10 : s.B (10^610) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h11 : s.B (10^611) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h600 : s.B (10^600) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have hmul : s.B (10^612) * s.B (10^612) ≤ s.B (10^613) := s.B_mul_B_le_ten (by decide) (by decide)
    have h13 : s.B (10^612) ≤ s.B (10^613) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^613)
    have hmul2 : s.B (10^600) * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by
      have : s.B (10^611) + s.B (10^612) + 1 + 1 ≤ 4 * s.B (10^612) := by omega
      calc
        _ ≤ s.B (10^612) * (4 * s.B (10^612)) := Nat.mul_le_mul h600 this
        _ = 4 * (s.B (10^612) * s.B (10^612)) := by ring
        _ ≤ 4 * s.B (10^613) := Nat.mul_le_mul_left 4 hmul
    have hsp : span s = s.B (10^610) := rfl
    have har : arity s = s.B (10^600) := rfl
    have hmul2' : arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by rw [har]; exact hmul2
    have h12_13 : s.B (10^612) ≤ s.B (10^613) := h13
    have h10_13 : s.B (10^610) ≤ s.B (10^613) := h10.trans h13
    calc
      span s + (7 * 0 + 37 + (3 * (s.B (10^612) + 1) + arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) + 1) + 1) + 1
          ≤ 100 * s.B (10^613) := by omega
      _ ≤ s.B (10^615) := s.mul_B_le_ten ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by
    have h1 : 1 ≤ s.B (10^700) := s.B_pos (10^700)
    have h15 : s.B (10^615) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
    have h30 : s.B 30000 ≤ s.B (10^700) := s.B_mono (le_trans (by omega : 30000 ≤ 10^5) (ten_pow_le (by decide)))
    have hmul : testBudget s * (arityGate s + 1) ≤ 2 * s.B (10^701) := by
      change s.B (10^700) * (s.B 30000 + 1) ≤ _
      calc
        _ ≤ s.B (10^700) * (2 * s.B (10^700)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (s.B (10^700) * s.B (10^700)) := by ring
        _ ≤ 2 * s.B (10^701) := Nat.mul_le_mul_left 2 (s.B_mul_B_le_ten (a := 700) (b := 700) (c := 701) (by decide) (by decide))
    have h00 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^701) := s.B_pos (10^701)
    calc
      s.B (10^615) + testBudget s * (arityGate s + 1) + 1 ≤ 10 * s.B (10^701) := by omega
      _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by
    have h9 : s.B (10^9) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h1 : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    calc
      3 * s.B (10^9) + 1 + s.B (10^615) + 1 ≤ 10 * s.B (10^615) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
public def requests := JointPairs.count (dataCodec s) (testBudget s)
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  have hd : (dataCodec s).len ≤ s.B (10^620) := (fast_data s 0).len_le
  have h1 : s.B (10^620) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
  have hp := s.B_pos (10^700)
  have h01 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
  calc
    _ ≤ 10 * s.B (10^701) := by
      have hmul : s.B (10^700) * s.B (10^700) ≤ s.B (10^701) := s.B_mul_B_le_ten (by decide) (by decide)
      nlinarith [s.B_pos (10^701)]
    _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    refine (requests_le s).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^710 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^710 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  have h30 : arityGate s + arityGate s ≤ s.B 30001 := s.B_add_le (by omega) (by omega)
  exact (Nat.add_le_add h h30).trans (s.B_add_le (i := 1) (j := 30001) (k := 1000000) (by omega) (by omega))
public def qh := (peak-gap/10) * s.T
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm
public abbrev Seat := Option (Pos (qh s))
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]
public abbrev Plan := Seat s → Packet s
public abbrev Plans := s.pid → Plan s
public abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : s.B (10^710) + 1 ≤ s.B (10^711) :=
      s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide); have := ten_pow_pos 710; omega)
    refine (Nat.mul_le_mul h1 h2).trans (s.B_mul_le ?_)
    have hsub := Scale.peak_sub_gap_add_le (a := 15) (b := 10) (k := 10^712)
      (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
    have := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
    have : 1 ≤ 10^711 := ten_pow_pos _
    omega)
variable {s}
public def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
public def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
public def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b
public def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)
public def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none
public def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)
public def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
public def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val
public def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)
public def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
public structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0
public def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih
public def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
public def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
public def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
public abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
public def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩
public def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩
public abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
public def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j
public def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    have hreq := requests_le s
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : arity s + (3 + requests s) ≤ s.B (10^711) := by
      have ha : s.B (10^600) ≤ s.B (10^710) := s.B_mono (ten_pow_le (by decide))
      have hp : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        s.B (10^600) + (3 + requests s) ≤ 5 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have hmul := (Nat.mul_le_mul h1 h2).trans (s.B_mul_le (k := peak - gap / 20 - 1) (by
      have hsub := Scale.peak_sub_gap_add_le (a := 20) (b := 10) (k := 10^712)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have hge : 1 ≤ peak - gap / 20 := by
        have := Nat.div_le_self gap 20
        have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
        rw [gap_eq, peak_eq]; omega
      have h10 := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
      have h2p : 2 ≤ 10^711 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
      have hstep : peak - gap / 10 + (1 + 10^711) + 1 ≤ peak - gap / 10 + 10^712 := by
        rw [Nat.add_assoc (peak - gap / 10) (1 + 10^711) 1]
        have : 1 + 10^711 + 1 = 10^711 + 2 := by omega
        rw [this]
        exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^711)) h2p).trans h10)
      omega))
    exact (Nat.add_le_add hmul le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
      have := Nat.div_le_self gap 20
      have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      rw [gap_eq, peak_eq]; omega))))
public def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)
public def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)
public def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]
public abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
public def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
public def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    classical
    refine Eq.symm ?_
    trans (∑ p : Reqs s, if q = req x i v p then (1 : ℤ) else 0)
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : q = req x i v p <;> simp [h]
    · simp only [Fintype.sum_prod_type, req, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by by_cases h : q = request (tag (header x i a) b) (v a b) c <;> simp [h]
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  have h2 : (s.B (peak - gap / 10) + 1) * requests s ≤ 2 ^ s.B 1 := by
    have ha : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
        ((Nat.add_le_add ((Nat.sub_le peak _).trans peak_eq.le) le_rfl).trans
          (le_trans (by have := ten_pow_pos 1000; omega)
            (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
    have hb : requests s ≤ s.B (10^710) := requests_le s
    refine ((Nat.mul_le_mul ha hb).trans (s.B_mul_B_le_ten (a := 1001) (b := 710) (c := 1002) (by decide) (by decide))).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^1002 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^1002 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  calc
    s.N * ((s.B (peak - gap / 10) + 1) * requests s)
        ≤ 2 ^ s.L * 2 ^ s.B 1 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (s.B 1000000 + s.B 1) := (pow_add ..).symm
    _ ≤ 2 ^ span s := Nat.pow_le_pow_right (by decide)
        ((s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)).trans (s.B_mono (by
          exact (by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 610) (by decide)))))
theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, if_neg hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl
theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff
theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)
theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
        s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
          ((Nat.add_le_add ((Nat.sub_le _ _).trans peak_eq.le) le_rfl).trans
            (le_trans (by have := ten_pow_pos 1000; omega) (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
      have hpos := s.B_pos (10^1001)
      calc
        (s.B (peak - gap / 10) + 1) * (2 * (0 + 6)) ≤ 12 * s.B (10^1001) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left 12 h1
        _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostVerify ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev queueNet := sorter (s.L + qh s) (Packet s)
public abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
public abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))
public abbrev Star := Dir s → State s
public abbrev Site := s.Header × Star s
public abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)
variable {s}
public def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)
open Classical in
public def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0
theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide
public abbrev States (s : Scale) := s.pid → State s
section
variable (x : s.Input) (i : s.Pin)
public def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)
public def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)
public def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)
theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩
theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm
theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => if_pos (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩
end
section
variable (s) (w : ℕ)
theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      have hqh : qh s ≤ s.B 2 := by
        rw [qh]
        exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
          s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
      have hdp : (queueNet s).depth + 1 ≤ s.B 3000000 := by
        have hsum : s.L + qh s ≤ s.B 1000001 :=
          (Nat.add_le_add le_rfl hqh).trans (s.B_add_le (by omega) (by omega))
        have hsq : (s.L + qh s) ^ 2 ≤ s.B 2000002 :=
          (Nat.pow_le_pow_left hsum 2).trans (s.B_pow_le (by decide))
        exact (Nat.add_le_add (queue_depth s) le_rfl).trans
          ((Nat.add_le_add hsq le_rfl).trans (s.B_add_lit_le (by
            rw [horizon_eq]; exact ten_pow_pos 5000) (by decide)))
      have hinner : s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1 ≤
          s.B (peak - gap / 10 + 10^711) := by
        have h1 : s.B (10^710) + 1 ≤ s.B (10^710 + 1) :=
          s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
        have h2 : s.B (peak - gap / 10) * (s.B (10^710) + 1) ≤ s.B (peak - gap / 10 + 10^710 + 1) := by
          calc
            _ ≤ s.B (peak - gap / 10) * s.B (10^710 + 1) := Nat.mul_le_mul_left _ h1
            _ = s.B (peak - gap / 10 + (10^710 + 1)) := (s.B_add _ _).symm
            _ = s.B (peak - gap / 10 + 10^710 + 1) := by rw [← Nat.add_assoc]
        exact (Nat.add_le_add h2 le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
          have h10 : 10^710 + 10^710 ≤ 10^711 := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide)
          have hpos : 2 ≤ 10^710 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
          rw [Nat.add_assoc (peak - gap / 10), Nat.add_assoc (peak - gap / 10)]
          exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^710)) hpos).trans h10)))
      have hq : ((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) ≤
          s.B (peak - gap / 40 - 2) := by
        refine (Nat.mul_le_mul hdp hinner).trans (s.B_mul_le ?_)
        have hk : 3000000 + 10^711 + 2 ≤ 10^800 := by
          have h3 : 3000002 ≤ 10^711 := (by omega : 3000002 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 711) (by decide))
          have h11 := add_ten_pow_le (a := 711) (b := 711) (c := 800) (by decide) (by decide)
          calc
            3000000 + 10^711 + 2 = 10^711 + 3000002 := by omega
            _ ≤ 10^711 + 10^711 := Nat.add_le_add le_rfl h3
            _ ≤ 10^800 := h11
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 10) (k := 3000000 + 10^711 + 2)
          (by decide) (by decide) (by decide) (by decide) hk
        have h2 : 2 ≤ peak - gap / 40 := by
          have hg : gap / 40 ≤ gap := Nat.div_le_self _ _
          have hp : gap + 2 ≤ peak :=
            (Nat.add_le_add (le_refl gap) ((by decide : 2 ≤ 10^1).trans (ten_pow_le_gap (by decide)))).trans
              (by rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
          omega
        omega
      have h15 : s.B (peak - gap / 15) ≤ s.B (peak - gap / 40 - 2) := s.B_mono (by
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 15) (k := 2) (by decide) (by decide) (by decide) (by decide)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide)))
        omega)
      have h30 : s.B (peak - gap / 30) ≤ s.B (peak - gap / 40 - 2) := s.B_mono (by
        have h1 := Scale.peak_sub_gap_add_le (a := 40) (b := 30) (k := 2) (by decide) (by decide) (by decide) (by decide)
          ((by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide)))
        omega)
      have hsub : 2 ≤ peak - gap / 40 := by
        have hg : gap / 40 ≤ gap := Nat.div_le_self _ _
        have hp : gap + 2 ≤ peak :=
          (Nat.add_le_add (le_refl gap) ((by decide : 2 ≤ 10^1).trans (ten_pow_le_gap (by decide)))).trans
            (by rw [gap_eq, peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide))
        omega
      have hsum1 : ((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) +
          s.B (peak - gap / 30) + 1 ≤ s.B (peak - gap / 40 - 1) := by
        have hpos : 1 ≤ s.B (peak - gap / 40 - 2) := s.B_pos _
        calc
          _ ≤ 3 * s.B (peak - gap / 40 - 2) := by omega
          _ ≤ s.B 1 * s.B (peak - gap / 40 - 2) := Nat.mul_le_mul_right _
            (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
          _ = s.B (1 + (peak - gap / 40 - 2)) := (s.B_add 1 _).symm
          _ ≤ s.B (peak - gap / 40 - 1) := s.B_mono (by omega)
      calc
        s.B (peak - gap / 15) +
            (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (10^710) + 1) + 1) +
              s.B (peak - gap / 30) + 1) + 1
            ≤ s.B (peak - gap / 40 - 1) + s.B (peak - gap / 40 - 1) + 1 := by
              have := s.B_mono (show peak - gap / 40 - 2 ≤ peak - gap / 40 - 1 by omega)
              omega
        _ ≤ 3 * s.B (peak - gap / 40 - 1) := by have := s.B_pos (peak - gap / 40 - 1); omega
        _ ≤ s.B 1 * s.B (peak - gap / 40 - 1) := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B (1 + (peak - gap / 40 - 1)) := (s.B_add 1 _).symm
        _ = s.B (peak - gap / 40) := congrArg s.B (by omega))
theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    have hL1 : s.L + 1 ≤ s.B 1000001 := s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have hst : s.B (peak - gap / 40) + 1 ≤ s.B (peak - gap / 40 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have hpi : (s.L + 1) * (s.B (peak - gap / 40) + 1) ≤ s.B (peak - gap / 40 + 1000002) :=
      (Nat.mul_le_mul hL1 hst).trans (s.B_mul_le (by omega))
    have hsub := Scale.peak_sub_gap_add_le (a := 50) (b := 40) (k := 1000004)
      (by decide) (by decide) (by decide) (by decide)
      ((by omega : 1000004 ≤ 10^7).trans (ten_pow_le (by decide)))
    have hhdr : s.B (10^9) ≤ s.B (peak - gap / 40 + 1000002) := s.B_mono (by
      have hg : gap / 40 ≤ 10^900 := (Nat.div_le_self gap 40).trans gap_eq.le
      have hp : 10^900 + 10^900 ≤ peak := by
        rw [peak_eq]; exact add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      have h9 : 10^9 ≤ 10^900 := ten_pow_le (a := 9) (b := 900) (by decide)
      have hsub9 : 10^900 ≤ peak - gap / 40 := Nat.le_sub_of_add_le ((Nat.add_le_add_left hg (10^900)).trans hp)
      exact (h9.trans hsub9).trans (Nat.le_add_right _ _))
    calc
      s.B (10^9) + (s.L + 1) * (s.B (peak - gap / 40) + 1) + 1
          ≤ 3 * s.B (peak - gap / 40 + 1000002) := by
            have := s.B_pos (peak - gap / 40 + 1000002); omega
      _ ≤ s.B 1 * s.B (peak - gap / 40 + 1000002) := Nat.mul_le_mul_right _
        (s.lit_le_B ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) le_rfl)
      _ = s.B (peak - gap / 40 + 1000003) := by rw [← s.B_add, Nat.add_comm 1, Nat.add_assoc]
      _ ≤ s.B (peak - gap / 50) := s.B_mono (by omega))
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  have h1 := (fast_state s 0).len_le
  have hpos : 0 < gap / 40 := by
    rw [gap_eq]
    have h10 : 10 ^ 898 ≤ 10 ^ 900 / 10 ^ 2 := ten_pow_le_div (a := 900) (b := 2) (c := 898) (by decide)
    have hdiv : 10 ^ 900 / 10 ^ 2 ≤ 10 ^ 900 / 40 := Nat.div_le_div_left (by decide) (by decide)
    exact lt_of_lt_of_le (ten_pow_pos 898) (h10.trans hdiv)
  have hgp : gap / 40 ≤ peak := (Nat.div_le_self _ _).trans gap_le_peak
  calc
    2 * (stateCodec s).len ≤ s.B 1 * s.B (peak - gap / 40) :=
      Nat.mul_le_mul (s.two_le_B le_rfl) h1
    _ = s.B (1 + (peak - gap / 40)) := (s.B_add 1 _).symm
    _ < s.B peak := s.B_strictMono (by
      have h2 : 2 ≤ gap / 40 := by
        rw [gap_eq]
        have h10 : 10 ^ 898 ≤ 10 ^ 900 / 10 ^ 2 := ten_pow_le_div (a := 900) (b := 2) (c := 898) (by decide)
        have hdiv : 10 ^ 900 / 10 ^ 2 ≤ 10 ^ 900 / 40 := Nat.div_le_div_left (by decide) (by decide)
        exact ((by decide : 2 ≤ 10^1).trans (ten_pow_le (a := 1) (b := 898) (by decide))).trans (h10.trans hdiv)
      omega)
theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    have hqh : qh s ≤ s.B 2 := by
      rw [qh]
      exact (Nat.mul_le_mul (s.lit_le_B ((Nat.sub_le _ _).trans peak_le_horizon) le_rfl)
        s.T_lt_B1.le).trans (s.B_add 1 1).symm.le
    have hdp : (sorter (s.L + qh s) (Packet s)).depth ≤ s.B 3000000 := by
      have hsum : s.L + qh s ≤ s.B 1000001 :=
        (Nat.add_le_add le_rfl hqh).trans (s.B_add_le (i := 1000000) (j := 2) (k := 1000001) (by omega) (by omega))
      exact (sorter_depth (s.L + qh s) (Packet s)).trans
        ((Nat.pow_le_pow_left hsum 2).trans (s.B_pow_le (i := 1000001) (d := 2) (k := 3000000) (by omega)))
    have hlen : (packetCodec s).len ≤ s.B (10^710) := (fast_packet s w).len_le
    have hbp : s.B (peak - gap / 10) ≤ s.B (10^1000) := s.B_mono ((Nat.sub_le _ _).trans peak_eq.le)
    have hk1 : 0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2 ≤ s.B (10^711) := by
      have hp710 : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        _ ≤ 18 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten (m := 18) (a := 710) (c := 711)
          ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)
    have hk2 : (packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1 ≤
        s.B (10^713) :=
      (Nat.add_le_add (Nat.mul_le_mul hlen hk1) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 710) (b := 711) (c := 713) (by decide) (by decide))
    have hterm : s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1 ≤
        s.B (10^1010) :=
      (Nat.add_le_add (Nat.mul_le_mul hbp hk2) le_rfl).trans
        (s.B_mul_B_add_one_le_ten (a := 1000) (b := 713) (c := 1010) (by decide) (by decide))
    have hlin : s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) ≤ s.B (10^1010) := by
      have hp710 : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      have ha : (packetCodec s).len * (0 + 0 + 2) + 1 ≤ s.B (10^711) := by
        calc
          _ ≤ 3 * s.B (10^710) := by omega
          _ ≤ s.B (10^711) := s.mul_B_le_ten (m := 3) (a := 710) (c := 711)
            ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)
      exact (Nat.mul_le_mul hbp ha).trans
        (s.B_mul_B_le_ten (a := 1000) (b := 711) (c := 1010) (by decide) (by decide))
    have hdp_big : (sorter (s.L + qh s) (Packet s)).depth ≤ s.B (10^1010) :=
      hdp.trans (s.B_mono ((by omega : 3000000 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 1010) (by decide))))
    have hmul : (sorter (s.L + qh s) (Packet s)).depth *
        (s.B (peak - gap / 10) *
          ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) ≤
        s.B (10^1011) :=
      (Nat.mul_le_mul hdp_big hterm).trans
        (s.B_mul_B_le_ten (a := 1010) (b := 1010) (c := 1011) (by decide) (by decide))
    have hm10 : s.B (10^1010) ≤ s.B (10^1020) := s.B_mono (ten_pow_le (a := 1010) (b := 1020) (by decide))
    have hm11 : s.B (10^1011) ≤ s.B (10^1020) := s.B_mono (ten_pow_le (a := 1011) (b := 1020) (by decide))
    have hpos : 1 ≤ s.B (10^1020) := s.B_pos (10^1020)
    have hsum :
        s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
          (sorter (s.L + qh s) (Packet s)).depth *
            (s.B (peak - gap / 10) *
              ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) +
          1 +
          s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
          1 +
          s.B (10^1020) +
          1 ≤
        7 * s.B (10^1020) := by omega
    exact hsum.trans (s.mul_B_le_ten (m := 7) (a := 1020) (c := 1030)
      ((by decide : 7 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide)))
theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by
      have h1 : s.B (10^1030) + s.B (10^1020) ≤ s.B (10^1031) :=
        s.B_add_B_le_ten (a := 1030) (b := 1020) (c := 1031) (by decide) (by decide)
      have hpos : 1 ≤ s.B (10^1031) := s.B_pos _
      have h2 : s.B (10^1031) + s.B (10^1031) ≤ s.B (10^1100) :=
        s.B_add_B_le_ten (a := 1031) (b := 1031) (c := 1100) (by decide) (by decide)
      omega)
end
public def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false
theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega
public def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩
theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dif_pos (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]
theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]
public def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩
theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dif_neg, dif_neg]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _
public def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))
public def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)
theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _
theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..
public def hot (s : Scale) : s.Cables := fun _ _ => true
theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h
open Classical in
public def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u
public def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)
theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, if_neg (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)
theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  if_pos rfl
theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, if_neg e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩
theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _
theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      have hpin := s.pin_len
      have hcab := s.cables_len.le
      have hinv := (s.fast_invocCodec (w := 0)).len_le
      have h1 : s.B (peak + 10^9) ≤ s.B (10^1001) := s.B_mono (by
        rw [peak_eq]; exact add_ten_pow_le (a := 1000) (b := 9) (c := 1001) (by decide) (by decide))
      have h2 : s.B (peak - gap / 50) ≤ s.B (10^1001) := s.B_mono (by
        exact ((Nat.sub_le _ _).trans peak_eq.le).trans (ten_pow_le (a := 1000) (b := 1001) (by decide)))
      have h3 : s.B (10^1100) ≤ s.B (10^1100) := le_rfl
      have h4 : s.B (10^1001) ≤ s.B (10^1100) := s.B_mono (ten_pow_le (a := 1001) (b := 1100) (by decide))
      have h5 : s.invocCodec.len ≤ s.B (10^1100) := hinv.trans (h1.trans h4)
      have h6 : s.cablesCodec.len ≤ s.B (10^1100) := hcab.trans (by
        calc
          s.L * s.n = s.B (1000000 + peak) := (s.B_add _ _).symm
          _ ≤ s.B (10^1100) := s.B_mono (by
            rw [peak_eq]
            have : 1000000 ≤ 10^1000 := (by omega : 1000000 ≤ 10^6).trans (ten_pow_le (a := 6) (b := 1000) (by decide))
            exact (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide)).trans' (by omega)
              |>.trans (ten_pow_le (a := 1001) (b := 1100) (by decide))))
      have h7 : s.pinCodec.len ≤ s.B (10^1100) := hpin.trans (by
        have hL := s.L_le_B_ten (c := 1000) (by decide)
        calc
          2 * s.L + 1 ≤ 3 * s.B (10^1000) := by have := s.B_pos (10^1000); omega
          _ ≤ s.B (10^1100) := s.mul_B_le_ten ((by decide : 3 ≤ 10^1).trans (ten_pow_le_horizon (a := 1) (by decide))) (by decide))
      have h8 : s.B 50 ≤ s.B (10^1100) := s.B_mono (le_trans (by decide : 50 ≤ 10^2) (ten_pow_le (a := 2) (b := 1100) (by decide)))
      have h2' : s.B (peak - gap / 50) ≤ s.B (10^1100) := h2.trans h4
      have hpos : 1 ≤ s.B (10^1100) := s.B_pos (10^1100)
      have hsum : s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) +
          (0 + (s.B (peak - gap / 50) + s.B (10^1100) + s.invocCodec.len * (0 + 2) + 2)) + 1 ≤
          12 * s.B (10^1100) := by omega
      exact hsum.trans (s.mul_B_le_ten (m := 12) (a := 1100) (c := 1200)
        ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (a := 2) (by decide))) (by decide)))
public def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩
public def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩
theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))
theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm
private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z
private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)
theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

namespace OAI.ERH
public def _m7 : Prop := ∀ u : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Weight, |u.val| ≤ 1
end OAI.ERH

namespace OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m7
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 => h2 hm1 hm2 hm3 hm4 hm5 hm6 h1

end OMA.R_ERH_extended_riemann_hypothesis_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
