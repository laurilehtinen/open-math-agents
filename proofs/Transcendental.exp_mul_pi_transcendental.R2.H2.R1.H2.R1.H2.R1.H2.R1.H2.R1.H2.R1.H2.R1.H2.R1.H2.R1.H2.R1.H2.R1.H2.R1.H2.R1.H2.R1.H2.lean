import OMAReductions.R_Transcendental_exp_mul_pi_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
This closed atomic reduction tree partitions the 649-module (~6.72 MB stripped)
proof into 15 reductions and 16 leaf proofs, each <= 460 KB and <= 60 local
definitions per reduction. The `scl` tactic / `Arith.Scl.*` and `generic_point`
modules were replaced with direct Mathlib proofs, and all disallowed `set_option`,
`attribute`, `notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Save ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
set_option synthInstance.maxSize 1024 in
instance _inst_dec_aux : DecidableEq P.Aux := inferInstance
set_option synthInstance.maxSize 1024 in
instance _inst_fin_aux : Fintype P.Aux := inferInstance
open Fintype
def localY (h : P.H) (xy : P.L.XY) := (P.tile h).val * P.baseChart.lo (xy,h)
structure Tight : Prop where
  hits (d : P.Addr) (a : d.Arg) :
    P.Hits d.i d.k (P.coeff d a false) (P.aim d)
  kick (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (xy : P.L.XY) :
    P.Hits d.i d.k (P.coeff d a b) (P.localY h xy)
  x (d : P.Addr) (a : d.Arg) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n
  y (d : P.Addr) (b : Bool) (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window
  xFee : card (P.V × P.L.Lens) * P.dust + P.fee ≤ P.rate
  yFee : card P.L.Axis * P.dust ≤ P.rate
  fee : P.fee ≤ P.rate
abbrev Wire (m : ℕ) := Bool → Matrix (P.Spine m) (P.Spine m) ℂ
variable (m : ℕ) (E : P.B.W → ℂ) (M : P.Mode)
variable (w : P.Wire m) (d : P.Addr)
def saveMotion (b : Bool) := (P.sys E M.σ).wire (w b) (P.chart m M.σ).edge
def Respects :=
  ∀ b j i, w b j i ≠ 0 → (P.chart m M.σ).center j = (P.chart m M.σ).center i
def saveDecoder {E} (hE : P.Sep E) : P.Decoder m :=
  P.decoder m ((P.chart m M.σ).basis (P.sys E M.σ) (P.sonde hE M))
def head (j : P.Spine m) : P.H :=
  P.deck.gal M.σ j.1
abbrev Ported (cost : ℝ) (f : d.Arg → P.ModelMat m) :=
  Braid.Ported (fun _ => ()) (fun _ => P.B.reads M.pad d.i d.k) cost f
section Slide
def slide (go : P.H → P.L.XY → P.L.XY)
    (phase : P.H → P.L.XY → P.B.Reads d.i → ℂ) : P.ModelMat m :=
  P.parade m (route
    (fun s => (go (P.head m M s.2) s.1, s.2))
    (fun s => diagonal (fun z => phase (P.head m M s.2) s.1
      (P.B.reads M.pad d.i d.k (z.2 ∘ Prod.swap)))))
lemma sig_swap_injective :
    Function.Injective (fun i : P.B.Sig => i ∘ Prod.swap) :=
  fun _ _ h => funext fun c => congrFun h c.swap
lemma port_slide (go : d.Arg → P.H → P.L.XY → P.L.XY)
    (phase : d.Arg → P.H → P.L.XY → P.B.Reads d.i → ℂ) :
    P.Ported m M d (logCard P.H)
      (fun a => P.slide m M d (go a) (phase a)) := by
  refine ⟨P.H, inferInstance, inferInstance, le_rfl,
    (fun h a r => .of fun u' u =>
      if u' = (u.1, go a h u.2) then phase a h u.2 r else 0),
    (fun h => .of fun j' j => if h = P.head m M j ∧ j' = j then 1 else 0), ?_⟩
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  rw [Fintype.sum_eq_single (P.head m M j)]
  swap
  · intro h hn; simp [hn]
  simp only [of_apply, slide, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    route_apply, diagonal_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true,
    true_and, mul_ite, mul_one, mul_zero]
  by_cases h : i' = i
  · subst i'
    simp only [and_true, ↓reduceIte, ← ite_and]
    exact if_congr (and_assoc.trans (and_comm.trans and_assoc)) rfl rfl
  · simp [h]
def serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) : P.ModelMat m :=
  P.parade m (.of fun (z',s') (z,s) =>
    if s'.1 = s.1 ∧ z' = z then v s'.2 s.2 else 0)
lemma port_serve (v : Matrix (P.Spine m) (P.Spine m) ℂ) :
    P.Ported m M d (logCard P.H) (fun _ => P.serve m v) := by
  refine ⟨Unit, inferInstance, inferInstance, ?_, fun _ _ _ => 1, fun _ => v, ?_⟩
  · rw [logCard_unit]; exact logCard_nonneg _
  rintro a i' ⟨z',x'⟩ j' i ⟨z,x⟩ j
  simp only [serve, parade, reindex_apply, submatrix_apply, relabel, Equiv.coe_fn_symm_mk,
    of_apply, Prod.mk.injEq, P.sig_swap_injective.eq_iff, and_true, one_apply,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩, fun h => ⟨h.2.2,h.2.1,h.1⟩⟩ rfl rfl
end Slide
variable (a : d.Arg)
def plan : Letter → P.ModelMat m
  | .X b => P.slide m M d
      (fun h xy => (xy.1 + (P.sys E M.σ).dx (P.dirX d a b) (P.frame h), xy.2))
      (fun h xy => P.response M d.i (P.coeff d a b) (P.localY h xy))
  | .Y b => P.slide m M d
      (fun h xy => (xy.1, xy.2 + P.L.dy (P.frame h) (P.dirY d b)))
      (fun _ _ _ => 1)
  | .H b => P.serve m (w b)
lemma port_plan (l) :
    P.Ported m M d (logCard P.H) (fun a => P.plan m E M w d a l) := by
  cases l <;> simp only [plan]
  case X => exact P.port_slide ..
  case Y => exact P.port_slide ..
  case H => exact P.port_serve ..
lemma port_play :
    P.Ported m M d (8 * logCard P.H) (fun a => play (P.plan m E M w d a)) := by
  rw [← play_count]
  exact Braid.Ported.list_prod (g := fun l a => P.plan m E M w d a l)
    (fun l _ => P.port_plan ..)
variable {E}
lemma save_decode (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) (l) :
    RankErr P.rate
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (P.cmd m E M.σ d a (P.saveMotion m E M w) l))
      (P.plan m E M w d a l) := by
  rw [saveDecoder, decode]
  cases l
  case H b =>
    rw [cmd, saveMotion, Chart.decode_wire _ _ _ _ (hw b), plan, serve]
    exact (RankErr.refl _).mono P.rate_pos.le
  case Y b =>
    rw [cmd, plan, slide]
    simp only [diagonal_one]
    apply RankErr.reindex
    exact ((P.chart m M.σ).decode_Y (P.sys E M.σ) (P.dirY d b) (P.sonde hE M)
      (fun _ _ _ => ht.y d b _ _ _)).mono ht.yFee
  case X b =>
    rw [cmd, plan, slide]
    apply RankErr.reindex
    apply RankErr.mono _ ht.xFee
    let act (s : P.Shell m) :=
      P.diagResponse M d.i d.k (P.coeff d a b) (P.localY (P.head m M s.2) s.1)
    refine (P.chart m M.σ).decode_X (P.sys E M.σ) (P.dirX d a b) (P.sonde hE M)
      (fun _ _ _ => ht.x d a b _ _ _) P.fee_nonneg (w := act) (fun s => ?_)
    rw [Chart.kick, Chart.xStep, Matrix.mul_assoc]
    exact P.sense hE M _ _ _ _ (ht.kick d a b (P.head m M s.2) s.1)
lemma save_decodes (hE : P.Sep E) (hw : P.Respects m M w)
    (ht : P.Tight) :
    RankErr (8 * P.rate)
      ((P.saveDecoder m M hE).change (P.saveDecoder m M hE)
        (play (P.cmd m E M.σ d a (P.saveMotion m E M w))))
      (play (P.plan m E M w d a)) := by
  rw [← play_count, play, play, Coord.change_list_prod]
  exact RankErr.list_prod fun _ _ => P.save_decode m M w d a hE hw ht _
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.Available ===
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
lemma HasModel.widen_span {X Y : Type*} [Fintype Y] [DecidableEq Y]
    {m n : ℕ} {h p r j : ℝ} {S S' : Set (Matrix X Y ℂ)} {d : ℂ} {g : Matrix X Y ℂ}
    {F : Matrix (X × Fin m) (Y × Fin n) ℂ}
    (hf : HasModel h p r j S d g F) (hs : S ⊆ Submodule.span ℂ S') :
    HasModel h p r j S' d g F := by
  obtain ⟨h1, h2, M, h3, h4⟩ := hf
  exact ⟨h1,h2,M,mem_allowed_iff.mpr fun i k =>
    (Submodule.span_le.mpr hs) (mem_allowed_iff.mp h3 i k),h4⟩
end OAI.NumberTheory.Transcendence.Curves.Continuation
namespace OAI.NumberTheory.Transcendence.Arc
open Matrix MatrixApprox Curves Kernel Continuation
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {t : Transition ι}
lemma Light.mono {h : Hol ι} {c c' : ℕ} (hh : Light t c h) (hle : c ≤ c') :
    Light t c' h where
  upper := hh.upper
  constant := hh.constant
  inField := hh.inField
  height N := (hh.height N).trans (by gcongr)
private lemma scale (Q : Prop) {D : ℝ} (hD : 1 ≤ D) {C : ℕ} (hC : 1 ≤ (C : ℝ))
    (t : Transition ι) :
    ∀ᶠ c : ℕ in atTop, ∀ (n a : ℕ) [NeZero n] (_ : 2 ≤ n) (_ : 2 ≤ a)
      (s : Slot ι n) (H : ℝ) (_ : 1 ≤ H) (_ : Q → H ≤ (n : ℝ)^C)
      (_ : s.Controlled t C H),
      ∃ e : ℕ, (Q → e = 0) ∧ ∀ m : ℕ, e ≤ m →
        ∀ b d : ℕ, 2 ≤ b → b ≤ a → 1 ≤ d → (n*a)^c * d ≤ m →
        let r := (D * b)^20
        (Fintype.card s.S : ℝ) ≤ m ∧ H ≤ m ∧ r ≤ m ∧
        8 * (H + Fintype.card s.S + d * (C * r)) ≤ m / r := by
  let f := Fintype.card ι * Fintype.card ι
  let r (x : ℝ) := (D*x)^20
  have h₁ : PowBound (fun x => (24 * x^C) * r x) (fun x => x) := by
    unfold r; exact ((PowBound.const 24).mul (PowBound.arg.pow C)).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₂ : PowBound (fun x => (24 * (C * x^f)) * r x) (fun x => x) := by
    unfold r; exact ((PowBound.const 24).mul ((PowBound.const (C : ℝ)).mul (PowBound.arg.pow f))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  have h₃ : PowBound (fun x => (24 * (C * r x)) * r x) (fun x => x) := by
    unfold r; exact ((PowBound.const 24).mul ((PowBound.const (C : ℝ)).mul (((PowBound.const D).mul PowBound.arg).pow 20))).mul (((PowBound.const D).mul PowBound.arg).pow 20)
  filter_upwards [h₁.bound, h₂.bound, h₃.bound] with c hc₁ hc₂ hc₃
  intro n a _ hn ha s H hH hQ hs
  let y : ℝ := ((n*a : ℕ) : ℝ)
  have hnya : n ≤ n*a := Nat.le_mul_of_pos_right _ (by omega)
  have haya : a ≤ n*a := Nat.le_mul_of_pos_left _ (by omega)
  have hny : (n : ℝ) ≤ y := Nat.cast_le.mpr hnya
  have hy : 2 ≤ y := le_trans (by exact_mod_cast hn) hny
  refine ⟨if Q then 0 else ⌈24 * H * r y⌉₊, fun h => if_pos h,
    fun m he b d hb hba hd hm' => ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : y^c * d ≤ m := by unfold y; exact_mod_cast hm'
  have hm₀ : y^c ≤ (m : ℝ) := (le_mul_of_one_le_right (by positivity) hd').trans hm
  have hr : 1 ≤ r b :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hD (by exact_mod_cast (by omega : 1 ≤ b)))
  have hr' : r b ≤ r y := by unfold r; gcongr; exact Nat.cast_le.mpr (hba.trans haya)
  have hh : 24 * H * r b ≤ m := by
    by_cases h : Q
    · refine le_trans ?_ ((hc₁ y hy).trans hm₀)
      have hu := (hQ h).trans (pow_le_pow_left₀ (by positivity) hny C)
      gcongr
    · rw [if_neg h] at he
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans (Nat.ceil_le.mp he)
  have hs' : 24 * Fintype.card s.S * r b ≤ m := by
    have hsheet : (Fintype.card (Sheet ι n) : ℝ) ≤ (n : ℝ)^f := by
      exact_mod_cast card_sheet_le ι n
    have hs'' : (Fintype.card s.S : ℝ) ≤ C * y^f :=
      hs.card.trans (mul_le_mul_of_nonneg_left
        (hsheet.trans (pow_le_pow_left₀ (by positivity) hny _)) (by positivity))
    refine le_trans ?_ ((hc₂ y hy).trans hm₀)
    gcongr
  have hc : (24 * (C * r b)) * r b * d ≤ m := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hc₃ y hy) (by positivity)).trans hm)
    have hry := hr.trans hr'
    gcongr
  have aux {x : ℝ} (hx : 0 ≤ x) : x ≤ 24 * x * r b :=
    (le_mul_of_one_le_left hx (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hr)
  refine ⟨(aux (by positivity)).trans hs', (aux (by positivity)).trans hh,
    (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_mul_of_one_le_of_one_le
      (by norm_num) hH)).trans hh, ?_⟩
  change 8 * (H + Fintype.card s.S + d * (C * r b)) ≤ m / r b
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh, hs', hc]
private lemma rank_budget {n : ℕ} [NeZero n] {s : Slot ι n} {C D H : ℝ}
    (hs : s.Controlled t C H) (hD : 0 < D) (hCD : C ≤ D)
    (J : Type) [Fintype J] (m b : ℕ) :
    Fintype.card (s.S × J) * (m : ℝ) / (D * b) ≤
      Fintype.card (Sheet ι n × J) * (m : ℝ) / b := by
  rw [← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀' hD).mpr ?_) (by positivity)
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [← mul_assoc D, ← mul_assoc D]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (hs.card.trans (mul_le_mul_of_nonneg_right hCD (by positivity))) (by positivity)
lemma Prepared.available (hc : ContinuationClaim) {Q : Prop}
    (hp : Prepared t Q) : Available t Q := by
  intro k
  obtain ⟨hf, R, hR₀, prep⟩ := hp
  have hR : 1 ≤ R := by linarith only [hR₀]
  obtain ⟨δ, hδ, cont⟩ := hc R (k+1) hR₀ (by simp)
  obtain ⟨l, w, C, h, h', hw, hdelta, hC, hh, hh', prep⟩ := prep δ hδ
  obtain ⟨U, _, hcont⟩ := cont l
  obtain ⟨X₀, kont⟩ := eventually_atTop.1 hcont
  obtain ⟨D, hDC, hDR, hDX⟩ :=
    ((eventually_ge_atTop (C : ℝ)).and
      ((eventually_ge_atTop R).and (eventually_ge_atTop X₀))).exists
  have hD := hR.trans hDR
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  obtain ⟨B,hB⟩ := Slot.gate_height t l w C
  obtain ⟨c, hc2, hcl, hcC, hcB, hcU, scl, short⟩ :=
    ((eventually_ge_atTop 2).and <|
     (eventually_ge_atTop (2^l)).and <|
     (eventually_ge_atTop C).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and <|
     (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop U)).and <|
     (scale Q hD hC' t).and
       (eventually_matches_small hf C (4*R) D (by linarith only [hR]))).exists
  refine ⟨c,h,h',hc2,hh.mono hcC,hh'.mono hcC,?_⟩
  intro n a _ hn ha
  obtain ⟨s,H,hH,hQ,hs,scenes⟩ := prep n hn
  obtain ⟨e,he,scl⟩ := scl n a hn ha s H hH hQ hs
  refine ⟨e, he, ?_⟩
  intro m hm he
  refine ⟨{
    l := len m l
    le := by rw [len_eq]; exact Nat.mul_le_mul_right m hcl
    ge := le_len _ _
    F := s.gate m l w
    height := ?_
    invariant := hs.gate_invariant hw _ _
    model := ?_ }⟩
  · obtain ⟨hs',hh',-⟩ := scl m he a 1 ha le_rfl le_rfl (by rwa [mul_one])
    exact smallHeight_iff.mp ((hB n hn s H hs m hs' hh').mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB (by positivity))
      (Real.log_natCast_nonneg n)))
  · intro J _ _ p d b σ hd hmd hp hσ hb hba
    obtain ⟨_,_,hmr,hbudget⟩ := scl m he b d hb hba hd hmd
    obtain ⟨P⟩ := scenes σ hσ
    have hDb : D ≤ D * b :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
    obtain ⟨u,v,y,z⟩ := P.growth hp
      (hDR.trans (hDb.trans (le_self_pow₀ (hD.trans hDb) (by norm_num))))
      hC' (by positivity) (by exact_mod_cast hd) hbudget
    have M := kont _ (hDX.trans hDb) m hmr P.geom (P.sound hp).system P.z P.chain
      (P.ins p) (P.out p) u v y z
    refine ⟨_, P.thru_target hp, ?_⟩
    rw [← P.full_gate hp, hdelta, map_sub, P.base, P.base]
    refine (M.mono (mul_le_mul_of_nonneg_right hcU (by positivity)) ?_
      (rank_budget hs (by positivity) hDC J m b) ?_).widen_span ?_
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hD) (by positivity)
    · rw [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by simp) (by positivity)
    · rintro _ ⟨q,hq,rfl⟩
      rw [P.out_transfer_ins hp]
      rcases P.thru_moves p (q.cast P.traces.source.symm P.traces.target.symm)
        with e|⟨g,hg,hm,e⟩
      · rw [e]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨g,⟨hg,short b hb P.moderate hσ (hq.cast ..) hm⟩, e.symm⟩
end OAI.NumberTheory.Transcendence.Arc
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Primitive ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive
open Matrix MatrixApprox Arc
variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {J : Type} [DecidableEq J] [Fintype J]
    {N A d m c C : ℕ} {t : Transition ι}
namespace Scale
variable (s : Scale N d A C m)
include s
lemma d_base : d ≤ N*d*A :=
  (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) s.n_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))
lemma n_base : N ≤ N*d*A :=
  (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)).trans
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge))
lemma arc_size {q : ℕ} (hc : (q+1)*c + 1 ≤ C) : (N*(q*A))^c * d ≤ m := by
  have hy : N*(q*A) ≤ (N*d*A)^(q+1) := by
    rw [mul_left_comm]
    refine le_trans ?_ (two_pow_expand q s.two)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.d_ge)))
  refine le_trans ?_ ((Nat.pow_le_pow_right s.one hc).trans s.m_ge)
  rw [pow_succ, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hy _) s.d_base
omit [DecidableEq J] in
lemma arc_dim [NeZero N] (hj : (Fintype.card J : ℝ) ≤ Real.exp d)
    (hc : Fintype.card ι * Fintype.card ι + c ≤ C)
    {l : ℕ} (hl : l ≤ c * m) :
    logIndex ι N J l ≤ m := by
  let h := Fintype.card (Sheet ι N)
  have hN : N ≤ N*A :=
    Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide) s.a_ge)
  have hb := s.n_ge.trans hN
  have hh : h * c ≤ (N*A)^C := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < N*A) hc)
    rw [pow_add]
    exact Nat.mul_le_mul ((card_sheet_le ..).trans (Nat.pow_le_pow_left hN _))
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
  have hd := s.dim hh hj
  simp only [logIndex, Index, Fintype.card_prod, Fintype.card_fin]
  change Real.log (↑(h * Fintype.card J * l : ℕ)) ≤ _
  rcases Nat.eq_zero_or_pos (h * Fintype.card J * l) with h0 | h0
  · simp [h0]
  refine le_trans (Real.log_le_log (by positivity) ?_)
    ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hd)
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left _ hl).trans_eq (by ring))
omit s in
def jetFee (c : ℕ) : ℝ := (1+1+c) + (c + c*c*2)
lemma arc_jet {l : ℕ} (hl : l ≤ c*m) :
    jetCost c d l ≤ jetFee c * m * Real.log ((N:ℝ)*d*A) := by
  let L := Real.log ((N:ℝ)*d*A)
  have hd := s.d_ge
  have hlog : 1 + Real.log d ≤ 2*L := by
    rw [two_mul]
    exact add_le_add s.log (Real.log_le_log (by positivity) (by exact_mod_cast s.d_base))
  have hm := s.degree
  have hd' : (d:ℝ) ≤ m*L :=
    (Nat.cast_le.mpr (by omega : d ≤ m)).trans (le_mul_of_one_le_right (by positivity) s.log)
  have hl' : (l:ℝ) ≤ c*m := by exact_mod_cast hl
  have := Real.log_natCast_nonneg d
  unfold jetCost jetFee
  calc
    _ ≤ (m*L + m*L + c*m*L) + ((m*L)*c + c*(c*m)*(2*L)) := by
      have := hl'.trans (le_mul_of_one_le_right (by positivity) s.log)
      have : 1 ≤ L := s.log
      gcongr
    _ = _ := by unfold L; ring
omit s in
def arcFee (c : ℕ) (t : Transition ι) : ℝ :=
  2 * jetFee c + c + 3 + (1 + Arith.height t.delta)
lemma arc_height [NeZero N] (hc : 2 ≤ c)
    (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    (hfee : arcFee c t ≤ C) {p : Poly ι J} {h h' : Hol ι} {k a : ℕ}
    (R : Realization t h h' k c N a m)
    (hh : Light t c h) (hh' : Light t c h') (hp : Test t.grade d p) :
    SmallHeight (budget N d A C m) (R.square p) := by
  refine (R.square_height hh hh' hp).mono ?_
  let L := Real.log ((N:ℝ)*d*A)
  have hn := s.n_ge
  have hm : m ≤ c*m := Nat.le_mul_of_pos_left _ (by omega)
  have hlog : Real.log N ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast s.n_base)
  let w := 1 + Arith.height t.delta
  have hw : 0 ≤ w := add_nonneg zero_le_one (Arith.height_nonneg _)
  have hml : (m:ℝ) ≤ m*L := le_mul_of_one_le_right (by positivity) s.log
  calc
    _ ≤ jetFee c * m * L + c * m * L + m*L + jetFee c * m * L + m*L +
        w * (m*L) + m*L :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (s.arc_jet hm) (mul_le_mul_of_nonneg_left hlog (by positivity)))
        ((s.arc_dim hp.card hdim hm).trans hml)) (s.arc_jet R.le))
        ((s.arc_dim hp.card hdim R.le).trans hml))
        (mul_le_mul_of_nonneg_left hml hw))
        ((s.arc_dim hp.card hdim R.le).trans hml)
    _ = arcFee c t * m * L := by unfold arcFee w; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfee (by positivity))
      (zero_le_one.trans s.log)
end Scale
namespace Affine
variable {K : IntermediateField ℚ ℂ} {x y : Vertex K ι}
    {b : ι → ℕ} {n k q : ℕ}
section
variable [NeZero N]
omit [DecidableEq J] [Fintype J] in
lemma Plan.map_lift (F : Plan K ι n N)
    (M : Matrix (Index ι N J m) (Index ι N J m) qbar) :
    (F.lift M).map qbar.val = F.lift (M.map qbar.val) :=
  withSpectator_map _ _ _ (map_zero _)
lemma Fits.localized (ht : Fits b y x t)
    (s : Scale N d A C m) (hk : 1 ≤ k)
    (hq : 2*k ≤ q) (hu : k + (2 + ‖emb 1 t.delta‖) ≤ q)
    (hc : (q+1)*c + 1 ≤ C) (hdim : Fintype.card ι * Fintype.card ι + c ≤ C)
    {h h' : Hol ι} (R : Realization t h h' k c N (q*A) m)
    {p : Poly ι J} (hp : Test t.grade d p)
    {ρ : AGL ι ℂ →* Matrix J J ℂ}
    (hr : ∀ g, run p g = ρ (AGL.linear g))
    {F : Plan K ι n N} (hs : Stable b k A C F.tiles)
    {B : ℕ} (hB : 2 ≤ B) (hBA : B ≤ A) :
    ∃ L, Localized ρ (F.station y) (F.station x) B L ∧
      Near ((Fintype.card (F.deck.State m J) : ℝ) / (k*B))
        (-((k:ℝ)*B*m)) ((F.lift (R.square p)).map qbar.val) L := by
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hb : 2 ≤ q*B := hB.trans (Nat.le_mul_of_pos_left _ (by omega))
  let u := ‖emb 1 t.delta‖
  have hu0 : 0 ≤ u := norm_nonneg _
  obtain ⟨L, hL, hn⟩ := R.square_loc hp hd (s.arc_size hc) 1 ht.valid hb
    (Nat.mul_le_mul_left q hBA) hu0
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have he : (q*B)^c ≤ B^C :=
    exp_expand (by omega) (two_pow_expand q hB) (by omega)
  rw [Plan.map_lift]
  refine (ht.lift_support F hr he hL).erase hk hB hBA hs ?_
  apply withSpectator_loc
  refine hn.mono ?_ ?_
  · push_cast
    gcongr
    exact_mod_cast hq
  · push_cast
    have hL' := s.arc_dim hp.card hdim R.le
    have hw : 2 + u ≤ (q:ℝ)*B - k*B := by
      rw [← sub_mul]
      exact (le_mul_of_one_le_right (show 0 ≤ 2+u by positivity)
        (show (1:ℝ) ≤ B by exact_mod_cast show 1 ≤ B by omega)).trans
        (mul_le_mul_of_nonneg_right (le_sub_comm.mpr (by linarith only [hu])) (by positivity))
    linarith only [hL', mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg m)]
end
variable {Q : Prop}
open Filter in
theorem Fits.deploy (ht : Fits b y x t) (hav : Available t Q) :
    Deploy b Q y x (fun _ => AGL.linear t.target) := by
  refine ⟨1, fun k hk => ?_⟩
  obtain ⟨c, h, h', hc, hh, hh', hR⟩ := hav k
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt ((k:ℝ) + (2 + ‖emb 1 t.delta‖))
  let q := max (2*k) q₀
  have hq : 2*k ≤ q := le_max_left ..
  have hu := hq₀.le.trans (Nat.cast_le.mpr (le_max_right (2*k) q₀))
  have hq1 : 1 ≤ q := by omega
  let g := AGL.linear (t.dR 1 t.target)
  obtain ⟨r, hr⟩ := (Set.finite_range fun z => ‖g.coord z‖).bddAbove
  obtain ⟨f, hf⟩ := exists_nat_gt r
  have hgb (z) : ‖g.coord z‖ ≤ Real.exp f :=
    ((hr (Set.mem_range_self z)).trans hf.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  obtain ⟨fee, hfee⟩ := exists_nat_gt (Scale.arcFee c t)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((q+1)*c + 1),
    eventually_ge_atTop (Fintype.card ι * Fintype.card ι + c),
    eventually_ge_atTop (f+2), eventually_ge_atTop fee]
    with C h2 hC hdC hfC hfeeC
  refine ⟨h2, ?_⟩
  intro N A _ hN hA
  have ha : 2 ≤ q*A := hA.trans (Nat.le_mul_of_pos_left _ hq1)
  obtain ⟨t₀, ht₀, hR'⟩ := hR hN ha
  refine ⟨t₀, ht₀, ?_⟩
  intro J _ _ ρ d m H s hm₀ hρ hH n F hs e
  have hd : 1 ≤ d := le_trans (by decide) s.d_ge
  have hm := s.arc_size hC
  obtain ⟨R⟩ := hR' ((Nat.le_mul_of_pos_right _ hd).trans hm) hm₀
  obtain ⟨p, hp, hp'⟩ := hρ.exists_test t.grade
  refine e.atom (fun _ => F.lift (R.square p)) (fun _ => ht.lift_square_covariant F R hh hh')
    ?_ ?_ ?_ ?_
  · apply withSpectator_height
    exact ((s.arc_height hc hdC (hfee.le.trans (Nat.cast_le.mpr hfeeC)) R hh hh' hp).mono hH).const
  · intro
    change MatSmall _ (ρ (relative _ _ (AGL.linear t.target)))
    rw [ht.relative_eq]
    refine (hρ.bound (by positivity) hgb).mono (le_trans ?_ (s.shift_room le_rfl hfC))
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast show 1 ≤ A by omega)
  · intro
    rw [Plan.map_lift, ← ht.lift_simultaneous F hp']
    exact withSpectator_ref _ (R.square_ref hp hd hm ht.valid ha)
  · exact fun _ _ hB hBA _ => ht.localized s hk hq hu hC hdC R hp hp' hs hB hBA
theorem ready_of_arcs {I : Type*} (f r : I → Transition ι)
    (hf : ∀ i, Fits b y x (f i) ∧ Available (f i) Q)
    (hr : ∀ i, Fits b x y (r i) ∧ Available (r i) Q)
    (hinv : ∀ i, (r i).target = (f i).target⁻¹)
    {v : ι → ℤ} (hv : Fixed x v)
    (span : Submodule.span ℤ (Set.range fun i => (f i).target.val *ᵥ v) = ⊤) :
    y.Ready Q := by
  apply ready_of_directions (b := b)
  apply top_unique
  rw [← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact direction_transport ((hf i).1.deploy (hf i).2)
    (by rw [← hinv]; exact (hr i).1.deploy (hr i).2) hv.direction
end Affine
end OAI.NumberTheory.Transcendence.Drive
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Kummer.PathSystem ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Kummer
open Matrix Groups Curves Drive PadicLogarithms Arith.Local
variable [CurveTopo] [Perfect] [FreeLine] [ProGalois]
variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
theorem exists_sys_single (L : LogData K ι) (i : ι) (h : L.alpha i ≠ 1)
    (S : Set Nat.Primes) :
    ∃ X : RSys qbar (↥S × ↥(GK K)) (Fin 2), PathGenerated X ∧
      X.P = entry tatePeriodUnit (L.ell i) ∧
      ∀ (p : S) (σ : GK K), ∃ g : GL (Fin 2) ℤ_[p.val.val],
        GeneralLinearGroup.map (stdEmbInt _) g = X.T (p, σ) ∧
        GeneralLinearGroup.map PadicInt.toZMod g = entry (modCyc _ σ) (L.kum _ σ i) := by
  obtain ⟨F, -, -, -, hP, hT⟩ := GM.exists_frame L i (fun h' => (h h').elim)
  let V := (F.vertex 1).reindex GM.wordEquiv.symm
  refine ⟨V.sys S, (tensorClosed_pathGenerated _ _).reindex (F.pathGenerated _ _) _, ?_, ?_⟩
  · apply Units.ext
    ext a b
    simp [V, hP, GM.matrix_apply]
  · intro p σ
    refine ⟨GeneralLinearGroup.map (ZHat.proj p.val) (V.gal σ), rfl, ?_⟩
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
      ZHat.eq_mod _ (PadicInt.toZMod.comp (ZHat.proj p.val))]
    unfold V
    rw [Vertex.reindex_gal, map_glReindex]
    apply Units.ext
    rw [glReindex_val, hT, entry_val]
    simp
theorem exists_sys [Fintype ι] [DecidableEq ι] (L : LogData K ι)
    (h : LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod L.ell))
    (S : Set Nat.Primes) :
    ∃ X : RSys qbar (↥S × ↥(GK K)) (Rows ι), PathGenerated X ∧
      X.P = point tatePeriodUnit L.ell ∧ Motion (group ι) S X.T := by
  rw [linearIndependent_tatePeriod_iff] at h
  have ne (i : ι) : L.alpha i ≠ 1 := by
    intro e
    exact one_ne_zero (h (fun _ => 1) {i} (by simp [e]) i (by simp))
  have hi (e : ι → ℤ) (he : ∏ i, L.alpha i ^ e i = 1) : e = 0 := by
    refine funext fun i => h e Finset.univ ?_ i (Finset.mem_univ _)
    simpa using congrArg qbar.val he
  choose X path hP hT using fun i => exists_sys_single L i (ne i) S
  refine ⟨RSys.iSum X, (tensorClosed_pathGenerated _ _).iSum path, ?_, motion L hi _ ?_⟩
  · simp [point, hP]
  · intro p σ
    choose g hg hg' using fun i => hT i p σ
    exact ⟨glBlock g, by simp [map_glBlock, hg], by simp [point, map_glBlock, hg']⟩
theorem Obstruction.assemblyStep (pco : PathCharacterObstruction) :
    Obstruction := by
  intro ι _ _ _ ℓ ha hi
  let z (i : ι) := Complex.exp (ℓ i)
  let K := IntermediateField.adjoin ℚ (Set.range z)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact ha i)
  have : NumberField K := NumberField.of_module_finite ℚ K
  let L : LogData K ι :=
    { alpha := fun i => ⟨z i, ha i⟩
      mem := fun i => IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
      ell := ℓ
      exp_ell := fun i => rfl }
  obtain ⟨X, path, hP, motion⟩ := exists_sys L hi Set.univ
  refine pco K _ X path (by simp) _ motion (group_closed _) (group_connected _)
    ((group_definedOver _).mono qbar) _ ?_
  change IsRationalPoint qbar (X.P * (point tatePeriodUnit L.ell)⁻¹)
  rw [hP, mul_inv_cancel]
  exact isRationalPoint_one
end OAI.NumberTheory.Transcendence.Exponential.Kummer
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Drive ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
def rep : AGL P.s.ι ℂ →* Matrix P.L.Leaf P.L.Leaf ℂ where
  toFun g := P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d g).val)
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [_root_.map_mul, Units.val_mul, Book.H_mul, ← mul_kronecker_mul, Matrix.one_mul]
def repCost := P.B.n ^ (P.B.b ^ 5)
abbrev Instrument (m : ℕ) := Gate P.s.V P.deck P.rep 1 P.cost P.A P.repCost m
lemma rep_dR (E) (σ) (g : AGL P.s.ι ℤ) :
    P.rep (P.s.V.dR g) =
      P.L.book.H (1 ⊗ₖ (P.sys E σ).lin (AGL.sym P.s.d g)) := by
  have he : P.s.V.dR g =
      AGL.linear P.s.V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear P.s.V.P)⁻¹ := rfl
  change P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d (P.s.V.dR g)).val) = _
  rw [he, _root_.map_mul, _root_.map_mul, map_inv, ← AGL.map_sym]
  rfl
open Fintype
abbrev Band (m : ℕ) := P.deck.State m P.L.Leaf
def std (m : ℕ) (b : Bool) : Matrix (P.Band m) (P.Band m) ℂ :=
  P.deck.ideal P.s.V P.rep m (P.pulse b).1
def shiftBand (m : ℕ) (σ : P.Gal) : Equiv.Perm (P.Band m) :=
  .prodCongr (.prodCongr (P.deck.gal σ) (.refl _)) (.refl _)
variable {m : ℕ} (g : P.Instrument m) (E : P.B.W → ℂ) (b : Bool)
def mech : P.GateMat m qbar := P.L.inflate (g.mat (P.pulse b))
lemma mat_gal (σ : P.Gal) :
    (g.mat (P.pulse b)).map (P.emb σ) =
      reindex (P.shiftBand m σ).symm (P.shiftBand m σ).symm
        ((g.mat (P.pulse b)).map qbar.val) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  exact congrArg (qbar.val) (g.invariant _ σ h' i' j' h i j)
lemma mat_ref :
    MatSmall (-(m : ℝ))
      ((g.mat (P.pulse b)).map qbar.val - P.std m b) := by
  simpa only [std, Nat.cast_one, one_mul] using g.ref (P.pulse b)
lemma mech_small (σ : P.Gal) {t : ℝ} (h : MatSmall t (P.std m b)) :
    MatSmall (max (-(m : ℝ)) t + 1) ((P.mech g b).map (P.emb σ)) := by
  rw [mech, map_inflate, mat_gal]
  have hm := (P.mat_ref g b).add h
  rw [sub_add_cancel] at hm
  exact P.L.small_inflate (hm.reindex _ _)
def rel (m : ℕ) : ℝ := P.rate * card (P.State m)
lemma rel_nonneg : 0 ≤ P.rel m := mul_nonneg P.rate_pos.le (by positivity)
lemma std_eq :
    P.std m b = (P.sys E 1).bare (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  simp only [std, Deck.ideal, System.bare, of_apply, basisMap_apply]
  rw [P.rep_dR E 1, move]
  simp [jump]
lemma ref_wire :
    P.refMotion m E b =
      (P.sys E 1).wire (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) :=
  System.refH_wire ..
lemma near_ref :
    Near (P.rel m) (-(m : ℝ)) ((P.mech g b).map (P.emb 1)) (P.refMotion m E b) := by
  rw [mech, map_inflate, ref_wire, System.wire, ← std_eq]
  apply near_inflate
  exact (P.mat_ref g b).near.mono (mul_nonneg P.rate_pos.le (by positivity)) le_rfl
variable (M : P.Mode)
private lemma locate (A : Matrix (P.Band m) (P.Band m) ℂ)
    (hA : P.deck.Localizes P.s.V P.rep P.A A) :
    ∃ c : Matrix (P.Spine m) (P.Spine m) ℂ,
      (∀ j i, c j i ≠ 0 →
        (P.chart m M.σ).center j = (P.chart m M.σ).center i) ∧
      reindex (P.shiftBand m M.σ).symm (P.shiftBand m M.σ).symm A =
        (P.sys E M.σ).bare c (P.chart m M.σ).edge := by
  choose c hc hc' using (fun j i : P.Spine m =>
    hA (P.deck.gal M.σ j.1) j.2 (P.deck.gal M.σ i.1) i.2)
  refine ⟨.of c, fun j i hn => ?_, ?_⟩
  · rw [chart_center, chart_center, hc j i hn]
  · ext ⟨j',k'⟩ ⟨j,k⟩
    refine (hc' j' j k' k).trans ?_
    rw [P.rep_dR E M.σ, _root_.map_mul, map_inv]
    rfl
lemma near_save :
    ∃ w : P.Wire m, P.Respects m M w ∧
      ∀ b, Near (P.rel m) (-(P.A * (m : ℝ)))
        ((P.mech g b).map (P.emb M.σ)) (P.saveMotion m E M w b) := by
  choose A loc near using (fun b => g.loc (P.pulse b) P.A2 le_rfl (P.pulse b).2)
  choose c hc he using (fun b => P.locate E M _ (loc b))
  refine ⟨c, hc, fun b => ?_⟩
  rw [mech, map_inflate, mat_gal, saveMotion, System.wire, ← he]
  apply near_inflate
  rw [rate, mul_comm, ← div_eq_mul_inv]
  exact (near b).reindex _ _
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arc.RouteAvailable ===
section
section
namespace OAI.NumberTheory.Transcendence.Arc.Family.Route
open Curves Cover Continuation Kernel Filter
variable {k α V : Type} [Field k] {L : Line k} {A : Cover L}
variable [Finite α] [DecidableEq α] {n : ℕ}
variable {F : Family A α V} {t : Transition (Word α n)} (R : F.Route t) {Q : Prop}
include R in
private lemma split_bound :
    ∃ d : ℕ, ∀ m : ℕ, [NeZero m] → 2 ≤ m → ∀ s : A.FrameSheet F.a α n m,
      ∃ B : Cover L, s.E.SplitBy B ∧ B.Regular ∧ s.E.deg + B.deg + 2 ≤ m^d := by
  let l := Fintype.card (Word α n)
  let e := Nat.card (Word α n) ^ 2 * A.deg
  have h : PowBound (fun x => (A.deg : ℝ) * x^(l*l) +
    A.deg.factorial * x^e + 2) (fun x => x) :=
    (((PowBound.const (A.deg : ℝ)).mul (PowBound.arg.pow (l*l))).add ((PowBound.const (A.deg.factorial : ℝ)).mul (PowBound.arg.pow e))).add (PowBound.const 2)
  obtain ⟨d, hd⟩ := h.bound.exists
  refine ⟨d, fun m _ hm s => ?_⟩
  obtain ⟨B, hr, hs, hB⟩ := s.split
  have hE : s.E.deg ≤ A.deg * m ^ (l*l) := by
    rw [s.deg_eq (F.b R.high), Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ (card_sheet_le _ _)
  refine ⟨B, hs, hr, le_trans (Nat.add_le_add_right (Nat.add_le_add hE hB) _) ?_⟩
  exact_mod_cast hd m (by exact_mod_cast hm)
variable [NumberField k] [Finite V] [FrameSheets] [Curves.Perfect] [CurveTopo] [WindowKit]
include R
theorem prepared (hT : HasTransfer Q) : Prepared t Q := by
  have ha (z v) : F.σ v (F.f (A.z z)) = (F.mark v z : ℂ) := F.restrict ..
  obtain ⟨B, hB, hg, trace⟩ := ((eventually_ge_atTop (100 : ℝ)).and <|
    (eventually_all.mpr (fun v => eventually_geometry (L.poles (F.ι v)))).and <|
    eventually_tracing_pi F.dense (ha R.x) (ha R.y) R.linePath).exists
  obtain ⟨d,hd⟩ := R.split_bound
  obtain ⟨C,hC,hA,hx,hy,he,hT'⟩ := ((eventually_ge_atTop 1).and <|
    (eventually_ge_atTop A.deg).and <|
    (R.eventually_light R.x).and <|
    (R.eventually_light R.y).and <|
    (eventually_all.mpr (F.eventually_edgeBound n)).and <|
    hT.eventually_bound L R.ρ (A.z R.x) R.source_ne R.centers d).exists
  refine ⟨R.finite_periods, B, hB, fun δ hδ => ?_⟩
  obtain ⟨l,w,w₀,w₁,hw⟩ := (trace δ hδ).exists
  refine ⟨l, fun i => R.r (w i), C, _, _, fun i => R.mem _, ?_, hC, hx, hy.inv, ?_⟩
  · simp only [w₀, w₁, R.delta]
  intro m _ hm
  obtain ⟨s⟩ := FrameSheets.nonempty (F.b R.high) F.a n m
  obtain ⟨_, hs, hr, hb⟩ := hd m hm s
  obtain ⟨T,H,hH,hQ,ht⟩ := hT' (by omega : 1 ≤ m) hs hr hb
  refine ⟨_, H, hH, hQ, R.slot_controlled s T (Nat.cast_le.mpr hA) ht, fun τ h => ?_⟩
  obtain ⟨z,heq,hc,hz⟩ := hw (R.low τ)
  exact ⟨R.scene s T h ht (he _) (hg _)
    (fun i => (R.commute h _).trans (heq i)) hc hz⟩
theorem available (hT : HasTransfer Q) (hc : ContinuationClaim) : Available t Q :=
  Prepared.available hc (R.prepared hT)
end OAI.NumberTheory.Transcendence.Arc.Family.Route
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Raw ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
section Flat
variable (d : P.Addr)
def signal := Complex.exp P.s.β ^ P.pos d
def grad (m : ℕ) : Coord (P.State m) (P.State m) ℂ :=
  Instructions.flat P.s.β P.wt (P.pos d)
def level : Matrix P.L.Reg P.L.Reg ℂ := P.L.book.scale (P.signal d) ⊗ₖ 1
variable {m : ℕ}
lemma grad_mat :
    (P.grad d m).mat = blockDiagonal fun _ => P.level d := by
  ext ⟨⟨u,t⟩,s⟩ ⟨⟨v,t'⟩,s'⟩
  simp only [grad, Instructions.flat, level, Book.scale_eq, signal, diagonal_apply, wt,
    blockDiagonal_apply, kroneckerMap_apply, one_apply, Prod.mk.injEq]
  by_cases h : s = s'
  · by_cases he : t = t' <;> simp [h, he]
  · simp [h]
lemma level_hBlock (A) :
    P.level d * P.L.hBlock A = P.L.hBlock A * P.level d := by
  rw [level, hBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_H]
lemma level_yBlock (v) :
    P.level d * P.L.yBlock v = P.L.yBlock v * P.level d := by
  rw [level, yBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_Y]
lemma level_xBlock (p z r) :
    P.level d * P.L.xBlock p z r = P.L.xBlock p z (P.signal d • r) * P.level d := by
  rw [level, xBlock, xBlock, ← mul_kronecker_mul, ← mul_kronecker_mul, Book.scale_X,
    kronecker_smul, Matrix.one_mul, Matrix.mul_one]
lemma grad_wire (S : P.L.System) (c a) :
    (P.grad d m).change (P.grad d m) (S.wire c a) = S.wire c a := by
  rw [Coord.change_eq_iff_comm, grad_mat]
  refine block_ext fun t s => ?_
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul, System.blockAt_wire]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul, System.HB, level_hBlock]
  · rw [Matrix.zero_mul, Matrix.mul_zero]
lemma grad_Y (S : P.L.System) (F y) :
    (P.grad d m).change (P.grad d m) (S.Y F y) = S.Y F y := by
  rw [Coord.change_eq_iff_comm, grad_mat, System.Y_eq, route_mul_blockDiagonal,
    blockDiagonal_mul_route, System.YB, level_yBlock]
lemma grad_X (p dx r) :
    (P.grad d m).change (P.grad d m) (P.L.rawX p dx r) =
      P.L.rawX p dx (P.signal d • r) := by
  rw [Coord.change_eq_iff_comm, grad_mat, rawX, rawX, route_mul_blockDiagonal,
    blockDiagonal_mul_route]
  simp_rw [level_xBlock]
end Flat
section Readout
variable {R S : Type*} [CommRing R] [CommRing S]
def readX (u : P.T → R) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear R :=
  P.L.sense u * (Matrix.map (P.dirX d a b) (Int.castRingHom R))
lemma map_readX (u d a b) (φ : R →+* S) :
    (P.readX u d a b).map φ = P.readX (φ ∘ u) d a b := by
  have es : (P.L.sense u).map φ = P.L.sense (φ ∘ u) := by
    ext; simp [Layout.sense, apply_ite φ]
  have ex : ((Matrix.map (P.dirX d a b) (Int.castRingHom R))).map φ = (Matrix.map (P.dirX d a b) (Int.castRingHom S)) := by ext; simp
  rw [readX, Matrix.map_mul, es, ex, readX]
def target (E : P.B.W → ℂ) (d : P.Addr) (a : d.Arg) (b : Bool) : P.L.Shear ℂ :=
  P.readX (P.link E) d a b * P.C⁻¹.val
end Readout
variable (m : ℕ)
def incrX (d : P.Addr) (a : d.Arg) (b : Bool) (j : P.Spine m) :=
  (Matrix.map (P.dirX d a b) (Int.castRingHom P.Zn)) * (P.frame j.1).val
def incrY (d : P.Addr) (b : Bool) (j : P.Spine m) :=
  P.L.dy (P.frame j.1) (P.dirY d b)
def mechY (d : P.Addr) (b : Bool) : P.GateMat m qbar :=
  P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom qbar)))
variable (u : P.T → qbar)
def mechX (d : P.Addr) (a : d.Arg) (b : Bool) : P.GateMat m qbar :=
  P.L.rawX P.padQ (P.incrX m d a b) (P.readX u d a b)
def letter {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) : Letter → P.GateMat m qbar
  | .X b => P.mechX m u d a b
  | .Y b => P.mechY m d b
  | .H b => P.mech g b
def raw {m} (g : P.Instrument m) (d : P.Addr) (a : d.Arg) :=
  play (P.letter u g d a)
variable (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
lemma exact_X :
    (P.sys E σ).X (P.F m σ) (P.dirX d a b) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.target E d a b) := by
  rw [System.X]
  simp_rw [dirX, sys_dx]
  rfl
lemma exact_Y :
    (P.sys E σ).Y (P.F m σ) (P.dirY d b) =
      P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  have h (j : P.Spine m) : P.L.dy (P.F m σ j) (P.dirY d b) = P.incrY m d b j := by
    rw [F_eq, incrY, dy, dy, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [← map_inv, gale, MonoidHom.comp_apply, MonoidHom.comp_apply, linear_dirY]
  rw [System.Y, System.liftY, sys]
  dsimp only
  rw [C, linear_dirY]
  simp_rw [h]
lemma map_mechY :
    (P.mechY m d b).map (P.emb σ) = (P.sys E σ).Y (P.F m σ) (P.dirY d b) := by
  have h : ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))).map (P.emb σ) = (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) := by ext; simp
  rw [exact_Y, mechY, map_rawY, h]
abbrev taps := P.emb 1 ∘ u
lemma map_mechX (h : P.emb σ ∘ u = P.taps u) :
    (P.mechX m u d a b).map (P.emb σ) =
      P.L.rawX (P.padC (P.cyc σ)) (P.incrX m d a b) (P.readX (P.taps u) d a b) := by
  rw [mechX, map_rawX, map_readX, h]
  rw [funext (P.map_padQ σ)]
lemma play_map {m} (g : P.Instrument m) :
    (P.raw u g d a).map (P.emb σ) =
      play (fun l => (P.letter u g d a l).map (P.emb σ)) := by
  rw [raw, play_eq, play_eq]
  simp only [Matrix.map_mul]
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Drive.Path ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Path
open Curves Arc Matrix
variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))
def family (h : Dense (K : Set ℂ)) : Family A α Unit where
  H := K
  f := RingHom.id _
  σ _ := algebraMap K ℂ
  ι _ := algebraMap K ℂ
  restrict _ _ := rfl
  dense :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp
      h.denseRange_val (Homeomorph.funUnique Unit ℂ).symm.continuous
  ω := F.ω
  basis := F.basis
  b _ := F.b
  a := F.x
variable [Finite α] [DecidableEq α] (n : ℕ)
def vertex (z : Sol (RingHom.id K) A) := ({ F with y := z }).vertex n
def endpoint (z : Sol (RingHom.id K) A) : Endpoint (Word α n) where
  period _ := (family F h).p n () z
  orient τ := (family F h).o n () () τ z
variable [NumberField K]
lemma endpointMatch [ProGalois] (z) :
    Affine.EndpointMatch (vertex F n z) (endpoint F h n z) where
  period := rfl
  orient τ m _ :=
    congrArg (GeneralLinearGroup.map (ZHat.mod m)) (F.b.gal_apply n F.x z τ (galRes_liftGQ _)).symm
variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))
def transition : Transition (Word α n) where
  K := K
  valid τ := τ ∈ GK K
  grade := revLen
  src := endpoint F h n x
  dst := endpoint F h n y
  delta := inclQbar K (A.z x) - inclQbar K (A.z y)
  target := (family F h).transport n () p
  moves _ := {g | g.val.BlockUnitriangular revLen}
lemma fits [ProGalois] :
    Affine.Fits revLen (vertex F n y) (vertex F n x) (transition F h n x y p) where
  field := le_rfl
  valid := (GK K).one_mem
  src := endpointMatch F h n x
  dst := endpointMatch F h n y
  delta := K.sub_mem (A.z x).property (A.z y).property
  upper _ := id
def route : (family F h).Route (transition F h n x y p) where
  x := x
  y := y
  γ _ := p
  r := (inclQbar K).toRingHom
  mem e := (e : K).property
  delta := rfl
  grade := rfl
  low _ := ()
  commute hv e := congrArg Subtype.val ((mem_GK_iff_incl K).mp hv e)
  high := ()
  valid g := g.property
  low_gk _ := rfl
  src _ := ⟨rfl, fun _ _ => rfl⟩
  dst _ := ⟨rfl, fun _ _ => rfl⟩
  target := rfl
  moves _ q := (family F h).transport_tri q n
open Cover Continuation
variable [ProGalois] [Curves.Perfect] [CurveTopo]
include h
lemma fixed : Affine.Fixed (vertex F n F.x) (nilVec α n) where
  dR := (family F h).p_fixed n ()
  gal m _ τ := by
    rw [← (endpointMatch F h n F.x).orient τ m]
    have hg : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
    exact (family F h).o_fixed n () () τ
      (fun e => (galRes_mem_GK K).mp hg _ e.property) m
variable [FrameSheets] [WindowKit]
theorem ready {Q : Prop} (hT : HasTransfer Q) (hc : ContinuationClaim) :
    (F.vertex n).Ready Q :=
  Affine.ready_of_arcs (b := revLen)
    (transition F h n F.x F.y)
    (fun q => transition F h n F.y F.x q.symm)
    (fun q => ⟨fits .., (route F h n F.x F.y q).available hT hc⟩)
    (fun q => ⟨fits .., (route F h n F.y F.x q.symm).available hT hc⟩)
    (fun q => (family F h).transport_symm q n)
    (fixed F h n)
    ((family F h).span n () F.xc F.yc)
omit h
theorem assemblyStepReadyQual (hT : HasTransferQual) (hc : ContinuationClaim) :
    CoverReadyQual where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc
theorem assemblyStepReadyQuant (hT : HasTransferQuant) (hc : ContinuationClaim) :
    CoverReadyQuant where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc
end OAI.NumberTheory.Transcendence.Drive.Path
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Build ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker
variable (P : Config)
open Fintype Instructions
def price (m : ℕ) : ℝ := (P.B.b : ℝ)^1200 * m
def allowance (m : ℕ) : ℝ := P.price m / (P.B.b : ℝ)^600
def token (m : ℕ) : ℝ := m / 1000
structure Timed (m : ℕ) : Prop where
  tight : P.Tight
  aux : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200
  ports : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000
  rate : 16 * P.rate ≤ ((P.B.b : ℝ)^600)⁻¹
  length : 1000 ≤ (m : ℝ)
  dim : Real.log (card (P.State m)) ≤ token m
  size : logCard (P.State m) ≤ P.price m ^ (0.00001 : ℝ)
  spend : (m : ℝ) ≤ P.allowance m
  refCost : P.price m ^ (0.99 : ℝ) ≤ m / 2
  saveCost : (P.B.b : ℝ)^1000 * P.price m ≤ P.A * (m : ℝ) / 2
  grad (d) : (P.grad d m).Small (token m)
  std (b) : MatSmall (token m) (P.std m b)
  y (d b) :
    MatSmall (token m) (P.L.rawY (P.incrY m d b) ((Matrix.map (P.dirY d b) (Int.castRingHom ℂ))))
structure Tuned (m : ℕ) (u : P.T → qbar) (E : P.B.W → ℂ) : Prop where
  sep : P.Sep E
  ref : (P.refDecoder m sep).Small (token m)
  save (M) : (P.saveDecoder m M sep).Small (token m)
  x (M : P.Mode) (d a b) :
    MatSmall (token m) ((P.mechX m u d a b).map (P.emb M.σ))
  error (M : P.Mode) (d a b) :
    MatSmall (-(P.A * (m : ℝ)))
      ((P.grad d m).change (P.grad d m) ((P.mechX m u d a b).map (P.emb M.σ)) -
        (P.sys E M.σ).X (P.F m M.σ) (P.dirX d a b))
variable {m : ℕ}
def Affordable (u : P.T → qbar) (g : P.Instrument m) : Prop :=
  ∀ d, affineHeight (fun x : d.Arg × P.State m × P.State m => P.raw u g d x.1 x.2.1 x.2.2)
    ≤ P.allowance m
variable {P} {u : P.T → qbar} {E : P.B.W → ℂ}
  (T : P.Timed m) (U : P.Tuned m u E)
include T in
lemma Timed.token_one : 1 ≤ token m := by unfold token; linarith [T.length]
include T in
lemma Timed.token_le : token m ≤ P.allowance m := by
  refine le_trans ?_ T.spend
  unfold token; linarith [T.length]
variable (g : P.Instrument m) (M : P.Mode) (d : P.Addr) (a : d.Arg)
include T U
lemma small_letter (l) :
    MatSmall (2 * token m) ((P.letter u g d a l).map (P.emb M.σ)) := by
  have le : token m ≤ 2 * token m := by linarith [T.token_one]
  cases l
  case X => rw [letter]; exact (U.x M _ _ _).mono le
  case Y =>
    rw [letter, P.map_mechY m E, exact_Y]
    exact (T.y _ _).mono le
  case H b =>
    rw [letter]
    refine (P.mech_small g b M.σ (T.std b)).mono ?_
    rw [max_eq_right (by linarith [T.token_one, T.length])]
    linarith [T.token_one]
lemma small_raw :
    MatSmall (P.allowance m) ((P.raw u g d a).map (P.emb M.σ)) := by
  rw [play_map, play]
  refine (MatSmall.list_prod (fun l _ => small_letter T U g M d a l)).mono ?_
  rw [word_length]
  have := T.dim
  unfold token at *
  linarith only [this, T.length, T.spend]
lemma simulate
    (motion : Bool → P.GateMat m ℂ) (v : ℝ)
    (vlo : (m : ℝ) ≤ v) (vhi : v ≤ P.A * (m : ℝ))
    (comm : ∀ b, (P.grad d m).change (P.grad d m) (motion b) = motion b)
    (hH : ∀ b, Near (P.rel m) (-v) ((P.mech g b).map (P.emb M.σ)) (motion b))
    (G : P.Decoder m) (hG : G.Small (token m))
    (w : P.ModelMat m)
    (hw : RankErr (8 * P.rate) (G.change G (play (P.cmd m E M.σ d a motion))) w) :
    Near (card (P.State m) / (P.B.b : ℝ)^600) (-(v / 2))
      ((G.comp (P.grad d m)).change (G.comp (P.grad d m))
        ((P.raw u g d a).map (P.emb M.σ))) w := by
  let f l := (P.grad d m).change (P.grad d m) ((P.letter u g d a l).map (P.emb M.σ))
  have hf (l) : MatSmall (6 * token m) (f l) :=
    ((small_letter T U g M d a l).change (T.grad d) (T.grad d)).mono (by linarith only [T.dim])
  have hn (l) : Near (P.rel m) (6 * token m - v) (f l) (P.cmd m E M.σ d a motion l) := by
    unfold f
    cases l
    case X b =>
      rw [letter, cmd]
      exact (U.error M d a b).near.mono P.rel_nonneg (by linarith only [vhi, T.token_one])
    case Y b =>
      rw [letter, cmd, P.map_mechY m E, grad_Y]
      exact (Near.refl _ _).mono P.rel_nonneg le_rfl
    case H b =>
      rw [letter, cmd, ← comm]
      exact ((hH b).change (T.grad d) (T.grad d)).mono le_rfl (by linarith only [T.dim, T.token_one])
  have hv : 0 ≤ v := (Nat.cast_nonneg _).trans vlo
  rw [Coord.comp_change, play_map, play, Coord.change_list_prod]
  refine (((Near.list_prod hv (fun l _ => hn l) (fun l _ => hf l)).change hG hG).trans_lowRank
    hw.low).mono ?_ ?_
  · rw [G.card, rel, word_length]
    push_cast
    calc
      _ = card (P.State m) * (16 * P.rate) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left T.rate (by positivity)
  · rw [word_length]
    have := T.dim
    unfold token at *
    linarith only [this, T.length, vlo]
omit T U
lemma A_mul_ge (P : Config) (m : ℕ) : (m : ℝ) ≤ P.A * (m : ℝ) :=
  le_mul_of_one_le_left (by positivity) (by exact_mod_cast P.Apos)
variable [NeZero m]
def columns (u : P.T → qbar) (g : P.Instrument m) : Columns P.B where
  S := P.State m
  wt := P.wt
  raw i k c := P.raw u g ⟨i,k,c⟩
  Aux := P.Aux
  Spine := P.Spine m
include T U
lemma reference :
    (columns u g).Reference P.s.β (P.price m) := by
  refine ⟨P.pad, P.κ, P.refDecoder m U.sep, P.refPad, U.ref.mono T.token_le, ?_⟩
  intro i k c x
  let d : P.Addr := ⟨i,k,c⟩
  have hs := simulate T U g P.home d x (P.refMotion m E) m le_rfl (P.A_mul_ge m)
    (fun b => by rw [ref_wire, grad_wire])
    (fun b => P.near_ref g E b)
    _ U.ref _ ((P.ref_decodes m d x U.sep (T.tight.hits d x)).mono
      (T.tight.fee.trans (by linarith only [P.rate_pos])))
  exact hs.mono le_rfl (neg_le_neg T.refCost)
lemma saving (hm : P.B.Masked M.pad) :
    (columns u g).Saving P.s.β (P.price m) M.σ.val := by
  refine ⟨(mem_GK _).mp M.fixed _ P.s.β_mem, fun i k c x => small_raw T U g M ⟨i,k,c⟩ x,
    M.pad, P.saveDecoder m M U.sep, hm, (U.save M).mono T.token_le, ?_⟩
  obtain ⟨w, hw, hH⟩ := P.near_save g E M
  intro i k c
  let d : P.Addr := ⟨i,k,c⟩
  refine ⟨fun x => play (P.plan m E M w d x),
    Braid.Ported.mono (P.port_play m E M w d) T.ports, fun x => ?_⟩
  have hs := simulate T U g M d x (P.saveMotion m E M w) (P.A * (m : ℝ)) (P.A_mul_ge m) le_rfl
    (fun b => by rw [saveMotion, grad_wire]) hH
    _ (U.save M) _ (P.save_decodes m M w d x U.sep hw T.tight)
  exact hs.mono le_rfl (neg_le_neg T.saveCost)
lemma valid_columns (hu : P.Affordable u g) :
    (columns u g).Valid P.s.β P.wtMax (P.price m) where
  wt_le := P.wt_le
  size := T.size
  aux_size := T.aux
  height i k c := hu ⟨i,k,c⟩
  reference := reference T U g
  saving := by
    rw [one_div]
    apply Often.mono P.saves le_rfl
    rintro σ ⟨h,h',pad,τ,hm,hr⟩
    exact saving T U g ⟨⟨σ,h'⟩,h,pad,τ,hr⟩ hm
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Proofs.ZetaAndExponentials ===
section
section
theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure
theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Issue ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter
open scoped Kronecker
variable (P : Config)
section
abbrev α := P.s.α
def seedTap : P.T → ℂ
  | (⟨i,k,j⟩,v) => P.s.u i k j v
lemma C_map :
    P.C.val.map P.α.ι = affMat P.s.d (P.s.V.P.val.map P.α.ι) 0 :=
  map_affMat_linear _ _ P.α.ι.toRingHom
lemma solder (d : P.Addr) (a : d.Arg) (b : Bool) :
    P.α.ι (P.signal d) • P.readX P.seedTap d a b =
      P.readX (P.link P.s.ev) d a b * P.C⁻¹.val.map P.α.ι := by
  suffices h :
      P.α.ι (P.signal d) • (P.readX P.seedTap d a b * P.C.val.map P.α.ι) =
      P.readX (P.link P.s.ev) d a b by
    rw [← h, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one, Matrix.mul_one] <;> simp
  ext i v
  refine congrFun (show P.α.ι (P.signal d) •
    ((P.readX P.seedTap d a b).row i ᵥ* P.C.val.map P.α.ι) =
    (P.readX (P.link P.s.ev) d a b).row i from ?_) v
  rw [signal, _root_.map_pow, C_map]
  rw [readX, readX, dirX, sense_x, sense_x, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_vecMul, smul_comm]
  exact congrArg (_ • ·) (P.s.law _ _ j)
structure Feed where
  u : P.T → P.α.s.portableAlg
  E : ℕ → P.B.W → ℂ
  repU (t) : P.α.Rep (fun r => P.α.s.portableSpec r (u t)) (P.seedTap t)
  field (t) : ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r (u t) : ℂ) ∈ P.s.K
  repE (i) : P.α.Rep (fun r => E r i) (P.s.ev i)
lemma exists_feed : Nonempty P.Feed := by
  have tap (t : P.T) :
      ∃ z : P.α.s.portableAlg,
        P.α.Rep (fun r => P.α.s.portableSpec r z) (P.seedTap t) ∧
        ∀ᶠ r in P.α.ultra, (P.α.s.portableSpec r z : ℂ) ∈ P.s.K := by
    obtain ⟨⟨i,k,j⟩,v⟩ := t
    obtain ⟨x, hx, hr, hf⟩ := P.s.u_light i k j v
    obtain ⟨y, hy, he⟩ := hx.light'.floating.portable
    refine ⟨⟨y,hy⟩, hr.congr' he.symm, (he.and hf).mono fun r h => ?_⟩
    have e : (y r : ℂ) = x r := h.1
    exact show (y r : ℂ) ∈ P.s.K from e.symm ▸ h.2
  choose u hu hf using tap
  choose E hE using fun i => P.α.exists_rep (P.s.ev i)
  exact ⟨u, fun r i => E i r, hu, hf, hE⟩
lemma rep_sense {l : ℕ → P.T → ℂ} {l₀ : P.T → ℂ}
    (hl : ∀ t, P.α.Rep (fun r => l r t) (l₀ t))
    (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r => (P.L.sense (l r) * (Matrix.map x (Int.castRingHom ℂ))) i j)
      ((P.L.sense l₀ * (Matrix.map x (Int.castRingHom ℂ))) i j) := by
  simp_rw [P.L.sense_mul, dotProduct]
  apply Scale.rep_sum
  intro t _
  exact (hl t).mul (P.α.rep_qbar (x (i,t) j))
namespace Feed
variable {P} (f : P.Feed)
def wireTap (r : ℕ) := P.α.s.portableSpec r ∘ f.u
lemma stable :
    ∀ᶠ r in P.α.ultra, ∀ M : P.Mode, P.emb M.σ ∘ f.wireTap r = P.taps (f.wireTap r) :=
  (eventually_all.mpr f.field).mono fun r h M =>
    funext fun t =>
      congrArg qbar.val ((mem_GK _).mp M.fixed (f.wireTap r t) (h t))
lemma rep_link (t : P.T) :
    P.α.Rep (fun r => P.link (f.E r) t) (P.link P.s.ev t) := by
  obtain ⟨⟨i,k,j⟩,v⟩ := t
  simp only [link, vecMul, dotProduct]
  apply Scale.rep_sum
  intro a _
  apply Scale.Rep.mul _ (P.α.rep_qbar (P.s.M i j a v))
  apply Scale.rep_sum
  intro w _
  exact (f.repE w).mul (P.α.rep_qbar (P.B.T i k w a))
lemma rep_exact (x : P.L.XDir ℤ) (i j) :
    P.α.Rep (fun r =>
      (P.L.sense (P.link (f.E r)) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val) i j)
      ((P.L.sense (P.link P.s.ev) * (Matrix.map x (Int.castRingHom ℂ)) * P.C⁻¹.val.map P.α.ι) i j) := by
  apply Scale.rep_sum
  intro k _
  exact (P.rep_sense f.rep_link x i k).mul (P.α.rep_const _)
variable (d : P.Addr) (a : d.Arg) (b : Bool)
def heard (r : ℕ) := P.readX (P.taps (f.wireTap r)) d a b
lemma rep_heard (i j) :
    P.α.Rep (fun r => f.heard d a b r i j) (P.readX P.seedTap d a b i j) :=
  P.rep_sense f.repU _ _ _
end Feed
lemma rep_xBlock (p : P.L.PadRule ℂ) (z)
    {x : ℕ → P.L.Shear ℂ} {x₀ : P.L.Shear ℂ}
    (hx : ∀ i j, P.α.Rep (fun r => x r i j) (x₀ i j)) (i j) :
    P.α.Rep (fun r => P.L.xBlock p z (x r) i j)
      (P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ i j) := by
  let x' : P.L.Shear P.α.s.mildRing := of fun i j => ⟨_, (hx i j).mild⟩
  let p' := fun t => (p t).map P.α.s.mildConst
  have hres :
      (P.L.xBlock p' z x').map P.α.residue.toRingHom =
        P.L.xBlock (fun t => (p t).map P.α.ι) z x₀ := by
    rw [map_xBlock]
    refine congrArg₂ (fun q y => P.L.xBlock q z y) ?_ ?_
    · exact funext fun t => Matrix.ext fun _ _ => P.α.valSeq_const _
    · exact Matrix.ext fun i j => (hx i j).2
  rw [← hres, map_apply]
  apply (P.α.rep_residue _).congr
  intro r
  exact congrFun (congrFun (P.L.map_xBlock p' z x' (P.α.s.mildSpec r).toRingHom) i) j
namespace Feed
variable {P} (f : P.Feed) (d : P.Addr) (a : d.Arg) (b : Bool)
lemma mild_heard (p z i j) :
    P.α.s.Mild (fun r => P.L.xBlock p z (f.heard d a b r) i j) :=
  (P.rep_xBlock p z (f.rep_heard d a b) i j).mild
lemma residual (p z i j) :
    P.α.s.Tiny (fun r =>
      P.L.xBlock p z (P.signal d • f.heard d a b r) i j -
      P.L.xBlock p z (P.target (f.E r) d a b) i j) := by
  have hs (i j) :
      P.α.Rep (fun r => (P.signal d • f.heard d a b r) i j)
        ((P.α.ι (P.signal d) • P.readX P.seedTap d a b) i j) :=
    (P.α.rep_const (P.signal d)).mul (f.rep_heard d a b i j)
  rw [P.solder d a b] at hs
  exact ((P.rep_xBlock p z hs i j).eq_iff_tiny
    (P.rep_xBlock p z (f.rep_exact (P.dirX d a b)) i j)).mp rfl
lemma height_xBlock (p z i j) :
    P.α.s.HeightO (fun r =>
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) i j) := by
  let p' := fun t => (p t).map (algebraMap qbar P.α.s.portableAlg)
  let N := P.L.xBlock p' z (P.readX f.u d a b)
  have he (r) :
      P.L.xBlock p z (P.readX (f.wireTap r) d a b) =
      N.map (P.α.s.portableSpec r).toRingHom := by
    rw [map_xBlock, map_readX]
    rfl
  simp_rw [he]
  exact (P.α.s.portableSpec_portable (N i j)).height
end Feed
end
section
open Fintype Real
def length (n : ℕ × ℕ) := n.1 * P.α.h n.2
abbrev tick (n : ℕ × ℕ) := token (P.length n)
abbrev along : Filter (ℕ × ℕ) := atTop.curry P.α.ultra
lemma length_top : Tendsto P.length P.along atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ (P.α.pos n.2))
    (tendsto_fst.mono_left curry_le_prod)
lemma tick_top : Tendsto P.tick P.along atTop :=
  (tendsto_natCast_atTop_atTop.comp P.length_top).atTop_div_const (by norm_num)
lemma along_ultra : Tendsto Prod.snd P.along P.α.s.U :=
  tendsto_snd.mono_left curry_le_prod
lemma tick_nonneg (n) : 0 ≤ P.tick n := by unfold tick token; positivity
lemma tick_gain (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, c * P.α.s.B n.2 ≤ P.tick n / d := by
  rw [along, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1000*d*c))]
    with k hk
  exact Eventually.of_forall fun r => by
    rw [le_div_iff₀ hd, tick, token, le_div_iff₀ (by norm_num)]
    simp only [Scale.s_B, length, Nat.cast_mul]
    calc
      _ = 1000*d*c * (P.α.h r : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)
lemma tick_for_mild {x : ℕ → ℂ} (hx : P.α.s.Mild x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (P.tick n / d) := by
  obtain ⟨c, _, h⟩ := P.α.s.mild_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact hn.trans (exp_le_exp.mpr hle)
lemma tick_for_sep {x : ℕ → ℂ} (hx : ¬ P.α.s.Tiny x) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, exp (-(P.tick n / d)) ≤ ‖x n.2‖ := by
  obtain ⟨c, _, h⟩ := P.α.s.not_tiny_iff.mp hx
  filter_upwards [P.along_ultra.eventually h, P.tick_gain c hd] with n hn hle
  exact le_trans (exp_le_exp.mpr (by rwa [neg_mul, neg_le_neg_iff])) hn
lemma tiny_along {x : ℕ → ℂ} (hx : P.α.s.Tiny x) :
    ∀ᶠ n in P.along, ‖x n.2‖ ≤ exp (-(P.A * (P.length n : ℝ))) := by
  rw [along, eventually_curry_iff]
  exact Eventually.of_forall fun k => by
    simpa only [Scale.s_U, Scale.s_B, neg_mul, mul_assoc, length, Nat.cast_mul]
      using P.α.s.tiny_iff.mp hx (P.A * (k : ℝ))
lemma ev_sep : P.Sep P.s.ev := by
  intro x y h
  have he := linearIndependent_iffₛ.mp P.s.ev_indep
    (fun i => ((x i).val : ℚ)) (fun i => ((y i).val : ℚ)) (by
      simpa only [Rat.cast_natCast, Rat.smul_def, node, dotProduct, mul_comm] using h)
  funext i
  exact ZMod.val_injective _ (by exact_mod_cast he i)
namespace Feed
variable {P} (f : P.Feed)
lemma rep_node (x : P.Nodes) :
    P.α.Rep (fun r => P.node (f.E r) x) (P.node P.s.ev x) := by
  apply Scale.rep_sum
  intro i _
  exact (f.repE i).mul (P.α.rep_qbar (x i).val)
lemma tame {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in P.along, Grid.Tame (P.tick n / d) (P.node (f.E n.2)) := by
  have hu := eventually_all.mpr fun x => P.tick_for_mild (f.rep_node x).mild hd
  have hl :
      ∀ᶠ n in P.along, ∀ x y : P.Nodes, x ≠ y →
        exp (-(P.tick n / d)) ≤ ‖P.node (f.E n.2) x - P.node (f.E n.2) y‖ := by
    simp only [eventually_all]
    exact fun x y h => P.tick_for_sep
      (mt ((f.rep_node x).eq_iff_tiny (f.rep_node y)).mpr (P.ev_sep.ne h)) hd
  exact (hu.and hl).mono fun n h => ⟨div_nonneg (P.tick_nonneg _) hd.le, h.1, h.2⟩
private lemma soaks (P : Config) (c d : ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in P.along, c * (P.tick n / e) + d ≤ P.tick n / 3 := by
  obtain ⟨e, he⟩ := exists_gt (max (6*c) 0)
  obtain ⟨he, ep⟩ := max_lt_iff.mp he
  refine ⟨e, ep, ?_⟩
  filter_upwards [P.tick_top.eventually (eventually_ge_atTop (6*d))] with n hn
  have h : 6*c * (P.tick n / e) ≤ P.tick n := by
    rw [← mul_div_assoc, div_le_iff₀ ep, mul_comm _ e]
    exact mul_le_mul_of_nonneg_right he.le (P.tick_nonneg _)
  linarith
lemma sonde_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2), ∀ M, (P.sonde he M).Small (P.tick n / 3) := by
  obtain ⟨e, ep, h⟩ := soaks P (card P.L.Cell * (P.pages * 2))
    (card P.L.Cell * (P.pages + log (card P.B.Label)))
  filter_upwards [h, f.tame ep] with n hn ht
  refine ⟨ht.injective, fun M =>
    (P.L.grid_small _ (P.wave_small ht.injective ht (P.freq M))).mono ?_⟩
  exact le_trans (le_of_eq (by ring)) hn
section Gauge
variable (a : GL P.T P.Zn) (c : P.Znˣ)
private def exactSys (r : ℕ) : P.L.System where
  C := P.C
  ℓ := P.link (f.E r)
  twist := a
  p := P.padC c
  padRep := P.padC_rep c
private abbrev MildMat (P : Config) (g : ℕ → Matrix P.L.Reg P.L.Reg ℂ) :=
  ∀ i j, P.α.s.Mild (fun r => g r i j)
private lemma mild_mat_mul {g h} (hg : MildMat P g) (hh : MildMat P h) :
    MildMat P (fun r => g r * h r) := by
  intro i j
  apply ExpScale.mild_sum
  exact fun k _ => (hg i k).mul (hh k j)
private lemma mild_XB (x y) :
    MildMat P (fun r => (f.exactSys a c r).XB x y) :=
  fun i j => (P.rep_xBlock (P.padC c)
    ((P.L.repeatRows a).val * (Matrix.map x (Int.castRingHom P.Zn)) * y) (f.rep_exact x) i j).mild
private lemma mild_HB (g) :
    MildMat P (fun r => (f.exactSys a c r).HB g) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).HB g i j)
private lemma mild_YB (y) :
    MildMat P (fun r => (f.exactSys a c r).YB y) :=
  fun i j => P.α.s.mild_const ((f.exactSys a c 0).YB y i j)
private lemma here_eventually (s : P.L.Shell P.H) :
    ∀ᶠ n in P.along, (P.baseChart.here (f.exactSys a c n.2) s).Small (P.tick n / 3) := by
  let g r := P.baseChart.here (f.exactSys a c r) s
  let x := P.baseChart.repX (f.exactSys a c 0) s
  have h : MildMat P (fun r => (g r).mat) := mild_mat_mul (f.mild_HB a c (P.tile s.2))
    (mild_mat_mul (f.mild_YB a c (P.baseChart.lo s)) (f.mild_XB a c x (P.baseChart.hi s)))
  have h' : MildMat P (fun r => (g r).inv) := mild_mat_mul (f.mild_XB a c (-x) (P.baseChart.hi s))
    (mild_mat_mul (f.mild_YB a c (-P.baseChart.lo s)) (f.mild_HB a c (P.tile s.2)⁻¹))
  have low (m) (hm : MildMat P m) :
      ∀ᶠ n in P.along, MatSmall (P.tick n / 3) (m n.2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => P.tick_for_mild (hm i j) (by norm_num)
  exact ((low _ h).and (low _ h')).mono fun _ h => ⟨h.1,h.2⟩
end Gauge
lemma gauges_ok :
    ∀ᶠ n in P.along, ∃ he : P.Sep (f.E n.2),
      (P.refDecoder (P.length n) he).Small (P.tick n) ∧
      ∀ M, (P.saveDecoder (P.length n) M he).Small (P.tick n) := by
  have hr := eventually_all.mpr fun a => eventually_all.mpr fun c =>
    eventually_all.mpr (f.here_eventually a c)
  filter_upwards [f.sonde_ok, hr,
    P.tick_top.eventually (eventually_ge_atTop (3 * log (card P.L.Reg)))] with n hg hn hd
  obtain ⟨he, hs⟩ := hg
  refine ⟨he, ?_, fun M => ?_⟩
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    exact Coord.blockDiagonal_small fun _ => (hs P.home).mono (by linarith [P.tick_nonneg n])
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    refine Coord.blockDiagonal_small fun s => ?_
    have hl :
        ((P.chart _ M.σ).here (P.sys (f.E n.2) M.σ) s).Small (P.tick n / 3) :=
      hn (P.twist M.σ) (P.cyc M.σ) (s.1, P.head _ M s.2)
    exact (hl.comp (hs M)).mono (by linarith)
lemma tune :
    ∀ᶠ n in P.along, P.Tuned (P.length n) (f.wireTap n.2) (f.E n.2) := by
  have low :
      ∀ᶠ n in P.along, ∀ c z d a b, MatSmall (P.tick n)
        (P.L.xBlock (P.padC c) z (f.heard d a b n.2)) := by
    simp only [MatSmall, eventually_all]
    intro c z d a b i j
    simpa using P.tick_for_mild (f.mild_heard d a b (P.padC c) z i j) one_pos
  have err :=
    eventually_all.mpr fun c => eventually_all.mpr fun z => eventually_all.mpr fun d =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
    P.tiny_along (f.residual d a b (P.padC c) z i j)
  filter_upwards [P.along_ultra.eventually f.stable, f.gauges_ok, low, err]
    with n h hg hl he
  obtain ⟨sep, h₁, h₂⟩ := hg
  refine ⟨sep, h₁, h₂, fun M d a b => ?_, fun M d a b => ?_⟩
  · rw [P.map_mechX _ _ _ _ _ _ (h M)]
    apply MatSmall.route
    exact fun _ => hl _ _ d a b
  · rw [P.map_mechX _ _ _ _ _ _ (h M), grad_X, exact_X]
    intro i j
    rw [Matrix.sub_apply, rawX, rawX, route_apply, route_apply]
    split_ifs
    · exact he _ _ d a b i.1 j.1
    · rw [sub_zero, norm_zero]; exact exp_nonneg _
end Feed
end
section
open Instructions Real
private lemma tick_matHeight {X m n : Type} [Fintype X] [Fintype m] [Fintype n]
    (g : ℕ → X → Matrix m n qbar)
    (h : ∀ x i j, P.α.s.HeightO (fun r => g r x i j)) :
    ∀ᶠ n in P.along, MatHeight (P.tick n) (g n.2) := by
  obtain ⟨c, _, hc⟩ := P.α.s.isBigO_B_iff.mp
    (ExpScale.affineHeightO (fun z : X × m × n => h z.1 z.2.1 z.2.2))
  filter_upwards [P.along_ultra.eventually hc, P.tick_gain c one_pos] with k hk he
  exact matHeight_iff.mpr ((le_abs_self _).trans (hk.trans (by simpa using he)))
private lemma height_magnetX (f : P.Feed) :
    ∀ᶠ n in P.along, ∀ d b,
      MatHeight (P.tick n) (fun a => P.mechX (P.length n) (f.wireTap n.2) d a b) := by
  simp only [eventually_all]
  intro d b
  let g r (x : d.Arg × P.L.ZDir P.Zn) :=
    P.L.xBlock P.padQ x.2 (P.readX (f.wireTap r) d x.1 b)
  filter_upwards [P.tick_matHeight g (fun _ => f.height_xBlock _ _ _ _ _)] with n hn
  refine hn.restrict fun a i j => ?_
  rw [mechX, rawX, route_apply]
  split_ifs
  · exact fun _ => ⟨(a,_), _, _, rfl⟩
  · simp
private lemma height_magnetY :
    ∀ᶠ n in P.along, ∀ d b, SmallHeight (P.tick n) (P.mechY (P.length n) d b) := by
  simp only [eventually_all]
  intro d b
  filter_upwards [P.tick_matHeight
    (fun _ (_ : Unit) => P.L.yBlock ((Matrix.map (P.dirY d b) (Int.castRingHom qbar))))
    (fun _ _ _ => P.α.s.heightO_const _)] with n hn
  refine hn.restrict fun _ i j => ?_
  rw [mechY, rawY, route_apply]
  split_ifs
  · exact fun _ => ⟨(), _, _, rfl⟩
  · simp
structure CanIssue : Prop where
  timed : ∀ᶠ m in atTop, P.Timed m
  drive (m : ℕ) : P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16
  cost : 2 ≤ P.repCost
  rep : SmallRep P.repCost P.rep
variable {P} (W : P.CanIssue)
include W
set_option synthInstance.maxSize 1024 in
private lemma height_mech {m} (g : P.Instrument m) (b) :
    SmallHeight (P.allowance m / 16) (P.mech g b) := by
  have hh : MatHeight (P.allowance m / 16) g.mat :=
    matHeight_iff.mpr (g.height.trans (W.drive m))
  rw [mech, inflate, ← add_zero (_ / _)]
  exact ((hh.eval _).kronecker SmallHeight.one).reindex _ _
private lemma issue (f : P.Feed) :
    ∀ᶠ n in P.along, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax (P.price (P.length n)) := by
  have instr : ∀ᶠ m in atTop, Nonempty (P.Instrument m) :=
    ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono
      fun _ h => P.works.gate W.cost h.1 h.2 W.rep
  filter_upwards [P.height_magnetX f, P.height_magnetY, f.tune,
    P.length_top.eventually (eventually_gt_atTop 0), P.length_top.eventually W.timed,
    P.length_top.eventually instr] with n hX hY U hz T hg
  have : NeZero (P.length n) := ⟨hz.ne'⟩
  obtain ⟨g⟩ := hg
  refine ⟨_, valid_columns T U g ?_⟩
  intro d
  have le : P.tick n ≤ P.allowance (P.length n) / 16 := by
    unfold tick token; linarith [T.spend, T.length]
  have hh (l) : MatHeight (P.allowance (P.length n) / 16)
      (fun a => P.letter (f.wireTap n.2) g d a l) := by
    cases l <;> simp only [letter]
    case X => exact (hX _ _).mono le
    case Y => exact ((hY _ _).mono le).const
    case H => exact (height_mech W g _).const
  refine ((MatHeight.list_prod (l := word) (fun l _ => hh l)).mono ?_).affineHeight_le
  rw [word_length]
  linarith [T.dim]
lemma CanIssue.frequent :
    ∃ᶠ D in atTop, ∃ C : Columns P.B, C.Valid P.s.β P.wtMax D := by
  obtain ⟨f⟩ := P.exists_feed
  have hp : Tendsto (P.price ∘ P.length) P.along atTop :=
    (tendsto_natCast_atTop_atTop.comp P.length_top).const_mul_atTop
      (by have := NeZero.pos P.B.b; positivity)
  intro h
  obtain ⟨k,hk⟩ := (eventually_curry_iff.mp ((issue W f).and (hp.eventually h))).exists
  obtain ⟨r,h₁,h₂⟩ := hk.exists
  exact h₂ h₁
end
end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Lift.Close ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker
variable (P : Config)
private lemma self_le_exp_real (x : ℝ) : x ≤ exp x := by
  linarith [add_one_le_exp x]
private lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by
  linarith [add_one_le_exp (1 : ℝ)]
private lemma log_two_le_one : log (2 : ℝ) ≤ 1 :=
  (log_le_iff_le_exp (by norm_num)).mpr two_le_exp_one
private lemma b_ge_100000 : 100000 ≤ P.B.b := by
  have h1 : (100000 : ℝ) ≤ (2 : ℝ) ^ 17 := by norm_num
  have h2 : (2 : ℝ) ^ 17 ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ 1000 ≤ exp 1000 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one 1000
    rw [← exp_nat_mul] at h
    norm_num at h
    exact h
  exact_mod_cast (h1.trans (h2.trans (h3.trans P.large)))
private lemma b_real_ge_100000 : (100000 : ℝ) ≤ (P.B.b : ℝ) := by
  exact_mod_cast P.b_ge_100000
private lemma b_real_ge_one : (1 : ℝ) ≤ (P.B.b : ℝ) := by
  linarith [P.b_real_ge_100000]
private lemma b_pos_real : (0 : ℝ) < (P.B.b : ℝ) := by
  linarith [P.b_real_ge_100000]
private lemma b_nat_pow_mono {m n : ℕ} (h : m ≤ n) : P.B.b ^ m ≤ P.B.b ^ n :=
  Nat.pow_le_pow_right (by have := P.b_ge_100000; omega) h
private lemma b_pow_mono {m n : ℕ} (h : m ≤ n) :
    (P.B.b : ℝ) ^ m ≤ (P.B.b : ℝ) ^ n :=
  pow_le_pow_right₀ P.b_real_ge_one h
private lemma b_pow_le_exp (k : ℕ) :
    (P.B.b : ℝ) ^ k ≤ exp ((k : ℝ) * (P.B.b : ℝ)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (self_le_exp_real _) k
private lemma log_b_le : log (P.B.b : ℝ) ≤ (P.B.b : ℝ) := by
  linarith [log_le_sub_one_of_pos P.b_pos_real]
lemma pop : 0 < P.B.n := NeZero.pos _
lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W
lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i
lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon
lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι
lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq
lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  calc
    card P.B.Col * card P.V ≤ P.B.b ^ 500 * P.B.b := by
      rw [P.cardCol]; exact Nat.mul_le_mul_left _ P.cardV
    _ = P.B.b ^ 501 := by ring
    _ ≤ P.B.b ^ 502 := P.b_nat_pow_mono (by omega)
lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * P.B.r ≤ _
  rw [P.cardCol, P.valid.r_eq]
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    P.B.b ^ 500 * (2 * P.B.b ^ 10000) = 2 * P.B.b ^ 10500 := by ring
    _ ≤ P.B.b * P.B.b ^ 10500 := Nat.mul_le_mul_right _ hb2
    _ = P.B.b ^ 10501 := by ring
    _ ≤ P.B.b ^ 10502 := P.b_nat_pow_mono (by omega)
lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by omega) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ = (P.B.ib + 1) * (P.B.b * P.B.b) := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
    _ ≤ (2 * P.B.b) * (P.B.b * P.B.b) := by
      have : P.B.ib + 1 ≤ 2 * P.B.b := by omega
      exact Nat.mul_le_mul_right _ this
    _ ≤ (P.B.b * P.B.b) * (P.B.b * P.B.b) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb2)
    _ = P.B.b ^ 4 := by ring
    _ ≤ P.B.b ^ 5 := P.b_nat_pow_mono (by omega)
lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  have hb2 : 2 ≤ P.B.b := by have := P.b_ge_100000; omega
  calc
    P.B.r * (card P.Key * card P.V) ≤ (2 * P.B.b ^ 10000) * (P.B.b ^ 5 * P.B.b) := by
      rw [P.valid.r_eq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul P.cardKey P.cardV)
    _ = 2 * P.B.b ^ 10006 := by ring
    _ ≤ P.B.b * P.B.b ^ 10006 := Nat.mul_le_mul_right _ hb2
    _ = P.B.b ^ 10007 := by ring
    _ ≤ P.B.b ^ 10010 := P.b_nat_pow_mono (by omega)
lemma powerPage : P.degree = P.pages * P.B.b ^ 50000 := P.degree_eq
lemma pages_pos : 0 < P.pages := NeZero.pos _
lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)
lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  unfold pages
  rw [Nat.cast_pow, log_pow]
  have hW : (card P.B.W : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardW
  have hn : 0 ≤ log (P.B.n : ℝ) := log_natCast_nonneg _
  calc
    (card P.B.W : ℝ) * log (P.B.n : ℝ) ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 101 :=
      mul_le_mul hW P.valid.n_high hn (by positivity)
    _ = (P.B.b : ℝ) ^ 102 := by ring
    _ ≤ (P.B.b : ℝ) ^ 103 := P.b_pow_mono (by omega)
lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  have hd_pos : (0 : ℝ) < (P.degree : ℝ) := by exact_mod_cast P.degree_pos
  have hdeg1 : (P.degree : ℝ) + 1 ≤ 2 * (P.degree : ℝ) := by
    have : (1 : ℝ) ≤ (P.degree : ℝ) := by exact_mod_cast P.degree_pos
    linarith
  have hlog : log ((P.degree : ℝ) + 1) ≤ log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by
    calc
      log ((P.degree : ℝ) + 1) ≤ log (2 * (P.degree : ℝ)) :=
        log_le_log (by positivity) hdeg1
      _ = log 2 + log (P.degree : ℝ) := log_mul (by norm_num) hd_pos.ne'
      _ = log 2 + (log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ)) := by
        rw [P.powerPage, Nat.cast_mul, Nat.cast_pow,
          log_mul (by exact_mod_cast P.pages_pos.ne') (pow_pos P.b_pos_real _).ne', log_pow]
        norm_num
      _ = log 2 + log (P.pages : ℝ) + 50000 * log (P.B.b : ℝ) := by ring
  have hb := P.b_real_ge_100000
  have hb2 : 1 + 50000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 103 := by
    have h1 : 1 + 50000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith
    exact h1.trans (P.b_pow_mono (by omega))
  have hb104 : 2 * (P.B.b : ℝ) ^ 103 ≤ (P.B.b : ℝ) ^ 104 := by
    have h1 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 103)
    have h2 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 103 = (P.B.b : ℝ) ^ 104 := by ring
    linarith
  linarith [hlog, log_two_le_one, P.pages_log, P.log_b_le]
lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  have hcard : (card (Mon P.L.Axis P.degree) : ℝ) ≤ ((P.degree : ℝ) + 1) ^ card P.L.Axis := by
    exact_mod_cast Mon.card_le P.L.Axis P.degree
  have hpos : (0 : ℝ) < (card (Mon P.L.Axis P.degree) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Mon P.L.Axis P.degree)
  have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have hlog0 : 0 ≤ log ((P.degree : ℝ) + 1) := log_nonneg (by linarith [show (0 : ℝ) ≤ P.degree by positivity])
  calc
    log (card (Mon P.L.Axis P.degree)) ≤ log (((P.degree : ℝ) + 1) ^ card P.L.Axis) :=
      log_le_log hpos hcard
    _ = (card P.L.Axis : ℝ) * log ((P.degree : ℝ) + 1) := log_pow ..
    _ ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 104 := mul_le_mul hAx P.degree_log hlog0 (by positivity)
    _ = (P.B.b : ℝ) ^ 606 := by ring
    _ ≤ (P.B.b : ℝ) ^ 610 := P.b_pow_mono (by omega)
lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  have hLens : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have hCol : (card P.B.Col : ℝ) = (P.B.b : ℝ) ^ 500 := by exact_mod_cast P.cardCol
  have h1 : (card P.L.Lens : ℝ) * (card P.V : ℝ) ≤ (P.B.b : ℝ) ^ 10011 := by
    calc
      (card P.L.Lens : ℝ) * (card P.V : ℝ) ≤ (P.B.b : ℝ) ^ 10010 * (P.B.b : ℝ) :=
        mul_le_mul hLens hV (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 10011 := by ring
  have h2 : (card P.V : ℝ) * (card P.B.Col : ℝ) ≤ (P.B.b : ℝ) ^ 10011 := by
    rw [hCol]
    calc
      (card P.V : ℝ) * (P.B.b : ℝ) ^ 500 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 500 :=
        mul_le_mul_of_nonneg_right hV (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 501 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10011 := P.b_pow_mono (by omega)
  have hsum : ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) ≤
      2 * (P.B.b : ℝ) ^ 10011 := by
    push_cast; linarith
  have hb2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  calc
    ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log (P.B.n : ℝ)
        ≤ (2 * (P.B.b : ℝ) ^ 10011) * (P.B.b : ℝ) ^ 101 :=
          mul_le_mul hsum P.valid.n_high (log_natCast_nonneg _) (by positivity)
    _ = 2 * (P.B.b : ℝ) ^ 10112 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10112 := mul_le_mul_of_nonneg_right hb2 (by positivity)
    _ = (P.B.b : ℝ) ^ 10113 := by ring
    _ ≤ (P.B.b : ℝ) ^ 10120 := P.b_pow_mono (by omega)
lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ) ^ 200 := by
  rw [logCard_prod, P.valid.r_eq]
  push_cast
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_mono (by omega)
  have h2 : (P.B.b : ℝ) ^ 10120 ≤ (P.B.b : ℝ) ^ 10200 := P.b_pow_mono (by omega)
  have h3 : (2 : ℝ) * (P.B.b : ℝ) ^ 10000 * (P.B.b : ℝ) ^ 200 = 2 * (P.B.b : ℝ) ^ 10200 := by ring
  linarith [P.lower_log, P.xy_log]
lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change logCard P.L.book.Lower + (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ _
  have hCell : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hprod : (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10605 := by
    calc
      (card P.L.Cell : ℝ) * log (P.pages : ℝ) ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 103 :=
        mul_le_mul hCell P.pages_log (log_natCast_nonneg _) (by positivity)
      _ = (P.B.b : ℝ) ^ 10605 := by ring
  have h1 : (P.B.b : ℝ) ^ 610 ≤ (P.B.b : ℝ) ^ 10605 := P.b_pow_mono (by omega)
  have hb2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  have h2 : 2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) ^ 10610 := by
    calc
      2 * (P.B.b : ℝ) ^ 10605 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10605 :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = (P.B.b : ℝ) ^ 10606 := by ring
      _ ≤ (P.B.b : ℝ) ^ 10610 := P.b_pow_mono (by omega)
  linarith [P.lower_log]
lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ) ^ 2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  have hpos : (0 : ℝ) < (card P.deck.H : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P.deck.H)
  have hcard : (card P.deck.H : ℝ) ≤ ((P.B.n : ℝ) * (P.A : ℝ)) ^ P.cost := by
    exact_mod_cast P.works.card
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]
    push_cast
    linarith [P.log_b_le]
  have h5000 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 101 := by
    have h1 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
    exact h1.trans (P.b_pow_mono (by omega))
  have hcost : (P.cost : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cost_le
  have hlogH : log (card P.deck.H : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 102 := by
    calc
      log (card P.deck.H : ℝ) ≤ log (((P.B.n : ℝ) * (P.A : ℝ)) ^ P.cost) :=
        log_le_log hpos hcard
      _ = (P.cost : ℝ) * (log (P.B.n : ℝ) + log (P.A : ℝ)) := by
        rw [log_pow, log_mul (by exact_mod_cast P.pop.ne') (by exact_mod_cast P.Apos.ne')]
      _ ≤ (P.B.b : ℝ) * (2 * (P.B.b : ℝ) ^ 101) := by
        apply mul_le_mul hcost _ (add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (by positivity)
        linarith [P.valid.n_high]
      _ = 2 * (P.B.b : ℝ) ^ 102 := by ring
  have hb16 : (16 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
  calc
    8 * log (card P.deck.H : ℝ) ≤ 16 * (P.B.b : ℝ) ^ 102 := by linarith
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 102 := mul_le_mul_of_nonneg_right hb16 (by positivity)
    _ = (P.B.b : ℝ) ^ 103 := by ring
    _ ≤ (P.B.b : ℝ) ^ 2000 := P.b_pow_mono (by omega)
lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  push_cast
  calc
    (P.B.b : ℝ) ^ 105 = (P.B.b : ℝ) ^ 5 * (P.B.b : ℝ) ^ 100 := by ring
    _ ≤ (P.B.b : ℝ) ^ 5 * log (P.B.n : ℝ) :=
      mul_le_mul_of_nonneg_left P.valid.n_low (by positivity)
lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 107 := by
  unfold repCost
  rw [Nat.cast_pow, log_pow]
  push_cast
  calc
    (P.B.b : ℝ) ^ 5 * log (P.B.n : ℝ) ≤ (P.B.b : ℝ) ^ 5 * (P.B.b : ℝ) ^ 101 :=
      mul_le_mul_of_nonneg_left P.valid.n_high (by positivity)
    _ = (P.B.b : ℝ) ^ 106 := by ring
    _ ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_mono (by omega)
lemma rep_nat : 2 ≤ P.repCost := by
  unfold repCost
  have hn2 : 2 ≤ P.B.n := P.valid.m_low.trans (P.valid.m_lt_U.trans P.valid.U_lt_n).le
  have hb5 : 1 ≤ P.B.b ^ 5 := Nat.one_le_pow 5 P.B.b (NeZero.pos _)
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (P.B.b ^ 5) := Nat.pow_le_pow_right (by omega) hb5
    _ ≤ P.B.n ^ (P.B.b ^ 5) := Nat.pow_le_pow_left hn2 _
private lemma exp_b105_le_repCost : exp ((P.B.b : ℝ) ^ 105) ≤ (P.repCost : ℝ) := by
  have hpos : (0 : ℝ) < (P.repCost : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) P.rep_nat
  exact (le_log_iff_exp_le hpos).mp P.rep_lower
lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  have hall : P.allowance m = (P.B.b : ℝ) ^ 600 * (m : ℝ) := by
    unfold allowance price
    have hbne : (P.B.b : ℝ) ≠ 0 := P.b_pos_real.ne'
    field_simp
  rw [hall]
  have hrep_pos : (0 : ℝ) < (P.repCost : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) P.rep_nat
  have hlogA : log (P.A : ℝ) ≤ 5000 * (P.B.b : ℝ) := by
    rw [P.Aeq, Nat.cast_pow, log_pow]; push_cast; linarith [P.log_b_le]
  have hlog : log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) ≤ 3 * (P.B.b : ℝ) ^ 107 := by
    rw [log_mul (mul_ne_zero (by exact_mod_cast P.pop.ne') hrep_pos.ne') (by exact_mod_cast P.Apos.ne'),
      log_mul (by exact_mod_cast P.pop.ne') hrep_pos.ne']
    have h1 : (P.B.b : ℝ) ^ 101 ≤ (P.B.b : ℝ) ^ 107 := P.b_pow_mono (by omega)
    have h2 : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 107 := by
      have : 5000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
      exact this.trans (P.b_pow_mono (by omega))
    linarith [P.valid.n_high, P.rep_upper]
  have hcost : (P.cost : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cost_le
  have h48 : 48 * (P.B.b : ℝ) ^ 108 ≤ (P.B.b : ℝ) ^ 600 := by
    calc
      48 * (P.B.b : ℝ) ^ 108 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 108 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (P.B.b : ℝ) ^ 109 := by ring
      _ ≤ (P.B.b : ℝ) ^ 600 := P.b_pow_mono (by omega)
  have hlog_nn : 0 ≤ log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) := by
    apply log_nonneg
    have h1 : (1 : ℝ) ≤ (P.B.n : ℝ) := by exact_mod_cast P.pop
    have h2 : (1 : ℝ) ≤ (P.repCost : ℝ) := by
      exact_mod_cast Nat.le_trans (by omega : 1 ≤ 2) P.rep_nat
    have h3 : (1 : ℝ) ≤ (P.A : ℝ) := by exact_mod_cast P.Apos
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have h1 : (P.cost : ℝ) * (m : ℝ) * log ((P.B.n : ℝ) * (P.repCost : ℝ) * (P.A : ℝ)) ≤
      (3 * (P.B.b : ℝ) ^ 108) * (m : ℝ) := by
    have hc := mul_le_mul hcost hlog hlog_nn (by positivity)
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (m : ℝ))
    linarith [show (P.B.b : ℝ) * (3 * (P.B.b : ℝ) ^ 107) * (m : ℝ) =
        3 * (P.B.b : ℝ) ^ 108 * (m : ℝ) by ring]
  have h2 := mul_le_mul_of_nonneg_right h48 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  linarith
def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d
open scoped MvPolynomialNorm
lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]
lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ) ^ 3) := by
  simp [variablesMat, one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * (P.B.b : ℝ) := by
      have : (card P.s.ι : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardInputs
      linarith [P.b_real_ge_one]
    have hd : P.s.d ≤ P.B.b := P.s.d_le
    calc
      ((card P.s.ι : ℝ) + 1) ^ P.s.d ≤ (2 * (P.B.b : ℝ)) ^ P.s.d :=
        pow_le_pow_left₀ (by positivity) hi _
      _ ≤ (2 * (P.B.b : ℝ)) ^ P.B.b := pow_le_pow_right₀ (by linarith [P.b_real_ge_one]) hd
      _ ≤ exp (2 * (P.B.b : ℝ)) ^ P.B.b :=
        pow_le_pow_left₀ (by positivity) (self_le_exp_real _) _
      _ = exp ((P.B.b : ℝ) * (2 * (P.B.b : ℝ))) := (exp_nat_mul ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 3) := by
        apply exp_le_exp.mpr
        have h2 : (2 : ℝ) ≤ (P.B.b : ℝ) := by linarith [P.b_real_ge_100000]
        have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 2)
        have h3 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2 = (P.B.b : ℝ) ^ 3 := by ring
        linarith [show (P.B.b : ℝ) * (2 * (P.B.b : ℝ)) = 2 * (P.B.b : ℝ) ^ 2 by ring]
  · rw [norm_zero]; exact exp_nonneg _
lemma complexity : SmallRep P.repCost P.rep := by
  have hdeg_exp : (P.degree : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) := by
    have h1 : (P.degree : ℝ) + 1 ≤ exp ((P.B.b : ℝ) ^ 104) :=
      (log_le_iff_le_exp (by positivity)).mp P.degree_log
    linarith
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    calc
      logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := P.leaf_log
      _ ≤ exp ((10610 : ℝ) * (P.B.b : ℝ)) := by simpa using P.b_pow_le_exp 10610
      _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
        apply exp_le_exp.mpr
        have h1 : 10610 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
        exact h1.trans (P.b_pow_mono (by omega))
      _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * P.s.d ≤ P.repCost
    have hreal : ((P.degree * P.s.d : ℕ) : ℝ) ≤ (P.repCost : ℝ) := by
      push_cast
      have hd : (P.s.d : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.s.d_le
      calc
        (P.degree : ℝ) * (P.s.d : ℝ) ≤ exp ((P.B.b : ℝ) ^ 104) * exp (P.B.b : ℝ) :=
          mul_le_mul hdeg_exp (hd.trans (self_le_exp_real _)) (by positivity) (by positivity)
        _ = exp ((P.B.b : ℝ) ^ 104 + (P.B.b : ℝ)) := (exp_add ..).symm
        _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
          apply exp_le_exp.mpr
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by simpa using P.b_pow_mono (show 1 ≤ 104 by decide)
          have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 104)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 104 = (P.B.b : ℝ) ^ 105 := by ring
            linarith
          linarith
        _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
    exact_mod_cast hreal
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ) ^ 4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 10502 :=
          (Nat.cast_le.mpr P.cardAxis).trans (by exact_mod_cast P.b_nat_pow_mono (show 502 ≤ 10502 by decide))
        have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
        have h1 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := one_le_pow₀ P.b_real_ge_one
        have hsum : ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
          push_cast
          have h3 : 3 * (P.B.b : ℝ) ^ 10502 ≤ (P.B.b : ℝ) ^ 10503 := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 10502)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10502 = (P.B.b : ℝ) ^ 10503 := by ring
            linarith
          linarith
        calc
          ((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 3)
              ≤ (P.B.b : ℝ) ^ 10503 * exp ((P.B.b : ℝ) ^ 3) := by gcongr
          _ ≤ exp ((10503 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 3) := by
              gcongr; simpa using P.b_pow_le_exp 10503
          _ = exp (10503 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 3) := (exp_add ..).symm
          _ ≤ exp ((P.B.b : ℝ) ^ 4) := by
              apply exp_le_exp.mpr
              have h1' : 10503 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
                have : 10503 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              have h2' : 2 * (P.B.b : ℝ) ^ 3 ≤ (P.B.b : ℝ) ^ 4 := by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                  (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 3)
                have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 3 = (P.B.b : ℝ) ^ 4 := by ring
                linarith
              linarith
      _ = exp ((P.degree : ℝ) * (P.B.b : ℝ) ^ 4) := (exp_nat_mul ..).symm
      _ ≤ exp (P.repCost : ℝ) := by
        apply exp_le_exp.mpr
        calc
          (P.degree : ℝ) * (P.B.b : ℝ) ^ 4
              ≤ exp ((P.B.b : ℝ) ^ 104) * exp (4 * (P.B.b : ℝ)) :=
                mul_le_mul hdeg_exp (by simpa using P.b_pow_le_exp 4) (by positivity) (by positivity)
          _ = exp ((P.B.b : ℝ) ^ 104 + 4 * (P.B.b : ℝ)) := (exp_add ..).symm
          _ ≤ exp ((P.B.b : ℝ) ^ 105) := by
            apply exp_le_exp.mpr
            have h4 : 4 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 104 := by
              have : 4 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 104 ≤ (P.B.b : ℝ) ^ 105 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 104)
              have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 104 = (P.B.b : ℝ) ^ 105 := by ring
              linarith
            linarith
          _ ≤ (P.repCost : ℝ) := P.exp_b105_le_repCost
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]
lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp ((P.B.b : ℝ) ^ 8) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((P.B.b : ℝ) ^ 4) := by
    rw [Int.norm_eq_abs]
    have hsm : |((P.deck.tile P.A h).coord k : ℝ)| ≤ (P.A : ℝ) ^ P.cost := by
      have h1 := P.works.small P.A2 le_rfl h k
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    calc
      |((P.deck.tile P.A h).coord k : ℝ)| ≤ ((P.B.b : ℝ) ^ 5000) ^ P.cost := by
        simpa [P.Aeq] using hsm
      _ = (P.B.b : ℝ) ^ (5000 * P.cost) := (pow_mul ..).symm
      _ ≤ (P.B.b : ℝ) ^ (5000 * P.B.b) := P.b_pow_mono (Nat.mul_le_mul_left 5000 P.cost_le)
      _ ≤ exp ((5000 * P.B.b : ℕ) * (P.B.b : ℝ)) := P.b_pow_le_exp (5000 * P.B.b)
      _ ≤ exp ((P.B.b : ℝ) ^ 4) := by
        apply exp_le_exp.mpr
        push_cast
        have h1 : 5000 * (P.B.b : ℝ) * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_right (show (5000 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
            (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 2)
          have h3 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2 = (P.B.b : ℝ) ^ 3 := by ring
          linarith [show 5000 * (P.B.b : ℝ) * (P.B.b : ℝ) = 5000 * (P.B.b : ℝ) ^ 2 by ring]
        exact h1.trans (P.b_pow_mono (by omega))
  have ho : 1 ≤ exp ((P.B.b : ℝ) ^ 4) := one_le_exp (by positivity)
  have up :
      ((card P.s.ι + 1) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d ≤ exp ((P.B.b : ℝ) ^ 8) := by
    have hi : (card P.s.ι : ℝ) + 1 ≤ 2 * (P.B.b : ℝ) := by
      have : (card P.s.ι : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardInputs
      linarith [P.b_real_ge_one]
    have hbase : ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4) ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
      calc
        ((card P.s.ι : ℝ) + 1) * exp ((P.B.b : ℝ) ^ 4)
            ≤ exp (2 * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 4) := by
              gcongr; exact hi.trans (self_le_exp_real _)
        _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 4) := (exp_add ..).symm
        _ ≤ exp (2 * (P.B.b : ℝ) ^ 4) := by
              apply exp_le_exp.mpr
              have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 4 := by
                have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              linarith
    calc
      ((card P.s.ι + 1 : ℝ) * exp ((P.B.b : ℝ) ^ 4)) ^ P.s.d
          ≤ exp (2 * (P.B.b : ℝ) ^ 4) ^ P.s.d := pow_le_pow_left₀ (by positivity) hbase _
      _ = exp ((P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4)) := (exp_nat_mul ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 8) := by
          apply exp_le_exp.mpr
          have hd : (P.s.d : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.s.d_le
          have h1 : (P.s.d : ℝ) * (2 * (P.B.b : ℝ) ^ 4) ≤ 2 * (P.B.b : ℝ) ^ 5 := by
            have := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 * (P.B.b : ℝ) ^ 4)
            linarith [show (P.B.b : ℝ) * (2 * (P.B.b : ℝ) ^ 4) = 2 * (P.B.b : ℝ) ^ 5 by ring]
          have h2 : 2 * (P.B.b : ℝ) ^ 5 ≤ (P.B.b : ℝ) ^ 6 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 5)
            have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 5 = (P.B.b : ℝ) ^ 6 := by ring
            linarith
          exact h1.trans (h2.trans (P.b_pow_mono (by omega)))
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩
lemma window_bounds :
    exp ((P.B.b : ℝ) ^ 20) ≤ P.window ∧ (P.window : ℝ) ≤ exp ((P.B.b : ℝ) ^ 21) := by
  unfold window
  constructor
  · rw [Nat.cast_min]
    refine le_min ?_ (Nat.le_ceil _)
    have h1 : (P.B.b : ℝ) ^ 20 ≤ log (P.B.n : ℝ) :=
      (P.b_pow_mono (show 20 ≤ 100 by decide)).trans P.valid.n_low
    exact (le_log_iff_exp_le (by exact_mod_cast P.pop)).mp h1
  · rw [Nat.cast_min]
    refine (min_le_right ..).trans ?_
    have h1 : (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) + 1 :=
      (Nat.ceil_lt_add_one (exp_pos _).le).le
    have h2 : (1 : ℝ) ≤ exp ((P.B.b : ℝ) ^ 20) := one_le_exp (by positivity)
    calc
      (⌈exp ((P.B.b : ℝ) ^ 20)⌉₊ : ℝ) ≤ 2 * exp ((P.B.b : ℝ) ^ 20) := by linarith
      _ ≤ exp 1 * exp ((P.B.b : ℝ) ^ 20) := by gcongr; exact two_le_exp_one
      _ = exp (1 + (P.B.b : ℝ) ^ 20) := (exp_add ..).symm
      _ ≤ exp ((P.B.b : ℝ) ^ 21) := by
        apply exp_le_exp.mpr
        have h1' : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 20 := one_le_pow₀ P.b_real_ge_one
        have h2' : 2 * (P.B.b : ℝ) ^ 20 ≤ (P.B.b : ℝ) ^ 21 := by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
            (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 20)
          have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 20 = (P.B.b : ℝ) ^ 21 := by ring
          linarith
        linarith
lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 40)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs, dust]
  have hUpos : (0 : ℝ) < (P.B.U : ℝ) := by exact_mod_cast NeZero.pos P.B.U
  have hUn : (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) ≤ (P.B.n : ℝ) := by
    have hlog : log ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50)) ≤ log (P.B.n : ℝ) := by
      rw [log_mul hUpos.ne' (exp_pos _).ne', log_exp]
      linarith [P.valid.U_gap]
    exact (log_le_log_iff (by positivity) (by exact_mod_cast P.pop)).mp hlog
  have hfac : 3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40) ≤ exp ((P.B.b : ℝ) ^ 50) := by
    calc
      3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)
          ≤ exp 3 * exp ((30000 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 40) := by
            gcongr
            · exact self_le_exp_real 3
            · simpa using P.b_pow_le_exp 30000
      _ = exp (3 + 30000 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 40) := by
            simp only [← exp_add]
      _ ≤ exp ((P.B.b : ℝ) ^ 50) := by
            apply exp_le_exp.mpr
            have h1 : 3 + 30000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 40 := by
              have : 3 + 30000 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 40 ≤ (P.B.b : ℝ) ^ 50 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 40)
              have heq : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 40 = (P.B.b : ℝ) ^ 41 := by ring
              have h41 : (P.B.b : ℝ) ^ 41 ≤ (P.B.b : ℝ) ^ 50 := P.b_pow_mono (by omega)
              linarith
            linarith
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos_real _)]
  calc
    3 * ‖z‖ * (P.B.b : ℝ) ^ 30000
        ≤ 3 * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40)) * (P.B.b : ℝ) ^ 30000 := by gcongr
    _ = (P.B.U : ℝ) * (3 * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 40)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 50) := by gcongr
    _ ≤ (P.B.n : ℝ) := hUn
lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))
section
variable (d : P.Addr) (a : d.Arg) (b : Bool)
lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le
lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp
lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have hI : (card (P.B.I d.i) : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardI d.i
  have hfac : (card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8) ≤
      exp ((P.B.b : ℝ) ^ 40) := by
    calc
      (card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8)
          ≤ (P.B.b : ℝ) * (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 8) := by gcongr
      _ ≤ exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 8) := by
          gcongr <;> exact self_le_exp_real _
      _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 8) := by simp only [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 40) := by
          apply exp_le_exp.mpr
          have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 8 := by
            have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
            exact this.trans (P.b_pow_mono (by omega))
          have h2 : 2 * (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 40 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 8)
            have h9 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 8 = (P.B.b : ℝ) ^ 9 := by ring
            have h40 : (P.B.b : ℝ) ^ 9 ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_mono (by omega)
            linarith
          linarith
  calc
    (card P.V : ℝ) * ((card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * 1) * exp ((P.B.b : ℝ) ^ 8))
        = (P.B.U : ℝ) * ((card P.V : ℝ) * (card (P.B.I d.i) : ℝ) * exp ((P.B.b : ℝ) ^ 8)) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by gcongr
lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]
lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  rw [dust, inv_mul_eq_div, le_div_iff₀ (pow_pos P.b_pos_real _)]
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  calc
    3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000
        ≤ 3 * (P.B.b : ℝ) ^ 30001 * exp ((P.B.b : ℝ) ^ 8) := by
          have h1 : 3 * ((card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * 1)) * (P.B.b : ℝ) ^ 30000 =
              3 * (card P.V : ℝ) * (P.B.b : ℝ) ^ 30000 * exp ((P.B.b : ℝ) ^ 8) := by ring
          rw [h1]
          have h2 : 3 * (P.B.b : ℝ) * (P.B.b : ℝ) ^ 30000 = 3 * (P.B.b : ℝ) ^ 30001 := by ring
          rw [← h2]
          gcongr
    _ ≤ exp 3 * exp ((30001 : ℝ) * (P.B.b : ℝ)) * exp ((P.B.b : ℝ) ^ 8) := by
          gcongr
          · exact self_le_exp_real 3
          · simpa using P.b_pow_le_exp 30001
    _ = exp (3 + 30001 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 8) := by simp only [← exp_add]
    _ ≤ exp ((P.B.b : ℝ) ^ 20) := by
          apply exp_le_exp.mpr
          have h1 : 3 + 30001 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 8 := by
            have : 3 + 30001 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
            exact this.trans (P.b_pow_mono (by omega))
          have h2 : 2 * (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 20 := by
            have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 8)
            have h9 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 8 = (P.B.b : ℝ) ^ 9 := by ring
            have h20 : (P.B.b : ℝ) ^ 9 ≤ (P.B.b : ℝ) ^ 20 := P.b_pow_mono (by omega)
            linarith
          linarith
    _ ≤ (P.window : ℝ) := P.window_bounds.1
lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hl (k) : ‖P.baseChart.lo (xy, h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy, h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  calc
    (card P.V : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * (P.window : ℝ))
        ≤ exp (P.B.b : ℝ) * (exp ((P.B.b : ℝ) ^ 8) * exp ((P.B.b : ℝ) ^ 21)) := by
          gcongr
          · exact hV.trans (self_le_exp_real _)
          · exact P.window_bounds.2
    _ = exp ((P.B.b : ℝ) + (P.B.b : ℝ) ^ 8 + (P.B.b : ℝ) ^ 21) := by
          simp only [← exp_add]; ring_nf
    _ ≤ exp ((P.B.b : ℝ) ^ 25) := by
          apply exp_le_exp.mpr
          have h1 : (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 21 := by simpa using P.b_pow_mono (show 1 ≤ 21 by decide)
          have h8 : (P.B.b : ℝ) ^ 8 ≤ (P.B.b : ℝ) ^ 21 := P.b_pow_mono (by omega)
          have h3 : 3 * (P.B.b : ℝ) ^ 21 ≤ (P.B.b : ℝ) ^ 25 := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
              (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 21)
            have h22 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 21 = (P.B.b : ℝ) ^ 22 := by ring
            have h25 : (P.B.b : ℝ) ^ 22 ≤ (P.B.b : ℝ) ^ 25 := P.b_pow_mono (by omega)
            linarith
          linarith
lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp ((P.B.b : ℝ) ^ 25) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    calc
      (P.B.b : ℝ) ^ P.s.d ≤ (P.B.b : ℝ) ^ P.B.b := P.b_pow_mono P.s.d_le
      _ ≤ exp ((P.B.b : ℝ) * (P.B.b : ℝ)) := P.b_pow_le_exp P.B.b
      _ ≤ exp ((P.B.b : ℝ) ^ 25) := by
        apply exp_le_exp.mpr
        rw [← sq]
        exact P.b_pow_mono (by omega)
  · rw [norm_zero]; exact exp_nonneg _
lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp ((P.B.b : ℝ) ^ 25)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have hI : (card (P.B.I d.i) : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardI d.i
  have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp ((P.B.b : ℝ) ^ 30) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    have hfac : (card (P.B.I d.i) : ℝ) * (card P.V : ℝ) *
        (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25)) ≤ exp ((P.B.b : ℝ) ^ 30) := by
      calc
        (card (P.B.I d.i) : ℝ) * (card P.V : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))
            ≤ exp (P.B.b : ℝ) * exp (P.B.b : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25)) := by
              gcongr
              · exact hI.trans (self_le_exp_real _)
              · exact hV.trans (self_le_exp_real _)
        _ = exp (3 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 25) := by
              simp only [← exp_add]; ring_nf
        _ ≤ exp ((P.B.b : ℝ) ^ 30) := by
              apply exp_le_exp.mpr
              have h1 : 3 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 25 := by
                have : 3 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
                exact this.trans (P.b_pow_mono (by omega))
              have h2 : 2 * (P.B.b : ℝ) ^ 25 ≤ (P.B.b : ℝ) ^ 30 := by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                  (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 25)
                have h26 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 25 = (P.B.b : ℝ) ^ 26 := by ring
                have h30 : (P.B.b : ℝ) ^ 26 ≤ (P.B.b : ℝ) ^ 30 := P.b_pow_mono (by omega)
                linarith
              linarith
    calc
      (card (P.B.I d.i) : ℝ) * ((P.B.U : ℝ) * ((card P.V : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))))
          = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (card P.V : ℝ) *
              (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 25))) := by ring
      _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30) := by gcongr
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  have hfac : (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30)) ≤
      exp ((P.B.b : ℝ) ^ 40) := by
    calc
      (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30))
          ≤ exp (P.B.b : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30)) := by
            gcongr; exact hI.trans (self_le_exp_real _)
      _ = exp (2 * (P.B.b : ℝ) + (P.B.b : ℝ) ^ 30) := by simp only [← exp_add]; ring_nf
      _ ≤ exp ((P.B.b : ℝ) ^ 40) := by
            apply exp_le_exp.mpr
            have h1 : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 30 := by
              have : 2 * (P.B.b : ℝ) ≤ (P.B.b : ℝ) ^ 2 := by nlinarith [P.b_real_ge_100000]
              exact this.trans (P.b_pow_mono (by omega))
            have h2 : 2 * (P.B.b : ℝ) ^ 30 ≤ (P.B.b : ℝ) ^ 40 := by
              have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (P.B.b : ℝ) by linarith [P.b_real_ge_100000])
                (by positivity : (0 : ℝ) ≤ (P.B.b : ℝ) ^ 30)
              have h31 : (P.B.b : ℝ) * (P.B.b : ℝ) ^ 30 = (P.B.b : ℝ) ^ 31 := by ring
              have h40 : (P.B.b : ℝ) ^ 31 ≤ (P.B.b : ℝ) ^ 40 := P.b_pow_mono (by omega)
              linarith
            linarith
  calc
    (card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * ((P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 30)))
        = (P.B.U : ℝ) * ((card (P.B.I d.i) : ℝ) * (exp (P.B.b : ℝ) * exp ((P.B.b : ℝ) ^ 30))) := by ring
    _ ≤ (P.B.U : ℝ) * exp ((P.B.b : ℝ) ^ 40) := by gcongr
end
lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    rw [P.powerPage, mul_comm P.pages]
    exact Nat.mul_le_mul_right _ (P.cardCell.trans (P.b_nat_pow_mono (by omega)))
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  rw [P.powerPage, dust, Nat.cast_mul, Nat.cast_pow]
  have hp_pos : (0 : ℝ) < (P.pages : ℝ) := by exact_mod_cast P.pages_pos
  have hb0 := P.b_pos_real
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
  have h1 : (card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000 ≤ (P.B.b : ℝ) ^ 50000 := by
    calc
      (card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000
          ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 30000 := by gcongr
      _ = (P.B.b : ℝ) ^ 41004 := by ring
      _ ≤ (P.B.b : ℝ) ^ 50000 := P.b_pow_mono (by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
  linarith [show (card P.L.Cell : ℝ) * (P.pages : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000 =
      (P.pages : ℝ) * ((card P.L.Cell : ℝ) * (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 30000) by ring]
lemma fee_small : P.fee ≤ P.rate / 2 := by
  unfold fee
  have hCe : (card P.L.Cell : ℝ) ≤ (P.B.b : ℝ) ^ 10502 := by exact_mod_cast P.cardCell
  have hW : (card P.B.W : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardW
  have h1 : P.L.book.waste + (card P.L.Cell : ℝ) * ((card P.B.W : ℝ) * P.dust) ≤
      (1 + (P.B.b : ℝ) ^ 10503) * P.dust := by
    have hprod : (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := by
      calc
        (card P.L.Cell : ℝ) * (card P.B.W : ℝ) ≤ (P.B.b : ℝ) ^ 10502 * (P.B.b : ℝ) :=
          mul_le_mul hCe hW (by positivity) (by positivity)
        _ = (P.B.b : ℝ) ^ 10503 := by ring
    have hmul := mul_le_mul_of_nonneg_right hprod P.dust_pos.le
    linarith [P.waste_small]
  refine h1.trans ?_
  have hb0 := P.b_pos_real
  rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1' : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 10503 := one_le_pow₀ P.b_real_ge_one
  calc
    (1 + (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 5000 * 2)
        ≤ (2 * (P.B.b : ℝ) ^ 10503) * ((P.B.b : ℝ) ^ 5000 * 2) := by gcongr; linarith
    _ = 4 * (P.B.b : ℝ) ^ 15503 := by ring
    _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 15503 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
    _ = (P.B.b : ℝ) ^ 15504 := by ring
    _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    have h1 : (card P.V : ℝ) * (card P.L.Lens : ℝ) * P.dust ≤ P.rate / 2 := by
      have hb0 := P.b_pos_real
      rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hV : (card P.V : ℝ) ≤ (P.B.b : ℝ) := by exact_mod_cast P.cardV
      have hLens : (card P.L.Lens : ℝ) ≤ (P.B.b : ℝ) ^ 10010 := by exact_mod_cast P.cardLens
      calc
        (card P.V : ℝ) * (card P.L.Lens : ℝ) * ((P.B.b : ℝ) ^ 5000 * 2)
            ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 10010 * ((P.B.b : ℝ) ^ 5000 * 2) := by gcongr
        _ = 2 * (P.B.b : ℝ) ^ 15011 := by ring
        _ ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 15011 :=
            mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 15012 := by ring
        _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
    push_cast
    linarith [P.fee_small]
  yFee := by
    have hb0 := P.b_pos_real
    rw [dust, rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hAx : (card P.L.Axis : ℝ) ≤ (P.B.b : ℝ) ^ 502 := by exact_mod_cast P.cardAxis
    calc
      (card P.L.Axis : ℝ) * (P.B.b : ℝ) ^ 5000 ≤ (P.B.b : ℝ) ^ 502 * (P.B.b : ℝ) ^ 5000 := by gcongr
      _ = (P.B.b : ℝ) ^ 5502 := by ring
      _ ≤ (P.B.b : ℝ) ^ 30000 := P.b_pow_mono (by omega)
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)
lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)
set_option synthInstance.maxSize 1024 in
lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩
set_option synthInstance.maxSize 1024 in
lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) (Matrix.map (P.dirY d b) (Int.castRingHom ℂ))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock (Matrix.map (P.dirY d b) (Int.castRingHom ℂ)) i j)] with m h
  exact MatSmall.route (fun _ => h) _
lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _
def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H
lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring
lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  let Kdim : ℝ := 2000 * (P.staticCost + log 2000)
  let Ksize : ℝ := max 1 (|P.staticCost| + 200000)
  let Kref : ℝ := (2 * (P.B.b : ℝ) ^ 1200) ^ 100
  let M0 : ℝ := max 1000 (max Kdim (max (Ksize ^ 200000) Kref))
  filter_upwards [P.grad_small, P.std_small, P.y_small,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M0)] with m hg hs hy hm
  have hm1000 : (1000 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left ..) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_nat : 0 < m := by exact_mod_cast hm_pos
  have : NeZero m := ⟨hm_nat.ne'⟩
  refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
  · have hb0 := P.b_pos_real
    rw [rate, P.Aeq, Nat.cast_pow, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      16 * (P.B.b : ℝ) ^ 600 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
      _ = (P.B.b : ℝ) ^ 601 := by ring
      _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_mono (by omega)
  · exact hm1000
  · rw [← logCard_eq_log_fintype_card, P.state_log, token]
    have hlogm : log (m : ℝ) ≤ log 2000 + (m : ℝ) / 2000 := by
      have heq : (m : ℝ) = 2000 * ((m : ℝ) / 2000) := by ring
      rw [heq, log_mul (by norm_num) (by positivity)]
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / 2000 by positivity)]
    have hKdim : Kdim ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_left ..) (le_max_right ..)) hm
    dsimp only [Kdim] at hKdim
    linarith
  · rw [P.state_log]
    have hKsize1 : (1 : ℝ) ≤ Ksize := le_max_left ..
    have hKsize_pos : 0 < Ksize := by linarith
    have hm_size : Ksize ^ 200000 ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
    let y : ℝ := (m : ℝ) ^ (0.000005 : ℝ)
    have hy_pos : 0 < y := rpow_pos_of_pos hm_pos _
    have hy_ge : Ksize ≤ y := by
      have h1 : (Ksize ^ (200000 : ℕ)) ^ (0.000005 : ℝ) ≤ y :=
        rpow_le_rpow (by positivity) hm_size (by norm_num)
      have h2 : (Ksize ^ (200000 : ℕ)) ^ (0.000005 : ℝ) = Ksize := by
        rw [← rpow_natCast, ← rpow_mul hKsize_pos.le]
        norm_num
      rwa [h2] at h1
    have hy1 : 1 ≤ y := hKsize1.trans hy_ge
    have hlogm : log (m : ℝ) ≤ 200000 * y := by
      have hly : log y ≤ y := by linarith [log_le_sub_one_of_pos hy_pos]
      rw [show log y = (0.000005 : ℝ) * log (m : ℝ) from log_rpow hm_pos _] at hly
      linarith
    have hstatic : P.staticCost ≤ |P.staticCost| * y :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hy1)
    have hyy : y * y = (m : ℝ) ^ (0.00001 : ℝ) := by
      dsimp only [y]
      rw [← rpow_add hm_pos]
      norm_num
    have hprice : (m : ℝ) ≤ P.price m := by
      unfold price
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ P.b_real_ge_one)
    calc
      P.staticCost + log (m : ℝ) ≤ (|P.staticCost| + 200000) * y := by linarith
      _ ≤ Ksize * y := mul_le_mul_of_nonneg_right (le_max_right ..) hy_pos.le
      _ ≤ y * y := mul_le_mul_of_nonneg_right hy_ge hy_pos.le
      _ = (m : ℝ) ^ (0.00001 : ℝ) := hyy
      _ ≤ P.price m ^ (0.00001 : ℝ) := rpow_le_rpow (by positivity) hprice (by norm_num)
  · unfold allowance price
    have hbne : (P.B.b : ℝ) ≠ 0 := P.b_pos_real.ne'
    have hall : (P.B.b : ℝ) ^ 1200 * (m : ℝ) / (P.B.b : ℝ) ^ 600 = (P.B.b : ℝ) ^ 600 * (m : ℝ) := by
      field_simp
    rw [hall]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ P.b_real_ge_one)
  · unfold price
    have hm_ref : Kref ≤ (m : ℝ) :=
      le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
    have hB12 : (1 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := one_le_pow₀ P.b_real_ge_one
    have hB12_rpow : ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) ≤ (P.B.b : ℝ) ^ 1200 := by
      simpa using rpow_le_rpow_of_exponent_le hB12 (show (0.99 : ℝ) ≤ 1 by norm_num)
    have hm01 : 2 * (P.B.b : ℝ) ^ 1200 ≤ (m : ℝ) ^ (0.01 : ℝ) := by
      have h1 : (Kref) ^ (0.01 : ℝ) ≤ (m : ℝ) ^ (0.01 : ℝ) :=
        rpow_le_rpow (by positivity) hm_ref (by norm_num)
      have h2 : (Kref) ^ (0.01 : ℝ) = 2 * (P.B.b : ℝ) ^ 1200 := by
        dsimp only [Kref]
        rw [← rpow_natCast, ← rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    rw [mul_rpow (by positivity) (by positivity)]
    calc
      ((P.B.b : ℝ) ^ 1200) ^ (0.99 : ℝ) * (m : ℝ) ^ (0.99 : ℝ)
          ≤ (P.B.b : ℝ) ^ 1200 * (m : ℝ) ^ (0.99 : ℝ) :=
            mul_le_mul_of_nonneg_right hB12_rpow (by positivity)
      _ ≤ ((m : ℝ) ^ (0.01 : ℝ) / 2) * (m : ℝ) ^ (0.99 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((m : ℝ) ^ (0.01 : ℝ) * (m : ℝ) ^ (0.99 : ℝ)) / 2 := by ring
      _ = (m : ℝ) / 2 := by rw [← rpow_add hm_pos]; norm_num
  · unfold price
    rw [P.Aeq, Nat.cast_pow]
    have h2 : 2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) ^ 5000 := by
      calc
        2 * (P.B.b : ℝ) ^ 2200 ≤ (P.B.b : ℝ) * (P.B.b : ℝ) ^ 2200 :=
          mul_le_mul_of_nonneg_right (by linarith [P.b_real_ge_100000]) (by positivity)
        _ = (P.B.b : ℝ) ^ 2201 := by ring
        _ ≤ (P.B.b : ℝ) ^ 5000 := P.b_pow_mono (by omega)
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (m : ℝ))
    linarith [show (P.B.b : ℝ) ^ 1000 * ((P.B.b : ℝ) ^ 1200 * (m : ℝ)) =
        (P.B.b : ℝ) ^ 2200 * (m : ℝ) by ring]
lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩
end Config
open Probe Instructions Filter
private lemma le_pow_of_pos (b k : ℕ) (hb : 0 < b) (hk : 1 ≤ k) : b ≤ b ^ k := by
  simpa using Nat.pow_le_pow_right hb hk
theorem NoLift.assemblyStep (stop : NoColumn) : NoLift := by
  have big : ∀ᶠ s : ℕ in atTop, Real.exp 1000 ≤ s :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [stop, big] with s stop hb
  intro B he v S κ ha pad href hs
  have large : Real.exp 1000 ≤ B.b := by
    rw [← he] at hb
    exact hb.trans (Nat.cast_le.mpr ((Nat.le_self_pow (by omega) _).trans v.b_low))
  have hn : 2 ≤ B.n := v.m_low.trans (v.m_lt_U.trans v.U_lt_n).le
  obtain ⟨cost, hcost, hdeck⟩ := S.decks
  let A := B.b ^ 5000
  have hA : 2 ≤ A := by
    have hb2_real : (2 : ℝ) ≤ (B.b : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 1 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
      exact h1.trans (h2.trans large)
    have hb2 : 2 ≤ B.b := by exact_mod_cast hb2_real
    exact hb2.trans (le_pow_of_pos B.b 5000 (NeZero.pos B.b) (by omega))
  obtain ⟨deck, works⟩ := hdeck hn hA
  let P : Config := ⟨B, v, large, S, κ, ha, pad, href, hs, A, rfl, hA, cost, hcost, deck, works, _, rfl⟩
  obtain ⟨_, ⟨C, hC⟩, bad⟩ :=
    (P.issues.frequent.and_eventually (stop P.B he.symm P.valid P.s.β P.wtMax)).exists
  exact bad C hC
end OAI.NumberTheory.Transcendence.Exponential.Lift
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence ===
section
section
theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)
theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»})
theorem OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.Rank :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assemblyStep
theorem OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.Rank.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.Auxiliary.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assembled :
    OAI.NumberTheory.Transcendence.Exponential.BasicExclusion :=
  @OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.TateSeparation.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.ExpSeparation.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.BasicExclusion.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpOverLog :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLogScaled.assembled)
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Proofs.EulerPi ===
section
section
theorem OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs :=
  @OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{0})
theorem OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ExpAndPi :=
  @OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.PiAndPrimeLogs.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.EAndPi.assembled :
    OAI.NumberTheory.Transcendence.Exponential.EAndPi :=
  @OAI.NumberTheory.Transcendence.Exponential.EAndPi.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ExpAndPi.assembled)
theorem OAI.NumberTheory.Transcendence.Exponential.SumAndProduct.assembled :
    OAI.NumberTheory.Transcendence.Exponential.SumAndProduct :=
  @OAI.NumberTheory.Transcendence.Exponential.SumAndProduct.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.EAndPi.assembled)
end
end


theorem OMA.solution : OMA.R_Transcendental_exp_mul_pi_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12 hm13 hm14 hm15
  letI : Fact OAI.Exp._m1 := ⟨hm1⟩
  letI : Fact OAI.Exp._m2 := ⟨hm2⟩
  letI : Fact OAI.Exp._m3 := ⟨hm3⟩
  letI : Fact OAI.Exp._m4 := ⟨hm4⟩
  letI : Fact OAI.Exp._m5 := ⟨hm5⟩
  letI : Fact OAI.Exp._m6 := ⟨hm6⟩
  letI : Fact OAI.Exp._m7 := ⟨hm7⟩
  letI : Fact OAI.Exp._m8 := ⟨hm8⟩
  letI : Fact OAI.Exp._m9 := ⟨hm9⟩
  letI : Fact OAI.Exp._m10 := ⟨hm10⟩
  letI : Fact OAI.Exp._m11 := ⟨hm11⟩
  letI : Fact OAI.Exp._m12 := ⟨hm12⟩
  letI : Fact OAI.Exp._m13 := ⟨hm13⟩
  letI : Fact OAI.Exp._m14 := ⟨hm14⟩
  letI : Fact OAI.Exp._m15 := ⟨hm15⟩
  exact OAI.NumberTheory.Transcendence.Exponential.SumAndProduct.assembled
