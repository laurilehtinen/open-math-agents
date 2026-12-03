import OMAStatements.S_mo_500004

open OMA.S_mo_500004 Set

private theorem metric_im (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  simpa [dist_eq_norm, Complex.sub_im] using Complex.abs_im_le_norm (z-w)

private theorem half_ball {z : ℂ} (hz : 0 < clearance z) :
    goodBall 4 z (clearance z/2) := by
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  intro w hw
  change dist w z < clearance z/2 at hw
  change 0 < clearance w
  have H := (metric_im w z).trans_lt hw
  have A : |w.im| ≤ |w.im-z.im|+|z.im| := by
    simpa using abs_add_le (w.im-z.im) z.im
  dsimp [clearance] at *
  linarith

private theorem strip_corkscrew : corkscrew 4 1 := by
  intro q hq r hr hsmall
  let z : ℂ := q - (q.im*r/2:ℝ)*Complex.I
  have height : |z.im| = 1-r/2 := by
    have eq : z.im = q.im*(1-r/2) := by simp [z, Complex.sub_im]; ring
    rw [eq, abs_mul, hq, abs_of_nonneg (by linarith)]
    ring
  have gap : clearance z = r/2 := by unfold clearance; rw [height]; ring
  have move : dist z q = r/2 := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, hq, abs_of_pos hr]
  refine ⟨z, ?_, move.trans_lt (by linarith), ?_⟩
  · change 0 < clearance z
    linarith
  · linarith

private noncomputable def point (a b : ℂ) (u : ℝ) : ℂ := (1-u) • a + u • b

private theorem point_clear {a b : ℂ} {ε u : ℝ} (ha : ε < clearance a)
    (hb : ε < clearance b) (hu : 0 ≤ u) (hv : u ≤ 1) : ε < clearance (point a b u) := by
  let B := max |a.im| |b.im|
  have bound : B < 1-ε := by
    apply max_lt <;> dsimp [clearance] at ha hb <;> linarith
  have one : 0 ≤ 1-u := by linarith
  have E : |(point a b u).im| ≤ B := by
    calc
      _ = |(1-u)*a.im+u*b.im| := by simp [point]
      _ ≤ |(1-u)*a.im|+|u*b.im| := abs_add_le ..
      _ = (1-u)*|a.im|+u*|b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg one, abs_of_nonneg hu]
      _ ≤ (1-u)*B+u*B := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) one)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hu)
      _ = B := by ring
  unfold clearance
  linarith

private theorem point_step (a b : ℂ) (i N : ℕ) (hN : 0 < N) :
    dist (point a b (i/N)) (point a b ((i+1)/N)) = dist a b / N := by
  have positive : 0 < (N:ℝ) := by exact_mod_cast hN
  have eq : point a b (i/N) - point a b ((i+1)/N) = (1/(N:ℝ)) • (a-b) := by
    simp only [point, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_add]
    ring
  rw [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), dist_eq_norm]
  ring

private theorem strip_weak : weakChain 4 := by
  intro C hC
  obtain ⟨N,hn⟩ := exists_nat_gt (2*C+1)
  have hnR : 0 < (N:ℝ) := by linarith
  have hnN : 0 < N := by exact_mod_cast hnR
  refine ⟨N+1, ?_⟩
  intro ε a b he ha hb hab
  let c (i : ℕ) := point a b ((i:ℝ)/N)
  let r (i : ℕ) := clearance (c i)/2
  have clear (i : ℕ) (hi : i ≤ N) : ε < clearance (c i) := by
    exact point_clear ha hb (by positivity) ((div_le_one hnR).mpr (by exact_mod_cast hi))
  have zero : c 0 = a := by simp [c, point]
  have last : c N = b := by
    change point a b ((N:ℝ)/N) = b
    rw [div_self hnR.ne']
    simp [point]
  refine ⟨N, le_rfl, c, r, fun i hi => half_ball (he.trans (clear i hi)), ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, zero, dist_self]
    dsimp [r]; linarith [clear 0 (Nat.zero_le _)]
  · rw [Metric.mem_ball, last, dist_self]
    dsimp [r]; linarith [clear N le_rfl]
  · intro i hi
    refine ⟨c (i+1), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm]
      have eq : dist (c i) (c (i+1)) = dist a b / N := by
        simpa [c, Nat.cast_add] using point_step a b i N hnN
      rw [eq]
      have step : dist a b / N < ε/2 := by
        rw [div_lt_iff₀ hnR]
        nlinarith [mul_pos (show 0 < (N:ℝ)-2*C by linarith) he]
      dsimp [r]; linarith [clear i hi.le]
    · rw [Metric.mem_ball, dist_self]
      dsimp [r]; linarith [clear (i+1) (by omega)]

private theorem chain_span {M : ℝ} (hm : 1 < M) {a b : ℂ} {k : ℕ} {c : ℕ → ℂ} {r : ℕ → ℝ}
    (chain : ballsJoin M a b k c r) : dist a b ≤ 2*((k:ℝ)+1) := by
  obtain ⟨good,start,finish,meet⟩ := chain
  have radius (i : ℕ) (hi : i ≤ k) : r i ≤ 1 := by
    obtain ⟨hr,_,h,_⟩ := good i hi
    have hp : 0 < r i/M := div_pos hr (by linarith)
    unfold clearance at h
    linarith [abs_nonneg (c i).im]
  have steps (i : ℕ) (hi : i < k) : dist (c i) (c (i+1)) ≤ 2 := by
    obtain ⟨z,hz,hz'⟩ := meet i hi
    change dist z (c i) < r i at hz
    change dist z (c (i+1)) < r (i+1) at hz'
    have h := dist_triangle (c i) z (c (i+1))
    rw [dist_comm (c i) z] at h
    linarith [radius i hi.le, radius (i+1) (by omega)]
  have along (i : ℕ) (hi : i ≤ k) : dist (c 0) (c i) ≤ 2*(i:ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := dist_triangle (c 0) (c i) (c (i+1))
      rw [Nat.cast_succ]
      linarith [steps i (by omega), ih (by omega)]
  change dist a (c 0) < r 0 at start
  change dist b (c k) < r k at finish
  rw [dist_comm b (c k)] at finish
  linarith [along k le_rfl, radius 0 (Nat.zero_le _), radius k le_rfl,
    dist_triangle a (c 0) (c k), dist_triangle a (c k) b]

private theorem square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)^2 ≤ (2:ℝ)^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ, pow_succ (2:ℝ) n]
    have big : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-4 by linarith) (show 0 ≤ (n:ℝ)+2 by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_500004.main := by
  refine ⟨strip_corkscrew, strip_weak, ?_⟩
  rintro ⟨M, hm, hypothesis⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (max 4 (8*M))
  have k4 : 4 ≤ k := by exact_mod_cast (le_max_left (4:ℝ) (8*M)).trans hk.le
  have high := (le_max_right (4:ℝ) (8*M)).trans_lt hk
  let L : ℝ := (2:ℝ)^k/4
  have hL : 0 < L := by dsimp [L]; positivity
  have distance : dist (0:ℂ) (L:ℂ) = L := by simp [dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, hL.le]
  obtain ⟨j,hj,c,r,chain,_⟩ := hypothesis k (1/2) 0 (L:ℂ) (by omega) (by norm_num)
    (by norm_num [clearance]) (by norm_num [clearance]) (by rw [distance]; dsimp [L]; linarith [show 0 < (2:ℝ)^k by positivity])
  have span := chain_span hm chain
  rw [distance] at span
  have sq := square_le_two_pow k k4
  have kp : 0 < (k:ℝ) := by positivity
  dsimp [L] at span
  nlinarith [mul_pos (sub_pos.mpr high) kp]
