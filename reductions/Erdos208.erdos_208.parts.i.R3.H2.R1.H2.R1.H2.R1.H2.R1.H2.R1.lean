import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms, license Apache-2.0) and Max Guillabert / CRX, max-otc/crx-erdos-208 (https://github.com/max-otc/crx-erdos-208, license Apache-2.0).
This closed atomic reduction tree partitions the 636-module (~4.49 MB stripped)
proof of `Erdos208.erdos_208.parts.i` into 14 reductions and 15 leaf proofs,
each <= 450 KB and <= 250 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`diag_bound` tactics, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker
public abbrev lg := Real.logb 2
public structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ
namespace Levels
variable (p : Levels)
public def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
public def γ : ℝ := p.G / lg p.k
public def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
public def R : ℝ := 10^6 * p.P * p.A / p.η
public structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100
end Levels
public def ht (γ : ℝ) := Real.sqrt (γ + γ^2)
public inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype
open Site
public def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]
public abbrev Label := { I : Finset Site // 2 ≤ I.card }
public abbrev Leg (I : Label) := { s // s ∈ I.val }
scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))
public def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ
public structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ
namespace Shape
variable {p : Levels} (s : Shape p)
public abbrev Symbol (I : Label) := Fin (s.alphabet I)
public abbrev Entry := ∀ I, Leg I → s.Symbol I
public abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val
public def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩
public def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0
public def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
public def baseline : ℝ := lg s.N + lg s.M + lg p.J
public structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price
public abbrev State (i) := Fin (s.state i)
public abbrev Mid := Fin s.middle
public abbrev Out (i) := Fin (s.memOut i)
public abbrev In (i) := Fin (s.memIn i)
public abbrev Row (i) := s.State i × s.Out i
public abbrev Col (i) := s.Mid × s.In i
public abbrev StatePair := ∀ i, s.State i
public abbrev Memory := ∀ i, s.Out i × s.In i
public abbrev Seam := s.StatePair × s.Memory
public abbrev Route := s.Seam × (Bool → Fin p.J)
public def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J
public def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)
public abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
public abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R
section
variable {R : Type} [CommSemiring R]
public def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)
public def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)
public def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t
end
public structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D
public abbrev Cell.N (c : Cell) := Bool → Fin c.n
public abbrev Cell.U (c : Cell) := Bool → Fin c.r
public abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D
public structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R
public def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)
public structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N
public def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z
public def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f
public structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)
public instance inst_OAI_NumberTheory_Transcendence_Tensor_SensorTwo_Shape_Family_finite_0 : ∀ {p : OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Levels} {s : OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape p} {E : Type} [inst : Field E] (self : s.Family E), Finite self.Param := @OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Family.finite
namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)
public def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)
public def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d
public def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family
public structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ
public def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose
public def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))
public def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)
public def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)
variable {E : Type} [Field E]
public def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2
public def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))
public def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))
variable [NumberField E]
public def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))
public def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))
end Shape
public def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open scoped Classical
public def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0
public structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y
public def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
public def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p
public def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
public structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size
namespace Label
variable (l : Label)
public instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩
public abbrev Index := ↥l.S → Fin l.size
public def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _
public def tensor : l.Index → ℤ :=
  shared _ _ _
public def cost : ℝ :=
  width l.S * Real.logb 2 l.size
end Label
public structure Target where
  n : ℕ
  label : Fin n → Label
namespace Target
variable (t : Target)
public abbrev Index := ∀ i, (t.label i).Index
public def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout
public def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor
public def cost : ℝ := ∑ i, (t.label i).cost
public def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)
end Target
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact if_pos ‹_›
  · exact (hi rfl).elim
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Scene ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
public structure Scene where
  g : ℝ
  t : ℝ
  gone : 1 ≤ g
  th : t ∈ Set.Icc (-1) 1
namespace Scene
public def pt (x y : ℝ) : Plane := !₂[x, y]
variable (s : Scene)
public def A (_s : Scene) : Plane := pt (-1) 0
public def L : Plane := pt 0 s.t
public def M : Plane := pt 1 s.t
public def T : Plane := pt (1 + s.g) 0
public def sites : Finset Plane := {s.A, s.L, s.M, s.T}
@[simp] lemma A_mem : s.A ∈ s.sites := by simp [sites]
@[simp] lemma L_mem : s.L ∈ s.sites := by simp [sites]
@[simp] lemma M_mem : s.M ∈ s.sites := by simp [sites]
@[simp] lemma T_mem : s.T ∈ s.sites := by simp [sites]
lemma sites_nonempty : s.sites.Nonempty := ⟨_, s.A_mem⟩
public def L0 (_s : Scene) : Plane := pt 0 0
public def M0 (_s : Scene) : Plane := pt 1 0
public def flat : Scene := ⟨s.g, 0, s.gone, by constructor <;> norm_num⟩
public def flip : Scene := ⟨s.g, -s.t, s.gone, by
  constructor <;> linarith only [s.th.1, s.th.2]⟩
lemma mid_L :
    (1 / 2 : ℝ) • s.L + (1 / 2 : ℝ) • s.flip.L = s.flat.L := by
  ext i
  fin_cases i <;> simp [L, pt, flat, flip]
lemma mid_M :
    (1 / 2 : ℝ) • s.M + (1 / 2 : ℝ) • s.flip.M = s.flat.M := by
  ext i
  fin_cases i <;> norm_num [M, pt, flat, flip]
lemma dist_pt (x y x' y' : ℝ) :
    dist (pt x y) (pt x' y') = Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq]
lemma dist_AT : dist s.A s.T = 2 + s.g := by
  rw [A, T, dist_pt, sub_self, pow_two (0 : ℝ), zero_mul, add_zero,
      show 1 + s.g - -1 = 2 + s.g by ring]
  exact Real.sqrt_sq (by linarith only [s.gone])
lemma dist_LM : dist s.L s.M = 1 := by
  rw [L, M, dist_pt]
  simp
lemma dist_AL0 : dist s.A s.L0 = 1 := by
  rw [A, L0, dist_pt]
  simp
lemma dist_M0T : dist s.M0 s.T = s.g := by
  rw [M0, T, dist_pt]
  simp [Real.sqrt_sq (show 0 ≤ s.g from zero_le_one.trans s.gone)]
lemma dist_AL : dist s.A s.L = Real.sqrt (1 + s.t ^ 2) := by
  rw [A, L, dist_pt]
  simp
lemma dist_MT : dist s.M s.T = Real.sqrt (s.g ^ 2 + s.t ^ 2) := by
  rw [M, T, dist_pt]
  simp
lemma dist_AM : dist s.A s.M = Real.sqrt (4 + s.t ^ 2) := by
  rw [A, M, dist_pt]
  norm_num
lemma dist_flip_AL : dist s.flip.A s.flip.L = dist s.A s.L := by
  rw [dist_AL, dist_AL]
  simp [flip]
lemma dist_flip_MT : dist s.flip.M s.flip.T = dist s.M s.T := by
  rw [dist_MT, dist_MT]
  simp [flip]
lemma gap {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + b ^ 2) - a ∈ Set.Icc 0 (b ^ 2 / (2 * a)) := by
  constructor
  · rw [sub_nonneg]
    exact (Real.sqrt_sq ha.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr ?_
    linarith only [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - a),
      Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]
lemma al : dist s.A s.L - 1 ∈ Set.Icc 0 (s.t ^ 2 / 2) := by
  rw [dist_AL]
  simpa using gap (b := s.t) zero_lt_one
lemma mt : dist s.M s.T - s.g ∈ Set.Icc 0 (s.t ^ 2 / (2 * s.g)) := by
  rw [dist_MT]
  exact gap (zero_lt_one.trans_le s.gone)
lemma mt' : (dist s.M s.T - s.g) * s.g ≤ s.t ^ 2 / 2 := by
  have := s.mt.2
  rw [← div_div, le_div_iff₀ (zero_lt_one.trans_le s.gone)] at this
  exact this
lemma am : 2 + s.t ^ 2 / 5 ≤ dist s.A s.M := by
  rw [dist_AM]
  refine Real.le_sqrt_of_sq_le ?_
  have h : s.t ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr s.th.1) (sub_nonneg.mpr s.th.2)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s.t), sq_nonneg s.t]
public def ofScale (S : ℝ) (hS : 1 ≤ S) : Scene :=
  have hs : 1 ≤ S ^ 40 := one_le_pow₀ hS
  ⟨S ^ 20, 1 / S ^ 40, one_le_pow₀ hS,
    (show 0 ≤ 1 / S ^ 40 from by positivity).trans' (by norm_num),
    (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩
end Scene
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))
theorem supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim
theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩
theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩
theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
theorem supp_comap (e : Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x, e.symm y, by simpa⟩
@[simp]
theorem supp_map (f : S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he, hn⟩ := Classical.not_imp.mp hs
    exact ⟨s, ⟨x,y,hn⟩, he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y, fun h' => h (h' s rfl)⟩
theorem subsingleton_of_supp {L : Layout S X} (h : L.supp = ∅) : Subsingleton X :=
  ⟨fun x y => L.separate fun _ => L.rel_of_notMem (by simp [h]) x y⟩
theorem injOn_rel : Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have ht : L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
theorem finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] theorem map_id : L.map id = L := by
  apply Layout.ext; intro s x y
  simp
theorem map_comp (f : S → S') (g : S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
theorem map_atom (s : S) (X : Type) (f : S → S') :
    (atom s X).map f = atom (f s) X := by
  apply Layout.ext; intro t x y
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
theorem map_prod (f : S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h => ⟨fun t e => (h t e).1, fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e, h.2 t e⟩⟩
@[simp]
theorem map_pi (f : S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  apply Layout.ext; intro s x y
  exact ⟨fun h i t e => h t e i, fun h t e i => h i t e⟩
@[simp]
theorem map_comap (f : S → S') (e : Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  apply Layout.ext; intro _ _ _; exact Iff.rfl
theorem map_congr {f g : S → S'} (h : Set.EqOn f g L.supp) : L.map f = L.map g := by
  apply Layout.ext; intro s x y
  constructor
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht : t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
theorem rel_map_of_injective (f : S → S') (hf : Function.Injective f) (s : S) (x y : X) :
    (L.map f).rel (f s) x y ↔ L.rel s x y :=
  ⟨fun h => h s rfl, fun h _ e => (hf e).symm ▸ h⟩
theorem local_id : L.Local L id := fun _ _ _ => id
theorem local_const (y : Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
theorem local_fst : (L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
theorem local_snd : (L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i
theorem local_comap (e : Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id
theorem local_comap_symm (e : Y ≃ X) : L.Local (L.comap e) e.symm := by
  intro s x y h
  simpa
theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
theorem at_atom (s : S) (f : X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
theorem At.pull {s : S} {g : Y → K} {f : X → Y} (hg : M.At s g) (hf : L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
theorem At.then_apply {s : S} {f : X → Y} (hf : L.At s f) (g : Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
theorem Local.prod {f : X → Y} {g : X → Z} (hf : L.Local M f) (hg : L.Local N g) :
    L.Local (M.prod N) (fun x => (f x, g x)) :=
  fun s _ _ e => ⟨hf s e, hg s e⟩
theorem local_pi {f : X → ∀ i, A i} (h : ∀ i, L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
theorem Local.map {f : X → Y} (h : L.Local M f) (g : S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
theorem At.map {s : S} {f : X → K} (h : L.At s f) (g : S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
theorem local_equiv_iff (e : X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    apply Layout.ext; intro s x y
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e
end
public def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩
public abbrev Leg (s : S) := Quotient (L.setoid s)
public def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x
@[simp]
theorem coord_eq_iff (s : S) (x y : X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
theorem at_coord (s : S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
variable {L} in
public def At.lift {s : S} {f : X → K} (h : L.At s f) : L.Leg s → K :=
  Quotient.lift f h
variable {L} in
@[simp]
theorem At.lift_coord {s : S} {f : X → K} (h : L.At s f) (x : X) :
    h.lift (L.coord s x) = f x := rfl
theorem coord_out (s : S) (x : L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
public instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
public def legEquiv [Nonempty X] : X ≃ ∀ s, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x, funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] theorem legEquiv_apply [Nonempty X] (x : X) (s : S) :
    L.legEquiv x s = L.coord s x := rfl
public def legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    X ≃ ∀ s : B, L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs : s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s : S) : L.Leg s := if hs : s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x, funext fun s => by simpa [g, s.property] using congrFun e s.val⟩)
@[simp] theorem legEquivOn_apply [Nonempty X] (B : Set S) (hB : L.supp ⊆ B)
    (x : X) (s : B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
theorem local_legEquivOn [Nonempty X] (B : Set S) (hB : L.supp ⊆ B) :
    L.Local (pi fun s : B => atom (s:S) (L.Leg s)) (L.legEquivOn B hB) :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Stack ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public def Scale.scene (σ : Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 10) σ.hS)
namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
public abbrev MinusN := Fin σ.n → d.Minus
public abbrev PlusN := Fin σ.n → d.Plus
public abbrev DN := Fin σ.n → d.D
public abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
public abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
public abbrev X := d.Base × d.Row
public def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
public def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
public abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
public def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
    else 0
public def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
public def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0
public def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
public def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))
public def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)
lemma layout_supp : d.layout.supp ⊆ σ.scene.sites := by
  unfold layout baseLayout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp
lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]
end Cost.Data
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.ScaleBounds ===
section
section
namespace OAI.NumberTheory.ABC.Scale
variable (σ : Scale)
theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le
theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
public instance : NeZero σ.n := ⟨σ.n_pos.ne'⟩
public instance : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
public instance : NeZero σ.N := ⟨σ.N_pos.ne'⟩
theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos)) σ.zeta_pos)
theorem separation_pos : 0 < σ.separation := zero_lt_one.trans σ.separation_gt_one
theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem kappa_pos : 0 < σ.kappa := pow_pos σ.S_pos _
theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _
theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
end OAI.NumberTheory.ABC.Scale
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.StackTensor ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
public abbrev MinusN := Fin σ.n → d.Minus
public abbrev PlusN := Fin σ.n → d.Plus
public abbrev DN := Fin σ.n → d.D
public abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
public abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
public abbrev X := d.Base × d.Row
public def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
public def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
public abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
public def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, d.R i j (y j) (x j)) * z i l r c
    else 0
public def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
public def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0
public def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
public def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))
public def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, f (d.R i j (y j) (x j))) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack, apply_ite f, map_mul, map_prod, map_zero]
public def skeleton : Cost.Data K σ :=
  { d with
    toLooseProbeData := d.toProbeData.toLooseProbeData
    R := fun _ _ => 1
    det_ne := by simp
    small := by
      intro i j y x
      have := d.h_pos i
      have := σ.zeta_pos
      have hl : |((1 : Matrix d.D d.D ℤ) y x : ℝ)| ≤ 1 := by
        rw [Matrix.one_apply]
        split <;> simp
      exact hl.trans (Real.one_le_exp (by positivity)) }
lemma layout_supp : d.layout.supp ⊆ σ.scene.sites :=
  d.skeleton.layout_supp
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- === MOD: OAI.NumberTheory.ABC.Cost.MarkedTensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
variable {S X R R' : Type}
public def wave (L : Layout S X) (M : S) (m : ℕ) : Layout S (Fin m × (Fin m → X)) :=
  (Layout.atom M _).prod (L.pow m)
public def markedTensor [CommMonoid R] (m : ℕ) (U C : X → R)
    (z : Fin m × (Fin m → X)) : R :=
  ∏ j, (if j = z.1 then C else U) (z.2 j)
lemma wave_supp {L : Layout S X} {M : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) : (wave L M m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hM))
    ((L.supp_pow _).trans hL))
lemma markedTensor_eq_mul_prod_erase [CommMonoid R] (m : ℕ) (U C : X → R)
    (k : Fin m) (x : Fin m → X) :
    markedTensor m U C (k,x) = C (x k) * ∏ j ∈ Finset.univ.erase k, U (x j) := by
  unfold markedTensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [if_neg (Finset.mem_erase.mp hj).1])
lemma markedTensor_map [CommMonoid R] [CommMonoid R'] {F : Type*} [FunLike F R R']
    [MonoidHomClass F R R'] (f : F) (m : ℕ) (U C : X → R) :
    f ∘ markedTensor m U C = markedTensor m (f ∘ U) (f ∘ C) := by
  funext ⟨k,x⟩
  simp only [Function.comp_apply, markedTensor_eq_mul_prod_erase, map_mul, map_prod]
lemma markedTensor_sub [CommRing R] (m : ℕ) (U C C' : X → R) :
    markedTensor m U (C - C') = markedTensor m U C - markedTensor m U C' := by
  funext ⟨k,x⟩
  simp only [Pi.sub_apply, markedTensor_eq_mul_prod_erase, sub_mul]
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
public def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
public def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
public def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)
public def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))
public def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
public structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
public structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))
public def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0
public abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v
public def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial
public structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField
variable {K : Type} [Field K] [NumberField K]
namespace Price
public def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)
public def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)
end Price
variable {A : Type} [Field A]
namespace ColdPrice
public structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T
public def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T
public def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i
end ColdPrice
public def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ABC.HeightPrice.Spec ===
section
section
namespace OAI.NumberTheory.ABC.HeightPrice
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Real
variable {K : Type} [Field K] [NumberField K]
public def Menu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ)
public def HasPrice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : ColdPrice K, Menu H ∧ H.ProductFormulaAt (RingHom.id K)
end OAI.NumberTheory.ABC.HeightPrice
end

-- === MOD: OAI.NumberTheory.ABC.Cost.MarkedSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)
public def markingCost (σ : Scale) : ℝ :=
  1 + (Flat.width σ.scene.sites + 1) * 300 / σ.zeta
public def intercept (σ : Scale) : ℝ :=
  σ.n * σ.B + log σ.N + log σ.S + σ.n * (σ.cmask * σ.B)
public def threshold (σ : Scale) : ℝ :=
  (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) / σ.zeta
public def MarkedBound : Prop :=
  ∀ {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (H : ColdPrice K) (i : Fin σ.N),
    d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
    H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1)) ≤
      H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar →
    ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
      H.val (wave d.layout σ.scene.M m)
          (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
        ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h
theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩
theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩
theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))
theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))
theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}
lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl
lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := if_neg hx
lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp
lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P : FlexPrice S v)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]
lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl
lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]
lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl
lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])
lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)
lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl
lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
section
variable [Finite X]
lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl
lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]
lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)
lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm
lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx
lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]
lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))
end
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)
lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]
end FlexPrice
lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩
lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩
lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)
namespace FlexPrice
variable (P : FlexPrice S v)
lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))
end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ABC.Cost.MarkedTools ===
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Finset
open Real (exp)
lemma markedTensor_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (1000*x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ 100*x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (100*x) →
      k * f (i.val+1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 1000*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (100*x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (100*x) * (f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (100*x) * (100*x) := by gcongr
      _ = (200*x + 1) * exp (100*x) - exp (100*x) := by ring
      _ ≤ exp (900*x) * exp (100*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 900*x + 100*x = 1000*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one
variable {K X : Type} [Field K]
lemma markedTensor_abv {v : AbsoluteValue K ℝ} (m : ℕ) {U C : X → K} {e c : ℝ}
    (he : 0 ≤ e) (hU : ∀ x, v (U x) ≤ exp e)
    (hC : ∀ x, v (C x) ≤ exp c) (z : Fin m × (Fin m → X)) :
    v (markedTensor m U C z) ≤ exp (c + m * e) := by
  rcases z with ⟨k,x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod, Real.exp_add]
  refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _ => v.nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j ∈ univ.erase k, exp e :=
      prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => hU _)
    _ = exp ((univ.erase k).card * e) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr
      exact (card_erase_le ..).trans_eq (by simp)
lemma markedTensor_price_le [Finite X]
    (H : ColdPrice K) (m : ℕ) (L : Layout Plane X) (M : Plane)
    (T U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = T (f (false,x)))
    (hC : ∀ x, C x = T (f (true,x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑((m : ℝ) * H.real L T) := by
  calc
    _ ≤ H.val (L.pow m) (tpow T m) := by
      refine H.val_le_of_pull (f := fun (k,x) j => f (decide (j = k), x j)) ?_ ?_
      · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
        exact hf a ⟨fun e => congrArg (fun i => decide (j = i)) (hk e), hx j⟩
      · rintro ⟨k,x⟩
        exact prod_congr rfl (fun j _ => by
          by_cases hj : j = k <;> simp [hj, hU, hC])
    _ = m • H.val L T := H.val_tpow L T m
    _ ≤ _ := by
      rw [← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (H.val_le_real L T) m
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.LogCard ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open Real (log)
lemma log_nat_card_prod (X : Type*) (Y : Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
lemma log_nat_card_fun (X : Type*) (Y : Type*) [Finite X] :
    log (Nat.card (X → Y)) = Nat.card X * log (Nat.card Y) := by
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow]
lemma log_card_prod (X : Type*) (Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    log (Fintype.card (X × Y)) = log (Fintype.card X) + log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y
lemma log_card_fun (X : Type*) (Y : Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
    log (Fintype.card (X → Y)) = Fintype.card X * log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.MarkedResult ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
namespace MarkedBound
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Fintype (card)
open Data
variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
public def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))
lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [if_pos (Nat.lt_succ_of_lt hj), if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  ·
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _
lemma diff_abv (p : LooseProbeData K σ) (i : Fin σ.N) (a : p.Alt)
    (v : Place K) (r : p.Row) (c : p.Col) :
    v.abv ((p.probe i p.first r c : K) - p.probe i a r c) ≤
      exp (Gauge.arch v (3 * p.h i)) := by
  rcases eq_or_ne a p.first with rfl | hne
  · rw [sub_self, map_zero]
    exact (Real.exp_pos _).le
  rcases eq_or_ne (p.probe i p.first r c) 0 with he | he
  · simpa only [he, map_zero, zero_sub, v.abv.map_neg] using p.upper i a v r c
  rw [p.disjoint i a hne r c he c]
  simpa using p.upper i p.first v r c
lemma abv_intCast_le {x : ℤ} {r : ℝ}
    (v : Place K) (hx : |(x : ℝ)| ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    change v x ≤ _
    rwa [v.map_intCast, Int.norm_eq_abs]
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact (Place.isNonarchimedean _ hv).apply_intCast_le_one
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_intCast_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le
lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma U_abv (v : Place K) (n : ℕ) (b : ℝ)
    (budget : ∀ j : Fin σ.N, j.val < n → 4 * d.h j ≤ b) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U n) x) ≤ exp (Gauge.arch v b) := by
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    have : σ.zeta * d.h j ≤ 1 * d.h j :=
      mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
    linarith only [budget j hj, this, d.h_pos j]
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma old_abv (v : Place K) (i : Fin σ.N) (win : d.Wins i) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply U_abv
  intro j hj
  rw [le_div_iff₀ hm0]
  have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
    rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
    linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
  linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le,
    mul_le_mul_of_nonneg_left (win.sep j hj) σ.zeta_pos.le]
lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (win : d.Wins i) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i win m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring
lemma size_bound (ht : d.Tall (threshold σ)) (i : Fin σ.N)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i := by
  have : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  have hn : (1 : ℝ) ≤ 2 * σ.n := by
    have : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
    linarith
  let R := log (card d.Row) + log (card d.Col) + log (card d.D)
  have hR : 0 ≤ R := add_nonneg
    (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    (Real.log_natCast_nonneg _)
  have hX : log (card d.X) ≤ intercept σ + 2 * σ.n * R := by
    unfold X Base MLeg MinusN PlusN DN
    simp only [log_card_prod, log_card_fun, Fintype.card_fin]
    have hmns := mul_le_mul_of_nonneg_left d.size_minus (Nat.cast_nonneg (α := ℝ) σ.n)
    have hpls := mul_le_mul_of_nonneg_left d.size_plus (Nat.cast_nonneg (α := ℝ) σ.n)
    have halt := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) d.halt
    have hdim := mul_le_mul_of_nonneg_right hn (add_nonneg
      (Real.log_natCast_nonneg (card d.Row)) (Real.log_natCast_nonneg (card d.Col)))
    unfold intercept R
    linear_combination hmns + hpls + halt + hdim
  rw [Nat.card_eq_fintype_card, log_card_prod, log_card_fun, Fintype.card_fin]
  have hint : 0 ≤ intercept σ := by
    have := σ.B_pos
    have := σ.cmask_pos
    have := Real.log_natCast_nonneg σ.N
    have := Real.log_nonneg σ.S_gt_one.le
    unfold intercept
    positivity
  calc
    _ ≤ 16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n * R)) := by
      gcongr
    _ ≤ (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) * (1 + R) := by
      have hac : 0 ≤ 16 + 8 * (log σ.mstar + σ.mstar * intercept σ) := by
        have := Real.log_natCast_nonneg σ.mstar
        positivity
      have hacR := mul_nonneg hac hR
      have hnn : 0 ≤ 8 * (σ.mstar : ℝ) * (2 * σ.n) := by positivity
      linear_combination hacR + hnn
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (ht i) σ.zeta_pos.le
      rw [← mul_assoc, threshold, mul_div_cancel₀ _ σ.zeta_pos.ne'] at h
      simpa only [R, add_assoc] using h
lemma price_first (i : Fin σ.N) (win : d.Wins i) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := win.saving
  have size := size_bound d ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i win m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i win m hm hm' a (f v) ha x
end MarkedBound
open MarkedBound
theorem markedBound : MarkedBound := by
  intro σ K _ _ d H i ht menu win low m hm hm'
  refine (price_first d i win H ht menu m hm hm').trans ?_
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans ?_
  rw [mul_add, ← mul_div_assoc, mul_one]
  gcongr
  exact (div_le_one (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.cast_le.mpr hm')
open OAI.NumberTheory.Transcendence.Arith NumberField Real
theorem Data.height_bound {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (ht : d.Tall (threshold σ)) (i : Fin σ.N) (win : d.Wins i) :
    16 + 8 * log (Nat.card d.X) ≤ d.h i ∧
      ∀ (v : Place K) x,
        v.abv ((algebraMap _ K ∘ d.U (i.val + 1)) x) ≤ exp (Gauge.arch v (4 * d.h i)) := by
  constructor
  · have sz := size_bound d ht i 1 le_rfl σ.mstar_pos
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, one_mul, pow_one] at sz
    exact sz.trans (mul_le_of_le_one_left (d.h_pos i).le σ.zeta_le_one)
  · intro v
    apply U_abv
    intro j hj
    have h : j ≤ i := Nat.le_of_lt_succ hj
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (le_mul_of_one_le_left (d.h_pos j).le σ.separation_gt_one.le).trans
        (win.sep j lt)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.ScaleLogs ===
section
namespace OAI.NumberTheory.ABC.Scale
open Real (exp log)
private lemma ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))
private lemma log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    log ⌈exp x⌉₊ ≤ 1 + x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
    Real.exp_add]
  refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  exact le_trans (by norm_num) (Real.add_one_le_exp 1)
section
variable (σ : Scale)
lemma one_le_S : 1 ≤ σ.S := σ.S_gt_one.le
lemma one_le_B : 1 ≤ σ.B := one_le_pow₀ σ.one_le_S
lemma one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B
lemma mstar_le : σ.mstar ≤ 2 * exp (100 * σ.n * σ.B) :=
  ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)
lemma le_log_mstar : 100 * σ.n * σ.B ≤ log σ.mstar :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)
lemma log_mstar_le : log σ.mstar ≤ 101 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]
lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]
end
end OAI.NumberTheory.ABC.Scale
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.DistinguishedTerm ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data
open OAI.NumberTheory.ABC.Cost.MarkedBound (diff_abv size_bound)
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith hiding Scale
open NumberField
open Real (exp log)
open Data
section
variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
public def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))
lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [if_pos (Nat.lt_succ_of_lt hj), if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  ·
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _
lemma abv_le {x : 𝓞 K} {r : ℝ}
    (v : Place K) (hx : ∀ w : InfinitePlace K, w x ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    exact hx v
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact FinPlace.abv_le_one v x
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le
lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma old_abv (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toProbeData.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    rw [le_sub_iff_add_le, le_div_iff₀ hm0]
    calc
      _ ≤ (4 * d.h j) * m :=
        mul_le_mul_of_nonneg_right (by
          have : σ.zeta * d.h j ≤ 1 * d.h j :=
            mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
          linarith only [this, d.h_pos j]) hm0.le
      _ ≤ σ.zeta * (σ.separation * d.h j) / 4 := by
        have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
          rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
          linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
        linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.h_sep j i hj) σ.zeta_pos.le) (by norm_num)
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le
lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring
lemma price_first (i : Fin σ.N) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := d.saving i
  have size : 16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i :=
    size_bound d.skeleton ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i m hm hm' a (f v) ha x
end
theorem markedTensorBound (σ : Scale) :
    ∃ h₀ : ℝ,
    ∀ {K : Type} [Field K] [NumberField K]
      (d : Data K σ) (H : ColdPrice K),
      d.Tall h₀ → HeightPrice.Menu H →
      H.real d.layout (algebraMap _ K ∘ d.U σ.N) -
        H.real d.layout (algebraMap _ K ∘ d.U 1) ≤ 100 * σ.n * σ.B →
      ∃ i : Fin σ.N, 1 ≤ i.val ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
          H.val (wave d.layout σ.scene.M m)
              (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
            ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ) := by
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d H ht menu hf
  obtain ⟨i, hi, hstep⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j))
    (by rw [← mul_assoc]; exact hf)
  refine ⟨i, hi, fun m hm hm' => (price_first d i H ht menu m hm hm').trans ?_⟩
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  exact add_le_add_left (hstep m (Nat.cast_nonneg _) (by
    rw [← mul_assoc (100 : ℝ)]
    exact (Nat.cast_le.mpr hm').trans σ.mstar_le)) _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end

-- === MOD: OAI.NumberTheory.ABC.Cost.ProbeRank ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open Matrix
open scoped Kronecker
variable {R A K I J U V : Type}
lemma leftInverse_detect [CommRing R] [CommRing A] [Nontrivial A] [Field K]
    [Fintype I] [Fintype J] [DecidableEq J]
    {q : R →+* A} (hq : Function.Surjective q)
    {i : R →+* K} (hi : Function.Injective i)
    {S : Matrix I J R} {B : Matrix J I A} (h : B * S.map q = 1) :
    ∃ C : Matrix J I K, C * S.map i = 1 := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix J I R, T.map q = B :=
    ⟨B.map (fun a => (hq a).choose), Matrix.ext fun _ _ => (hq _).choose_spec⟩
  have hn : (T * S).det ≠ 0 := by
    intro hz
    have hd : ((T * S).map q).det = 0 :=
      (q.map_det _).symm.trans (by rw [hz, map_zero])
    rw [Matrix.map_mul, hT, h, Matrix.det_one] at hd
    exact one_ne_zero hd
  have hu : IsUnit ((T * S).map i).det := by
    rw [show ((T * S).map i).det = _ from (i.map_det _).symm, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff i hi).mpr hn
  refine ⟨((T * S).map i)⁻¹ * T.map i, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu]
lemma leftInverse_of_kronecker [Semiring R] [Fintype U] [Fintype I]
    [DecidableEq V] [DecidableEq J] [Nonempty V]
    {P : Matrix U V R} {S : Matrix I J R} {B : Matrix (V × J) (U × I) R}
    (h : B * (P ⊗ₖ S) = 1) :
    ∃ C : Matrix J I R, C * S = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Matrix.of (fun j i => ∑ u, B (v,j) (u,i) * P u v), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e := congrArg (fun M => M (v,j) (v,k)) h
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq, true_and, ← mul_assoc] using e
lemma leftInverse_sub [Ring R] [Fintype I] [DecidableEq J]
    {S T : Matrix I J R} (hST : ∀ i, (∀ j, S i j = 0) ∨ (∀ j, T i j = 0))
    {B : Matrix J I R} (h : B * S = 1) :
    ∃ C : Matrix J I R, C * (S - T) = 1 := by
  classical
  refine ⟨Matrix.of (fun j i => if ∀ k, T i k = 0 then B j i else 0), ?_⟩
  rw [← h]
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply, Matrix.sub_apply]
  split
  · next ht => rw [ht, sub_zero]
  · next ht => rw [zero_mul, ((hST i).resolve_right ht), mul_zero]
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Decodability ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
namespace Residue
variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)
lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _
lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h
end Residue
variable (d : Data K σ)
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- === MOD: OAI.NumberTheory.ABC.Cost.StackBoundInterface ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Data
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
end Data
public def BoundSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K), d.Decodable →
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.StackBoundSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {K α D V δ R : Type}
public abbrev Shape (α D V δ R : Type) := (α × D × V × δ) × R
public abbrev layout (A L M T : Plane) (α D V δ R : Type) :
    Layout Plane (Shape α D V δ R) :=
  ((Layout.atom A α).prod
    ((.atom L D : Layout Plane D).prod
      ((Layout.atom M V).prod (.atom T δ)))).prod (.atom T R)
public def fee (A L M T : Plane) (α D δ : Type) : ℝ :=
  dist A L * Real.log (Nat.card α) +
  dist L M * Real.log (Nat.card D) +
  dist M T * Real.log (Nat.card δ)
public def benchmark (A L M T : Plane) (α D δ R : Type) : ℝ :=
  fee A L M T α D δ + dist M T * Real.log (Nat.card R)
public def Copied [Zero K] (z : Shape α D V δ R → K) (mask : D → α) : Prop :=
  ∀ a x v b i, z ((a, x, v, b), i) ≠ 0 → a = mask x
public def Balanced (mask : D → α) : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (e : D ≃ α × I), ∀ x, (e x).1 = mask x
variable [Field K]
public def HasLeftInv [Fintype R] (p : Matrix R D K) : Prop :=
  ∃ q : Matrix D R K, q * p = 1
variable {E C : Type}
public structure Block [Fintype E] [Fintype R]
    (z : Shape α D V δ R → K) (mask : D → α) (out : E → δ)
    (e : Matrix E D K) (p : Matrix R C K) (idx : E → C → V) : Prop where
  entry : ∀ a x y c b i, z ((a, x, idx y c, b), i) =
    if a = mask x ∧ b = out y then e y x * p i c else 0
  bal_in : Balanced mask
  bal_out : Balanced out
  card_eq : Nat.card D = Nat.card E
  full_transport : HasLeftInv e
  full_probe : HasLeftInv p
public structure Mirror (A L M T L' M' L₀ M₀ : Plane) : Prop where
  al : dist A L' = dist A L
  lm : dist L' M' = dist L M
  mt : dist M' T = dist M T
  l_mid : L₀ = (1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L'
  m_mid : M₀ = (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • M'
  path : dist A T = dist A L₀ + dist L₀ M₀ + dist M₀ T
public def Spec : Prop :=
  ∀ {K α D V δ R : Type} [Field K]
    [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Fintype R] [Nonempty R]
    (P : PlanePrice (trivAV K)) (A L M T : Plane)
    (z : Shape α D V δ R → K) (mask : D → α),
    Copied z mask →
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) ∧
    ∀ {E C : Type} [Fintype E] [Finite C] [Nonempty C]
      {out : E → δ} {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
      {L' M' L₀ M₀ : Plane},
      Mirror A L M T L' M' L₀ M₀ → Block z mask out e p idx →
      (↑(benchmark A L M T α D δ R -
        2 * (fee A L M T α D δ - fee A L₀ M₀ T α D δ +
          dist M T * (Real.log (Nat.card R) - Real.log (Nat.card C)))) : WithBot ℝ) ≤
      P.val (layout A L M T α D V δ R) z
end OAI.NumberTheory.ABC.Cost.StackBound
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Function Filter Topology
open scoped Classical
variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}
section
public def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b
public def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c
public def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
end
lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩
variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]
include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])
include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1
include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]
include splitter dself dsymm
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Function
@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl
@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero
lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]
lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]
lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]
lemma expBot_injective : Injective expBot := expBot_strictMono.injective
variable {x y : WithBot ℝ}
@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt
@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]
@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]
variable {a b : ℝ}
@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := if_neg ha
@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]
@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp
lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]
lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]
lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab
lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]
lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]
@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl
@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]
@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]
lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]
lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)
lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha
lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}
lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := if_pos rfl
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, if_neg hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)
@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, if_neg h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp
@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))
lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]
lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h
variable {K : I → Type*} [∀ i, Fintype (K i)]
lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _
lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)
private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot
 lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous
 lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]
lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) :=
      continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [if_neg hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]
lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => if_neg (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl
lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩
lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩
lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute ===
section
section
namespace OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory Real Set
section
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring
end
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
public abbrev μ := stdGaussian Plane
lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))
lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]
lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp
variable {s : Finset Plane}
public def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0
lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dif_pos h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]
lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]
lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dif_pos (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dif_pos hs]
lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx
lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih
lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]
lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq
  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]
lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b
lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall
public structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start
public def orth (z : Plane) : Plane := !₂[-(z 1), z 0]
lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring
lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)
namespace Frame
variable (k : Frame s)
public def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b
public def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]
lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩
lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind
lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dif_pos hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)
  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
public structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b
public inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)
namespace Frame
variable (k : Frame s)
public def stage (t : ℝ) := insert (k.x t) s
lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)
    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)
end Frame
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)
lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  apply Layout.ext; intro b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h _ e => by rw [h e.symm]; exact L.refl _ _⟩
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)
private lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])
lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e
private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
section general
variable [DecidableEq S]
lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩
lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    apply Layout.ext; intro _ _ _; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..
lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..
lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)
end general
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}
public def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card
@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]
@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]
@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]
theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
end Signs
open scoped BigOperators
public abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}
theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]
variable (K : Type*) [CommRing K] {Q b : ℕ}
public def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0
public def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0
private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp
private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  have h1 := contract_create_entry (b := b + 1) K i j R S
  have h2 := create_contract_entry (b := b) K i j R S
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]
lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)
open Real in
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
variable {A Y R K : Type} [Field K] [Fintype A]
section
public def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)
public def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)
end
variable (v : AbsoluteValue K ℝ)
lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]
lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · have ha := congrFun (congrFun (anticommutator (b := b) (K := K) (e i) (e i)) t) s
      rw [Matrix.add_apply] at ha
      refine (congrArg (T (i, y) * ·) ha).trans ?_
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      have ha := congrFun (congrFun (anticommutator (b := b) (K := K) (e i) (e j)) t) s
      rw [Matrix.add_apply] at ha
      refine (congrArg (T (j, y) * ·) ha).trans ?_
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}
lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]
variable {X : Type} [Finite X]
lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)
lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]
variable [DecidableEq S]
include p in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a
lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      apply Layout.ext; intro _ _ _; exact and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]
variable {a b : S} {c : ℝ}
lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]
variable {M : Type}
open Function
public noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)
public def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)
variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}
omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..
lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]
lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]
lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩
theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint
variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)
theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => if_pos hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)
theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩
lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]
theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this
theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ABC.Cost.StackBoundProof ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {K α D V δ R C E : Type} [Field K] (P : PlanePrice (trivAV K))
  (A L M T : Plane)
private lemma val_wire_dist (A T : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire A T X) (wire X K) = ↑(dist A T * Real.log (Nat.card X)) := by
  rw [P.val_wire, Flat.Cap.width_pair]
private lemma upper [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Finite R] [Nonempty R]
    (z : Shape α D V δ R → K) (mask : D → α) (hc : Copied z mask) :
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) := by
  unfold benchmark fee
  rw [WithBot.coe_add, WithBot.coe_add, WithBot.coe_add,
    ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P,
    ← P.val_tmul, ← P.val_tmul, ← P.val_tmul]
  let := Fintype.ofFinite (D × δ × R)
  refine P.val_le_of_pull_contract (.atom M (D × δ × R))
    (fun (((a, x, _, b), i), y, c, j) => ((((a, mask x), (x, y)), (c, b)), (j, i)))
    (fun (((_, _, v, _), _), y, c, j) => z ((mask y, y, v, c), j))
    ?_ (Layout.At.pure (s := M) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s p q ⟨⟨⟨ha, hx, -, hb⟩, hi⟩, hs⟩
    exact ⟨⟨⟨⟨ha, fun h => congrArg mask (hx h)⟩,
        hx, fun h => congrArg Prod.fst (hs h)⟩,
        (fun h => congrArg (fun a : D × δ × R => a.2.1) (hs h)), hb⟩,
        (fun h => congrArg (fun a : D × δ × R => a.2.2) (hs h)), hi⟩
  · intro p q hpq
    change z ((mask p.2.1, p.2.1, p.1.1.2.2.1, p.2.2.1), p.2.2.2)
      = z ((mask q.2.1, q.2.1, q.1.1.2.2.1, q.2.2.1), q.2.2.2)
    rw [hpq.1.1.2.2.1 rfl, hpq.2 rfl]
  · rintro ⟨⟨a, x, v, b⟩, i⟩
    rw [Finset.sum_eq_single (x, b, i)]
    · by_cases h : a = mask x
      · simp [wire, h]
      · simp [wire, h]
        exact not_not.mp fun hz => h (hc _ _ _ _ _ hz)
    · rintro ⟨y, c, j⟩ - h
      simp only [ne_eq, Prod.mk.injEq, not_and] at h
      by_cases hxy : y = x
      · by_cases hbc : c = b
        · simp [wire, h hxy hbc]
        · simp [wire, hbc]
      · simp [wire, Ne.symm hxy]
    · simp
private abbrev carrierLayout {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))
private def carrier (mask : D → α) (out : E → δ) (e : Matrix E D K)
    (x : α × D × E × δ) : K :=
  if x.1 = mask x.2.1 ∧ x.2.2.2 = out x.2.2.1 then e x.2.2.1 x.2.1 else 0
private lemma extract [Finite α] [Finite D] [Finite V] [Finite δ]
    [Fintype R] [Fintype E] [Finite C] [Nonempty C]
    {z : Shape α D V δ R → K} {mask : D → α} {out : E → δ}
    {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
    (h : Block z mask out e p idx) :
    P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist M T * Real.log (Nat.card C)) ≤
    P.val (layout A L M T α D V δ R) z := by
  rw [← val_wire_dist P, ← P.val_tmul]
  obtain ⟨q, hq⟩ := h.full_probe
  refine P.val_le_of_pull_contract (.atom T R)
    (fun (((a, x, y, b), c, _), i) => ((a, x, idx y c, b), i))
    (fun ((_, _, c'), i) => q c' i)
    ?_ (Layout.At.pure (s := T) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s u v ⟨⟨⟨ha, hx, hy, hb⟩, hc, -⟩, hi⟩
    exact ⟨⟨ha, hx, (fun hs => congrArg₂ idx (hy hs) (hc hs)), hb⟩, hi⟩
  · intro u v huv
    exact congrArg₂ q (huv.1.2.2 rfl) (huv.2 rfl)
  · rintro ⟨⟨a, x, y, b⟩, c, c'⟩
    simp only [tmul_apply, carrier, wire, h.entry]
    split
    · rw [eq_comm (a := c), ← Matrix.one_apply, ← hq, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
private lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
    (mask : D → α) (out : E → δ) (e : Matrix E D K)
    {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (eqi : D ≃ α × I) (eqj : E ≃ δ × J)
    (hi : ∀ x, (eqi x).1 = mask x) (hj : ∀ y, (eqj y).1 = out y) :
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) ≤
      P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist A L * Real.log (Nat.card I)) +
      ↑(dist M T * Real.log (Nat.card J)) := by
  rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
    (fun ((x, y), u, v) =>
     (((mask x, u, v, out y), (eqi x).2, (eqi u).2), (eqj v).2, (eqj y).2))
    (fun _ => 1)
    ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_
  · rintro s z z' ⟨⟨hx, hy⟩, hu, hv⟩
    exact ⟨⟨⟨(fun h => congrArg mask (hx h)), hu, hv, (fun h => congrArg out (hy h))⟩,
      (fun h => congrArg (fun u => (eqi u).2) (hx h)),
      (fun h => congrArg (fun u => (eqi u).2) (hu h))⟩,
      (fun h => congrArg (fun v => (eqj v).2) (hv h)),
      (fun h => congrArg (fun v => (eqj v).2) (hy h))⟩
  · rintro ⟨x, y⟩
    rw [Finset.sum_eq_single (x, y)]
    · simp [carrier, wire]
    · rintro ⟨u, v⟩ - h
      simp only [tmul_apply, carrier, wire, ← hi, ← hj, mul_one]
      split
      · rename_i h₀
        split
        · rename_i h₁
          split
          · rename_i h₂
            exact (h (Prod.ext
              (eqi.injective (Prod.ext h₀.1 h₁)).symm
              (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
          · rw [mul_zero]
        · rw [mul_zero, zero_mul]
      · rw [zero_mul, zero_mul]
    · simp
private lemma val_inj [Finite D] [Nonempty D] [Fintype E]
    {e : Matrix E D K} (he : HasLeftInv e) :
    ↑(dist A T * Real.log (Nat.card D)) ≤
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) := by
  obtain ⟨q, hq⟩ := he
  rw [← val_wire_dist P]
  refine P.val_le_of_pull_contract (.atom T E)
    (fun ((x, _), i) => (x, i))
    (fun ((_, y), i) => q y i)
    (fun _ _ _ h => ⟨h.1.1, h.2⟩)
    (Layout.At.pure (s := T) (fun _ _ h => congrArg₂ q (h.1.2 rfl) (h.2 rfl)))
    (fun _ => trivAV_le_one _) ?_
  rintro ⟨x, y⟩
  simp only [wire]
  rw [eq_comm (a := x), ← Matrix.one_apply, ← hq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..
private lemma flat [Finite α] [Nonempty α] [Finite D] [Nonempty D]
    [Fintype E] [Finite δ] [Nonempty δ]
    (path : dist A T = dist A L + dist L M + dist M T)
    {mask : D → α} {out : E → δ} {e : Matrix E D K}
    (hmask : Balanced mask) (hout : Balanced out)
    (hcard : Nat.card D = Nat.card E) (he : HasLeftInv e) :
    ↑(fee A L M T α D δ) ≤
    P.val (carrierLayout A L M T α D E δ) (carrier mask out e) := by
  obtain ⟨I, _, _, eqi, hi⟩ := hmask
  obtain ⟨J, _, _, eqj, hj⟩ := hout
  let := Fintype.ofFinite D
  have h := (val_inj P A T he).trans
    (retrieve P A L M T mask out e eqi eqj hi hj)
  suffices hlog : fee A L M T α D δ + dist A L * Real.log (Nat.card I) +
      dist M T * Real.log (Nat.card J) = dist A T * Real.log (Nat.card D) by
    rw [← hlog, WithBot.coe_add, WithBot.coe_add] at h
    simpa only [WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)] using h
  unfold fee
  rw [path, add_mul, add_mul]
  have li : Real.log (Nat.card D) = Real.log (Nat.card α) + Real.log (Nat.card I) := by
    rw [Nat.card_congr eqi, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  have lj : Real.log (Nat.card D) = Real.log (Nat.card δ) + Real.log (Nat.card J) := by
    rw [hcard, Nat.card_congr eqj, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  linear_combination -dist A L * li - dist M T * lj
private lemma convex
    [Finite α] [Finite D] [Finite E] [Finite δ]
    {A L M T L' M' L₀ M₀ : Plane} (hm : Mirror A L M T L' M' L₀ M₀)
    (W : α × D × E × δ → K) :
    P.real (carrierLayout A L₀ M₀ T α D E δ) W ≤
    (1 / 2) * P.real (carrierLayout A L M T α D E δ) W +
    (1 / 2) * P.real (carrierLayout A L' M' T α D E δ) W := by
  have h := (P.convexOn_real (carrierLayout (0 : Fin 4) 1 2 3 α D E δ) W).2
    (Set.mem_univ ![A, L, M, T]) (Set.mem_univ ![A, L', M', T])
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hid (x : Plane) : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
    rw [← add_smul]; norm_num
  simpa [-one_div, carrierLayout, Layout.map_prod, Layout.map_atom, hid, hm.l_mid, hm.m_mid]
    using h
theorem stackBound : Spec := by
  intro K α D V δ R _ _ _ _ _ _ _ _ _ _ P A L M T z mask hc
  refine ⟨upper P A L M T z mask hc, ?_⟩
  intro E C _ _ _ out e p idx L' M' L₀ M₀ hm hb
  have flat0 := flat P A L₀ M₀ T hm.path hb.bal_in hb.bal_out hb.card_eq hb.full_transport
  have hne : carrier mask out e ≠ 0 := by
    intro h
    rw [h, P.val_zero] at flat0
    exact WithBot.coe_ne_bot (bot_unique flat0)
  rw [P.val_eq_real _ hne, WithBot.coe_le_coe] at flat0
  have reflUpper := (extract P A L' M' T hb).trans (upper P A L' M' T z mask hc)
  have heq : benchmark A L' M' T α D δ R = benchmark A L M T α D δ R := by
    rw [benchmark, fee, hm.al, hm.lm, hm.mt]; rfl
  rw [P.val_eq_real _ hne, ← WithBot.coe_add, WithBot.coe_le_coe, heq, hm.mt] at reflUpper
  refine le_trans ?_ (extract P A L M T hb)
  rw [P.val_eq_real _ hne, ← WithBot.coe_add, WithBot.coe_le_coe]
  unfold benchmark at *
  linarith only [flat0, convex P hm (carrier mask out e), reflUpper]
end OAI.NumberTheory.ABC.Cost.StackBound
end

-- === MOD: OAI.NumberTheory.ABC.Cost.DataBasic ===
section
section
namespace OAI.NumberTheory.ABC.Cost.Data
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
namespace Residue
variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)
lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _
lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h
end Residue
variable (d : Data K σ)
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])
end OAI.NumberTheory.ABC.Cost.Data
end

-- === MOD: OAI.NumberTheory.ABC.Cost.StackBoundApply ===
section
noncomputable section
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox
namespace OAI.NumberTheory.ABC.Cost.StackBound
lemma mirror (s : Scene) :
    Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring
lemma loss {S : ℝ} (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : Scene) (hs : s = Scene.ofScale S hS1)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * S ^ 200)
    (hd : Real.log (Nat.card δ) ≤ n * (S ^ 20 * S ^ 200))
    (hl : l ≤ n) :
    2 * (fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
      dist s.M s.T * l) ≤ 3 * n * S ^ 120 := by
  have ht : s.t = 1 / S ^ 40 := hs ▸ rfl
  have hg : s.g = S ^ 20 := hs ▸ rfl
  have hscale : s.t ^ 2 * (n * S ^ 200) = n * S ^ 120 := by rw [ht]; field_simp
  have hpos : 0 ≤ n * S ^ 200 := mul_nonneg hn (pow_nonneg (zero_le_one.trans hS1) _)
  have hin : (dist s.A s.L - 1) * Real.log (Nat.card α) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.A s.L - 1) * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_left ha s.al.1
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.al.2 hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hout : (dist s.M s.T - s.g) * Real.log (Nat.card δ) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.M s.T - s.g) * (n * (S ^ 20 * S ^ 200)) :=
        mul_le_mul_of_nonneg_left hd s.mt.1
      _ = (dist s.M s.T - s.g) * s.g * (n * S ^ 200) := by rw [hg]; ring
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.mt' hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hdist : dist s.M s.T ≤ S ^ 120 / 2 := by
    have haux : dist s.M s.T - s.g ≤ 1 := by
      calc
        _ ≤ (dist s.M s.T - s.g) * s.g := le_mul_of_one_le_right s.mt.1 s.gone
        _ ≤ s.t ^ 2 / 2 := s.mt'
        _ ≤ 1 := by nlinarith only [s.th.1, s.th.2]
    rw [hg] at haux
    calc
      _ ≤ S ^ 20 + 1 := sub_le_iff_le_add'.mp haux
      _ ≤ S ^ 21 / 2 := by
        linarith only [one_le_pow₀ (n := 20) hS1,
          mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith only [hS])
            (show 0 ≤ S ^ 20 by positivity)]
      _ ≤ S ^ 120 / 2 := by gcongr; norm_num
  rw [fee, fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]
lemma balanced_pi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩
lemma log_card {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (Int.castRingHom K)
lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((Int.castRingHom K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr <| d.det_ne i j
omit [NumberField K] in
lemma drop_dec {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim
lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp
lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim
lemma bench_eq (d : Data K σ) :
    benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P := by
  simp only [benchmark, fee, Data.P, Nat.card_eq_fintype_card]
lemma fee_loss (d : Data K σ) :
    let g A L M T := fee A L M T d.MinusN d.DN d.PlusN
    let s := σ.scene
    2 * (g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
      dist s.M s.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
      3 * σ.n * σ.S ^ 120 := by
  have hS1 : 1 ≤ σ.S := le_trans (by norm_num) σ.hS
  apply loss σ.hS hS1 σ.scene rfl
  · positivity
  · exact log_card d.size_minus
  · exact log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect
lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  rw [bench_eq d] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d) _) lo, up⟩
end OAI.NumberTheory.ABC.Cost.StackBound
namespace OAI.NumberTheory.ABC.Cost
theorem boundSpec : BoundSpec := by
  intro K _ _ σ d H dec
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply StackBound.inRange d H (d.old j) i l
    rw [Data.old, if_pos (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply StackBound.inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, if_pos ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.UniformBounds ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost.StackBound hiding transport transport_inv block copied inRange
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)
private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((algebraMap (𝓞 K) K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  have inj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  exact (map_ne_zero_iff _ inj).mpr (d.det_ne i j)
private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp
private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim
private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  have value :
      benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P :=
    bench_eq d.skeleton
  rw [value] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d.skeleton) _) lo, up⟩
theorem inRange_both (d : Data K σ) (H : ColdPrice K) (dec : d.Decodable) :
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i) := by
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply inRange d H (d.old j) i l
    rw [Data.old, if_pos (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, if_pos ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Tail ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.MatrixApprox (piKronecker)
variable {I D b V A C F : Type} [Field F] {n : ℕ}
public def tail (β : ℝ) (f g : Fin n → Matrix V b F) :
    Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J : Finset (Fin n) with β * n < J.card,
    piKronecker (J.piecewise (f - g) g)
public abbrev TailIdx (n : ℕ) (I D b V : Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)
public def tailTensor (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F) :
    TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.UpperDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
public structure UpperPrice (F : Type) [Field F] where
  Cheap {X : Type} [Finite X] (L : Layout Plane X) (T : X → F) (b : ℝ) : Prop
  mono' {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b b' : ℝ} :
    Cheap L T b → b ≤ b' → Cheap L T b'
  zero {X : Type} [Finite X] (L : Layout Plane X) (b : ℝ) :
    Cheap L 0 b
  tmul' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b c : ℝ} :
    Cheap L T b → Cheap M U c → Cheap (L.prod M) (tmul T U) (b+c)
  res' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b : ℝ} :
    Cheap L T b → L.Res T M U → Cheap M U b
  sum {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} {T : I → X → F}
      {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {b : ℝ} :
    (∀ i, Cheap L (T i) b) →
      Cheap L (∑ i, T i) (b + Flat.width s * Real.log (Fintype.card I))
  tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
      {L : ∀ i, Layout Plane (X i)} {T : ∀ i, X i → F} {b : I → ℝ} :
    (∀ i, Cheap (L i) (T i) (b i)) → Cheap (Layout.pi L) (tpi T) (∑ i, b i)
  wire (a b : Plane) (X : Type) [Finite X] :
    Cheap (Layout.wire a b X) (wire X F) (dist a b * Real.log (Nat.card X))
namespace UpperPrice
variable {F : Type} [Field F] (R : UpperPrice F)
public def HasMid (w : ℝ) (n : ℕ) : Prop :=
  ∀ {X I : Type} [Finite X] {L : Layout I X} {a b : I → Plane} {T : X → F} {u v : ℝ},
    R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
    ∀ {s : Finset Plane}, s.Nonempty → (L.map b).supp ⊆ s →
    Flat.width s ≤ w → Nat.card X ≤ n →
    R.Cheap (L.map ((2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b)) T
      ((u + v + Flat.width s * Real.log 2)/2)
open NumberField
public structure Recovers (w : ℝ) (n : ℕ) {K : Type} [Field K] [NumberField K]
    (H : ColdPrice K) (red : 𝓞 K →+* F)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) : Prop where
  mid : R.HasMid w n
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M (algebraMap _ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ}
    (h : R.Cheap (L.prod (Layout.wire a b Y))
      (tmul (red ∘ T) (OAI.NumberTheory.Transcendence.Tensor.wire Y F)) c)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (ha : a ∈ s) (hb : b ∈ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X * (Nat.card Y)^2 ≤ n) :
    H.val L (algebraMap _ K ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ)
      ≤ ↑(c + Flat.width s * Real.log 2 + 1)
end UpperPrice
open NumberField Filter
public def Recovery {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ R : UpperPrice (ZMod p), R.Recovers w (p^D) H red L T
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailSpec ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)
public def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Tape ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker
variable {K L X Y : Type}
public def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
public def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)
public def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
public def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
public structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K
namespace Tape
variable (t : Tape K)
public def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩
public abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl
variable [Ring K]
public def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
public def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F
public def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
public def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K
public def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)
variable [Ring K] [Ring L] (f : K →+* L)
theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]
theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _
theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]
theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]
namespace Tape
variable (t : Tape K)
theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl
theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]
theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Chain ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem perm_mat (e : n ≃ m) : (perm K e).mat = basisMap K e := rfl
@[simp] theorem perm_inv (e : n ≃ m) : (perm K e).inv = basisMap K e.symm := rfl
variable (K m) in
public def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem map_mat (σ : F) : (G.map σ).mat = G.mat.map σ := rfl
@[simp] theorem map_inv (σ : F) : (G.map σ).inv = G.inv.map σ := rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
public def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem kronecker_mat (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).mat = G.mat ⊗ₖ H.mat := rfl
@[simp] theorem kronecker_inv (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).inv = G.inv ⊗ₖ H.inv := rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem transpose_mat (G : Coord m n K) : G.transpose.mat = G.matᵀ := rfl
@[simp] theorem transpose_inv (G : Coord m n K) : G.transpose.inv = G.invᵀ := rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem ofUnits_mat [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).mat = U := rfl
@[simp] theorem ofUnits_inv [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).inv = (↑U⁻¹) := rfl
public def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal_mat (G : ι → Coord m n K) : (blockDiagonal G).mat = Matrix.blockDiagonal (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal_inv (G : ι → Coord m n K) : (blockDiagonal G).inv = Matrix.blockDiagonal (fun i => (G i).inv) := rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
public def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal'_mat (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).mat = Matrix.blockDiagonal' (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal'_inv (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).inv = Matrix.blockDiagonal' (fun i => (G i).inv) := rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem diagonal_mat [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).mat = Matrix.diagonal f := rfl
@[simp] theorem diagonal_inv [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).inv = Matrix.diagonal fun i => (f i)⁻¹ := rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem reindex_mat (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).mat = Matrix.reindex e f G.mat := rfl
@[simp] theorem reindex_inv (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).inv = Matrix.reindex f e G.inv := rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.KroneckerRank ===
section
section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
public def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem piKronecker_mat (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).mat = MatrixApprox.piKronecker (fun i => (G i).mat) := rfl
@[simp] theorem piKronecker_inv (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).inv = MatrixApprox.piKronecker (fun i => (G i).inv) := rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailStackRank ===
section
namespace OAI.NumberTheory.ABC.Cost
open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp)
variable {I X Y F : Type} [Field F] {n : ℕ}
private theorem vcat_sum {K : Type} (s : Finset K) (A : I → K → Matrix Y X F) :
    vcat (fun i => ∑ k ∈ s, A i k) = ∑ k ∈ s, vcat (fun i => A i k) := by
  ext
  simp only [vcat, Matrix.of_apply, Matrix.sum_apply]
variable [Fintype X]
private theorem rank_sum_sets {s : Finset (Finset (Fin n))}
    {A : Finset (Fin n) → Matrix Y X F} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ K ∈ s, LowRank r (A K)) :
    LowRank (2 ^ n * r) (∑ K ∈ s, A K) := by
  apply (LowRank.finset_sum (r := fun _ => r) h).mono
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  exact_mod_cast (show s.card ≤ 2 ^ n from by simpa using s.card_le_univ)
variable [Fintype Y]
private theorem rank_vcat [Fintype I] {A : I → Matrix Y X F} {r : ℝ}
    (h : ∀ i, LowRank r (A i)) :
    LowRank (Fintype.card I * r) (vcat A) := by
  classical
  let D : Matrix (X × I) X F := .of fun p x => if p.1 = x then 1 else 0
  have hv : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨i, y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [hv]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id
private theorem rank_prod {r d : ℝ} (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (A j)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n) (piKronecker A) := by
  have ha (j : Fin n) :
      LowRank ((if j ∈ J then exp d else 1) * Fintype.card X) (A j) := by
    split
    · exact h j ‹_›
    · rw [one_mul]; exact LowRank.width _
  apply (LowRank.piKronecker ha).mono
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hJ hd)) (by positivity)
variable [Fintype I] {r d d' : ℝ}
private theorem rank_vcat_prod (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : I → Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => A i j))) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (A i))) := by
  have eqn : vcat (fun i => piKronecker (A i)) =
      (piKronecker (fun j => vcat (fun i => A i j))).submatrix (fun p j => (p.1, p.2 j)) id :=
    rfl
  rw [eqn]
  exact (rank_prod hd hJ h).submatrix _ _
private theorem rank_piece (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (C T : I → Fin n → Matrix Y X F)
    (hC : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)))
    (hT : ∀ i j, LowRank (exp d' * Fintype.card X) (T i j)) (K : Finset (Fin n)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (K.piecewise (T i) (C i)))) := by
  by_cases hK : r ≤ K.card
  ·
    have each (i : I) : LowRank (exp (r * d') * (Fintype.card X : ℝ) ^ n)
        (piKronecker (K.piecewise (T i) (C i))) := by
      apply rank_prod hd' hK
      intro j hj
      simpa [hj] using hT i j
    apply (rank_vcat each).mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (by positivity)
  ·
    have large : r ≤ (J \ K).card := by
      have : (J.card : ℝ) ≤ (J \ K).card + (K.card : ℝ) := by
        exact_mod_cast (J.card_sdiff_add_card_inter K).symm.le.trans
          (Nat.add_le_add (le_refl _) (card_le_card inter_subset_right))
      linarith only [hJ, this, hK]
    apply rank_vcat_prod hd large
    intro j hj
    simpa [(mem_sdiff.mp hj).2] using hC j (mem_sdiff.mp hj).1
private theorem rank_outer (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (Δ G : I → Fin n → Matrix Y X F)
    (hsplit : ∀ j, ∃ E E' : I → Matrix Y X F, (∀ i, Δ i j = E i + E' i) ∧
      LowRank (exp d * Fintype.card X) (vcat E) ∧
      ∀ i, LowRank (exp d' * Fintype.card X) (E' i)) :
    LowRank (2 ^ n * (exp (r * d) * (Fintype.card X : ℝ) ^ n))
      (vcat (fun i => piKronecker (J.piecewise (Δ i) (G i)))) := by
  choose E E' hΔ hE hE' using hsplit
  let C i := J.piecewise (fun j => E j i) (G i)
  let T i := J.piecewise (fun j => E' j i) 0
  have hC (j) (hj : j ∈ J) :
      LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)) := by
    simpa [C, hj] using hE j
  have hT (i j) : LowRank (exp d' * Fintype.card X) (T i j) := by
    by_cases hj : j ∈ J
    · simpa [T, hj] using hE' j i
    · simp only [T, piecewise_eq_of_notMem J _ _ hj, Pi.zero_apply]
      exact LowRank.zero.mono (by positivity)
  have eqn (i) : piKronecker (J.piecewise (Δ i) (G i)) =
      ∑ K : Finset (Fin n), piKronecker (K.piecewise (T i) (C i)) := by
    have : J.piecewise (Δ i) (G i) = T i + C i := by
      funext j
      by_cases hj : j ∈ J <;> simp [hj, C, T, hΔ, add_comm]
    rw [this]
    exact piKroneckerMulti.map_add_univ (T i) (C i)
  rw [funext eqn, vcat_sum]
  exact rank_sum_sets (by positivity)
    (fun K _ => rank_piece hd hd' hcost hJ C T hC hT K)
theorem HasSplit.rank_stack_tail {β lam κ B : ℝ} (P Q : I → Fin n → Matrix Y X F)
    (hsplit : HasSplit lam κ B (fun i j => P i j - Q i j))
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : Fintype.card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => tail β (P i) (Q i))) := by
  unfold tail
  rw [vcat_sum]
  refine (rank_sum_sets ?_ (fun J hj =>
    rank_outer hd hd' hcost (hr.trans (mem_filter.mp hj).2.le)
      (fun i => P i - Q i) Q hsplit)).mono ?_
  · positivity
  · rw [← mul_assoc, ← mul_assoc, Real.exp_add]
    have h2 : (2 : ℝ)^n ≤ exp n := by
      simpa [← Real.exp_nat_mul] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (by linarith only [Real.add_one_le_exp 1] : (2 : ℝ) ≤ exp 1) n)
    rw [two_mul (n : ℝ), Real.exp_add]
    gcongr
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailCuts ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
section
variable {A L M T F : Type}
public def hcut (Z : A × L × M × T → F) : Matrix (M × T) (A × L) F :=
  Matrix.of fun mt al => Z (al.1, al.2, mt.1, mt.2)
public def vcut (Z : A × L × M × T → F) : Matrix (L × M) (A × T) F :=
  Matrix.of fun lm at' => Z (at'.1, lm.1, lm.2, at'.2)
end
open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)
variable {I D b V A C F : Type} [Field F] {n : ℕ}
variable (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V]
theorem rank_hcut_tail {lam κ B r : ℝ}
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B)))
    (hsplit : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (card (D × b) : ℝ) ^ n)
      (hcut (tailTensor β m l R f g)) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hsplit
  have stack := hsplit.rank_stack_tail P Q hd hd' hr hcost
  have eqn : hcut (tailTensor β m l R f g) =
      (vcat (fun i => tail β (P i) (Q i))).submatrix
        (fun ((i, y), v) => (i, fun j => (y j, v j)))
        (fun (a, x) j => (x j, a j)) := by
    ext ⟨⟨i, y⟩, v⟩ ⟨a, x⟩
    simp only [hcut, tailTensor, Matrix.of_apply, Matrix.submatrix_apply, vcat, tail,
      Matrix.sum_apply, Finset.mul_sum, piKronecker_apply, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl (fun J _ => Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [eqn]
  exact stack.submatrix _ _
private theorem rank_of_rows {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    {Z : Matrix S T F} (r : S → F) (s : S → U) (Y : Matrix U T F)
    (h : ∀ x y, Z x y = r x * Y (s x) y) : LowRank (card U) Z := by
  classical
  have : Z = Matrix.diagonal r * Y.submatrix s id := by
    ext x y
    simpa using h x y
  rw [this]
  exact ((LowRank.height Y).submatrix s id).mul_left _
theorem rank_vcut_tail [Fintype A] [Fintype C] :
    LowRank (card (I × (Fin n → A) × (Fin n → C)))
      (vcut (tailTensor β m l R f g)) :=
  rank_of_rows
    (fun (x, i, y) => ∏ j, R i j (y j) (x j))
    (fun (x, i, y) => (i, m ∘ x, l ∘ y))
    (.of fun (i, α, δ) (a, v) => tail β (f ∘ α) (fun j => g i j (δ j)) v a)
    (fun _ _ => rfl)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.UpperBasic ===
section
section
namespace OAI.NumberTheory.ABC.Cost.UpperPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {F X Y : Type} [Field F]
variable {R : UpperPrice F}
variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T T' : X → F} {U : Y → F} {b c : ℝ}
namespace Cheap
section
variable [Finite X] [Finite Y] (h : R.Cheap L T b)
include h
theorem mono (bc : b ≤ c) : R.Cheap L T c :=
  R.mono' h bc
theorem res (hr : L.Res T M U) : R.Cheap M U b :=
  R.res' h hr
theorem tmul (h' : R.Cheap M U c) :
    R.Cheap (L.prod M) (tmul T U) (b+c) :=
  R.tmul' h h'
theorem tpow (n : ℕ) :
    R.Cheap (L.pow n) (tpow T n) (n*b) := by
  simpa using R.tpi (fun (_ : Fin n) => h)
theorem congr {L' : Layout Plane X}
    (hL : L = L') (hT : ∀ x, T x = T' x) (hb : b = c) :
    R.Cheap L' T' c :=
  hL ▸ funext hT ▸ hb ▸ h
theorem neg : R.Cheap L (-T) b := by
  apply h.res
  change L.Res T L (fun x => -T x)
  simpa using Layout.res_mul T (L.pure_const (-1))
theorem pull {f : Y → X} (hf : M.Local L f) :
    R.Cheap M (fun y => T (f y)) b :=
  h.res (Layout.res_pull T hf)
theorem of_pull (f : Y → X) (hf : M.Local L f) (he : ∀ y, U y = T (f y)) :
    R.Cheap M U b :=
  funext he ▸ h.pull hf
theorem of_pull_mul (f : Y → X) (g : Y → F)
    (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_mul T hf hg)
theorem of_pull_contract {Z : Type} [Fintype Z] (N : Layout Plane Z)
    (f : Y × Z → X) (g : Y × Z → F)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_contract T hf hg)
variable {s : Finset Plane}
theorem add (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T + T') (max b c + Flat.width s * Real.log 2) := by
  have hi : ∀ i, R.Cheap L (![T,T'] i) (max b c) := by
    intro i
    fin_cases i
    · exact h.mono (le_max_left ..)
    · exact h'.mono (le_max_right ..)
  simpa [Fin.sum_univ_two] using R.sum hs hL hi
theorem sub (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T - T') (max b c + Flat.width s * Real.log 2) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hs hL
end
theorem of_kernel [Fintype X] [Finite Y] (h : R.Cheap L T b)
    (f : X × Y → F) (hf : (L.prod M).Pure f)
    (he : ∀ y, U y = ∑ x, T x * f (x,y)) :
    R.Cheap M U b :=
  h.res ((L.res_iff M _ _).mpr ⟨f, hf, he⟩)
end Cheap
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
theorem Recovers.upper [Finite X] [Finite Y]
    {w n} {K : Type} [Field K] [NumberField K] {H : ColdPrice K} {red : 𝓞 K →+* F}
    {T : X → 𝓞 K} (h : R.Recovers w n H red L T) (M : Layout Plane Y) (U : Y → 𝓞 K) :
    R.Cheap M (red ∘ U) (H.real M (algebraMap _ K ∘ U)) :=
  h.reduce (H.val_le_real ..)
end OAI.NumberTheory.ABC.Cost.UpperPrice
end

-- === MOD: OAI.NumberTheory.ABC.Cost.UpperCold ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {F : Type} [Field F]
theorem price_val_wire {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X F) =
      ↑(dist a b * Real.log (Nat.card X)) := by
  classical
  rw [P.val_wire, Flat.Cap.width_pair]
theorem price_val_wire_le {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X F) ≤
      ↑(dist a b * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [show wire X F = 0 from Subsingleton.elim .., P.val_zero]
    exact bot_le
  · exact (price_val_wire ..).le
public def UpperPrice.ofCold (H : ColdPrice F) : UpperPrice F where
  Cheap L T b := H.val L T ≤ ↑b
  mono' h hb := h.trans (WithBot.coe_le_coe.mpr hb)
  zero L b := by rw [H.val_zero]; exact bot_le
  tmul' h h' := by
    rw [H.val_tmul, WithBot.coe_add]
    exact add_le_add h h'
  res' h hr := (H.val_le_of_res hr).trans h
  sum hs hL _ h := by
    rw [WithBot.coe_add]
    exact H.val_sum_le hs hL h
  tpi h := by
    rw [H.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum fun i _ => h i
  wire := price_val_wire_le H.toPrice
theorem UpperPrice.ofCold_cheap (H : ColdPrice F)
    {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b : ℝ} :
    (UpperPrice.ofCold H).Cheap L T b ↔ H.val L T ≤ ↑b := Iff.rfl
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.UpperMatrix ===
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence Tensor
variable {F X Y X' Y' : Type} [Field F] [Fintype X] [Fintype Y]
theorem res_matrix {S : Type} (a b : S)
    (A : Matrix X Y F) (B : Matrix X' Y' F)
    (L : Matrix X' X F) (M : Matrix Y Y' F) (h : L * A * M = B) :
    ((Layout.atom a X).prod (Layout.atom b Y)).Res (fun p => A p.1 p.2)
      ((Layout.atom a X').prod (Layout.atom b Y')) (fun p => B p.1 p.2) := by
  subst B
  rw [Layout.res_iff]
  refine ⟨fun p => L p.2.1 p.1.1 * M p.1.2 p.2.2, Layout.Pure.mul ?_ ?_, ?_⟩
  · refine Layout.At.pure (s := a) ?_
    intro p q h
    dsimp only
    rw [h.1.1 rfl, h.2.1 rfl]
  · refine Layout.At.pure (s := b) ?_
    intro p q h
    dsimp only
    rw [h.1.2 rfl, h.2.2 rfl]
  · intro p
    rw [Matrix.mul_assoc, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))
private theorem one_wire (n : ℕ) :
    (fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) F) p.1 p.2)
      = wire _ F := by
  ext p
  rw [Matrix.one_apply, wire]
  split_ifs <;> rfl
theorem UpperPrice.matrix (R : UpperPrice F) (a b : Plane) (T : Matrix X Y F) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * Real.log T.rank) := by
  obtain ⟨L,M,he⟩ := MatrixApprox.factor_rank T
  have h := R.wire a b (Fin T.rank)
  rw [← one_wire, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.res (res_matrix a b 1 T L M (by rw [Matrix.mul_one, he]))
omit [Fintype X] in
theorem eq_zero_of_rank_eq_zero {T : Matrix X Y F} (h : T.rank = 0) : T = 0 := by
  exact MatrixApprox.LowRank.eq_zero (by simp [MatrixApprox.LowRank, h])
theorem UpperPrice.matrix_of_rank_le (R : UpperPrice F) (a b : Plane)
    {T : Matrix X Y F} {r : ℝ} (h : T.rank ≤ Real.exp r) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * r) := by
  by_cases hz : T.rank = 0
  · rw [eq_zero_of_rank_eq_zero hz]
    exact R.zero ..
  refine (R.matrix a b T).mono (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h
theorem cold_val_matrix (H : ColdPrice F) (a b : Plane)
    (T : Matrix X Y F) (h : T.rank ≠ 0) :
    H.val ((Layout.atom a X).prod (Layout.atom b Y)) (fun p => T p.1 p.2)
      = ↑(dist a b * Real.log T.rank) := by
  apply le_antisymm ((UpperPrice.ofCold_cheap H).mp ((UpperPrice.ofCold H).matrix a b T))
  obtain ⟨L,M,he⟩ := MatrixApprox.op_to_rank T
  have : NeZero T.rank := ⟨h⟩
  have hle := H.val_le_of_res (res_matrix a b T 1 L M he)
  rw [one_wire] at hle
  have hw := price_val_wire H.toPrice a b (Fin T.rank)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hw
  rw [← hw]
  exact hle
theorem cold_real_matrix (H : ColdPrice F) (a b : Plane) (T : Matrix X Y F) :
    H.real ((Layout.atom a X).prod (Layout.atom b Y)) (fun p => T p.1 p.2)
      = dist a b * Real.log T.rank := by
  by_cases h : T.rank = 0
  · rw [h, Nat.cast_zero, Real.log_zero, mul_zero, eq_zero_of_rank_eq_zero h]
    exact H.real_zero ..
  rw [FlexPrice.real, cold_val_matrix H a b T h]
  rfl
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailRectangle ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.UpperPrice
open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)
variable {A L M T F : Type}
private abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))
private theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]
variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R : UpperPrice F)
include R
private theorem cheap_horizontal (x y : Plane) {Z : A × L × M × T → F} {h : ℝ}
    (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩
private theorem cheap_vertical (x y : Plane) {Z : A × L × M × T → F} {v : ℝ}
    (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩
private theorem cheap_mid (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.L0 s.L s.M s.M0) Z (h + s.t * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, s.t) (1, s.t) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2 * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt 0 0) = 2 * s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by positivity : 0 ≤ 2 * s.t)
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * s.t * v) := by
    simpa only [layout, map_quad, vertical, mul_zero, dy] using
      cheap_vertical R (pt 0 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt]
  rw [width] at middle
  simp only [layout, map_quad, point] at middle
  exact middle.mono (by linarith only)
private theorem move {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, OAI.NumberTheory.Transcendence.Tensor.wire]
theorem cheap_rectangle (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap
      ((Layout.atom s.A A).prod
        ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
      Z (h + s.t * v + log 2 + (log (Fintype.card A) + s.g * log (Fintype.card T))) := by
  have hc := cheap_mid R s ht mid hw hn hh hv
  simpa only [dist_comm s.L0 s.A, s.dist_AL0, s.dist_M0T, one_mul,
    Nat.card_eq_fintype_card] using move R s.A s.T hc
end OAI.NumberTheory.ABC.Cost.UpperPrice
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailResult ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (log exp)
variable (σ : Scale)
public def thresh := σ.beta * σ.n / 2
public def labelCost := 1001 * σ.n * σ.B
public def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)
public def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))
theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  unfold thresh Scale.beta Scale.lam Scale.B
  field_simp
theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa Scale.B
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]
theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]
theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.B Scale.cmask
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]
theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]
variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
public abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus
theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound
theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus
theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)
theorem tailSpec : TailSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Tail ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding Data stack horizontal_rank vertical_rank aspect
open Fintype (card)
open Real (log exp)
variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus
private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => (d.R i j).map r.red) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound
private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus
theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)
theorem tailBound
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180) := by
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusAct ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]
public def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
variable {S X R : Type}
public abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m
public def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)
public def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0
lemma focus_map [CommMonoidWithZero R] {R' : Type} [CommMonoidWithZero R']
    {F : Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f : F) (m : ℕ) (U C : X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
  funext y
  rw [Function.comp_apply, focus, focus]
  split
  · exact congrFun (markedTensor_map ..) _
  · exact map_zero _
lemma FocusIdx.wire_supp {A T : S} {s : Set S} (hA : A ∈ s) (hT : T ∈ s) :
    (Layout.wire A T X).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))
lemma focal_supp {L : Layout S X} {M A T : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hA : A ∈ s) (hT : T ∈ s) :
    (focal L M A T m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Bonus ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
public def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
public def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err
public def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.RestoreDecoder ===
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
namespace OAI.NumberTheory.ABC.Cost.Restore
variable {F : Type} [Field F]
variable {n : ℕ} {B V H d : Type}
private lemma sum_left {I : Type} (s : Finset I) (A : I → Matrix V B F) (P : Matrix H d F) :
    (∑ i ∈ s, A i) ⊗ₖ P = ∑ i ∈ s, A i ⊗ₖ P :=
  map_sum ((kroneckerBilinear (R := F)).flip P) A s
private lemma split_tail (minus plus : Fin n → Matrix V B F) (β : ℝ) :
    piKronecker minus =
    (∑ J : Finset (Fin n) with (J.card : ℝ) ≤ β * n,
      piKronecker (J.piecewise (minus - plus) plus)) + tail β minus plus := by
  rw [add_comm]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin n) => β * n < J.card)
    (fun J => piKronecker (J.piecewise (minus - plus) plus))
  simp only [not_lt] at h
  refine Eq.trans ?_ h.symm
  simpa only [piKroneckerMulti_apply, sub_add_cancel] using
    piKroneckerMulti.map_add_univ (minus - plus) plus
variable [Fintype V] [Fintype H]
public def Robust (β : ℝ)
    (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F) (π : Matrix B V F)
    (plus : Fin n → Matrix V B F) (P Q : Matrix H d F) : Prop :=
  ∀ (g : Fin n → Matrix V B F) (J : Finset (Fin n)), (J.card : ℝ) ≤ β * n →
    (∀ j ∉ J, g j = plus j) →
    D * (piKronecker g ⊗ₖ P) = piKronecker (fun j => π * g j) ⊗ₖ Q
lemma decode_minus [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F} (hm : ∀ j, π * minus j = 1)
    (hp : ∀ j, π * plus j = 1) {P Q : Matrix H d F}
    (rob : Robust β D π plus P Q) :
    D * (piKronecker minus ⊗ₖ P) = (1 ⊗ₖ Q) + D * (tail β minus plus ⊗ₖ P) := by
  have he : ((∅ : Finset (Fin n)).card : ℝ) ≤ β * n := by
    simpa using mul_nonneg hβ (Nat.cast_nonneg n)
  rw [split_tail minus plus β, add_kronecker, Matrix.mul_add, add_left_inj, sum_left,
    Matrix.mul_sum]
  refine (Finset.sum_eq_single_of_mem ∅
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩) ?_).trans ?_
  · intro J hJ hne
    rw [rob _ J (Finset.mem_filter.1 hJ).2
      (fun _ hj => Finset.piecewise_eq_of_notMem _ _ _ hj)]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [piKronecker_eq_zero _ (i := j), zero_kronecker]
    rw [Finset.piecewise_eq_of_mem _ _ _ hj, Pi.sub_apply, Matrix.mul_sub, hm, hp, sub_self]
  · rw [Finset.piecewise_empty, rob _ ∅ he (fun _ _ => rfl), funext hp, piKronecker_one]
variable {β : ℝ} {π : Matrix B V F}
lemma Robust.zero (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)
    (plus : Fin n → Matrix V B F) :
    Robust β D π plus (0 : Matrix H d F) 0 := by
  intro g J _ _
  rw [kronecker_zero, Matrix.mul_zero, kronecker_zero]
lemma restoring_decoder [Fintype B] [Fintype d] [DecidableEq d]
    {I J C : Type} {S : I → J → Matrix H d F} {first : J}
    {g : I → Fin n → C → Matrix V B F}
    (h : Decoder.HasDecode β S first π g)
    (target : I) (δ : Fin n → C) :
    ∃ D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F,
      (∀ i j, Robust β D π (fun k => g i k (δ k)) (S i first - S i j) 0) ∧
      Robust β D π (fun k => g target k (δ k)) (S target first) (S target first) := by
  classical
  obtain ⟨dec, hd⟩ := h target δ
  have hma (A : Matrix ((Fin n → B) × H) ((Fin n → B) × d) F)
      (B' : Matrix ((Fin n → B) × d) ((Fin n → V) × H) F)
      (C : Matrix ((Fin n → V) × H) ((Fin n → B) × d) F) :
      (A * B') * C = A * (B' * C) := by
    ext x y
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  refine ⟨(1 ⊗ₖ S target first) * dec, ?_, ?_⟩
  · intro i j P E hE hP
    exact (hma (1 ⊗ₖ S target first) dec (piKronecker P ⊗ₖ (S i first - S i j))).trans (by
      rw [(hd i P E hE hP).1 j, Matrix.mul_zero, kronecker_zero])
  · intro P E hE hP
    exact (hma (1 ⊗ₖ S target first) dec (piKronecker P ⊗ₖ S target first)).trans (by
      rw [(hd target P E hE hP).2 rfl, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one])
end OAI.NumberTheory.ABC.Cost.Restore
end

namespace OAI.JR
public def _milestoneProp_6 : Prop := ∀ (σ : OAI.NumberTheory.ABC.Scale), 0 < σ.Cstar
end OAI.JR
namespace OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.JR._milestoneProp_6
def H2 : Prop := OAI.JR._milestoneProp_1 → OAI.JR._milestoneProp_2 → OAI.JR._milestoneProp_3 → OAI.JR._milestoneProp_4 → OAI.JR._milestoneProp_5 → OAI.JR._milestoneProp_6 → ∀ ε > (0 : ℝ), Asymptotics.IsBigO Filter.atTop (fun n => ((Erdos208.erdos208.s (n + 1) : ℝ) - (Erdos208.erdos208.s n : ℝ))) (fun n => (Erdos208.erdos208.s n : ℝ) ^ ε)
theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 => h2 hm1 hm2 hm3 hm4 hm5 h1
end OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
