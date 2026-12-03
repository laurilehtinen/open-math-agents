import Mathlib

/-!
# A strip separates the two Harnack-chain conditions as written
Source: https://mathoverflow.net/questions/500004
Credit: @laurilehtinen

The Euclidean strip has local corkscrews and short chains at every fixed ratio,
yet no global logarithmic chain bound. The radius condition involving distances
to the endpoints in the question is retained. The published local scale
restriction is not present in the displayed conditions of the question.
-/
namespace OMA.S_mo_500004

noncomputable section

def clearance (z : ℂ) : ℝ := 1 - |z.im|
def strip : Set ℂ := {z | 0 < clearance z}

/-- In this strip the distance of an interior ball to the boundary is the
clearance of its center minus its radius. -/
def goodBall (M : ℝ) (z : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ Metric.ball z r ⊆ strip ∧ r/M < clearance z-r ∧ clearance z-r < M*r

def ballsJoin (M : ℝ) (a b : ℂ) (k : ℕ) (c : ℕ → ℂ) (r : ℕ → ℝ) : Prop :=
  (∀ i, i ≤ k → goodBall M (c i) (r i)) ∧ a ∈ Metric.ball (c 0) (r 0) ∧
  b ∈ Metric.ball (c k) (r k) ∧ ∀ i, i < k →
    (Metric.ball (c i) (r i) ∩ Metric.ball (c (i+1)) (r (i+1))).Nonempty

def corkscrew (M R : ℝ) : Prop :=
  ∀ q : ℂ, |q.im|=1 → ∀ r : ℝ, 0 < r → r < R →
    ∃ z ∈ strip, dist z q < r ∧ r/M < clearance z

def weakChain (M : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ (ε : ℝ) (a b : ℂ),
    0 < ε → ε < clearance a → ε < clearance b → dist a b < C*ε →
    ∃ k : ℕ, k+1 ≤ N ∧ ∃ c r, ballsJoin M a b k c r

def logChain (M : ℝ) : Prop :=
  ∀ (k : ℕ) (ε : ℝ) (a b : ℂ), 1 ≤ k → 0 < ε → ε < clearance a →
    ε < clearance b → dist a b < (2:ℝ)^k*ε →
    ∃ j : ℕ, (j+1:ℝ) ≤ M*k ∧ ∃ c r, ballsJoin M a b j c r ∧
      ∀ i, i ≤ j → min (Metric.infDist a (Metric.ball (c i) (r i)))
        (Metric.infDist b (Metric.ball (c i) (r i))) / M < r i

theorem main : corkscrew 4 1 ∧ weakChain 4 ∧ ¬ ∃ M : ℝ, 1 < M ∧ logChain M := by
  sorry

end
end OMA.S_mo_500004
