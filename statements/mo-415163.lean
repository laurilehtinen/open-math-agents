import Mathlib

/-!
# The equal-variable specialization of Marcel's multiple factorial series

Source: https://mathoverflow.net/questions/415163
Credit: @laurilehtinen

The final displayed conjecture in the question is an identity of formal power
series when `a = b`. We state the equality of each coefficient over a field of
characteristic zero at every substitution where its displayed denominators
are nonzero. `Ring.multichoose x i` is the rising factorial divided by `i!`,
and `Ring.choose x l` is the falling factorial divided by `l!`.
-/

namespace OMA.S_mo_415163

open Finset

/-- Coefficient of `a^d` in the original series after substituting `b = a`.
For source indices `n,m,i,r,l,q,k`, put `j=i+r`, `t=l+q`, `u=n+m+j-k`
and `v=k+t`. Conversely `k=v-t` and `n+m=(u-j)+(v-t)`. Thus `u+v=d`,
and for fixed `u,v,j,t` there are exactly `(u-j)+(v-t)+1` splits into `n,m`.
The two antidiagonals below enumerate all original splits of `j` and `t`.
The factorials `u!` and `v!` in the numerator give the normalized binomial
coefficients in the denominator. -/
noncomputable def coefficient {F : Type*} [Field F] [CharZero F] (x y : F) (d : ℕ) : F :=
  (∑ uv ∈ antidiagonal d, ∑ j ∈ range (uv.1 + 1), ∑ t ∈ range (uv.2 + 1),
    ((uv.1 - j + (uv.2 - t) + 1 : ℕ) : F) * (-1) ^ (uv.2 - t) *
      (∑ ir ∈ antidiagonal j, Ring.multichoose x ir.1 * Ring.multichoose y ir.2) *
      (∑ lq ∈ antidiagonal t, Ring.choose x lq.1 * Ring.choose y lq.2) /
      (Ring.multichoose (x + y + 1) uv.1 * Ring.choose (x + y - 1) uv.2)) / (d + 1)

/-- The coefficient of `a^d` in `1/(1-a)^2 - z^2*a/((z-1)*(z+1)*(1-a)^2)`,
where `z=x+y`, equals the coefficient in the multiple series. -/
theorem main : ∀ {F : Type*} [Field F] [CharZero F] (x y : F) (d : ℕ),
    x + y - 1 ≠ 0 → x + y + 1 ≠ 0 →
    (∀ k ≤ d, Ring.multichoose (x+y+1) k ≠ 0 ∧ Ring.choose (x+y-1) k ≠ 0) →
    coefficient x y d = (d + 1 : F) - d * (x+y)^2 / ((x+y-1)*(x+y+1)) := by
  sorry

end OMA.S_mo_415163
