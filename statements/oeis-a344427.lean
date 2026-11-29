import Mathlib

/-!
# OEIS A344427: Iterating the Riemann zeta function from a point beyond its fixed point

Source: https://oeis.org/A344427
Credit: Sudharsan Rajendiran

A344427 is the decimal expansion of `-zeta'(alpha)`, where `alpha = 1.8337726516...` (A069995) is
the fixed point of the Riemann zeta function in `(1, +oo)`. The entry (Jianing Song) states that it
seems that for any real `s_0 > alpha`, with `s_n = zeta(s_{n-1})` for `n ≥ 1`, one has
`... > s_{2n} > s_{2n-2} > ... > s_2 > s_0 > alpha > s_1 > s_3 > ... > s_{2n+1} > ...`, that
`{s_{2n}}` diverges to `+oo`, and that `{s_{2n+1}}` converges to `1`. We state all these claims.

Conventions: on reals `x > 1` the zeta function is `(riemannZeta x).re` (the value is real there).
`alpha` is any real number `> 1` with `zeta(alpha) = alpha` (this fixed point is unique, but we do
not need to assume that). The orbit is `orbit s0 n = zeta^[n] s0`. The chain of inequalities is
stated as: the even-indexed terms are strictly increasing, the odd-indexed terms are strictly
decreasing, and `s_1 < alpha` (with `alpha < s_0` as hypothesis).
-/

namespace OMA.S_oeis_a344427

/-- The Riemann zeta function on real arguments (real part of `riemannZeta`). -/
noncomputable def zetaR (x : ℝ) : ℝ := (riemannZeta (x : ℂ)).re

/-- The orbit `s_n` with `s_0 = s0` and `s_n = zeta(s_{n-1})`. -/
noncomputable def orbit (s0 : ℝ) (n : ℕ) : ℝ := zetaR^[n] s0

theorem main : ∀ α : ℝ, 1 < α → zetaR α = α → ∀ s0 : ℝ, α < s0 →
    StrictMono (fun n : ℕ => orbit s0 (2 * n)) ∧
    StrictAnti (fun n : ℕ => orbit s0 (2 * n + 1)) ∧
    orbit s0 1 < α ∧
    Filter.Tendsto (fun n : ℕ => orbit s0 (2 * n)) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℕ => orbit s0 (2 * n + 1)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a344427
