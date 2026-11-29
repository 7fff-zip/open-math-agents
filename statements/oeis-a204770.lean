import Mathlib

/-!
# OEIS A204770: Expansion of psi(x^3) * f(-x)

Source: https://oeis.org/A204770
Credit: Sudharsan Rajendiran

A204770(n) (offset 0) is the coefficient of `x^n` in `psi(x^3) f(-x)`, where `psi`, `f` are
Ramanujan theta functions; by the entry, its g.f. is
`∏_{k > 0} (1 - x^k) (1 + x^(3k)) (1 - x^(6k))` (Michael Somos). The entry conjectures that the
density of zero terms (slowly) approaches 1; we state that the natural density of
`{n | a(n) = 0}` is 1: `#{n < N : a(n) = 0} / N → 1` as `N → ∞`.

Conventions: the coefficient of `x^n` only depends on the factors with `k ≤ n` (every other factor
is `1 + O(x^(n+1))`), so `a n` is the coefficient of `x^n` in the finite product over
`1 ≤ k ≤ n`, as a polynomial over `ℤ`.
-/

namespace OMA.S_oeis_a204770

open Polynomial in
/-- A204770(n): the coefficient of `x^n` in `∏_{k ≥ 1} (1 - x^k)(1 + x^(3k))(1 - x^(6k))`. -/
noncomputable def a (n : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 1 n, ((1 - X ^ k) * (1 + X ^ (3 * k)) * (1 - X ^ (6 * k)) : ℤ[X])).coeff n

theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => a n = 0)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a204770
