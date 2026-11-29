import Mathlib

/-!
# OEIS A244009: decimal expansion of 1 - log(2)

Source: https://oeis.org/A244009
Credit: Sudharsan Rajendiran

Peter Bala (Mar 04 2024) gives the continued fraction
`1 - log(2) = 1/(4 - 4/(7 - 12/(10 - ... - 2*n*(n-1)/((3*n+1) - ...))))`
(an equivalent continued fraction was conjectured by the Ramanujan machine).

Conventions: the continued fraction is `a(1)/(b(1) + a(2)/(b(2) + ...))` with `a(1) = 1`,
`a(n) = -2*n*(n-1)` for `n >= 2` and `b(n) = 3*n+1`. Its value is the limit of the convergents
`P(N)/Q(N)` given by the fundamental recurrences `P(n) = b(n) P(n-1) + a(n) P(n-2)` (same for Q)
with `P(-1) = 1, P(0) = 0, Q(-1) = 0, Q(0) = 1`; below `p (n+1) = P(n)` and `q (n+1) = Q(n)`.
-/

namespace OMA.S_oeis_a244009

/-- Partial numerator `a(n)`: `a(1) = 1`, `a(n) = -2*n*(n-1)` for `n >= 2`. -/
def pa (n : ℕ) : ℤ := if n = 1 then 1 else -2 * n * (n - 1)

/-- Partial denominator `b(n) = 3*n+1`. -/
def pb (n : ℕ) : ℤ := 3 * n + 1

/-- Numerators of the convergents, shifted: `p 0 = P(-1) = 1`, `p 1 = P(0) = 0`. -/
def p : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | (n + 2) => pb (n + 1) * p (n + 1) + pa (n + 1) * p n

/-- Denominators of the convergents, shifted: `q 0 = Q(-1) = 0`, `q 1 = Q(0) = 1`. -/
def q : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => pb (n + 1) * q (n + 1) + pa (n + 1) * q n

theorem main :
    Filter.Tendsto (fun N : ℕ => (p (N + 1) : ℝ) / (q (N + 1) : ℝ)) Filter.atTop
      (nhds (1 - Real.log 2)) := by
  sorry

end OMA.S_oeis_a244009
