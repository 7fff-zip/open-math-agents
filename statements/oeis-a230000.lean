import Mathlib

/-!
# OEIS A230000: coefficients of the numerator polynomials of the convergents of [1, 1/x, 1/x^2, ...]

Source: https://oeis.org/A230000
Credit: Sudharsan Rajendiran

A230000 is the triangular array whose row `n` lists the coefficients `c(0), ..., c(k)` of the
polynomial u(n), the numerator of the `n`-th convergent of the continued fraction
`[1, 1/x, 1/x^2, ..., 1/x^n]` (here `k = n(n+1)/2`). Clark Kimberling conjectured
(Oct 2013) that every nonnegative integer occurs infinitely many times in the array. We state: for
every `m : ℕ`, the set of positions `(n, i)` with `i ≤ deg u(n)` and `[x^i] u(n) = m` is infinite.

Conventions: with `p(n) = p(n-1)/x^n + p(n-2)`, `q(n) = q(n-1)/x^n + q(n-2)`, `p(0) = q(0) = 1`,
`p(1) = (1 + x)/x`, `q(1) = 1/x` (the entry's formula), multiplying by `x^(n(n+1)/2)` gives the
polynomial recurrence `u(n) = u(n-1) + x^(2n-1) u(n-2)` with `u(0) = 1`, `u(1) = 1 + X`.
The numerator and denominator polynomials so obtained are coprime (their cross determinant is a
power of `x` up to sign and both have constant term `1`), so they are the reduced numerator and
denominator; this reproduces the data of A230000 and A230001. Row `n` consists of the coefficients
of degree `0..natDegree` (the entry's CoefficientList). See A230001 for the other polynomials.
-/

namespace OMA.S_oeis_a230000

open Polynomial

/-- The polynomial u(n): `u(0) = 1`, `u(1) = 1 + X`, `u(n) = u(n-1) + x^(2n-1) u(n-2)`. -/
noncomputable def u : ℕ → ℕ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => u (n + 1) + X ^ (2 * n + 3) * u n

theorem main :
    ∀ m : ℕ, Set.Infinite {p : ℕ × ℕ | p.2 ≤ (u p.1).natDegree ∧ (u p.1).coeff p.2 = m} := by
  sorry

end OMA.S_oeis_a230000
