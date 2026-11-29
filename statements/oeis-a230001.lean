import Mathlib

/-!
# OEIS A230001: coefficients of the denominator polynomials of the convergents of [1, 1/x, 1/x^2, ...]

Source: https://oeis.org/A230001
Credit: Sudharsan Rajendiran

A230001 is the triangular array whose row `n` lists the coefficients `c(0), ..., c(k)` of the
polynomial v(n), the denominator of the `n`-th convergent of the continued fraction
`[1, 1/x, 1/x^2, ..., 1/x^n]` (here `k = n(n+1)/2 for even n and (n-1)(n+2)/2 for odd n`). Clark Kimberling conjectured
(Oct 2013) that every nonnegative integer occurs infinitely many times in the array. We state: for
every `m : ℕ`, the set of positions `(n, i)` with `i ≤ deg v(n)` and `[x^i] v(n) = m` is infinite.

Conventions: with `p(n) = p(n-1)/x^n + p(n-2)`, `q(n) = q(n-1)/x^n + q(n-2)`, `p(0) = q(0) = 1`,
`p(1) = (1 + x)/x`, `q(1) = 1/x` (the entry's formula), multiplying by `x^(n(n+1)/2)` gives the
polynomial recurrence `v(n) = v(n-1) + x^(2n-1) v(n-2)` with `v(0) = 1`, `v(1) = 1`.
The numerator and denominator polynomials so obtained are coprime (their cross determinant is a
power of `x` up to sign and both have constant term `1`), so they are the reduced numerator and
denominator; this reproduces the data of A230000 and A230001. Row `n` consists of the coefficients
of degree `0..natDegree` (the entry's CoefficientList). See A230000 for the other polynomials.
-/

namespace OMA.S_oeis_a230001

open Polynomial

/-- The polynomial v(n): `v(0) = 1`, `v(1) = 1`, `v(n) = v(n-1) + x^(2n-1) v(n-2)`. -/
noncomputable def v : ℕ → ℕ[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => v (n + 1) + X ^ (2 * n + 3) * v n

theorem main :
    ∀ m : ℕ, Set.Infinite {p : ℕ × ℕ | p.2 ≤ (v p.1).natDegree ∧ (v p.1).coeff p.2 = m} := by
  sorry

end OMA.S_oeis_a230001
