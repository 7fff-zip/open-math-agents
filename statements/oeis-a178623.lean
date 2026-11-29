import Mathlib

/-!
# OEIS A178623: denominators of the umbral inverse Bernoulli polynomials at rows p - 1

Source: https://oeis.org/A178623 (Paul Curtz, May 31 2010), the conjecture in its comment.
Credit: @mjkang-estrella

The entry: A178623 is the triangle with `T(n, 0) = prime(n)` and `T(n, m) = 1` for `m >= 1`.
Its comment: the sequence reflects a conjecture on the denominators of the inverse Bernoulli
polynomials in A178340: if the row index is one less than one of the numbers in A008578 (the
noncomposite numbers, that is `1` and the primes), the row of denominators starts with that
number and contains 1's in the remaining entries.

A178340 (Paul Curtz, May 25 2010) is the triangle `T(n, m)`, `0 <= m <= n`: the denominator of
the coefficient `[x^m]` of the umbral inverse Bernoulli polynomial `B^{-1}(n, x)`.

Encoding.
* The Bernoulli polynomials form the Appell sequence `B(n, x) = Sum_{j=0..n} C(n, j) B_j x^(n-j)`
  with exponential generating function `g(t) e^(x t)`, `g(t) = t / (e^t - 1)`. Mathlib's
  `bernoulli` has `B_1 = -1/2`, the convention of `t / (e^t - 1)`, and
  `bernoulliPowerSeries ℚ` is this `g(t)` (coefficient of `t^n` is `B_n / n!`).
* The umbral inverse of an Appell sequence with generating function `g(t)` is the Appell
  sequence with generating function `e^(x t) / g(t)`. So `B^{-1}(n, x) =
  Sum_{j=0..n} C(n, j) b_j x^(n-j)` with `b_j = j! * [t^j] (1 / g(t))`, the inverse taken in
  the ring of formal power series over `ℚ`. This is `invBernoulliPoly n`, written exactly like
  Mathlib's `Polynomial.bernoulli` with `b_j` in place of `B_j`. (For example the rows
  `1/4, 1, 3/2, 1` and `1/6, 1, 5/2, 10/3, 5/2, 1` of A178340's rational triangle are the
  coefficients of `B^{-1}(3, x)` and `B^{-1}(5, x)`, constant term first.)
* `T n m` is `Rat.den` of the coefficient of `x^m`: the denominator of the reduced fraction,
  as in A178340. Coefficients are taken for `0 <= m <= n`.
* Membership of `n + 1` in A008578 is `n + 1 = 1 ∨ Nat.Prime (n + 1)`. The theorem states the
  conjecture for every such row index `n`: `T(n, 0) = n + 1` and `T(n, m) = 1` for
  `1 <= m <= n`.
-/

namespace OMA.S_oeis_a178623

open Polynomial Finset

/-- `b_j = j! * [t^j] (t / (e^t - 1))⁻¹`, the coefficients of the umbral inverse Bernoulli
polynomials. -/
noncomputable def invBernoulli (j : ℕ) : ℚ :=
  (j.factorial : ℚ) * PowerSeries.coeff j (bernoulliPowerSeries ℚ)⁻¹

/-- The umbral inverse Bernoulli polynomial `B^{-1}(n, x) = Sum_{j=0..n} C(n, j) b_j x^(n-j)`. -/
noncomputable def invBernoulliPoly (n : ℕ) : ℚ[X] :=
  ∑ j ∈ range (n + 1), monomial (n - j) ((n.choose j : ℚ) * invBernoulli j)

/-- A178340: `T(n, m)` is the denominator of the coefficient of `x^m` in `B^{-1}(n, x)`. -/
noncomputable def T (n m : ℕ) : ℕ := ((invBernoulliPoly n).coeff m).den

/-- The conjecture of A178623: if `n + 1` is `1` or a prime, row `n` of A178340 is
`n + 1, 1, 1, ..., 1`. -/
theorem main :
    ∀ n : ℕ, (n + 1 = 1 ∨ Nat.Prime (n + 1)) →
      T n 0 = n + 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n → T n m = 1 := by
  sorry

end OMA.S_oeis_a178623
