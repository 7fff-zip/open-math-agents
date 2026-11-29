import Mathlib

/-!
# OEIS A059928: periodic points of the toral automorphism of Lehmer's polynomial

Source: https://oeis.org/A059928
Credit: Sudharsan Rajendiran

A059928(n) (offset 1) is the number of points of period `n` of the toral automorphism
`x ↦ A x mod 1` on `[0,1)^10`, where `A` is the companion matrix of Lehmer's polynomial
`x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`; that is, `a(n) = |det(A^n - I)|`.
The entry (T. D. Noe, Sep 15 2003) states that all terms are squares and conjectures that the
sequence of square roots (A087612) contains infinitely many primes. We state both, as a
conjunction: every `a(n)` with `n ≥ 1` is a perfect square, and the set of `n ≥ 1` for which
`sqrt(a(n))` is prime is infinite.

Conventions: `A` is the integer companion matrix with ones on the subdiagonal and last column
`-c_0, ..., -c_9`, where `c_i` is the coefficient of `x^i`; the determinant, and hence `a(n)`,
depends only on the characteristic polynomial. The square root is `Nat.sqrt`, which is the exact
square root once `a(n)` is known to be a square.
-/

namespace OMA.S_oeis_a059928

/-- Coefficients `c_0, ..., c_9` of Lehmer's polynomial (the leading coefficient of `x^10` is 1). -/
def c : Fin 10 → ℤ := ![1, 1, 0, -1, -1, -1, -1, -1, 0, 1]

/-- The companion matrix of Lehmer's polynomial. -/
def A : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if j.val = 9 then -c i else if i.val = j.val + 1 then 1 else 0

/-- A059928(n) = |det(A^n - I)|, the number of points of period `n`. -/
def a (n : ℕ) : ℕ := (Matrix.det (A ^ n - 1)).natAbs

theorem main :
    (∀ n : ℕ, 1 ≤ n → IsSquare (a n)) ∧
      Set.Infinite {n : ℕ | 1 ≤ n ∧ (Nat.sqrt (a n)).Prime} := by
  sorry

end OMA.S_oeis_a059928
