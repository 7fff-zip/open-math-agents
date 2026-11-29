import Mathlib

/-!
# A220672: the polynomials h(2,n,x^2) of the generalized Melham conjecture for fifth powers

Source: https://oeis.org/A220672

Name (from the entry): Coefficients of powers of x^2 of polynomials, called h(2,n,x^2),
appearing in a conjecture on alternating sums of fifth powers of odd-indexed Chebyshev S
polynomials stated in A220671.

Conjecture (comments and formula section of the entry, Wolfdieter Lang, Jan 14 2013):

  A generalized Melham conjecture involving fifth powers (m=2) of odd-indexed Chebyshev S
  polynomials (see A049310) is H(2,n,x^2):= (x^2-3)*(x^4-5*x^2+5)*sum(((-1)^k)*(S(2*k-1,x)/x)^(2*m+1),
  k=0..n)/((1 - (-1)^n*S(2*n,x))/x^2)^2 = h(2,n,x^2) - 3*z(n) + 8*z(n)^2 + 4*z(n)^3, with
  z(n):= ((-1)^n)*S(2*n,x), and h an integer polynomial of degree 3*n.

  The present array a(n,p) appears as h(2,n,x^2) = sum(a(n,p)*x^(2*p),p=0..3*n), n >= 1. The
  entry a(0,0) := -14 has been used because, in accordance with the original Melham conjecture
  (see a comment on A220671), h(2,n,i^2), with the imaginary unit i, is conjectured to be -14,
  for all n >= 1.

  a(n,p) = [x^(2p)] h(0,2,n,x^2), with the polynomial h defined above in a comment. The
  conjecture is that h is an integer polynomial of degree 3n in x^2.

Formalization notes.
* S(n,x) is the Chebyshev polynomial of A049310: S(-1,x) = 0, S(0,x) = 1 and
  S(n,x) = x*S(n-1,x) - S(n-2,x). This is exactly Mathlib's `Polynomial.Chebyshev.S`, which is
  indexed by the integers (so S(-1,x) = 0 is built in; it occurs in the k = 0 summand). All
  expressions are read in the field `RatFunc ℚ` of rational functions in x, so that the
  divisions by x and by (1 - (-1)^n*S(2*n,x))/x^2 are divisions of rational functions; `Sx n`
  is S(n,x) viewed there, and `RatFunc.X` is x.
* m = 2 throughout, so the exponent 2*m+1 is 2*2+1 = 5. `H n` is H(2,n,x^2) and `z n` is z(n).
* The claim is for every n >= 1 (the rows n >= 1 of the array; row n = 0 is the convention
  a(0,0) := -14). h(2,n,x^2) is a polynomial in the variable x^2: it is an integer polynomial
  `h : ℤ[X]` in one variable, of degree 3*n, and h(2,n,x^2) is `h` evaluated at x^2, i.e.
  `aeval (RatFunc.X ^ 2) h`. Its coefficients are then the row a(n,0), ..., a(n,3*n).
* The accompanying conjecture h(2,n,i^2) = -14 for all n >= 1 is h evaluated at
  x^2 = i^2 = -1, i.e. `h.eval (-1) = -14`; it is included as the last conjunct.
-/

open Polynomial

namespace OMA.S_oeis_a220672

/-- S(n,x) of A049310 (Mathlib's Chebyshev S polynomial), viewed as a rational function in x. -/
noncomputable def Sx (n : ℤ) : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) (Chebyshev.S ℚ n)

/-- z(n) = (-1)^n * S(2*n,x). -/
noncomputable def z (n : ℕ) : RatFunc ℚ := (-1) ^ n * Sx (2 * n)

/-- H(2,n,x^2) = (x^2-3)*(x^4-5*x^2+5) * sum_{k=0..n} (-1)^k*(S(2*k-1,x)/x)^(2*m+1)
divided by ((1 - (-1)^n*S(2*n,x))/x^2)^2, with m = 2. -/
noncomputable def H (n : ℕ) : RatFunc ℚ :=
  (RatFunc.X ^ 2 - 3) * (RatFunc.X ^ 4 - 5 * RatFunc.X ^ 2 + 5) *
    (∑ k ∈ Finset.range (n + 1), (-1) ^ k * (Sx (2 * (k : ℤ) - 1) / RatFunc.X) ^ (2 * 2 + 1)) /
    ((1 - (-1) ^ n * Sx (2 * n)) / RatFunc.X ^ 2) ^ 2

/-- For every n >= 1 there is an integer polynomial h (in the variable x^2) of degree 3*n with
H(2,n,x^2) = h(2,n,x^2) - 3*z(n) + 8*z(n)^2 + 4*z(n)^3, and moreover h(2,n,i^2) = -14. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ h : ℤ[X], h.natDegree = 3 * n ∧
    H n = aeval (RatFunc.X ^ 2 : RatFunc ℚ) h - 3 * z n + 8 * z n ^ 2 + 4 * z n ^ 3 ∧
    h.eval (-1) = -14 := by
  sorry

end OMA.S_oeis_a220672
