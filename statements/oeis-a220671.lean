import Mathlib

/-!
# A220671: polynomials in a generalized Melham conjecture (fifth powers, Chebyshev S)

Source: https://oeis.org/A220671

Conjecture (Wolfdieter Lang, Jan 11 2013), quoted from the entry:
Here the conjecture is considered for m=2 (fifth powers):
H(2,n,x^2):= product(tau(j,x), j=0..2) * sum(((-1)^k)*(S(2*k-1,x)/x)^5, k=0..n) / (P(n,x^2)^2),
with P(n,x^2):= (1 - (-1)^n*S(2*n,x))/x^2. For tau(j,x):= 2*T(2*j+1,x/2)/x, with Chebyshev's
T polynomials. The conjecture is that H(2,n,x^2) is an integer polynomial of degree 3*n:
H(2,n,x^2) = sum(a(n,p)*x^(2*p), p=0..3*n), n >= 1.

Formalization notes:
* `S(n,x)` is Chebyshev's S polynomial (A049310), S(n,x) = U(n,x/2): S(-1) = 0, S(0) = 1,
  S(n+1) = x*S(n) - S(n-1). This is Mathlib's `Polynomial.Chebyshev.S ℤ n` (integer index).
  For k = 0 the summand involves S(-1,x) = 0.
* `tau(j,x) = 2*T(2j+1,x/2)/x`. Mathlib's `Polynomial.Chebyshev.C ℤ n` is the polynomial with
  C(n,x) = 2*T(n,x/2) (see `Polynomial.Chebyshev.C_eq_two_mul_T_comp_half_mul_X`), so
  tau(j,x) = C(2j+1,x)/x; e.g. tau(0) = 1, tau(1) = x^2 - 3, tau(2) = x^4 - 5x^2 + 5.
* The divisions by x and by x^2 in S(2k-1,x)/x, C(2j+1,x)/x and P(n,x^2) are exact divisions
  of integer polynomials (S(2k-1) and C(2j+1) are odd polynomials, and 1 - (-1)^n*S(2n,x)
  vanishes to order 2 at x = 0); they are written with division by the monic polynomials
  `X` and `X ^ 2` (`/ₘ`), which is the exact quotient in these cases.
* The claim that the rational function H(2,n,x^2) = (product * sum) / P(n,x^2)^2 is an integer
  polynomial of degree 3n in x^2 is stated, equivalently (P(n,x^2) is a nonzero polynomial), as
  the existence of an integer polynomial h of degree exactly 3n with
  product * sum = P(n,x^2)^2 * h(x^2), i.e. H(2,n,x^2) = h(x^2), for every n >= 1.
-/

namespace OMA.S_oeis_a220671

open Polynomial

/-- tau(j,x) = 2*T(2j+1,x/2)/x = C(2j+1,x)/x. -/
noncomputable def tau (j : ℕ) : ℤ[X] := Chebyshev.C ℤ (2 * (j : ℤ) + 1) /ₘ X

/-- P(n,x^2) = (1 - (-1)^n*S(2n,x))/x^2. -/
noncomputable def P (n : ℕ) : ℤ[X] := (1 - (-1) ^ n * Chebyshev.S ℤ (2 * (n : ℤ))) /ₘ (X ^ 2)

/-- For every n >= 1, H(2,n,x^2) = product(tau(j,x), j=0..2) *
sum(((-1)^k)*(S(2*k-1,x)/x)^5, k=0..n) / P(n,x^2)^2 is an integer polynomial of degree 3n
in x^2. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ h : ℤ[X], h.natDegree = 3 * n ∧
    (∏ j ∈ Finset.range 3, tau j) *
        ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (Chebyshev.S ℤ (2 * (k : ℤ) - 1) /ₘ X) ^ 5 =
      P n ^ 2 * h.comp (X ^ 2) := by
  sorry

end OMA.S_oeis_a220671
