import Mathlib

/-!
# A239275: a(n) = numerator(2^n * Bernoulli(n, 1)).

Source: https://oeis.org/A239275

Formalizes the conjecture recorded in the FORMULA section of OEIS A239275 (Paul Curtz, Mar 2014):
the terms are the numerators of the binomial transform of A157779(n)/(interleave A001897(n), 1)
(conjectured).

Formalization notes (all sequences have offset 0):
* `Polynomial.bernoulli n` is the Bernoulli polynomial B(n, x) with rational coefficients, so
  Bernoulli(n, 1) is `(Polynomial.bernoulli n).eval 1`; the numerator is the numerator of the
  reduced rational number (`Rat.num`), an integer which may be negative or zero. Data
  1, 1, 2, 0, -8, 0, 32, 0, -128, 0, 2560, 0, -1415168, ...
* A157779(n) is the numerator of Bernoulli(n, 1/2): data 1, 0, -1, 0, 7, 0, -31, 0, 127, ...
* A001897(n) is the denominator of the cosecant number -2*(2^(2*n-1)-1)*Bernoulli(2*n), where
  Bernoulli(m) is the m-th Bernoulli number (`bernoulli` in Mathlib; only even indices occur, so the
  sign convention for Bernoulli(1) is irrelevant). For n = 0 the power 2^(-1) is read in the
  rationals, giving 1. Data 1, 3, 15, 21, 15, 33, 1365, 3, ...
* interleave A001897(n), 1 is the sequence d with d(2*m) = A001897(m) and d(2*m+1) = 1.
* The binomial transform of a sequence c is the sequence n -> Sum_{k=0..n} binomial(n, k)*c(k).
  Here c(k) = A157779(k)/d(k) is a rational number, and the statement is that for every n >= 0,
  a(n) is the numerator (as a reduced fraction) of Sum_{k=0..n} binomial(n, k)*A157779(k)/d(k).
-/

namespace OMA.S_oeis_a239275

/-- A239275(n) = numerator(2^n * Bernoulli(n, 1)). -/
noncomputable def a (n : ℕ) : ℤ := ((2 : ℚ) ^ n * (Polynomial.bernoulli n).eval 1).num

/-- A157779(n): the numerator of Bernoulli(n, 1/2). -/
noncomputable def A157779 (n : ℕ) : ℤ := ((Polynomial.bernoulli n).eval (1 / 2 : ℚ)).num

/-- A001897(n): the denominator of the cosecant number -2*(2^(2*n-1)-1)*Bernoulli(2*n). -/
def A001897 (n : ℕ) : ℕ := ((-2 : ℚ) * ((2 : ℚ) ^ ((2 * n : ℤ) - 1) - 1) * bernoulli (2 * n)).den

/-- interleave A001897(n), 1: d(2*m) = A001897(m), d(2*m+1) = 1. -/
def d (n : ℕ) : ℕ := if n % 2 = 0 then A001897 (n / 2) else 1

/-- Conjecture: a(n) is the numerator of the binomial transform of A157779(n)/d(n). -/
theorem main : ∀ n : ℕ, a n =
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * ((A157779 k : ℚ) / (d k : ℚ))).num := by
  sorry

end OMA.S_oeis_a239275
