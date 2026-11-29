import Mathlib

/-!
# A202367: LCM of denominators of the coefficients of Q^(2)_m(n)

Source: https://oeis.org/A202367
Credit: @max-otc

Claim: a(n) = Product over primes p of p^(Sum_{k>=0} floor((n-1)/(ceiling((p-1)/2)*p^k))), for n >= 1.
Conventions: offset 1, and a(n) is the LCM of the coefficient denominators of Q_(n-1), where Q_0 = 1 and Q_m(x) = Sum_{i=1..x} i^2 Q_(m-1)(i).
The summation operator is built from Mathlib's Bernoulli numbers (bernoulli 1 = -1/2). For a prime p, ceiling((p-1)/2) = p/2 in ℕ.
Not stated here: the consequence A007814(a(n+1)) = A007814(n!) + n, which is only a corollary.
-/

namespace OMA.S_oeis_a202367

/-- Polynomial with value sum_{i=0}^{n-1} i^k at n (valid for k ≥ 1), from Bernoulli numbers. -/
noncomputable def powSumPoly (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (bernoulli i * ((k + 1).choose i : ℚ) / ((k : ℚ) + 1)) * Polynomial.X ^ (k + 1 - i)

/-- Polynomial with value sum_{i=1}^{n} i^k at n (valid for k ≥ 1). -/
noncomputable def powSumPoly1 (k : ℕ) : Polynomial ℚ := (powSumPoly k).comp (Polynomial.X + 1)

/-- The operator P ↦ (n ↦ sum_{i=1}^n i^2 P(i)) on polynomials; exponents k+2 are at least 2. -/
noncomputable def sumOp (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ P.support, Polynomial.C (P.coeff k) * powSumPoly1 (k + 2)

/-- qpoly m is Q^(2)_m. -/
noncomputable def qpoly : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => sumOp (qpoly m)

/-- a n = LCM of denominators of coefficients of Q_(n-1), offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  (qpoly (n - 1)).support.lcm (fun k => ((qpoly (n - 1)).coeff k).den)

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = ∏ᶠ (p : ℕ) (_ : p.Prime), p ^ (∑ᶠ k : ℕ, (n - 1) / ((p / 2) * p ^ k)) := by
  sorry

end OMA.S_oeis_a202367
