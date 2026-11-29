import Mathlib

/-!
# OEIS A377219: supercongruences for [x^(s n)] A(x)^(r n)

Source: https://oeis.org/A377219

Credit: @max-otc

Claim: A(x) is the power series with A(0) = 1 and [x^n] A(x)^(120 n) = (5n)!/n!^5 for all n ≥ 0.
For all positive integers r, s, the sequence v(n) = [x^(s n)] A(x)^(r n) satisfies
v(n p^k) ≡ v(n p^(k-1)) (mod p^(3k)) for all primes p ≥ 5 and positive integers n, k.
Conventions: A is taken in ℤ⟦x⟧ (the OEIS terms are integers), and is characterised by the hypotheses.
The supercongruences are those stated for the central binomial coefficients in the comments.
-/

namespace OMA.S_oeis_a377219

/-- The sequence v(r,s; n) = [x^(s n)] A(x)^(r n). -/
noncomputable def v (A : PowerSeries ℤ) (r s n : ℕ) : ℤ :=
  PowerSeries.coeff (s * n) (A ^ (r * n))

theorem main : ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 →
    (∀ n : ℕ, PowerSeries.coeff n (A ^ (120 * n)) = (((5 * n).factorial / (n.factorial) ^ 5 : ℕ) : ℤ)) →
    ∀ r s : ℕ, 0 < r → 0 < s →
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n k : ℕ, 0 < n → 0 < k →
      ((p : ℤ) ^ (3 * k)) ∣ v A r s (n * p ^ k) - v A r s (n * p ^ (k - 1)) := by
  sorry

end OMA.S_oeis_a377219
