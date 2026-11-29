import Mathlib

/-!
# OEIS A377218: supercongruences for coefficients of powers of A(x)

Source: https://oeis.org/A377218

Credit: @max-otc

Claim: let A(x) be the power series with constant term 1 such that [x^n] A(x)^(24n) = (4n)!/n!^4 for all n ≥ 0. For all positive integers r, s, the sequence v(n) = [x^(s n)] A(x)^(r n) satisfies v(n p^k) ≡ v(n p^(k-1)) (mod p^(3k)) for all primes p ≥ 5 and positive integers n, k.
Conventions: A is quantified over PowerSeries ℤ with constant coefficient 1 satisfying the defining relation (written without division as coeff * n!^4 = (4n)!). Such A is unique, and it is the integer series of A377218.
-/

namespace OMA.S_oeis_a377218

/-- v r s m = [x^(s*m)] A(x)^(r*m). -/
noncomputable def v (A : PowerSeries ℤ) (r s m : ℕ) : ℤ :=
  PowerSeries.coeff (s * m) (A ^ (r * m))

/-- Conjecture: all such v satisfy the supercongruences. -/
theorem main : ∀ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 →
    (∀ n : ℕ, PowerSeries.coeff n (A ^ (24 * n)) * ((Nat.factorial n : ℤ) ^ 4)
      = (Nat.factorial (4 * n) : ℤ)) →
    ∀ r s : ℕ, 0 < r → 0 < s → ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ n k : ℕ, 0 < n → 0 < k →
      v A r s (n * p ^ k) ≡ v A r s (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  sorry

end OMA.S_oeis_a377218
