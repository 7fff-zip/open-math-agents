import Mathlib

/-!
# OEIS A365025: supercongruences for row sequences

Source: https://oeis.org/A365025
Credit: @max-otc

Claim: for every row n of the array T(n, k), the row sequence u(k) = T(n, k) satisfies
u(m * p^r) ≡ u(m * p^(r-1)) (mod p^(3*r)) for all primes p ≥ 5 and all positive integers m, r.
Conventions: T(n, k) is defined by the integer sum formula
T(n,k) = Sum_{j=0..n*k} binomial((2n+1)k, nk-j)^2 * binomial(k+j-1, j), for n, k ≥ 0.
At k = 0, j = 0 the truncated value binomial(0, 0) = 1 gives T(n, 0) = 1, as required.
Rows are indexed by all n ≥ 0 (row 0 is constantly 1).
-/

namespace OMA.S_oeis_a365025

/-- A365025 via the integer sum formula. -/
def T (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n * k + 1),
    (Nat.choose ((2 * n + 1) * k) (n * k - j)) ^ 2 * Nat.choose (k + j - 1) j

theorem main : ∀ n : ℕ, ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m r : ℕ, 0 < m → 0 < r →
    T n (m * p ^ r) ≡ T n (m * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a365025
