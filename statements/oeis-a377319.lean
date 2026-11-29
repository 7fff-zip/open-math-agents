import Mathlib

/-!
# A377319: existence bound under strong Goldbach

Source: https://oeis.org/A377319

Credit: @max-otc

Claim: if every even number >= 8 is the sum of two distinct primes, then for every n >= 4
there is a positive integer k <= A082467(n) such that n + k and n - k have the same number of divisors.
A082467(n) is the least k > 0 with n - k and n + k both prime (offset 4).
Conventions: n, k are natural numbers. If k >= n then n - k = 0 has 0 divisors while n + k has at least one, so such k never qualifies.
-/

namespace OMA.S_oeis_a377319

/-- A082467(n): least k > 0 such that n - k and n + k are both prime. -/
noncomputable def A082467 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (n - k).Prime ∧ (n + k).Prime}

theorem main :
    (∀ m : ℕ, Even m → 8 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = m) →
    ∀ n : ℕ, 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k ≤ A082467 n ∧
      (n + k).divisors.card = (n - k).divisors.card := by
  sorry

end OMA.S_oeis_a377319
