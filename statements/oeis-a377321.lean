import Mathlib

/-!
# OEIS A377321: existence of k ≤ A082467(n) under strong Goldbach

Source: https://oeis.org/A377321
Credit: @max-otc

Claim: if every even number ≥ 8 is a sum of two distinct primes, then for every n ≥ 4 there is a positive integer k ≤ A082467(n) such that n + k and n - k have the same number of distinct prime factors.
Conventions: A082467(n) is the least k > 0 with n - k and n + k both prime, defined by sInf. Natural subtraction is harmless there since n - k = 0 is not prime. The witness k is required to satisfy k < n so that n - k is a genuine positive integer.
-/

namespace OMA.S_oeis_a377321

/-- A082467(n): least k > 0 such that n - k and n + k are both prime. -/
noncomputable def A082467 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (n - k).Prime ∧ (n + k).Prime}

theorem main :
    (∀ m : ℕ, Even m → 8 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = m) →
    ∀ n : ℕ, 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ k ≤ A082467 n ∧
      (n - k).primeFactors.card = (n + k).primeFactors.card := by
  sorry

end OMA.S_oeis_a377321
