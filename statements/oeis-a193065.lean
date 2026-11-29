import Mathlib

/-!
# OEIS A193065: Odd numbers N for which numerator(sigma(N)/N) is a prime

Source: https://oeis.org/A193065
Credit: Sudharsan Rajendiran

A193065 lists the odd numbers `N` for which the numerator of `sigma(N)/N` is prime
(9, 25, 289, ...). Antti Karttunen remarked (Nov 04 2026) that this is a subsequence of A401382
(numbers `k` such that the largest divisor of `sigma(k)` coprime with `k` is a prime) if
Pomerance's conjecture concerning A105402 is true. A105402 lists the positive `k` such that every
prime factor of `sigma(k)` divides `k`, and Pomerance conjectured that all its terms after the
initial 1 are even. We state this implication.

Conventions: the numerator of `sigma(N)/N` in lowest terms is `sigma(N) / gcd(sigma(N), N)`. The
largest divisor of `m` coprime with `k` is `∏ p^(v_p(m))` over the primes `p ∣ m` with `p ∤ k`.
-/

namespace OMA.S_oeis_a193065

/-- The largest divisor of `m` coprime with `k`. -/
def coprimePart (m k : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ k), p ^ m.factorization p

/-- Membership in A193065. -/
def IsTerm (N : ℕ) : Prop :=
  Odd N ∧ (ArithmeticFunction.sigma 1 N / Nat.gcd (ArithmeticFunction.sigma 1 N) N).Prime

/-- Membership in A401382. -/
def IsA401382 (k : ℕ) : Prop :=
  (coprimePart (ArithmeticFunction.sigma 1 k) k).Prime

/-- Membership in A105402: `k > 0` and every prime factor of `sigma(k)` divides `k`. -/
def IsA105402 (k : ℕ) : Prop :=
  0 < k ∧ ∀ p : ℕ, p.Prime → p ∣ ArithmeticFunction.sigma 1 k → p ∣ k

/-- Pomerance's conjecture: every term of A105402 other than 1 is even. -/
def PomeranceConjecture : Prop :=
  ∀ k : ℕ, IsA105402 k → k ≠ 1 → Even k

theorem main : PomeranceConjecture → ∀ N : ℕ, IsTerm N → IsA401382 N := by
  sorry

end OMA.S_oeis_a193065
