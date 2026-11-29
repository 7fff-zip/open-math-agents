import Mathlib

/-!
# OEIS A152454: numbers whose proper divisors sum to n

Source: https://oeis.org/A152454
Credit: Sudharsan Rajendiran

A152454 is the irregular triangle whose row `n` (`n >= 2`) lists the numbers `k` whose proper
divisors sum to `n`, i.e. `A001065(k) = n`. The entry states: when `n > 7` is odd, the largest number
in row `n` is less than `((n-1)/2)^2` and, if a strong form of the Goldbach conjecture is true, it
has the form `p*q` with primes `p < q` and `p + q = n - 1`. We state both parts as a conjunction:
(1) for odd `n > 7`, every `k` in row `n` satisfies `k < ((n-1)/2)^2`; (2) assuming the strong
Goldbach conjecture, for odd `n > 7` the row is nonempty and its greatest element is `p*q` for some
primes `p < q` with `p + q = n - 1`.

Conventions: the sum of proper divisors is `∑ d ∈ Nat.properDivisors k, d`. The strong form of the
Goldbach conjecture is taken as: every even number `m >= 8` is a sum `p + q` of primes with `p < q`
(this is the form needed for the claim; it is what makes `p*q` lie in row `n`).
-/

namespace OMA.S_oeis_a152454

/-- The sum of the proper divisors of `k` (A001065). -/
def s (k : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors k, d

/-- Strong Goldbach: every even `m >= 8` is a sum of two distinct primes. -/
def StrongGoldbach : Prop :=
  ∀ m : ℕ, Even m → 8 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = m

theorem main :
    (∀ n : ℕ, Odd n → 7 < n → ∀ k : ℕ, s k = n → k < ((n - 1) / 2) ^ 2) ∧
      (StrongGoldbach → ∀ n : ℕ, Odd n → 7 < n →
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n - 1 ∧ IsGreatest {k : ℕ | s k = n} (p * q)) := by
  sorry

end OMA.S_oeis_a152454
