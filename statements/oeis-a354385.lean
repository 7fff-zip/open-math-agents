import Mathlib

/-!
# A354385: smallest odd number with n middle divisors

Source: https://oeis.org/A354385
Credit: @max-otc

Conjecture: for every k there is an n such that every a(m) with m ≥ n is divisible by the first k odd primes.
Conventions: offset 1, so m ranges over m ≥ N with N ≥ 1. A middle divisor d of m satisfies sqrt(m/2) ≤ d < sqrt(2m), written as m ≤ 2d² and d² < 2m. For odd m the boundaries are never attained. The first k odd primes are Nat.nth Nat.Prime (i+1) for i < k.
-/

namespace OMA.S_oeis_a354385

/-- Number of middle divisors of m. -/
def midCount (m : ℕ) : ℕ :=
  ((Nat.divisors m).filter (fun d => m ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * m)).card

/-- a n is the smallest odd number with n middle divisors. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | Odd m ∧ midCount m = n}

theorem main : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m →
    ∀ i : ℕ, i < k → Nat.nth Nat.Prime (i + 1) ∣ a m := by
  sorry

end OMA.S_oeis_a354385
