import Mathlib

/-!
# Ratios of sums of m consecutive primes (conjecture accompanying OEIS A390352)

Source: https://oeis.org/A390352
Credit: @max-otc

Conjecture: for m > 1 let P(m) be the set of sums of m consecutive primes.
(i) If m is even, every positive rational equals p/q with p, q in P(m).
(ii) If m is odd, for all positive odd integers a, b we have a/b = p/q with p, q in P(m).
Conventions: primes are indexed from 0 via Nat.nth Nat.Prime (so the first prime is 2). The statement is the conjunction of (i) and (ii) for all m > 1.
-/

namespace OMA.S_oeis_a390352

/-- The set of sums of `m` consecutive primes. -/
def P (m : ℕ) : Set ℕ :=
  {s | ∃ k : ℕ, s = ∑ i ∈ Finset.range m, Nat.nth Nat.Prime (k + i)}

theorem main : ∀ m : ℕ, 1 < m →
    (Even m → ∀ r : ℚ, 0 < r → ∃ p ∈ P m, ∃ q ∈ P m, r = (p : ℚ) / q) ∧
    (Odd m → ∀ a b : ℕ, Odd a → Odd b →
      ∃ p ∈ P m, ∃ q ∈ P m, (a : ℚ) / b = (p : ℚ) / q) := by
  sorry

end OMA.S_oeis_a390352
