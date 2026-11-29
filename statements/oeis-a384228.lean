import Mathlib

/-!
# OEIS A384228: numbers k such that 128 * 3^k - 1 is prime

Source: https://oeis.org/A384228
Credit: Sudharsan Rajendiran

A384228 lists the k ≥ 0 such that 128 * 3^k - 1 is prime. The entry conjectures that this sequence
intersects A388408 (the k such that 128 * 3^k + 1 is prime) only at k = 2, giving the twin primes
1151, 1153 around 2^7 * 3^2 = 1152. We state: 128 * 3^k - 1 and 128 * 3^k + 1 are both prime
if and only if k = 2.
-/

namespace OMA.S_oeis_a384228

/-- Membership in A384228: 128 * 3^k - 1 is prime. -/
def InA384228 (k : ℕ) : Prop := (128 * 3 ^ k - 1).Prime

/-- Membership in A388408: 128 * 3^k + 1 is prime. -/
def InA388408 (k : ℕ) : Prop := (128 * 3 ^ k + 1).Prime

/-- Conjecture: the only common term of A384228 and A388408 is 2. -/
theorem main : ∀ k : ℕ, (InA384228 k ∧ InA388408 k) ↔ k = 2 := by
  sorry

end OMA.S_oeis_a384228
