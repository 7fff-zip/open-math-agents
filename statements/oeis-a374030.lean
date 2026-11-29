import Mathlib

/-!
# OEIS A374030: decompositions of 2n-1 as prime + primitive practical number

Source: https://oeis.org/A374030

Credit: @max-otc

Claim: every odd number from 3 on is the sum of a prime and a primitive practical number (A267124), i.e. a(n) > 0 for all n ≥ 2.
Conventions: offset 1; a(n) counts primitive practical q with 0 < q < 2n-1 such that 2n-1-q is prime. A practical number is n ≥ 1 such that every m ≤ n is a sum of distinct divisors of n. A primitive practical number is a practical number n such that for every prime p with p^2 ∣ n, n/p is not practical (squarefree practical numbers satisfy this vacuously).
-/

namespace OMA.S_oeis_a374030

/-- Practical number: positive, and every m ≤ n is a sum of a subset of the divisors of n. -/
abbrev IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m ∈ Finset.range (n + 1), ∃ s ∈ n.divisors.powerset, ∑ d ∈ s, d = m

/-- Primitive practical number (A267124). -/
abbrev IsPrimPractical (n : ℕ) : Prop :=
  IsPractical n ∧ ∀ p ∈ n.primeFactors, p ^ 2 ∣ n → ¬ IsPractical (n / p)

/-- A374030 (offset 1): number of q primitive practical with 2n-1-q prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n - 1)).filter (fun q => IsPrimPractical q ∧ (2 * n - 1 - q).Prime)).card

theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a374030
