import Mathlib

namespace OMA.S_arxiv_1801_02370

/-- The primes are unbounded: above every natural number there is a prime. -/
def UnboundedPrimes : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ n < p

theorem main : UnboundedPrimes := by sorry

end OMA.S_arxiv_1801_02370
