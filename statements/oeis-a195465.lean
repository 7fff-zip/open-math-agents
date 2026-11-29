import Mathlib

/-!
# A195465 conjecture: a(n) > 0 for n > 1

Source: https://oeis.org/A195465

Credit: @max-otc

Claim: for every n ≥ 2, the least n-gap prime exists and is the lesser of a twin prime pair. This is equivalent to a(n) > 0, and also to all terms of A195325 being lesser twin primes.
Conventions: a prime p is an n-gap prime if, with q the next prime after p, there is no prime r with n*p < r < n*q (strict betweenness).
The statement includes the existence of a least n-gap prime for each n ≥ 2.
Not stated here: the sequence a(n) itself, which is equivalent to this claim.
-/

namespace OMA.S_oeis_a195465

/-- p is an n-gap prime: p is prime and, for q the next prime after p, no prime lies strictly between n*p and n*q. -/
def NGap (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, q.Prime → p < q → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    ∀ r : ℕ, n * p < r → r < n * q → ¬ r.Prime

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, IsLeast {p | NGap n p} p ∧ (p + 2).Prime := by
  sorry

end OMA.S_oeis_a195465
