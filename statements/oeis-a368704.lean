import Mathlib

/-!
# OEIS A368704: greatest k whose arithmetic derivative is the n-th primorial

Source: https://oeis.org/A368704

Credit: @max-otc

Claim (David Corneth's conjecture): for n > 1, a(n) = p*q with p, q prime, p+q = A002110(n), p ≤ q, and q - p minimal among all such prime pairs.
Conventions: offset 1. The n-th primorial is the product of the first n primes, so primorial 1 = 2. The set of k with derivative equal to the primorial is finite, so sSup gives the greatest element, and 0 when the set is empty.
Not stated here: the remark that this depends on Goldbach's conjecture holding for primorials. Here the claim includes the existence of such a prime pair.
-/

namespace OMA.S_oeis_a368704

/-- Arithmetic derivative: d 0 = d 1 = 0, and d n = n * sum of e/p over prime powers p^e dividing n. -/
def arithDer (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else ∑ p ∈ n.primeFactors, n / p * n.factorization p

/-- The n-th primorial: product of the first n primes. -/
noncomputable def primorial' (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A368704: greatest k with arithmetic derivative equal to the n-th primorial, 0 if none. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | arithDer k = primorial' n}

theorem main : ∀ n : ℕ, 1 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
    p + q = primorial' n ∧
    (∀ p' q' : ℕ, p'.Prime → q'.Prime → p' ≤ q' → p' + q' = primorial' n → q - p ≤ q' - p') ∧
    a n = p * q := by
  sorry

end OMA.S_oeis_a368704
