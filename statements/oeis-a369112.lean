import Mathlib

/-!
# OEIS A369112: converse conjecture on prime signatures

Source: https://oeis.org/A369112
Credit: @max-otc

Claim: if m = A025487(n) (the least integer with its prime signature) is neither of the form b^e
(b > 0 nonprime, e > 1) nor 2^p (p prime, 2^p - 1 composite), then some number with the same
prime signature as m is 1 greater than a prime.
Conventions: m ranges over positive integers that are least among positive integers with their
prime signature (these are exactly the terms of A025487). The prime signature is the multiset of
exponents in the prime factorization.
-/

namespace OMA.S_oeis_a369112

/-- Prime signature of k: multiset of the exponents of its prime factorization. -/
def sig (k : ℕ) : Multiset ℕ :=
  k.primeFactors.val.map (fun p => k.factorization p)

/-- Conjecture: the converse of the stated condition for a(n) = -1. -/
theorem main : ∀ m : ℕ, 0 < m → (∀ k : ℕ, 0 < k → sig k = sig m → m ≤ k) →
    ¬ (∃ b e : ℕ, 0 < b ∧ ¬ b.Prime ∧ 1 < e ∧ m = b ^ e) →
    ¬ (∃ p : ℕ, p.Prime ∧ m = 2 ^ p ∧ ¬ (2 ^ p - 1).Prime) →
    ∃ k : ℕ, 0 < k ∧ sig k = sig m ∧ (k - 1).Prime := by
  sorry

end OMA.S_oeis_a369112
