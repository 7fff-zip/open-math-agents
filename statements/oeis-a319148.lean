import Mathlib

/-!
# A319148 conjecture: gcd(h(n), p(n+1)) = 1 for the Jacobsthal function of primorials

Source: https://oeis.org/A319148

Credit: @max-otc

Claim: with p(1)=2 the primes in order, p(n)# the n-th primorial and h(n) the Jacobsthal
function of p(n)#, gcd(h(n), p(n+1)) = 1 for all n ≥ 1.
Conventions: h(N) is the least m ≥ 1 such that every m consecutive positive integers contain
one coprime to N. p(k) is `Nat.nth Nat.Prime (k-1)`, so p(n+1) is `Nat.nth Nat.Prime n`.
n ranges over n ≥ 1.
-/

namespace OMA.S_oeis_a319148

/-- The primorial p(n)#: product of the first n primes. -/
noncomputable def primorialN (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- Jacobsthal function of N: least m ≥ 1 such that any m consecutive integers
contain one coprime to N. -/
noncomputable def jacobsthal (N : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, a < i ∧ i ≤ a + m ∧ Nat.Coprime i N}

theorem main : ∀ n : ℕ, 1 ≤ n →
    Nat.gcd (jacobsthal (primorialN n)) (Nat.nth Nat.Prime n) = 1 := by
  sorry

end OMA.S_oeis_a319148
