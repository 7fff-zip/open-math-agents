import Mathlib

/-!
# OEIS A090291: first occurrences in A090290

Source: https://oeis.org/A090291
Credit: Sudharsan Rajendiran

A090290 gives, for the n-th prime p, the least k such that 10^k - p is prime (or 0 if there is
none), and A090291(n) is the index of the first occurrence of n in A090290, or 0 if n does not
occur. The entry conjectures: no term is zero, i.e. every positive integer n occurs as a value of
A090290.

We state this directly, independently of the (inconsistent) offsets of the two entries: for every
n ≥ 1 there is a prime p such that 10^n - p is prime and 10^k - p is not prime for all k < n.

Conventions: subtraction is in ℕ; when 10^k ≤ p the truncated difference 10^k - p is 0,
which is not prime, matching the requirement that 10^k - p be a positive prime.
-/

namespace OMA.S_oeis_a090291

/-- The least exponent of the form 10^k - p (a prime) equals n: 10^n - p is prime and no smaller
exponent k gives a prime. (Truncated subtraction: 10^k - p = 0 is not prime when 10^k ≤ p.) -/
def LeastExp (p n : ℕ) : Prop :=
  (10 ^ n - p).Prime ∧ ∀ k < n, ¬ (10 ^ k - p).Prime

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ LeastExp p n := by
  sorry

end OMA.S_oeis_a090291
