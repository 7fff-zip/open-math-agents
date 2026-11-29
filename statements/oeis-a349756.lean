import Mathlib

/-!
# OEIS A349756: odd part of sigma(k) equals gcd(sigma(k), A003961(k))

Source: https://oeis.org/A349756
Credit: Sudharsan Rajendiran

A349756 lists the numbers `k` such that the odd part of `sigma(k)` is equal to
`gcd(sigma(k), A003961(k))`, where A003961 is fully multiplicative with `A003961(p) = nextprime(p)`
(the prime shift) and `sigma` is the sum of divisors. Antti Karttunen asked (Jul 23 2022), see also
the conjecture in A350072: is `1` the only square in this sequence? We state the conjectured
positive answer: every square term equals `1`.

Conventions: terms are positive integers `k`; `sigma(k) = Sum_{d | k} d`; the odd part of `s` is
`s / 2^(v_2(s))` with `v_2(s) = s.factorization 2`; `nextprime(p)` is the least prime greater than
`p`, written `Nat.nth Nat.Prime (Nat.primeCounting p)` (the primes `≤ p` are the first
`primeCounting p` primes, indexed from `0`); A003961 is
`k.factorization.prod (fun p e => nextprime(p)^e)`.
-/

namespace OMA.S_oeis_a349756

/-- The sum of divisors `sigma(k)`. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- The odd part of `s`: `s` divided by the largest power of `2` dividing it. -/
def oddPart (s : ℕ) : ℕ := s / 2 ^ (s.factorization 2)

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting p)

/-- A003961: the fully multiplicative prime shift, `p ↦ nextprime(p)`. -/
noncomputable def primeShift (k : ℕ) : ℕ := k.factorization.prod fun p e => nextPrime p ^ e

/-- `k` is a term of A349756. -/
def InSeq (k : ℕ) : Prop := 0 < k ∧ oddPart (sigma k) = Nat.gcd (sigma k) (primeShift k)

theorem main : ∀ k : ℕ, InSeq k → IsSquare k → k = 1 := by
  sorry

end OMA.S_oeis_a349756
