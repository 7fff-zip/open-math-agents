import Mathlib

/-!
# A058213: Triangular arrangement of solutions of phi(x) = 2^n (n >= 0), where phi=A000010 is Euler's totient function.

Source: https://oeis.org/A058213
Credit: @luciusacarr

The entry (data 1, 2, 3, 4, 6, 5, 8, 10, 12, 15, ...) records the claim: phi(x) is a power of 2
if and only if x is a power of 2 multiplied by a product of distinct Fermat primes. So if, as is
conjectured, there are only 5 Fermat primes, then there are only 32 possibilities for the odd
part of x, namely the divisors of 2^32-1, given in A004729.

Reading of the source:
* A Fermat prime is a prime of the form 2^(2^k) + 1 (k >= 0); the five known ones are
  3, 5, 17, 257, 65537. The hypothesis there are only 5 Fermat primes is stated as: the set of
  Fermat primes has exactly 5 elements (`Set.ncard`; an infinite set would have ncard 0).
* The odd part of x >= 1 is x / 2^v where 2^v is the largest power of 2 dividing x.
* The claim (the conditional consequence that the comment draws): under that hypothesis, the set
  of odd parts of the positive integers x with phi(x) a power of 2 is exactly the set of
  divisors of 2^32 - 1 = 3 * 5 * 17 * 257 * 65537 (of which there are 32). The first sentence
  (the classical characterization of phi(x) = 2^n) is the known fact the comment builds on.
-/

namespace OMA.S_oeis_a058213

/-- The odd part of `x`: `x` divided by the largest power of 2 dividing it. -/
def oddPart (x : ℕ) : ℕ := x / 2 ^ x.factorization 2

/-- The Fermat primes: primes of the form `2^(2^k) + 1`. -/
def FermatPrimes : Set ℕ := {p | p.Prime ∧ ∃ k : ℕ, p = 2 ^ 2 ^ k + 1}

theorem main : FermatPrimes.ncard = 5 →
    {m | ∃ x, 0 < x ∧ (∃ n, Nat.totient x = 2 ^ n) ∧ oddPart x = m} = {d | d ∣ 2 ^ 32 - 1} := by
  sorry

end OMA.S_oeis_a058213
