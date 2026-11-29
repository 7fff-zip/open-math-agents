import Mathlib

/-!
# OEIS A063719: numbers n such that usigma(cototient(n)) is prime

Source: https://oeis.org/A063719
Credit: Sudharsan Rajendiran

A063719 lists the numbers `n` such that `usigma(n - phi(n))` is prime, where `usigma` is the sum
of unitary divisors. David Wasserman (Jul 09 2002) notes that a prime value of `usigma` must be a
Fermat prime and that, if the conjecture that there are only 5 Fermat primes is true, the sequence
has no more terms than the 17 listed. We state this implication: if every Fermat prime
`2^(2^m) + 1` has `m ≤ 4`, then the set of such `n` is exactly the 17 listed terms.

Conventions: `usigma x` is the sum of the divisors `d` of `x` with `gcd(d, x/d) = 1`
(so `usigma 0 = 0`, which is not prime); the cototient is `n - Nat.totient n`; `n ≥ 1`.
-/

namespace OMA.S_oeis_a063719

/-- The sum of unitary divisors of `x`. -/
def usigma (x : ℕ) : ℕ := ∑ d ∈ x.divisors.filter (fun d => Nat.Coprime d (x / d)), d

/-- The defining property of A063719. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ (usigma (n - Nat.totient n)).Prime

/-- The conjecture that there are only five Fermat primes, `F_0, ..., F_4`. -/
def OnlyFiveFermatPrimes : Prop := ∀ m : ℕ, (2 ^ (2 ^ m) + 1).Prime → m ≤ 4

theorem main :
    OnlyFiveFermatPrimes →
      {n : ℕ | IsTerm n} = {4, 6, 8, 24, 28, 32, 384, 448, 496, 508, 512, 98304, 114688,
        126976, 130048, 131056, 131072} := by
  sorry

end OMA.S_oeis_a063719
