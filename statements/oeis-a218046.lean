import Mathlib

/-!
# A218046: primes p such that 8p + 2r is a primorial for some
twin-prime r

Source: https://oeis.org/A218046
Credit: @gaudinfrederic

Definition (OEIS): primes `p` such that `8 * p + 2 * r` is a primorial
for some `r` in `A006512`, the sequence of greater members of twin
prime pairs; equivalently `b# / 2 = 4 * p + r` for some primorial
`b#` and some twin prime pair `(r - 2, r)`.

Conjecture (verbatim in the entry): "I conjecture that this sequence
(and therefore the sequence of twin primes) is infinite." `main`
states that the set of such primes `p` is infinite.

## Encoding

* `IsPrimorial m`: `m` is the product of the first `k` primes for some
  `k` (`k = 0` gives the empty product `1`), matching `A002110`.
* `r` is the greater member of a twin prime pair: `r - 2` and `r`
  both prime.
-/

namespace OMA.S_oeis_a218046

/-- `m` is a primorial: the product of the first `k` primes for some
`k`. -/
def IsPrimorial (m : ℕ) : Prop :=
  ∃ k : ℕ, m = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The conjecture in A218046: infinitely many primes `p` satisfy
`8 * p + 2 * r` being a primorial for some greater twin prime
`r`. -/
theorem main :
    {p : ℕ | Nat.Prime p ∧ ∃ r : ℕ, Nat.Prime (r - 2) ∧ Nat.Prime r ∧
      IsPrimorial (8 * p + 2 * r)}.Infinite := by
  sorry

end OMA.S_oeis_a218046
