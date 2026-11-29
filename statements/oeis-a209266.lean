import Mathlib

/-!
# A209266: 3-prime arithmetic progressions with 5-smooth gaps around the n-th prime

`a(n)` is the number of three-term arithmetic progressions of primes
`prime(n) - j, prime(n), prime(n) + j` around the `n`-th prime whose common difference `j` is a
5-smooth number (that is, `j` has no prime factor exceeding 5).

The entry's Mathematica program is

    Table[p = Prime[i]; ct = 0;
      Do[If[(PrimeQ[p - j]) && (PrimeQ[p + j]),
           f = Last[FactorInteger[j]][[1]]; If[f <= 5, ct++]], {j, 2, p, 2}]; ct, {i, 3, 89}]

so `a(n)` counts the even `j` with `2 <= j <= prime(n)` for which `prime(n) - j` and
`prime(n) + j` are both prime and every prime factor of `j` is at most 5. This is the definition
below, with `prime(n)` read off as `Nat.nth Nat.Prime (n - 1)`.

The conjecture recorded in the entry is `a(n) > 0`, attributed to the conjecture of A211376 that a
5-smooth `k` with `prime(n) - k` and `prime(n) + k` prime exists for all `n > 2`. The program above
and the b-file both begin at `n = 3`: `a(1) = a(2) = 0`, since no such progression exists around
`2` or `3`. The claim is therefore stated for `n >= 3`, the range of A211376, and agrees with every
one of the first 150 terms of the b-file (in particular `a(11) = 1`, `a(43) = 4`, `a(46) = 2`, and
the only zeros among the 10000 listed terms are at `n = 1, 2`).

Conjecture 1 of A211376 is a strictly stronger statement (it pins the smallest such `k`); only the
existence part, i.e. `a(n) > 0`, is claimed here.

*References:*
- [A209266](https://oeis.org/A209266)
- [A211376](https://oeis.org/A211376)
-/

namespace OMA.S_oeis_a209266

/-- The `n`-th prime, indexed from 1: `p n = prime(n)`, so `p 1 = 2`. -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `j` is 5-smooth: every prime factor of `j` is at most 5. -/
def Smooth5 (j : ℕ) : Prop := ∀ q ∈ j.primeFactors, q ≤ 5

/-- `a n` is the number of even `j` with `2 ≤ j ≤ p n` such that `p n - j` and `p n + j` are both
prime and `j` is 5-smooth. This reproduces the Mathematica program of A209266, where the largest
prime factor of `j` is tested against 5. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 (p n)).filter fun j =>
    (2 ∣ j ∧ Nat.Prime (p n - j) ∧ Nat.Prime (p n + j) ∧ Smooth5 j)).card

/-- A209266: for every `n ≥ 3` there is at least one three-term arithmetic progression of primes
with 5-smooth common difference centred at the `n`-th prime. -/
theorem main : ∀ n : ℕ, 3 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a209266
