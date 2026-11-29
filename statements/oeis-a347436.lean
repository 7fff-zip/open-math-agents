import Mathlib

/-!
# OEIS A347436: least odd number with exactly n decompositions as a sum of three primes

Source: https://oeis.org/A347436
Credit: Sudharsan Rajendiran

A347436(n) (offset 0) is the least odd number that has exactly `n` decompositions as the sum of
three primes, or `0` if there is no such odd number; the entries `0` are conjectural. The entry
(Robert Israel) remarks: assuming Goldbach's conjecture, if `k` is odd then
`A068307(k) >= pi(k-4) - pi((k-1)/2)`; using Pierre Dusart's bounds on `pi(x)` this implies, for
example, `A068307(k) >= 4292` for odd `k >= 10^5`; thus, on the assumption of Goldbach's
conjecture, the given entries of `0` are correct. We state these three consequences of Goldbach's
conjecture as a conjunction.

Conventions: `A068307(k)` (`r3 k`) is the number of triples of primes `p <= q <= r` with
`p + q + r = k`. Goldbach's conjecture: every even `n >= 4` is a sum of two primes. The inequality
is taken in `ℤ`, with `k - 4` truncated at `0` for `k < 4` (where `pi` of a negative number is `0`
anyway) and `(k-1)/2` the integer quotient. The listed entries equal to `0` are those with
`n` in `{18, 23, 26, 31, 32, 39, 40, 41, 44, 48, 51, 52, 56, 63, 64, 66, 67, 70, 71, 72}`;
an entry `0` is correct when no odd number has exactly `n` decompositions.
-/

namespace OMA.S_oeis_a347436

/-- A068307(k): the number of decompositions of `k` as `p + q + r` with primes `p <= q <= r`. -/
def r3 (k : ℕ) : ℕ :=
  ((Finset.Icc 0 k ×ˢ Finset.Icc 0 k ×ˢ Finset.Icc 0 k).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
      t.1 + t.2.1 + t.2.2 = k).card

/-- Goldbach's conjecture: every even number `n >= 4` is the sum of two primes. -/
def Goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- The indices `n` at which the listed data of A347436 are `0`. -/
def zeroIdx : Finset ℕ :=
  {18, 23, 26, 31, 32, 39, 40, 41, 44, 48, 51, 52, 56, 63, 64, 66, 67, 70, 71, 72}

theorem main :
    Goldbach →
      (∀ k : ℕ, Odd k →
        ((Nat.primeCounting (k - 4) : ℤ) - Nat.primeCounting ((k - 1) / 2)) ≤ (r3 k : ℤ)) ∧
      (∀ k : ℕ, Odd k → 10 ^ 5 ≤ k → 4292 ≤ r3 k) ∧
      (∀ n ∈ zeroIdx, ∀ k : ℕ, Odd k → r3 k ≠ n) := by
  sorry

end OMA.S_oeis_a347436
