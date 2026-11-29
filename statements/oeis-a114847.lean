import Mathlib

/-!
# A114847: Primes that can be partitioned as sum of k primes, where k is the number of digits in n-th prime.

Source: https://oeis.org/A114847
Credit: @sobrien032

Definition (Giovanni Teofilatto, 2006; OEIS offset `1,1`). Read the name as a filter of
the primes in increasing order. For each candidate `prime n`, with `n ≥ 1` and
`prime 1 = 2`, take `k` to be the number of decimal digits of that candidate, without
leading zeros. Keep it if it is a sum of exactly `k` primes. Repetitions are allowed,
and the order of summands is immaterial. For `k = 1` the candidate itself is a valid
partition. The kept primes form A114847, whose first term is 2 at index 1. Since 2
already exceeds 1, the second component of the OEIS offset is also 1. For example,
the eleventh kept prime, 101 = 2 + 2 + 97, uses three summands because 101 has three
digits.

A000040 is the increasing sequence of primes. The comment compares the sets of
values, which determine the two increasing enumerations after the specified deletions.
Goldbach's weak conjecture is the assertion that every odd integer greater than 5
is a sum of three primes, with repetitions allowed.

Conjecture (Charles R. Greathouse IV, November 15, 2010):
"Under Goldbach's weak conjecture, this sequence is precisely A000040 \ {11, 17, 23, 29, 37, 41, 47, 53, 59, 67, 71, 79, 83, 89, 97}."
-/

namespace OMA.S_oeis_a114847

/-- The `n`-th prime for `n ≥ 1`, counted from `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The number of decimal digits of a positive candidate. -/
def digitCount (p : ℕ) : ℕ := (Nat.digits 10 p).length

/-- There is a partition of `p` into exactly `k` prime summands. -/
def HasPrimePartition (p k : ℕ) : Prop :=
  ∃ parts : List ℕ, parts.length = k ∧ (∀ q ∈ parts, q.Prime) ∧ parts.sum = p

/-- The set of terms of the increasing sequence A114847 of offset 1. -/
def terms : Set ℕ :=
  {p | ∃ n : ℕ, 1 ≤ n ∧ prime n = p ∧ HasPrimePartition p (digitCount p)}

/-- The three-prime form of weak Goldbach. -/
def WeakGoldbach : Prop :=
  ∀ m : ℕ, 5 < m → Odd m →
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

/-- The fifteen exceptions listed in the OEIS comment. -/
def exceptions : Finset ℕ :=
  {11, 17, 23, 29, 37, 41, 47, 53, 59, 67, 71, 79, 83, 89, 97}

theorem main : WeakGoldbach → terms = {p : ℕ | p.Prime} \ (exceptions : Set ℕ) := by
  sorry

end OMA.S_oeis_a114847
