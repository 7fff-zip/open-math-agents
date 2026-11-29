import Mathlib

/-!
# A089637: Smallest member of a pair of consecutive twin prime pairs that have exactly n primes between them.

Source: https://oeis.org/A089637
Credit: @sobrien032

Conjecture (David A. Corneth, Dec 27 2019):
"If this sequence is well defined then the Twin Prime Conjecture is true."

Definition (Cino Hilliard, 2004; offset 0,1): a twin prime pair has lower member `p`
and upper member `p + 2`, both prime. Consecutive pairs have lower members `p < q`
with no twin prime pair starting strictly between `p` and `q`. The prime count
uses the open interval from `p + 2` to `q`. In particular, the pairs `(3, 5)`
and `(5, 7)` are consecutive and have an empty interval between them.

At each index `n`, `a(n)` is the least lower member `p` of a consecutive pair
of twin prime pairs with exactly `n` primes between them. The relation `IsTerm`
represents this partial sequence by its graph. If no start qualifies, the index
has no value. The linked cutoff table uses 0 to mark terms above its search cutoff.

The first offset is 0, so the indices are all natural numbers, including 0.
The secondary offset 1 records that the first displayed term, `a(0) = 3`,
already has absolute value greater than 1. Well defined means that every
index has a least qualifying start. The Twin Prime Conjecture asserts that
infinitely many `p` start twin prime pairs.
-/

namespace OMA.S_oeis_a089637

/-- The lower member of a twin prime pair. -/
def TwinStart (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime

/-- The pair starting at `q` is the next twin prime pair after the one starting at `p`. -/
def ConsecutiveTwinStarts (p q : ℕ) : Prop :=
  TwinStart p ∧ TwinStart q ∧ p < q ∧ ¬ ∃ r, TwinStart r ∧ p < r ∧ r < q

/-- The number of primes strictly between the inner endpoints `p + 2` and `q`. -/
def primeCountBetween (p q : ℕ) : ℕ :=
  ((Finset.range q).filter fun r => p + 2 < r ∧ r.Prime).card

/-- `p` is the value of A089637 at index `n`. -/
def IsTerm (n p : ℕ) : Prop :=
  IsLeast {r : ℕ | ∃ q, ConsecutiveTwinStarts r q ∧ primeCountBetween r q = n} p

/-- Infinitely many natural numbers are lower members of twin prime pairs. -/
def TwinPrimeConjecture : Prop :=
  {p : ℕ | TwinStart p}.Infinite

theorem main : (∀ n : ℕ, ∃ p, IsTerm n p) → TwinPrimeConjecture := by
  sorry

end OMA.S_oeis_a089637
