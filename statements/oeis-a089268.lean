import Mathlib

/-!
# A089268: Odd semiprimes m such that m-2 is composite.

Source: https://oeis.org/A089268
Credit: @sobrien032

Definition (Reinhard Zumkeller, 2003; offset `1,1`): A089268 lists in increasing order the odd
semiprimes `m` such that `m - 2` is composite. Indexing starts at 1, with `a(1) = 35`. The second
offset field records that the first term of magnitude greater than 1 is at position 1. The claim
is about which numbers occur, so `IsTerm` expresses membership directly.

A semiprime is a product of two positive primes, with repetitions allowed. A prime sum also
allows repeated primes. A natural number is composite when it is at least 2 and is not prime.
Every semiprime is at least 4, so subtraction by 2 has its ordinary integer value on all
semiprime candidates. The equivalence concerns every natural number `m`.

The conjecture (Michael B. Porter, February 8, 2013):
"Assuming Goldbach's conjecture that every even number greater than 2 is the sum of two primes,
these are the numbers that are the product of two primes but not the sum of two primes."

The separate comment `A087942(a(n)) = 0` lies outside the quoted characterization.
-/

namespace OMA.S_oeis_a089268

/-- A product of two primes, possibly equal. -/
def IsSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p * q = m

/-- A sum of two primes, possibly equal. -/
def IsPrimeSum (m : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m

/-- A natural number at least 2 that is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ Nat.Prime m

/-- Membership in A089268, as defined by the entry's name. -/
def IsTerm (m : ℕ) : Prop :=
  Odd m ∧ IsSemiprime m ∧ IsComposite (m - 2)

theorem main :
    (∀ n : ℕ, Even n → 2 < n → IsPrimeSum n) →
      ∀ m : ℕ, IsTerm m ↔ IsSemiprime m ∧ ¬ IsPrimeSum m := by
  sorry

end OMA.S_oeis_a089268
