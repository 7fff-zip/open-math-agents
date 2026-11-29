import Mathlib

/-!
# A107393: a(n) = -1 if n is a prime, else a(n) = 1 if n is the sum of three odd primes, else a(n) = 2 if n is the sum of two primes, else a(n) = 0.

Source: https://oeis.org/A107393
Credit: @sobrien032

Giovanni Teofilatto defined the sequence in 2005. M. F. Hasler revised the definition in 2018.
The `%O` line is `0,5`. The first index is 0, and the fifth listed term, `a(4) = 2`,
is the first with absolute value greater than 1. The index is a natural number and the value
is an integer. The first applicable branch gives `-1` for a prime index, `1` for a sum of
three odd primes, `2` for a sum of two primes, and `0` otherwise. Primes may repeat in either sum.
The two-prime branch allows 2. In particular, `a(0) = a(1) = 0`, and `a(9) = 1`
because `9 = 3 + 3 + 3`, although `9 = 2 + 7` also holds.

The entry's comment:
"A less natural variant of A051034, which counts the minimal number of primes that add up to n.
The Goldbach conjecture implies that a(n) is nonzero for all n > 1."

The strong (binary) Goldbach conjecture says that every even natural number greater than 2
is the sum of two primes. This is the hypothesis used here. The comparison with A051034
describes the related sequence.
-/

namespace OMA.S_oeis_a107393

/-- A sum of two primes, with repetition allowed. -/
def SumTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- A sum of three odd primes, with repetition allowed. -/
def SumThreeOddPrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ r.Prime ∧ Odd r ∧ p + q + r = n

open Classical in
/-- A107393 at index `n`, using the entry's ordered cases. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n.Prime then -1
  else if SumThreeOddPrimes n then 1
  else if SumTwoPrimes n then 2
  else 0

/-- The strong Goldbach conjecture. -/
def StrongGoldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → SumTwoPrimes n

/-- Strong Goldbach implies that A107393 is nonzero at every index greater than 1. -/
theorem main : StrongGoldbach → ∀ n : ℕ, 1 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a107393
