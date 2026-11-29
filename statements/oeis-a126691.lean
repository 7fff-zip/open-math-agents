import Mathlib

/-!
# A126691: Prime numbers p such that 100-p is also a prime

Source: https://oeis.org/A126691
Credit: @xor2k

The catalogue row reads: Suggested by the Goldbach Conjecture. This is a remark; the Goldbach
conjecture itself is NOT formalized. The entry (Tomas Xordan, Feb 14 2007) has keywords fini and
full: it asserts that the sequence is finite and that its DATA field lists all of its terms,

  3, 11, 17, 29, 41, 47, 53, 59, 71, 83, 89, 97.

Formalized claim: a natural number `p` is a term (`p` and `100 - p` are both prime) if and only if
it is one of these twelve numbers. (In particular 100 is a sum of two primes, the instance of the
Goldbach conjecture that suggested the entry.)

Conventions:
* `p` is a term iff `p` and `100 - p` are both prime. Natural subtraction truncates to `0` for
  `p > 100`, and `0` is not prime, so this agrees with the integer reading.
* Numeric check: the terms computed from this definition (python, trial division, all p < 300) are
  3, 11, 17, 29, 41, 47, 53, 59, 71, 83, 89, 97; compared with DATA: identical for all 12 terms.
-/

namespace OMA.S_oeis_a126691

/-- `p` is a term of A126691: `p` and `100 - p` are both prime. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ (100 - p).Prime

/-- A126691 is finite and its terms are exactly 3, 11, 17, 29, 41, 47, 53, 59, 71, 83, 89, 97. -/
theorem main :
    ∀ p : ℕ, IsTerm p ↔ p ∈ ({3, 11, 17, 29, 41, 47, 53, 59, 71, 83, 89, 97} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a126691
