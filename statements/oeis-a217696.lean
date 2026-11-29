import Mathlib

/-!
# A217696: Let p = A002145(n) be the n-th prime of the form 4k+3, then a(n) is the smallest number such that p is the smallest prime of the form 4k+3 for which 4*a(n)+2-p is prime.

Source: https://oeis.org/A217696
Credit: @sobrien032

Definition (Lei Zhou, 2013). The OEIS offset 1,2 gives starting index 1 and marks
the second term as the first with absolute value greater than 1. A002145 also
starts at 1 and lists the primes congruent to 3 modulo 4 in increasing order,
beginning with 3, 7, 11. For the n-th such prime p, a(n) is the least positive
integer k for which p is the smallest prime r congruent to 3 modulo 4 with prime
complement 4*k+2-r. A prime complement is expressed by a natural prime q with
r + q = 4*k+2. Its congruence to 3 modulo 4 follows from that of r. Equal summands
are allowed, as in a(1) = 1 from 3 + 3. The sequence value is represented by
`some k` when it exists and by `none` when there is no qualifying k or n = 0.

The conjecture:
"It is conjectured that a(n) is defined for all positive integers."
-/

namespace OMA.S_oeis_a217696

/-- The primes of the form 4k+3. -/
def primeThreeModFour (p : ℕ) : Prop := p.Prime ∧ p % 4 = 3

/-- A002145(n), with one-based indexing for positive n. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth primeThreeModFour (n - 1)

/-- The complement of r in 4*k+2 is a prime. -/
def hasPrimeComplement (k r : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ r + q = 4 * k + 2

/-- The positive indices k for which p is the smallest eligible prime. -/
def qualifies (p k : ℕ) : Prop :=
  0 < k ∧ primeThreeModFour p ∧ hasPrimeComplement k p ∧
    ∀ r : ℕ, r < p → primeThreeModFour r → ¬ hasPrimeComplement k r

open Classical in
/-- A217696(n) is the least qualifying k, when defined. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if h : 1 ≤ n ∧ ∃ k, qualifies (prime n) k then some (Nat.find h.2) else none

/-- For every positive n, A217696(n) is defined. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, a n = some k := by
  sorry

end OMA.S_oeis_a217696
