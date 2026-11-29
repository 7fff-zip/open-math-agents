import Mathlib

/-!
# OEIS A268483: infinitely many primes where balanced evil and odious prime counts tie

Source: https://oeis.org/A268483
Credit: Sudharsan Rajendiran

A268483 lists the primes `p` such that the numbers of primes not exceeding `p` in A268476
(balanced evil primes: primes with an even number of runs of 1's in their binary expansion) and
in A268477 (balanced odious primes: primes with an odd number of runs of 1's) are equal. The
entry (Vladimir Shevelev) conjectures that this sequence is infinite.

Conventions: the number of runs of 1's in the binary expansion of `n` is the number of positions
`i` with bit `i` of `n` equal to 1 and bit `i + 1` equal to 0 (each maximal run of 1's ends at
exactly one such position); positions `i ≤ n` suffice since `n < 2 ^ (n + 1)`.
-/

namespace OMA.S_oeis_a268483

/-- The number of runs of 1's in the binary expansion of `n`. -/
def runsOfOnes (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card

/-- The number of balanced evil primes (A268476) not exceeding `x`. -/
def evilCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ Even (runsOfOnes p))).card

/-- The number of balanced odious primes (A268477) not exceeding `x`. -/
def odiousCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ Odd (runsOfOnes p))).card

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ evilCount p = odiousCount p} := by
  sorry

end OMA.S_oeis_a268483
