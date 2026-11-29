import Mathlib

/-!
# A236228: Number of solutions (x,y,z) to the Diophantine equation 2^x + p^y = z^2 where p = prime(n).

Source: https://oeis.org/A236228
Credit: @sobrien032

Definition (Michel Lagneau, 2014; offset 2): `prime n` is the `n`-th prime, with
`prime 1 = 2` and `prime 2 = 3`. The sequence starts at `n = 2`, so its primes
are the odd primes. In the OEIS offset `2,1`, the second number records the
position of the first term of absolute value at least 2.

For each `n ≥ 2`, `a n` counts the triples of natural numbers `(x,y,z)` with
`2^x + (prime n)^y = z^2`. Both exponents may be zero, and `z` is the
nonnegative square root. The equation forces `z` to be positive. The count
uses extended natural numbers, where finite counts have their usual values.
The entry's search bounds describe how the listed terms were computed.

Conjecture (Jean-François Alcover, January 24, 2014):
"The maximum x should be at least 30 because of the identity 2^30 + (2^16+1)^1 = (2^15+1)^2 involving the conjectured greatest prime Fermat number 2^16+1 = 65537."

The identity supports the reading that some solution over the full range
of indices has `x ≥ 30`. The separate conjecture that 65537 is the greatest
Fermat prime is mentioned as context for the witness.
-/

namespace OMA.S_oeis_a236228

/-- The `n`-th prime in the usual one-based enumeration. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The triples solving the entry's equation at index `n`. -/
def solutions (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 2 ^ t.1 + (prime n) ^ t.2.1 = t.2.2 ^ 2}

/-- The number of solutions at an OEIS index `n ≥ 2`. -/
noncomputable def a (n : ℕ) : ℕ∞ := (solutions n).encard

/-- Some solution at an index of A236228 has exponent `x` at least 30. -/
theorem main : ∃ n ≥ 2, ∃ x ≥ 30, ∃ y z : ℕ, (x, y, z) ∈ solutions n := by
  sorry

end OMA.S_oeis_a236228
