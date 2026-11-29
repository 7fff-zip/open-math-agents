import Mathlib

/-!
# OEIS A161622: limit of ratios of prime counts in consecutive square intervals

Source: https://oeis.org/A161622
Credit: @max-otc

Claim: with R(n) = (π((n+1)^2) - π(n^2)) / (π((n+2)^2) - π(n^2)), the limit of R(n) as n → ∞ is 1/2.
Conventions: π is Nat.primeCounting (primes ≤ x); n ≥ 1 is the OEIS offset, and R is evaluated in ℚ and ℝ.
The sequence a(n) is the denominator of R(n) in lowest terms (offset 1).
Not stated here: the remark that this implies Legendre's conjecture.
-/

namespace OMA.S_oeis_a161622

/-- The ratio R(n) as a rational number. -/
def Rq (n : ℕ) : ℚ :=
  ((Nat.primeCounting ((n + 1) ^ 2) - Nat.primeCounting (n ^ 2) : ℕ) : ℚ) /
  ((Nat.primeCounting ((n + 2) ^ 2) - Nat.primeCounting (n ^ 2) : ℕ) : ℚ)

/-- A161622: denominator of R(n) in lowest terms, for n ≥ 1. -/
def a (n : ℕ) : ℕ := (Rq n).den

/-- The ratio R(n) as a real number. -/
noncomputable def R (n : ℕ) : ℝ := (Rq n : ℝ)

theorem main : Filter.Tendsto R Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a161622
