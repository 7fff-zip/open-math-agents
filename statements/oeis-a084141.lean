import Mathlib

/-!
# A084141: infinitely many k with exactly one m > 0 having k primes strictly between m and 2m

Source: https://oeis.org/A084141

Credit: @max-otc

The claim is the conjecture that there are infinitely many k such that there is exactly one m > 0 with exactly k primes strictly between m and 2m (that is, A084138(k) = 1).
Conventions: k ranges over ℕ (k = 0 is included, matching the OEIS term 0, with m = 1 as the unique witness); primes are counted in the open interval (m, 2m).
Not stated here: the remark that the calculation relies on Pi(2m) - Pi(m) > m/(3 log m) for m ≥ 5.
-/

namespace OMA.S_oeis_a084141

/-- Number of primes p with m < p < 2m. -/
def cnt (m : ℕ) : ℕ := ((Finset.Ioo m (2 * m)).filter Nat.Prime).card

theorem main : Set.Infinite {k : ℕ | ∃! m : ℕ, 0 < m ∧ cnt m = k} := by
  sorry

end OMA.S_oeis_a084141
