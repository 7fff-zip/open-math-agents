import Mathlib

/-!
# OEIS A271725: concentric squares with a prime in each right angle

Source: https://oeis.org/A271725
Credit: @max-otc

Claim: there are infinitely many concentric squares (all centred at 5) with a prime at each of the four right angles.
Convention: following the OEIS comment, the square indexed by m has corner values 4m^2-10m+7, (2m-1)^2-2, 4m^2+1 and 4(m+1)^2-6(m+1)+1, and the conjecture is that infinitely many m make all four prime.
Natural-number subtraction is exact here: 4m^2+7 ≥ 10m, 2m-1 ≥ 1 with (2m-1)^2 ≥ 2 for m ≥ 2, and 4(m+1)^2+1 ≥ 6(m+1).
Not stated here: the geometric description of the distorted Ulam spiral. It is encoded only through the four polynomials.
-/

namespace OMA.S_oeis_a271725

/-- The four corner values of the square indexed by m, as given in the OEIS comment. -/
def corners (m : ℕ) : Fin 4 → ℕ
  | 0 => 4 * m ^ 2 + 7 - 10 * m
  | 1 => (2 * m - 1) ^ 2 - 2
  | 2 => 4 * m ^ 2 + 1
  | 3 => 4 * (m + 1) ^ 2 + 1 - 6 * (m + 1)

/-- There are infinitely many m ≥ 2 for which all four corner values are prime. -/
theorem main : Set.Infinite {m : ℕ | 2 ≤ m ∧ ∀ i : Fin 4, Nat.Prime (corners m i)} := by
  sorry

end OMA.S_oeis_a271725
