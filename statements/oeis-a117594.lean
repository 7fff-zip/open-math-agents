import Mathlib

/-!
# OEIS A117594: numbers whose fifth powers are closer to cubes than to squares

Source: https://oeis.org/A117594
Credit: Sudharsan Rajendiran

A117594 lists the numbers n whose fifth powers are closer to cubic numbers than to square numbers;
numbers which are cubes themselves are excluded as trivial. T. D. Noe (Apr 07 2006) remarks that it
appears that this sequence is infinite. We state this conjecture.

Conventions: n is a term iff n is not a cube and some cube c^3 is strictly closer to n^5 than
every square s^2 (equivalently, the distance from n^5 to the nearest cube is less than the distance
to the nearest square, as in the Mathematica program); distances are taken in ℤ.
-/

namespace OMA.S_oeis_a117594

/-- n is a term of A117594. -/
def IsTerm (n : ℕ) : Prop :=
  (¬ ∃ m : ℕ, m ^ 3 = n) ∧
    ∃ c : ℕ, ∀ s : ℕ, |((n : ℤ) ^ 5 - (c : ℤ) ^ 3)| < |((n : ℤ) ^ 5 - (s : ℤ) ^ 2)|

theorem main : {n : ℕ | IsTerm n}.Infinite := by
  sorry

end OMA.S_oeis_a117594
