import Mathlib

/-!
# A subadditivity conjecture for the twin prime counting function

Source: https://mathoverflow.net/questions/363012
Credit: @jarrettbranch

With `π_2(x) = #{primes p ≤ x : p + 2 is also prime}`, the question states (inspired by the second
Hardy–Littlewood conjecture) *Conjecture 1. One has π_2(x+y) ≤ π_2(x) + π_2(y) + 1 for all integer
x ≥ 2 and all integer y ≥ 2*, and asks whether it can be proved or refuted. (Its Conjecture 2, the
same inequality for `x, y ≥ K`, is a consequence and is not formalized separately.)

Conventions:
* `main` states Conjecture 1.
-/

namespace OMA.S_mo_363012

/-- `π_2(x)`. -/
def pi2 (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter fun p => p.Prime ∧ (p + 2).Prime).card

/-- Conjecture 1 of mo-363012. -/
theorem main : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → pi2 (x + y) ≤ pi2 x + pi2 y + 1 := by
  sorry

end OMA.S_mo_363012
