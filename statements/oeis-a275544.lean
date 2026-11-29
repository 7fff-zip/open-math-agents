import Mathlib

/-!
# A275544: Number of distinct terms at a given iteration of the Collatz (or 3x+1) map starting with 0.

Source: https://oeis.org/A275544
Credit: @sobrien032

Board conjecture:
> If one considers an algebraic approach to the Collatz conjecture, the tree of outcomes of the
> "Half Or Triple Plus One" process starting with a natural number n: · An empirical observation
> suggests that the same sequence of numbers arises if we analogously consider the 3n-1 problem
> (the Collatz conjecture can be referred to as the 3n+1 problem).

A275544 counts the distinct constant terms of the affine expressions in the entry's tree.
Evaluating each expression at the initial value 0 gives its constant term, so the outcome
sets start at `{0}`. At every step each value `x` contributes both `x / 2` and `3 * x + 1`.
Halving is exact and applies unconditionally, as in the entry's rational-arithmetic program.
The analogous procedure keeps the same initial value and halving branch and uses `3 * x - 1`
for the other branch. Outcomes are rational, including negative values in the minus variant.
Repeated values at the same depth count once.

The offset is `0,2`: depth 0 is the first index, and the second listed term is the first
greater than 1. The two counts are compared at every depth `i = 0, 1, 2, ...`, after exactly
`i` steps. The entry also discusses a necessary condition for Collatz cycles, a recurrence
involving A275545, and a nine-term coincidence with the tetranacci numbers.
-/

namespace OMA.S_oeis_a275544

/-- The distinct outcomes after exactly `i` steps from 0 with branches `x / 2` and `3 * x + c`. -/
def outcomes (c : ℚ) : ℕ → Finset ℚ
  | 0 => {0}
  | i + 1 => (outcomes c i).image (fun x => x / 2) ∪
      (outcomes c i).image (fun x => 3 * x + c)

/-- A275544(i), the number of distinct outcomes for the plus branch. -/
def a (i : ℕ) : ℕ := (outcomes 1 i).card

/-- The analogous count for the `3 * x - 1` branch. -/
def aMinus (i : ℕ) : ℕ := (outcomes (-1) i).card

/-- The plus and minus procedures give the same number of distinct outcomes at every depth. -/
theorem main : ∀ i : ℕ, a i = aMinus i := by
  sorry

end OMA.S_oeis_a275544
