import Mathlib

/-!
# OEIS A267969: starting values of the 5x+1 map that reach a cycle avoiding 1

Source: https://oeis.org/A267969
Credit: Sudharsan Rajendiran

Consider the Collatz-like map `T`: if `x > 1` and `x` is odd, `x ↦ 5x + 1`; if `x` is even,
`x ↦ x / 2`. A267969 is the conjectured list of positive `k` whose trajectory under `T` eventually
reaches a cycle that does not contain `1`. As N. J. A. Sloane (Jan 2016) notes, the list is
conjectural in that there is no proof that it is complete as far as it goes (some numbers whose
trajectories seem to diverge, A267970, might in fact reach such a cycle).

We state that the 56 listed terms are complete as far as they go: a positive `k ≤ 526` has a
trajectory that reaches a cycle not containing `1` if and only if `k` is one of the listed terms.

Conventions: `T 1 = 1` (the rule `5x + 1` only applies to `x > 1`), so the only cycle through `1`
is the fixed point `1`. The trajectory of `k` reaches a cycle avoiding `1` iff there are `m` and
`p > 0` with `T^[m + p] k = T^[m] k` and `T^[i] k ≠ 1` for all `i`.
-/

namespace OMA.S_oeis_a267969

/-- The map: `x ↦ 5x + 1` for odd `x > 1`, `x ↦ x / 2` for even `x`, and `1 ↦ 1`. -/
def T (x : ℕ) : ℕ := if 1 < x ∧ x % 2 = 1 then 5 * x + 1 else if x % 2 = 0 then x / 2 else x

/-- The trajectory of `k` is eventually periodic and never reaches `1`. -/
def ReachesOtherCycle (k : ℕ) : Prop :=
  (∃ m p : ℕ, 0 < p ∧ T^[m + p] k = T^[m] k) ∧ ∀ i : ℕ, T^[i] k ≠ 1

/-- The listed terms of A267969. -/
def data : List ℕ :=
  [5, 10, 13, 17, 20, 26, 27, 33, 34, 40, 43, 52, 54, 66, 68, 80, 83, 86, 104, 105, 108, 132,
    136, 160, 166, 172, 181, 185, 208, 210, 211, 215, 216, 245, 263, 264, 269, 272, 275, 320, 329,
    332, 344, 362, 370, 416, 420, 422, 430, 432, 435, 453, 457, 463, 490, 526]

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 526 → (ReachesOtherCycle k ↔ k ∈ data) := by
  sorry

end OMA.S_oeis_a267969
