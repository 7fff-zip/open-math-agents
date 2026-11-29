import Mathlib

/-!
# OEIS A230107: merging of digit-sum-addition trajectories

Source: https://oeis.org/A230107
Credit: Sudharsan Rajendiran

Define a sequence by b(1) = n, b(k+1) = b(k) + (sum of decimal digits of b(k)). A230107(n) is the
number of steps needed to reach a term of A004207 (the trajectory starting at 1), or -1 if it never
does. N. J. A. Sloane and Reinhard Zumkeller (Oct 2013) conjectured that the b sequence, for any
starting value `n`, eventually merges with one of A000004 (the zero sequence), A004207 (the
trajectory of 1), A016052 (the trajectory of 3) or A016096 (the trajectory of 9).

We state: for every `n ≥ 0`, either `n = 0` (whose trajectory is the zero sequence), or some iterate
of `n` equals some iterate of 1, 3 or 9 under the map `x ↦ x + digitsum(x)`. (For `n ≥ 1` the
trajectory is strictly increasing and never meets the zero sequence.)
-/

namespace OMA.S_oeis_a230107

/-- The map `x ↦ x + (sum of decimal digits of x)`. -/
def step (x : ℕ) : ℕ := x + (Nat.digits 10 x).sum

theorem main : ∀ n : ℕ, n = 0 ∨
    ∃ c ∈ ({1, 3, 9} : Finset ℕ), ∃ i j : ℕ, step^[i] n = step^[j] c := by
  sorry

end OMA.S_oeis_a230107
