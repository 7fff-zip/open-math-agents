import Mathlib

/-!
# OEIS A297475: totients whose smallest totient preimage divides the largest

Source: https://oeis.org/A297475
Credit: Sudharsan Rajendiran

A297475 lists the numbers `k` such that `phi(x) = k` for more than one value of `x`, and the smallest
such `x` divides the largest. The entry states two conjectures (checked to `k = 2 * 10^5`):
1. the number of solutions of `phi(x) = k`, excluding the two endpoints (smallest and largest
   solution), is always `0` or an odd number;
2. if both endpoints are divisible by `5`, then the number of solutions (for `k` not in A007366,
   i.e. `k` with not exactly two solutions) is of the form `4m + 1`.

Conventions: the solution set is `S(k) = {x : ℕ | 0 < x ∧ phi(x) = k}` (finite for `k ≥ 1`), its
endpoints are `sInf (S k)` and `sSup (S k)`. Conjecture 1 says `|S(k)| - 2` is `0` or odd, i.e.
`|S(k)| = 2` or `|S(k)|` is odd. In conjecture 2 we read the number of solutions as the full count
`|S(k)|` (this is the reading matching the data: for `k = 8, 128, 368, 416` the counts are
`5, 9, 5, 5`), and excluding A007366 means `|S(k)| ≠ 2`. Both are stated as a conjunction.
-/

namespace OMA.S_oeis_a297475

/-- The set of solutions `x ≥ 1` of `phi(x) = k`. -/
def S (k : ℕ) : Set ℕ := {x : ℕ | 0 < x ∧ Nat.totient x = k}

/-- `k` is a term of A297475: `phi(x) = k` has more than one solution and the smallest solution
divides the largest. -/
def InSeq (k : ℕ) : Prop := 1 < (S k).ncard ∧ sInf (S k) ∣ sSup (S k)

theorem main :
    (∀ k : ℕ, InSeq k → (S k).ncard = 2 ∨ Odd (S k).ncard) ∧
      (∀ k : ℕ, InSeq k → 5 ∣ sInf (S k) → 5 ∣ sSup (S k) → (S k).ncard ≠ 2 →
        (S k).ncard % 4 = 1) := by
  sorry

end OMA.S_oeis_a297475
