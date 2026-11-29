import Mathlib

/-!
# OEIS A064237: numbers `k` such that `k! + 1` is divisible by a square

Source: https://oeis.org/A064237
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` such that `k! + 1` is divisible by a square (greater than `1`)
(offset 1: `4, 5, 7, 12, 23`, and also `229` and `562`; e.g. `4! + 1 = 5²`, `5! + 1 = 11²`, while
`6! + 1 = 721 = 7 · 103`). The entry states: the sequence is conjectured to be infinite.

Conventions:
* `k! + 1` is divisible by a square `> 1` exactly when it is not squarefree (Mathlib's
  `Squarefree`). The terms are positive integers `k ≥ 1`.
-/

namespace OMA.S_oeis_a064237

/-- The conjecture stated in the entry: there are infinitely many `k ≥ 1` such that `k! + 1` is
not squarefree. -/
theorem main : {k : ℕ | 1 ≤ k ∧ ¬ Squarefree (k.factorial + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a064237
