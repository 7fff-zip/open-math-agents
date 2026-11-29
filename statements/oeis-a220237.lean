import Mathlib

/-!
# A220237: Triangle read by rows: sorted terms of Collatz trajectories.

Source: https://oeis.org/A220237
Credit: @sobrien032

Conjecture: "T(n,1) = 1 if Collatz conjecture is true."

The Collatz map halves an even natural number and sends an odd one to `3*n + 1`.
The Collatz conjecture says that every positive starting value reaches 1 after
some number of steps, including zero steps for the starting value 1.

Row `n` sorts the Collatz trajectory from `n` through its first 1, inclusive
at both ends. This follows the entry's displayed examples and its Maple,
Mathematica and Haskell definitions. A006577(n) counts steps, so the row has
A006577(n) + 1 entries. The comment using A006577 as the last 1-based index
omits one entry. In particular, row 1 is `[1]`.

The flattened offset is `1,3`: the first term has index 1, and the first
term whose absolute value exceeds 1 is at position 3. The Haskell accessors
number rows and columns from 1. `T n k` has value `some x` for a defined
entry of value `x`, and `none` for an out-of-range coordinate or a start
with no finite trajectory ending at 1. Under the hypothesis every positive
start has such a trajectory. The conditional is the entry's only conjecture.
-/

namespace OMA.S_oeis_a220237

/-- The unaccelerated Collatz map. -/
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- Every positive starting value reaches 1 under the Collatz map. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, collatzStep^[k] n = 1

/-- The iterates from step zero through the least step that reaches 1. -/
def trajectory (n : ℕ) (h : ∃ k : ℕ, collatzStep^[k] n = 1) : List ℕ :=
  (List.range (Nat.find h + 1)).map (fun k => collatzStep^[k] n)

open Classical in
/-- The finite trajectory in increasing order, when it exists. -/
noncomputable def row (n : ℕ) : Option (List ℕ) :=
  if h : ∃ k : ℕ, collatzStep^[k] n = 1 then
    some ((trajectory n h).mergeSort (· ≤ ·))
  else none

/-- The entry in row `n`, column `k`, with both indices starting at 1. -/
noncomputable def T (n k : ℕ) : Option ℕ :=
  if 1 ≤ n ∧ 1 ≤ k then (row n).bind (fun xs => xs[k - 1]?) else none

/-- If the Collatz conjecture holds, the first entry of each positive row is 1. -/
theorem main : CollatzConjecture → ∀ n : ℕ, 1 ≤ n → T n 1 = some 1 := by
  sorry

end OMA.S_oeis_a220237
