import Mathlib

/-!
# The factor-counting sequence

Source: https://mathoverflow.net/questions/376929
Credit: @jarrettbranch

Start with `1` and, at each step, append the number of entries already in the sequence that are
factors of the last one: `1, 1, 2, 3, 3, 4, 4, 5, 3, 5, 4, 6, 7, 3, …` (OEIS A124056). The question
asks: *Is it true that every natural number appears in `F`?*

Conventions:
* `pre n` is the list of the first `n + 1` terms and `F n` is its last entry (`F 0 = 1`). The count
  includes the last entry itself (it divides itself), which matches the listed terms.
* "Natural number" means positive integer (all terms are `≥ 1`). `main` states that every positive
  integer appears.
-/

namespace OMA.S_mo_376929

/-- The next term after the list `l`. -/
def next (l : List ℕ) : ℕ := l.countP fun x => decide (x ∣ l.getLastD 1)

/-- The first `n + 1` terms. -/
def pre : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pre n ++ [next (pre n)]

/-- The `n`-th term, from `n = 0`. -/
def F (n : ℕ) : ℕ := (pre n).getLastD 1

/-- Every positive integer appears in the sequence. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n, F n = m := by
  sorry

end OMA.S_mo_376929
