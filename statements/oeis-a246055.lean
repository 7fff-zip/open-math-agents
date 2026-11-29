import Mathlib

/-!
# OEIS A246055: Mean-median map (Shultz-Shiflett strong terminating conjecture)

Source: https://oeis.org/A246055
Credit: Sudharsan Rajendiran

A246055 lists denominators of the first rational corners of the limit function `m(x)` of the
mean-median map. The map: start with the multiset `{0, x, 1}` and repeatedly append a new number
chosen so that the mean of the enlarged multiset equals the median of the current one. The entry
records the conjecture of Shultz and Shiflett that for all real `x` this process ends after
finitely many steps. We state it: for every real `x`, the sequence of medians of the multisets
produced from `{0, x, 1}` is eventually constant.

Conventions: the multiset after `k` steps is the list `terms x k` (length `k + 3`). The median of a
list of length `m` is the middle element of its sorted version if `m` is odd, and the average of
the two middle elements if `m` is even. If `l` has length `m`, sum `S` and median `M`, the next term
is `(m + 1) M - S`, which makes the mean of the `m + 1` numbers equal to `M`. The process ends
after finitely many steps exactly when the medians become constant (from then on every new term
equals that median).
-/

namespace OMA.S_oeis_a246055

/-- The median of a finite list of reals. -/
noncomputable def median (l : List ℝ) : ℝ :=
  let s := l.insertionSort (· ≤ ·)
  if l.length % 2 = 1 then s.getD (l.length / 2) 0
  else (s.getD (l.length / 2 - 1) 0 + s.getD (l.length / 2) 0) / 2

/-- The next term of the mean-median map: the mean of `l ++ [next l]` is the median of `l`. -/
noncomputable def next (l : List ℝ) : ℝ := (l.length + 1 : ℝ) * median l - l.sum

/-- The list of numbers after `k` steps of the mean-median map started at `{0, x, 1}`. -/
noncomputable def terms (x : ℝ) : ℕ → List ℝ
  | 0 => [0, x, 1]
  | k + 1 => terms x k ++ [next (terms x k)]

theorem main : ∀ x : ℝ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → median (terms x k) = median (terms x N) := by
  sorry

end OMA.S_oeis_a246055
