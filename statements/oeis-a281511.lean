import Mathlib

/-!
# A sequence avoiding "additive" triple repeats (OEIS A281511)

Source: https://oeis.org/A281511
Credit: @jarrettbranch

A281511 is *the lexicographically earliest sequence of positive integers such that for all
k >= j >= 1, if a(n) = a(n + j) = a(n + k) then a(n + j + k) != a(n).* It begins
`1, 1, 2, 1, 2, 2, 3, 1, 3, 2, …`. The comments: *Conjecture: For all positive i, j, k there exists
some n such that a(n) = a(n + j) = a(n + k) = i.*

Conventions:
* Positions are indexed from `0`. The lexicographically earliest sequence is built greedily (a new
  value is always admissible, so the greedy choice never gets stuck): the term at position `N` is
  the least positive `m` such that there are no `j ≤ k` (`j ≥ 1`) and `p` with `p + j + k = N` and
  the terms at positions `p, p + j, p + k` all equal to `m`. This reproduces the data.
* `pre N` is the list of the first `N` terms and `a N = next (pre N)`.
-/

namespace OMA.S_oeis_a281511

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ ¬ ∃ p j k : ℕ, 1 ≤ j ∧ j ≤ k ∧ p + j + k = l.length ∧
    l.getD p 0 = m ∧ l.getD (p + j) 0 = m ∧ l.getD (p + k) 0 = m}

/-- The first `N` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A281511. -/
theorem main : ∀ i j k : ℕ, 0 < i → 0 < j → 0 < k →
    ∃ n, a n = i ∧ a (n + j) = i ∧ a (n + k) = i := by
  sorry

end OMA.S_oeis_a281511
