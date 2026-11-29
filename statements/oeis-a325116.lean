import Mathlib

/-!
# A325116: longest run of consecutive even integers having exactly n divisors

Source: https://oeis.org/A325116
Credit: @trnorga

`A325116(n)` is the length of a longest maximal run of consecutive even integers each having
exactly `n` divisors; it is `0` when no such run exists (e.g. for `n = 1`, since no even number
has exactly one divisor). The entry records the bounds `14 <= a(24) <= 15` and the remark that
`Dickson's conjecture implies a(24) = 15`.

`main` states that conjectured value: the longest run of consecutive even integers having exactly
`24` divisors has length `15`. The upper bound `a(24) <= 15` is already proved in the entry, so the
open content is the existence of `15` consecutive positive even integers each with exactly `24`
divisors; the entry derives it only conditionally, from Dickson's conjecture. The related entry
A325117 (starts of the first maximal runs) records a run of `14` such integers starting below
`1010085195622895590495442`.

The definition was checked out of band against A325117: for every row of that table with an
explicit start, the run has exactly the tabulated length and cannot be extended on either side,
and the row lengths reproduce all `22` tabulated values of A325116 for `2 <= n <= 23`.
-/

namespace OMA.S_oeis_a325116

/-- `HasRun n k`: some `k` consecutive positive even integers all have exactly `n` divisors. -/
def HasRun (n k : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ i : ℕ, i < k → (2 * (m + i)).divisors.card = n

/-- The set of lengths of runs of consecutive positive even integers having exactly `n` divisors. -/
def runLengths (n : ℕ) : Set ℕ := {k : ℕ | HasRun n k}

/-- OEIS A325116 at `n = 24`: the longest run of consecutive even integers having exactly `24`
divisors has length `15` (conjectured; the entry derives it from Dickson's conjecture). -/
theorem main : IsGreatest (runLengths 24) 15 := by
  sorry

end OMA.S_oeis_a325116
