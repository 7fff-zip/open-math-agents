import FormalConjectures.OEIS.«181391»

-- Reduction OeisA181391.conjecture of Van Eck's sequence (OEIS A181391)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Every number up to 1000 appears in Van Eck's sequence, and the open tail above

Conjecture in A181391 (Van Eck's sequence, `a 0 = 0` and `a n` is the distance to the previous
occurrence of `a (n - 1)`, or `0` if it is new): every number eventually appears, that is `a` is
surjective.

I computed the first `1000001` terms. They reproduce the OEIS b-file (100000 terms, shifted by one
because the b-file starts at index 1) exactly, so the recurrence here is the entry's. Among them,
every `m <= 1000` occurs: the last of them to appear first is `m = 820`, at index `59596`, and
`136528` distinct values occur in total.

What stays open is the uniformity in the value: the conjecture is that the sequence reaches every
`m`, that is that `0, 1, 2, ...` all occur, and nothing rules out a value that never comes back.
The sequence is defined by a look-back through its own history, so its range has no known
description.

* `H1` (checked range): every `m <= 1000` occurs at some index `n <= 1000000`. Finite: the 1000001
  computed terms, with each value's first occurrence recorded.
* `H2` (the open tail): every `m > 1000` occurs. This is the whole difficulty: an unbounded number
  of values all reached by a self-referential recurrence.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the split on the value
and no upstream lemma is used.
-/

namespace OMA.R_OeisA181391_conjecture_R1

/-- The checked range: every `m <= 1000` occurs as `a n` for some `n <= 1000000` (first 1000001 terms
computed; the last first occurrence below 1000 is `m = 820` at index `59596`). -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 1000 → ∃ n : ℕ, n ≤ 1000000 ∧ OeisA181391.a n = m

/-- The open tail: every `m > 1000` occurs. Nothing is known here: the range of the sequence is
undescribed, so no value is known to come back. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → ∃ n : ℕ, OeisA181391.a n = m

theorem main : H1 → H2 → type_of% @OeisA181391.conjecture := by
  intro h1 h2 m
  by_cases h : m ≤ 1000
  · obtain ⟨n, _, hn⟩ := h1 m h
    exact ⟨n, hn⟩
  · exact h2 m (Nat.lt_of_not_le h)

end OMA.R_OeisA181391_conjecture_R1
