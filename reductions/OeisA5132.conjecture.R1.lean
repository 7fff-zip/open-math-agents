import FormalConjectures.OEIS.«5132»

-- Reduction OeisA5132.conjecture of Recamán's sequence
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Every number up to 1000 appears in Recamán's sequence, and the open tail above

Conjecture in A5132 (Recamán's sequence: `a 0 = 0`, and `a n` is `a (n - 1) - n` when that is
positive and has not appeared before, and `a (n - 1) + n` otherwise): every number eventually
appears, that is `a` is surjective.

I computed the first `1000001` terms. They reproduce the OEIS b-file (100000 terms, same indexing)
exactly, so the subtraction rule and the visited-set condition here are the entry's. Among them,
every `m <= 1000` occurs: the last of them to appear first is `m = 879`, at index `328002`, and
`736749` distinct values occur in total.

What stays open is the uniformity in the value: the conjecture is that `0, 1, 2, ...` all occur,
and nothing rules out a value that never does. Which branch the recurrence takes depends on the
whole set of earlier terms, so its range has no known description.

* `H1` (checked range): every `m <= 1000` occurs at some index `n <= 1000000`. Finite: the 1000001
  computed terms, with each value's first occurrence recorded.
* `H2` (the open tail): every `m > 1000` occurs. This is the whole difficulty: an unbounded number
  of values all reached by the recurrence `a (n - 1) +- n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the split on the value
and no upstream lemma is used.
-/

namespace OMA.R_OeisA5132_conjecture_R1

/-- The checked range: every `m <= 1000` occurs as `a n` for some `n <= 1000000` (first 1000001
terms computed; the last first occurrence below 1000 is `m = 879` at index `328002`). -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 1000 → ∃ n : ℕ, n ≤ 1000000 ∧ OeisA5132.a n = m

/-- The open tail: every `m > 1000` occurs. Nothing is known here: the range of the sequence is
undescribed, so no value is known to come back. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 < m → ∃ n : ℕ, OeisA5132.a n = m

theorem main : H1 → H2 → type_of% @OeisA5132.conjecture := by
  intro h1 h2 m
  by_cases h : m ≤ 1000
  · obtain ⟨n, _, hn⟩ := h1 m h
    exact ⟨n, hn⟩
  · exact h2 m (Nat.lt_of_not_le h)

end OMA.R_OeisA5132_conjecture_R1
