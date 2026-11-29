import Mathlib

/-!
# Longest 2-increasing sequences of triples (OEIS A341822)

Source: https://oeis.org/A341822
Credit: @jarrettbranch

A triple `(a_1, a_2, a_3)` is 2-less than `(b_1, b_2, b_3)` if `a_i < b_i` for at least two
coordinates `i`; a sequence of triples is 2-increasing if each term is 2-less than every later term.
`a(n)` is the length of the longest 2-increasing sequence of positive integer triples with entries
`≤ n` (Gowers–Long). It begins `1, 2, 4, 8, 10, 14, 17, 21, 27, 30, 35`. The comments: *It is
conjectured that a(n) <= n^{3/2} for all n.*

Conventions:
* Entries `1, …, n` are represented by `Fin n`. A sequence is a list `l`, 2-increasing when
  `l.Pairwise TwoLess`; `a n` is the supremum of the lengths of such lists (finite, since a
  2-increasing list has no repeated triple).
-/

namespace OMA.S_oeis_a341822

/-- `t` is 2-less than `u`. -/
def TwoLess {n : ℕ} (t u : Fin n × Fin n × Fin n) : Prop :=
  (t.1 < u.1 ∧ t.2.1 < u.2.1) ∨ (t.1 < u.1 ∧ t.2.2 < u.2.2) ∨ (t.2.1 < u.2.1 ∧ t.2.2 < u.2.2)

/-- `a(n)`: the length of the longest 2-increasing sequence. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ l : List (Fin n × Fin n × Fin n), l.length = k ∧ l.Pairwise TwoLess}

/-- The conjecture of A341822. -/
theorem main : ∀ n : ℕ, (a n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  sorry

end OMA.S_oeis_a341822
