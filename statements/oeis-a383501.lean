import Mathlib

/-!
# A383501: terms of A382935, sorted

Source: https://oeis.org/A383501 and https://oeis.org/A382935.

A383501 lists the nonnegative integers without the digit 9 such that every odd digit except the
leftmost is immediately preceded by a larger digit. A382935 is the lexicographically earliest
sequence of distinct nonnegative integers such that, in the digit stream (ignoring commas), every
odd digit is preceded by a larger digit. OEIS conjecture (A383501): its terms are those of
A382935, sorted.

Encoding (same as the merged statement of the sibling entry oeis-a383248):
* `digitStep d e`: the rule between a digit `d` and the following digit `e`, namely if `e` is
  odd then `d > e`.
* `admissible n`: `n` has no digit 9 and the rule holds between consecutive digits of `n`
  (digits read from most to least significant). The number 0 has no digits and is admissible.
* `follows n m`: the rule holds across the boundary from the last digit of `n` to the first digit
  of `m` (the first and last digits of 0 are taken to be 0).
* `a`: the greedy sequence, each term the least unused admissible value that may follow the
  previous term, started from the seed previous term `0` (whose last digit 0 restricts nothing).
  Its first term is `a 0 = 0`, the source's a(1) = 0. The digit 9 can never occur in the stream,
  since it would need a larger previous digit. Greedy choice never reaches a dead end, because a
  fresh repdigit 88…8 can always follow and be followed. So `a` is A382935 indexed from 0.

The conjecture says the terms are distinct and their set is exactly the admissible numbers.
-/

namespace OMA.S_oeis_a383501

/-- The digit rule: if the digit `e` is odd, the previous digit `d` is larger than `e`. -/
def digitStep (d e : ℕ) : Prop := e % 2 = 1 → e < d

/-- A383501 membership: no digit 9, and every odd digit after the first is preceded by a larger
digit. -/
def admissible (n : ℕ) : Prop :=
  9 ∉ Nat.digits 10 n ∧
    ((Nat.digits 10 n).reverse).IsChain digitStep

/-- The leading decimal digit (0 for the number 0). -/
def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

/-- The last decimal digit (0 for the number 0). -/
def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

/-- The digit rule across the boundary between the term `n` and the next term `m`. -/
def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

/-- The least unused admissible value that may follow `previous`. -/
noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | admissible m ∧ m ∉ used ∧ follows previous m}

/-- The used terms and the previous term before step `n`. -/
noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 0)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

/-- A382935, indexed from zero (`a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The terms of A382935 are distinct and, as a set, are exactly the terms of A383501. -/
theorem main : Function.Injective a ∧
    ∀ m : ℕ, (∃ n : ℕ, a n = m) ↔ admissible m := by
  sorry

end OMA.S_oeis_a383501
