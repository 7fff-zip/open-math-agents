import Mathlib.Data.Set.Card

/-!
# Numbers that can be written as a sum of three cubes in exactly one way

Source: https://mathoverflow.net/questions/320124

The question asks whether there are numbers with only one representation as a sum of three
cubes. In the comments the asker confirms that cubes of positive integers are meant; the
answer points to OEIS A025395, the numbers that are the sum of three positive cubes in exactly
one way.

Stated here: there is a positive integer `n` with exactly one representation
`n = a^3 + b^3 + c^3` by positive integers, counted up to order (`a ≤ b ≤ c`).
-/

namespace OMA.S_mo_320124

/-- Representations of `n` as a sum of three positive cubes, up to order. -/
def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = n}

theorem main : ∃ n : ℕ, 0 < n ∧ (reps n).ncard = 1 := by
  sorry

end OMA.S_mo_320124
