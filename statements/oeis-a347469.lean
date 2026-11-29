import Mathlib

/-!
# Intersections of two Beatty sequences

Source: https://oeis.org/A347469
Credit: @stoyanov-x

Let `s(k)` be the increasing enumeration of the positive integers occurring
both as `floor(n * sqrt 2)` and as `floor(m * sqrt 3)`. OEIS A347469 records
the indices `k` for which `s(k) = floor(k * sqrt 6)` and conjectures that there
are infinitely many such indices.
-/

namespace OMA.S_oeis_a347469

/-- A positive integer lies in both Beatty sequences for `sqrt 2` and
`sqrt 3`. -/
def IsCommonBeattyValue (x : ℕ) : Prop :=
  0 < x ∧
    (∃ n : ℕ, 1 ≤ n ∧ x = ⌊(n : ℝ) * Real.sqrt 2⌋₊) ∧
    ∃ n : ℕ, 1 ≤ n ∧ x = ⌊(n : ℝ) * Real.sqrt 3⌋₊

/-- The increasing enumeration of the common Beatty values. -/
noncomputable def s (k : ℕ) : ℕ :=
  by
    classical
    exact Nat.nth IsCommonBeattyValue k

/-- **OEIS A347469 conjecture.** The common Beatty value at position `k`
agrees with `floor(k * sqrt 6)` infinitely often. -/
theorem main :
    Set.Infinite {k : ℕ | s k = ⌊(k : ℝ) * Real.sqrt 6⌋₊} := by
  sorry

end OMA.S_oeis_a347469
