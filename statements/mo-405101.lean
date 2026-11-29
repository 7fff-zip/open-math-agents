import Mathlib

/-!
# Lines through many points `(c^n, c^m)`

Source: https://mathoverflow.net/questions/405101
Credit: @jarrettbranch

For `c > 1` let `X ⊂ ℝ²` be the set of points `(c^n, c^m)`, `n, m ∈ ℤ`. The question asks for the
maximal number of points of `X` on a line `L` that is not horizontal, not vertical and does not pass
through `(0, 0)`, with `c` allowed to vary, and adds: *It would be great even to prove that such a
number is bounded* (the best examples have `4` points).

Conventions:
* Such a line is `y = α x + β` with `α ≠ 0` (not horizontal; a non-vertical line has this form) and
  `β ≠ 0` (not through the origin). A point of `X` on it is a pair `(n, m) ∈ ℤ²` with
  `c^m = α c^n + β` (`c ↦ c^n` is injective for `c > 1`, so pairs and points correspond).
* `main` states the boundedness: there is `M` such that for every `c > 1` and every such line, every
  finite set of points of `X` on the line has at most `M` elements.
-/

namespace OMA.S_mo_405101

/-- Boundedness, as asked in mo-405101. -/
theorem main : ∃ M : ℕ, ∀ c α β : ℝ, 1 < c → α ≠ 0 → β ≠ 0 → ∀ S : Finset (ℤ × ℤ),
    (∀ p ∈ S, c ^ p.2 = α * c ^ p.1 + β) → S.card ≤ M := by
  sorry

end OMA.S_mo_405101
