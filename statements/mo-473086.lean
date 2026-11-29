import Mathlib

/-!
# Sumsets containing the first n squares

Source: https://mathoverflow.net/questions/473086
Credit: @jarrettbranch

If `A` is a set of integers with `A + A ⊇ {1^2, 2^2, …, n^2}`, then `|A| > n^{0.666}` for large `n`
(an AoPS problem). The question asks *if the bound could be improved to n^{1-ε}*.

Conventions:
* `A` is a finite set of integers and `A + A = {a + b : a, b ∈ A}`.
* `main` states the affirmative answer: for every `ε > 0`, for all sufficiently large `n`, such an
  `A` has more than `n^{1-ε}` elements.
-/

namespace OMA.S_mo_473086

/-- The question of mo-473086, in the affirmative. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℤ,
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = (k : ℤ) ^ 2) →
    (n : ℝ) ^ (1 - ε) < A.card := by
  sorry

end OMA.S_mo_473086
