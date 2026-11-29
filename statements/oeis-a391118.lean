import Mathlib

/-!
# Gaps between integers with a divisor in (n, 2n) (OEIS A391118)

Source: https://oeis.org/A391118
Credit: @jarrettbranch

Let `B_n = {b_1 < b_2 < …}` be the set of those integers in `[n, n^2]` which have a divisor in
`(n, 2n)`, and let `a(n)` be the largest gap `b_{i+1} - b_i`. The comments recall the
*Conjecture of Erdős: a(n) <= (log(n))^O(1).*

Conventions:
* `B n` is the set of `b ∈ [n, n^2]` with a divisor `d`, `n < d < 2n`.
* "`a(n) ≤ (log n)^{O(1)}`" is stated as: there is `C` such that for all `n ≥ 3`, every `b ∈ B_n`
  that is not the largest element has a next element of `B_n` within distance `(log n)^C`.
-/

namespace OMA.S_oeis_a391118

/-- The set `B_n`. -/
def B (n : ℕ) : Set ℕ := {b | n ≤ b ∧ b ≤ n ^ 2 ∧ ∃ d, n < d ∧ d < 2 * n ∧ d ∣ b}

/-- The conjecture of Erdős quoted in A391118. -/
theorem main : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ b ∈ B n, (∃ b'' ∈ B n, b < b'') →
    ∃ b' ∈ B n, b < b' ∧ ((b' - b : ℕ) : ℝ) ≤ Real.log n ^ C := by
  sorry

end OMA.S_oeis_a391118
