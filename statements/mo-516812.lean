import Mathlib

/-!
# Composite repunits with a near-repunit prime in every base

Source: https://mathoverflow.net/questions/516812
Credit: @jarrettbranch

With `R_n(b) = (b^n - 1)/(b - 1)`, the question: *for every base b ≥ 2, do there always exist
integers n ≥ 3 and 1 ≤ k ≤ n-2 such that R_n(b) is composite and
R_n(b) - b^k = (b^n - 1)/(b - 1) - b^k is prime?*

Conventions:
* `R_n(b) = Σ_{i<n} b^i`; composite means `> 1` and not prime.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_516812

/-- The repunit `R_n(b)`. -/
def R (n b : ℕ) : ℕ := ∑ i ∈ Finset.range n, b ^ i

/-- The question of mo-516812, in the affirmative. -/
theorem main : ∀ b : ℕ, 2 ≤ b → ∃ n k : ℕ, 3 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧
    1 < R n b ∧ ¬ (R n b).Prime ∧ (R n b - b ^ k).Prime := by
  sorry

end OMA.S_mo_516812
