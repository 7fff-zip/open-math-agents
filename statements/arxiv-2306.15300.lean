import Mathlib

namespace OMA.S_arxiv_2306_15300

/-- A prime number lying in the interval `(n, 2n]`. -/
def IsBertrandPrime (n p : ℕ) : Prop :=
  Nat.Prime p ∧ n < p ∧ p ≤ 2 * n

theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, IsBertrandPrime n p := by sorry

end OMA.S_arxiv_2306_15300
