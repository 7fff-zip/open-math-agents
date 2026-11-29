import Mathlib

/-! MathOverflow 239546. The requested threshold depends only on ε and
is required to work for every real dilation c greater than one. The
difference of the two prime counts includes both interval endpoints. -/
namespace OMA.S_mo_239546

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 1 < c →
      let count : ℝ := (Nat.primeCounting ⌊c * n⌋₊ : ℝ) - Nat.primeCounting (n - 1)
      (c - 1 - ε) * n / Real.log n ≤ count ∧
        count ≤ (c - 1 + ε) * n / Real.log n := by sorry

end OMA.S_mo_239546
