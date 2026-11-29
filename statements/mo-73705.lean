import Mathlib

/-! MathOverflow 73705. The logarithm with imaginary part in (0, 2π)
is specified by its graph, so the positive real branch cut is excluded. -/
namespace OMA.S_mo_73705

noncomputable def rootRadius (N : ℕ) : ℝ := (N : ℝ) ^ (1 / (N : ℝ))

noncomputable def center (N j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * j / N) / (rootRadius N : ℂ)

theorem main :
    ∀ N n : ℕ, 0 < N → 0 < n → ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∃! z : ℂ, ‖z‖ < rootRadius N ∧ z ≠ 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ N → ε ≤ dist z (center N j)) ∧
      ∃ w : ℂ, Complex.exp w = z ∧ 0 < w.im ∧ w.im < 2 * Real.pi ∧
        z ^ N - w - 1 / N - (Real.log N : ℂ) / N =
          2 * Real.pi * Complex.I * k / n := by sorry

end OMA.S_mo_73705
