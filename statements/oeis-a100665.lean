import Mathlib

/-!
# A100665: a(n) = round(sqrt(Fibonacci(n))).

Source: https://oeis.org/A100665
Credit: @Aryan-Poonacha

I follow the displayed initial values through g(m) in the OEIS formula.
The recurrence then applies for n > m. The parenthetical count of initial
ones differs by one; the Fibonacci counterexample also obeys the
recurrence beginning at n = m.
-/

namespace OMA.S_oeis_a100665

theorem main :
    ∀ (m : ℕ), 0 < m → ∀ (b c : Fin m → ℝ) (g : ℕ → ℝ),
    (∀ i, 0 < b i) → (∀ i, 0 < c i) →
    g 0 = 0 → (∀ j, 1 ≤ j → j ≤ m → g j = 1) →
    (∀ n, m < n → g n = ∑ i, b i * g (n - (i.val + 1)) ^ c i) →
    ∀ (x : ℝ), 0 < x → ∀ n, m < n →
      (∑ i, b i * (g (n - (i.val + 1)) ^ c i) ^ x) ^ (1 / x) = g n ^ (1 / x) := by
  sorry

end OMA.S_oeis_a100665
