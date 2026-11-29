import Mathlib

/-!
# A prime in every interval (x - 2e^{-γ}(ln x)^2, x]

Source: https://mathoverflow.net/questions/511070
Credit: @jarrettbranch

With `γ` the Euler–Mascheroni constant, the question asks: *whether for every x ≥ 2 there is a prime p
satisfying x - 2e^{-γ}(ln x)^2 < p ≤ x* (equivalently, whether `(p_{n+1} - p_n)/ln^2 p_{n+1} < 2e^{-γ}`
for all `n`, where `2e^{-γ}` is the conjectured lim sup).

Conventions:
* `x` is real; `γ = Real.eulerMascheroniConstant`. `main` states the affirmative answer.
-/

namespace OMA.S_mo_511070

/-- The question of mo-511070, in the affirmative. -/
theorem main : ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧
    x - 2 * Real.exp (-Real.eulerMascheroniConstant) * Real.log x ^ 2 < p ∧ (p : ℝ) ≤ x := by
  sorry

end OMA.S_mo_511070
