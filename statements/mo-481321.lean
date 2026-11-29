import Mathlib

/-!
# Irrational x with a convergent series of fractional parts of n!·x

Source: https://mathoverflow.net/questions/481321
Credit: @jarrettbranch

There are irrational `x` for which `Σ_{n ≥ 1} {n! x}` converges (`{·}` the fractional part). The
question: *whether all the irrational numbers x which make the series Σ{n!x} converge are
transcendental numbers?*

Conventions:
* The series has non-negative terms, so convergence is `Summable`. `{y}` is `Int.fract y`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_481321

/-- Every irrational `x` with `Σ {n! x} < ∞` is transcendental. -/
theorem main : ∀ x : ℝ, Irrational x →
    Summable (fun n : ℕ => Int.fract ((Nat.factorial (n + 1) : ℝ) * x)) → Transcendental ℚ x := by
  sorry

end OMA.S_mo_481321
