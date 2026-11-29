import Mathlib

/-!
# Does equal divisor entropy force equal multiplicative functions?

Source: https://mathoverflow.net/questions/277455

Let f be a multiplicative arithmetic function with f at least 1, and F_f(n) the sum of f(d) over
the divisors d of n. The entropy of n with respect to f is
H_f(n) = - sum over d dividing n of (f(d)/F_f(n)) * log(f(d)/F_f(n)).
The question asks: does H_f = H_g imply f = g, or is there a counterexample?

Formalization notes:
* `f, g` are real-valued multiplicative arithmetic functions (`ArithmeticFunction.IsMultiplicative`)
  with values at least 1 at every positive integer.
* `F f n` and `H f n` are the sums above, over `n.divisors`.
* `main` is the affirmative answer: equal entropies at every positive integer force f(n) = g(n)
  at every positive integer.
-/

namespace OMA.S_mo_277455

open ArithmeticFunction

/-- `F f n` is the sum of `f d` over the divisors `d` of `n`. -/
noncomputable def F (f : ArithmeticFunction ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, f d

/-- The entropy of `n` with respect to `f`. -/
noncomputable def H (f : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  -∑ d ∈ n.divisors, (f d / F f n) * Real.log (f d / F f n)

/-- Equal entropy functions force equal multiplicative functions (the affirmative answer). -/
theorem main : ∀ f g : ArithmeticFunction ℝ, f.IsMultiplicative → g.IsMultiplicative →
    (∀ n : ℕ, 0 < n → 1 ≤ f n) → (∀ n : ℕ, 0 < n → 1 ≤ g n) →
    (∀ n : ℕ, 0 < n → H f n = H g n) → ∀ n : ℕ, 0 < n → f n = g n := by
  sorry

end OMA.S_mo_277455
