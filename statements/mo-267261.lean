import Mathlib

/-!
# The geometric-series function f(t) = sum_{n >= 0} exp(-n t)

The question defines f(t) = sum_{n >= 0} e^{-nt}, equal to 1/(1 - e^{-t}) and to
e^{t/2}/(e^{t/2} - e^{-t/2}), and observes that the right-hand side extends to
all real t != 0. This file formalizes the stated closed forms for t > 0: the
series converges (as a `HasSum`) to 1/(1 - e^{-t}), and this equals
e^{t/2}/(e^{t/2} - e^{-t/2}) = e^{t/2}/(2 sinh(t/2)). (The last expression
in the question's display carries an extra factor 4 in front, which is
not formalized.) The conjecture about the continuation of
g(t) = sum e^{-sqrt(n) t} is not formalized.

Source: https://mathoverflow.net/questions/267261
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_267261

theorem main : ∀ t : ℝ, 0 < t →
    HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) ∧
    1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) ∧
    1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by sorry

end OMA.S_mo_267261
