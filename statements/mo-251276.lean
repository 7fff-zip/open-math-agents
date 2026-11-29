import Mathlib

/-!
# Reciprocal sums S(f) = sum_{n >= 1} 1/f(n) for f = n^2 and f = n^2 + n
Formalizes two of the examples listed in the question: S(n^2) = zeta(2) = pi^2/6
and S(n^2 + n) = 1, with the sums indexed over the positive integers n = k + 1,
k = 0, 1, 2, .... This covers only these listed examples, not the asked
decidability or rationality criteria for general polynomials.

Source: https://mathoverflow.net/questions/251276
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_251276

theorem main : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 6) ∧
    HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1))) 1 := by sorry

end OMA.S_mo_251276
