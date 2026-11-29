import Mathlib

/-!
# The Rudin-Shapiro sequence satisfies the stated recursion
The Rudin-Shapiro sequence is `WS(n) = (-1)^(a n)` where `a n` is the sum of
`ε_i ε_{i+1}` over adjacent binary digits of `n` (the number of occurrences of
the block `11` in the binary expansion). The question states that this sequence
also satisfies `r_{2n} = r_n` and `r_{2n+1} = (-1)^n r_n`. This file formalizes
that stated recursion (not the question's request for a closed form): for every
natural number `n`, the digit-defined sequence satisfies both recursive equations.

Source: https://mathoverflow.net/questions/460644

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_460644

/-- Sum of products of adjacent binary digits of `n` (little-endian digit list). -/
def a (n : ℕ) : ℕ :=
  ((Nat.digits 2 n).zipWith (· * ·) (Nat.digits 2 n).tail).sum

/-- The Rudin-Shapiro sequence `WS(n) = (-1)^(a n)`. -/
def WS (n : ℕ) : ℤ := (-1) ^ a n

theorem main : ∀ n : ℕ, WS (2 * n) = WS n ∧ WS (2 * n + 1) = (-1) ^ n * WS n := by sorry

end OMA.S_mo_460644
