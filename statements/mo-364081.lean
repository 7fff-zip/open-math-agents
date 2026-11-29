import Mathlib

/-!
# Tamari interval numbers T_n are odd for n = 2^h - 1 (checked for h = 1, ..., 7)

The question defines T_n = 2/(n(n+1)) * binom(4n+1, n-1), the number of intervals of the Tamari
lattice, and says it is simple to prove that T_n is odd when n = 2^h - 1 (the question asks only
for a combinatorial justification). This formalizes the finite check of that statement for
h = 1, ..., 7 (that is, n = 1, 3, 7, 15, 31, 63, 127), with T_n computed as the natural number
`2 * (4n+1).choose (n-1) / (n*(n+1))` (the division is exact). The general-h statement and the
combinatorial justification are not formalized.

Source: https://mathoverflow.net/questions/364081
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_364081

theorem main : ∀ h ∈ Finset.Icc 1 7, Odd
    (2 * (4 * (2 ^ h - 1) + 1).choose (2 ^ h - 1 - 1) / ((2 ^ h - 1) * (2 ^ h - 1 + 1))) := by sorry

end OMA.S_mo_364081
