import Mathlib

/-!
# The value a_12 = 110 for strings of consecutive integers divisible by 1, ..., n
For each n, a_n is the least integer greater than n such that a_n, a_n + 1, ...,
a_n + (n - 1) are divisible, in some order, by 1, 2, ..., n. Formalizes the
worked example stated in the question: a_12 = 110. "In some order" is a bijection
sigma of the n positions with the divisor (sigma i + 1) dividing a + i. This is the
specific value n = 12 only, not the asked-for estimates of a_n.

Source: https://mathoverflow.net/questions/326659
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_326659

theorem main : IsLeast {a : ℕ | 12 < a ∧
    ∃ σ : Fin 12 → Fin 12, Function.Bijective σ ∧ ∀ i : Fin 12, ((σ i : ℕ) + 1) ∣ a + (i : ℕ)} 110 := by sorry

end OMA.S_mo_326659
