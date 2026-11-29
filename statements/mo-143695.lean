import Mathlib

/-!
# Deficiency of the square of a prime square

Source: https://mathoverflow.net/questions/143695
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks about divisors of twice n² minus the sum of divisors of n²
for composite n. This formalizes the evaluation for the composite case
n = p², where the divisors of n² are precisely the powers from p⁰ to p⁴.
-/

namespace OMA.S_mo_143695

theorem main : ∀ p : ℕ, p.Prime →
    2 * (((p ^ 2) ^ 2 : ℕ) : ℤ) -
      (∑ d ∈ ((p ^ 2) ^ 2).divisors, (d : ℤ)) =
      (p : ℤ)^4 - p^3 - p^2 - p - 1 := by
  sorry

end OMA.S_mo_143695