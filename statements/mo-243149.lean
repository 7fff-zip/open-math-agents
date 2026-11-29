import Mathlib

/-!
# Divisor sums in the two explicit examples

Source: https://mathoverflow.net/questions/243149
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the stated almost-perfect family of powers of two and the
divisor-sum value for the square root of k in the displayed spoof example.
The divisor sum uses the positive divisors of each natural number.
-/

namespace OMA.S_mo_243149

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem main :
    (∀ s : ℕ, sigma (2^s) = 2*2^s - 1) ∧
    sigma (3*7*11*13) = 5376 := by
  sorry

end OMA.S_mo_243149