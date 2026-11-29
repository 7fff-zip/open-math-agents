import Mathlib

/-!
# The two displayed Wieferich primes and Goormaghtigh values

Source: https://mathoverflow.net/questions/420327
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the two stated Wieferich primes, their displayed factorizations
of p−1, and the two stated Goormaghtigh values with their usual bases and
exponents. These are assertions about the given examples.
-/

namespace OMA.S_mo_420327

def geometricQuotient (a b : ℕ) : ℕ := (a^b - 1) / (a - 1)

theorem main :
    Nat.Prime 1093 ∧ Nat.Prime 3511 ∧
    1093^2 ∣ (2 : ℕ)^1092 - 1 ∧ 3511^2 ∣ (2 : ℕ)^3510 - 1 ∧
    1093 - 1 = 4 * geometricQuotient 16 3 ∧
    3511 - 1 = 6 * geometricQuotient 8 4 ∧
    geometricQuotient 5 3 = 31 ∧ geometricQuotient 2 5 = 31 ∧
    geometricQuotient 90 3 = 8191 ∧ geometricQuotient 2 13 = 8191 := by
  sorry

end OMA.S_mo_420327