import Mathlib

/-!
# Largest cousin primes of each decimal length

OEIS A240170 lists the larger member of the greatest cousin prime pair with `n` digits,
starting at `n = 1`. Abhiram R Devesh's entry gives `7, 83, 971, 9887, ...`. N. J. A. Sloane
conjectured that there is such a pair for every digit length.

Source: https://oeis.org/A240170
-/

namespace OMA.S_oeis_a240170

/-- Upper endpoints of pairs of primes differing by four, both with `n` decimal digits. -/
def upperEndpoints (n : ℕ) : Set ℕ :=
  {q | ∃ p : ℕ, p.Prime ∧ q.Prime ∧ q = p + 4 ∧ 10 ^ (n - 1) ≤ p ∧ q < 10 ^ n}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ q : ℕ, IsGreatest (upperEndpoints n) q := by
  sorry

end OMA.S_oeis_a240170
