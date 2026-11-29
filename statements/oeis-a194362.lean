import Mathlib

/-!
# A194362: K = log(1151)/log(95) is the least exponent giving a prime between n^K and (n+1)^K

Source: https://oeis.org/A194362

Credit: @max-otc

Claim (conjectured): K = log 1151 / log 95 is the least real c such that for every n > 0
there is a prime p with n^c ≤ p ≤ (n+1)^c.
Conventions: real exponents c, real powers via rpow, closed interval, n ranges over all n ≥ 1.
The endpoint choice matters: 95^K = 1151 is prime, so the closed interval is the one that makes K attainable.
Not stated here: the decimal expansion itself.
-/

namespace OMA.S_oeis_a194362

/-- The set of real exponents c such that every interval [n^c, (n+1)^c], n ≥ 1, contains a prime. -/
def goodExponents : Set ℝ :=
  {c : ℝ | ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧
    (n : ℝ) ^ c ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ) + 1) ^ c}

theorem main : IsLeast goodExponents (Real.log 1151 / Real.log 95) := by
  sorry

end OMA.S_oeis_a194362
