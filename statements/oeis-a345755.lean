import Mathlib

/-!
# OEIS A345755: Primes in consecutive logarithm-squared intervals

Source: https://oeis.org/A345755

The lower endpoint is excluded and the upper endpoint is included.
The minimal-exponent claim quantifies over positive real exponents.
-/

namespace OMA.S_oeis_a345755

noncomputable def boundary (n : ℕ) (e : ℝ) : ℝ :=
  n * (Real.log n / Real.log 2) ^ e

def HasPrime (n : ℕ) (e : ℝ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ boundary n e < (p : ℝ) ∧ (p : ℝ) ≤ boundary (n + 1) e

theorem main :
    (∀ n : ℕ, 0 < n → HasPrime n 2) ∧
      ∀ e : ℝ, 0 < e → e < 2 → ∃ n : ℕ, 0 < n ∧ ¬ HasPrime n e := by
  sorry

end OMA.S_oeis_a345755
