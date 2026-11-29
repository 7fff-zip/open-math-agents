import Mathlib

/-!
# OEIS A066001: sum of digits of 5^n

Source: https://oeis.org/A066001
Credit: Sudharsan Rajendiran

A066001(n) is the sum of the decimal digits of `5^n` (offset 0). M. F. Hasler conjectured
(May 18 2017) that `a(n) ~ 4.5 * log_10(5) * n`.

Conventions: the digit sum is `(Nat.digits 10 (5 ^ n)).sum`; `log_10(5)` is `Real.logb 10 5`;
`~` is `Asymptotics.IsEquivalent` along `Filter.atTop` for real-valued functions of `n : ℕ`.
-/

namespace OMA.S_oeis_a066001

/-- A066001(n): the sum of the decimal digits of `5^n`. -/
def a (n : ℕ) : ℕ := (Nat.digits 10 (5 ^ n)).sum

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 4.5 * Real.logb 10 5 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a066001
