import Mathlib

/-!
# OEIS A141492: floor of 1/((10^n)^(1/10^n) - 1)

Source: https://oeis.org/A141492
Credit: Sudharsan Rajendiran

A141492(n) is the floor of the reciprocal of the difference between the 10^n-th root of 10^n and
1, i.e. `a(n) = floor(1/((10^n)^(1/10^n) - 1))` (offset 1). Jon E. Schoenfield conjectured
(Aug 05 2021) that `a(n) = floor(10^n/(log(10) * n) - 1/2)` for `n ≥ 1`. We state this conjecture.
(The other comment, that the sequence converges to the prime counting values `pi(10^n)`, is not a
precise claim and is not stated.)

Conventions: real powers `Real.rpow`, natural logarithm `Real.log`, floors `Int.floor`.
-/

namespace OMA.S_oeis_a141492

/-- A141492(n) = floor(1/((10^n)^(1/10^n) - 1)). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊1 / (((10 : ℝ) ^ n) ^ (1 / (10 : ℝ) ^ n) - 1)⌋

theorem main :
    ∀ n : ℕ, 1 ≤ n → a n = ⌊(10 : ℝ) ^ n / (Real.log 10 * n) - 1 / 2⌋ := by
  sorry

end OMA.S_oeis_a141492
