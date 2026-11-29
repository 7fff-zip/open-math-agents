import Mathlib

/-!
# OEIS A240167: lesser of the first cousin prime pair with n digits

Source: https://oeis.org/A240167
Credit: Sudharsan Rajendiran

A240167(n) (offset 1) is the lesser member of the first cousin prime pair `(p, p + 4)` with `n`
digits: `3, 13, 103, 1009, 10099, ...`. N. J. A. Sloane remarked (Aug 22 2014) that it is only a
(plausible) conjecture that this sequence is well-defined. We state that conjecture: for every
`n ≥ 1` there is a cousin prime pair with `n` digits.

Conventions: a cousin prime pair is `(p, p + 4)` with both `p` and `p + 4` prime; it has `n`
(decimal) digits when `10^(n-1) ≤ p` and `p + 4 < 10^n`, i.e. both members have exactly `n` digits.
-/

namespace OMA.S_oeis_a240167

/-- `(p, p + 4)` is a cousin prime pair whose members both have exactly `n` decimal digits. -/
def IsCousinPairWithDigits (n p : ℕ) : Prop :=
  p.Prime ∧ (p + 4).Prime ∧ 10 ^ (n - 1) ≤ p ∧ p + 4 < 10 ^ n

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, IsCousinPairWithDigits n p := by
  sorry

end OMA.S_oeis_a240167
