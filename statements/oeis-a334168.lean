import Mathlib

/-!
# A334168: numbers m whose leading digit and remaining digits appear before and after the decimal point of the m-th root

Source: https://oeis.org/A334168
Credit: @max-otc

Claim: with a(n) the n-th term (offset 1), the two conjectured closed forms hold:
a(n) = 10^(n-1) + floor((n-1)*log 10) for n ≥ 1, and a(n+1) = floor(10^(n/10^n) * 10^n) for n ≥ 0.
Conventions: m is a term iff floor(m^(1/m) * 10^(k-1)) = m, where k is the number of decimal digits of m.
This is encoded exactly in naturals by raising to the m-th power: m^m ≤ m*t^m and m*t^m < (m+1)^m, with t = 10^(k-1).
a n = Nat.nth P (n-1).
Not stated here: the conjecture that the last nonzero digits of the terms form the Beatty sequence A059545.
-/

namespace OMA.S_oeis_a334168

/-- m is a term iff m ≤ t * m^(1/m) < m+1 with t = 10^(digits of m, minus 1), written without roots. -/
def P (m : ℕ) : Prop :=
  m ^ m ≤ m * (10 ^ ((Nat.digits 10 m).length - 1)) ^ m ∧
  m * (10 ^ ((Nat.digits 10 m).length - 1)) ^ m < (m + 1) ^ m

/-- The OEIS sequence with offset 1: the n-th number satisfying P. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 10 ^ (n - 1) + ⌊((n : ℝ) - 1) * Real.log 10⌋₊) ∧
    (∀ n : ℕ, a (n + 1) = ⌊(10 : ℝ) ^ ((n : ℝ) / 10 ^ n) * 10 ^ n⌋₊) := by
  sorry

end OMA.S_oeis_a334168
