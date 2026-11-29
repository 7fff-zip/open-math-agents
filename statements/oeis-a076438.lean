import Mathlib

/-!
# OEIS A076438: numbers with a unique representation as a difference of two perfect powers

Source: https://oeis.org/A076438
Credit: Sudharsan Rajendiran

A076438 lists the numbers `k` which appear to have a unique representation as the difference of two
perfect powers, i.e. only one solution of Pillai's equation `a^x - b^y = k` with `a, b > 0` and
`x, y > 1`. The terms were found by examining all perfect powers (A001597, which includes 1) below
`2^63 - 1`, and the entry notes that a larger search might show that some of them are not unique. We
state the conjecture that the listed data terms are correct, i.e. each of
`1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142, 146, 150, 154, 166, 170, 173`
is the difference `P - Q` of exactly one pair `(P, Q)` of perfect powers.

Conventions: a perfect power is a number `a^x` with `a > 0` and `x > 1` (so 1 is one); a
representation is a pair of perfect-power values `(P, Q)` with `P = Q + k` (as in the search over
A001597, so e.g. `16 = 2^4 = 4^2` counts once). For `k = 1` this is Mihailescu's theorem (Catalan's
conjecture), `9 - 8`.
-/

namespace OMA.S_oeis_a076438

/-- `m` is a perfect power `a^x` with `a > 0` and `x > 1`. -/
def IsPerfectPower (m : ℕ) : Prop :=
  ∃ a x : ℕ, 0 < a ∧ 1 < x ∧ a ^ x = m

/-- Conjecture: each listed term has exactly one representation as a difference of two perfect
powers. -/
theorem main : ∀ k ∈ ({1, 2, 10, 29, 30, 38, 43, 46, 52, 59, 122, 126, 138, 142, 146, 150, 154, 166,
    170, 173} : Finset ℕ),
    ∃! p : ℕ × ℕ, IsPerfectPower p.1 ∧ IsPerfectPower p.2 ∧ p.1 = p.2 + k := by
  sorry

end OMA.S_oeis_a076438
