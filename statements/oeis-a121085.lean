import Mathlib

/-!
# OEIS A121085: primitive Pythagorean-like triples a^2 + b^2 = c^2 - 3

Source: https://oeis.org/A121085
Credit: Sudharsan Rajendiran

A121085(n) (offset 1) is the number of primitive Pythagorean-like triples with
`a^2 + b^2 = c^2 + k` for `k = -3` and `0 < c <= 10^n`. The first author of the entry
conjectured that `a(n)/10^n` tends to `1/(2*sqrt(3))` as `n` tends to infinity. We state this
limit with `Filter.Tendsto`.

Conventions (matching the data and the example in the entry): a triple is `(a, b, c)` of natural
numbers with `1 <= a <= b`, `1 <= c <= 10^n`, `a^2 + b^2 + 3 = c^2` and `gcd(a, b, c) = 1`.
Since `a^2 + b^2` is at most `c^2`, the bounds `a, b <= 10^n` lose nothing.
-/

namespace OMA.S_oeis_a121085

/-- A121085(n): the number of primitive triples `1 <= a <= b`, `1 <= c <= 10^n` with
`a^2 + b^2 = c^2 - 3`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n)).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 3 = t.2.2 ^ 2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop
      (nhds (1 / (2 * Real.sqrt 3))) := by
  sorry

end OMA.S_oeis_a121085
