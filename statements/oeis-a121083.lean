import Mathlib

/-!
# OEIS A121083: Primitive Pythagorean-like triples a^2 + b^2 = c^2 - 2

Source: https://oeis.org/A121083
Credit: Sudharsan Rajendiran

A121083(n) is the number of primitive Pythagorean-like triples `a^2 + b^2 = c^2 + k` for `k = -2`
with `0 < c ≤ 10^n`. Tito Piezas III conjectured that `a(n) / 10^n → 1/(4 √2) = 0.17677...`.

Conventions (matching the examples `(1,1,2), (3,5,6), (7,7,10)` for `a(1) = 3`): a triple is
`(a, b, c)` of positive integers with `a ≤ b`, `a^2 + b^2 + 2 = c^2`, `c ≤ 10^n`, and primitive means
`gcd(a, b, c) = 1`. Since `a, b < c`, all three range over `1..10^n`.
-/

namespace OMA.S_oeis_a121083

/-- A121083(n): the number of primitive triples `a ≤ b`, `a^2 + b^2 = c^2 - 2`, `0 < c ≤ 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n) ×ˢ Finset.Icc 1 (10 ^ n)).filter
    (fun t : ℕ × ℕ × ℕ => t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 2 = t.2.2 ^ 2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)).card

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop
      (nhds (1 / (4 * Real.sqrt 2))) := by
  sorry

end OMA.S_oeis_a121083
