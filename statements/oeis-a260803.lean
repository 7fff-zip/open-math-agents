import Mathlib

/-!
# OEIS A260803: representations n = xyz + x + y + z with 1 ≤ x ≤ y ≤ z ≤ n

Source: https://oeis.org/A260803
Credit: Sudharsan Rajendiran

A260803(n) is the number of ways to write `n = x*y*z + x + y + z` with `1 ≤ x ≤ y ≤ z ≤ n`
(offset 0). Vladimir Shevelev conjectured (Aug 02 2015) that `liminf_{n → ∞} a(n) = 0`.

Conventions: `a n` counts triples `(x, y, z)` in `[1, n]^3` with `x ≤ y ≤ z` and
`x*y*z + x + y + z = n`. Since `a` takes values in `ℕ`, `liminf a(n) = 0` is equivalent to
`a(n) = 0` for infinitely many `n`, which is how we state it.
-/

namespace OMA.S_oeis_a260803

/-- A260803(n): the number of triples `1 ≤ x ≤ y ≤ z ≤ n` with `x*y*z + x + y + z = n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 * t.2.1 * t.2.2 + t.1 + t.2.1 + t.2.2 = n)).card

theorem main : Set.Infinite {n : ℕ | a n = 0} := by
  sorry

end OMA.S_oeis_a260803
