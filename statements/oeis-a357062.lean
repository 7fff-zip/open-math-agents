import Mathlib

/-!
# A357062: number of ordered solutions to `n = x*y*z + x + y + z` in positive integers

Source: https://oeis.org/A357062
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A357062(n) (offset 0) is the number of ordered solutions to `n = x*y*z + x + y + z` in positive
integers: 0, 0, 0, 0, 1, 0, 3, 0, 3, 3, 3, 0, 9, 0, 4, 6, 6, ... For instance `a(6) = 3` since
`6 = 2*1*1 + 2 + 1 + 1` and its two rearrangements.

Conjecture (Conrey and Shah, as reported in the formula section): `a(n) << n^e` for any
`e > 0`. (They prove `a(n) << n^(1.3) * log n * (log log n)^4`.)

Formalization notes:
* Each of `x, y, z` is at most `n`, so the solutions are counted inside `{1, ..., n}^3`.
* `a(n) << n^e` is the big-O bound of `a(n)` by `n^e` as `n` tends to infinity, stated for
  every real `e > 0`.
-/

namespace OMA.S_oeis_a357062

/-- A357062(n): the number of triples `(x, y, z)` of positive integers with
`x y z + x + y + z = n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
    t.1 * t.2.1 * t.2.2 + t.1 + t.2.1 + t.2.2 = n).card

/-- `a(n) = O(n^ε)` for every `ε > 0`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] fun n : ℕ => (n : ℝ) ^ ε := by
  sorry

end OMA.S_oeis_a357062
