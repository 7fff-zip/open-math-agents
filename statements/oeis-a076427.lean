import Mathlib

/-!
# OEIS A076427: Pillai's equation `a^x - b^y = n`

Source: https://oeis.org/A076427
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of solutions to Pillai's equation `a^x - b^y = n`, with `a > 0`, `b > 0`,
`x > 1`, `y > 1` (offset 1: `1, 1, 2, 3, 2, 0, 5, 3, 4, 1, …`; e.g. `a(4) = 3`, since
`4 = 2³ - 2² = 6² - 2⁵ = 5³ - 11²`). The entry recalls that Pillai conjectured that there are only
a finite number of solutions for each `n` (a generalization of Catalan's conjecture).

Conventions:
* As the data show, a solution is a pair of perfect powers `(a^x, b^y)` with difference `n`,
  i.e. a pair of values, with `1 = 1^y` allowed (e.g. `a(3) = 2` counts `4 - 1` and
  `128 - 125`). Counting tuples `(a, b, x, y)` instead would make `a(3)` infinite (`b = 1` with
  any `y`), so the solutions are the pairs `(u, v)` of perfect powers with `u - v = n`.
* A perfect power here is `c^e` with `c > 0` and `e > 1`.
* The conjecture: for every `n ≥ 1` the set of solutions is finite.
-/

namespace OMA.S_oeis_a076427

/-- `u = c^e` for some `c > 0` and `e > 1`. -/
def IsPerfectPower (u : ℕ) : Prop :=
  ∃ c e : ℕ, 0 < c ∧ 1 < e ∧ u = c ^ e

/-- The conjecture stated in the entry (Pillai): for every `n ≥ 1` there are only finitely many
pairs of perfect powers `(u, v)` with `u - v = n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    {uv : ℕ × ℕ | IsPerfectPower uv.1 ∧ IsPerfectPower uv.2 ∧ uv.1 = uv.2 + n}.Finite := by
  sorry

end OMA.S_oeis_a076427
