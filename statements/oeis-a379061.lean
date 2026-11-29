import Mathlib

/-!
# OEIS A379061: first differences of A377091

Source: https://oeis.org/A379061
Credit: Sudharsan Rajendiran

A377091 is defined by `b(0) = 0` and, for `n >= 1`, `b(n)` is the integer of least absolute value not
yet in the sequence such that `|b(n-1) - b(n)|` is a square, preferring the positive value in case of
a tie. A379061(n) = `b(n+1) - b(n)` (offset 0). M. F. Hasler conjectured (Feb 08 2025) that
`lim sup a(n)/n = - lim inf a(n)/n = 1`.

Conventions: the integers are listed in the preference order `0, 1, -1, 2, -2, ...` by `enc`, so the
greedy choice is `enc` of the least index `m` such that `enc m` is unused and `|b(n-1) - enc m|` is a
square; the list table `tab N` holds `b(0), ..., b(N)`. Such an `m` always exists (infinitely many
integers are at square distance from `b(n-1)`). The statements `lim sup a(n)/n = 1` and
`lim inf a(n)/n = -1` are written out in epsilon form: for every `ε > 0`, eventually
`a(n)/n <= 1 + ε` and frequently `a(n)/n >= 1 - ε`, and symmetrically for the lim inf.
-/

namespace OMA.S_oeis_a379061

/-- The preference order `0, 1, -1, 2, -2, 3, -3, ...` on the integers. -/
def enc (m : ℕ) : ℤ :=
  if m % 2 = 1 then (((m + 1) / 2 : ℕ) : ℤ) else -((m / 2 : ℕ) : ℤ)

/-- `tab N` is the list `[b(0), ..., b(N)]` of the first terms of A377091. -/
noncomputable def tab : ℕ → List ℤ
  | 0 => [0]
  | N + 1 =>
    let t := tab N
    t ++ [enc (sInf {m : ℕ | enc m ∉ t ∧ IsSquare (t.getD N 0 - enc m).natAbs})]

/-- A377091(n). -/
noncomputable def b (n : ℕ) : ℤ :=
  (tab n).getD n 0

/-- A379061(n) = A377091(n+1) - A377091(n). -/
noncomputable def a (n : ℕ) : ℤ :=
  b (n + 1) - b n

theorem main :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) / n ≤ 1 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in Filter.atTop, 1 - ε ≤ (a n : ℝ) / n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, -1 - ε ≤ (a n : ℝ) / n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in Filter.atTop, (a n : ℝ) / n ≤ -1 + ε) := by
  sorry

end OMA.S_oeis_a379061
