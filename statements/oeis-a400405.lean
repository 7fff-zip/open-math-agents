import Mathlib

/-!
# OEIS A400405: Deterministic random Fibonacci sequence, signs from A076478, seed (0,1)

Source: https://oeis.org/A400405
Credit: Sudharsan Rajendiran

A400405 is the deterministic version of Viswanath's random Fibonacci sequence with seed
`a(0) = 0`, `a(1) = 1` and signs read from the binary Champernowne word A076478 (all binary vectors of lengths 1, 2, 3, ... concatenated in numerical order, i.e. the base-2 digits of 2, 3, 4, ... with the leading 1 removed): for `n ≥ 2`,
`a(n) = a(n-1) + a(n-2)` if `A076478(n-2) = 1`, otherwise `a(n) = a(n-1) - a(n-2)`.
Jwalin Bhatt conjectured (Sep 2026) that `lim |a(n)|^(1/n) = 1.1319882487943...` (A078416),
Viswanath's constant.

Conventions: Viswanath's constant is pinned down by its decimal expansion as given: we state that
`|a(n)|^(1/n)` (real power) converges to some `c` with `1.1319882487943 ≤ c < 1.1319882487944`.
-/

namespace OMA.S_oeis_a400405

/-- The binary Champernowne word A076478 (offset 0): all binary vectors of lengths `1, 2, 3, ...`
in numerical order, i.e. the base-2 digits of `2, 3, 4, ...` with the leading 1 removed. The first
`i + 1` of these vectors contribute at least `i + 1` digits. -/
def signDigit (i : ℕ) : ℕ :=
  ((List.range (i + 1)).flatMap (fun j => (Nat.digits 2 (j + 2)).reverse.tail)).getD i 0

/-- A400405(n). -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) + (if signDigit n = 1 then a n else -a n)

theorem main :
    ∃ c : ℝ, 1.1319882487943 ≤ c ∧ c < 1.1319882487944 ∧
      Filter.Tendsto (fun n : ℕ => (|(a n : ℝ)|) ^ ((1 : ℝ) / n)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a400405
