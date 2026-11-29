import Mathlib

/-!
# OEIS A400370: Deterministic random Fibonacci sequence, signs from A030190, seed (1,0)

Source: https://oeis.org/A400370
Credit: Sudharsan Rajendiran

A400370 is the deterministic version of Viswanath's random Fibonacci sequence with seed
`a(0) = 1`, `a(1) = 0` and signs read from the binary Champernowne word A030190 (the base-2 digits of 0, 1, 2, 3, ... juxtaposed, 0 written as a single digit 0): for `n ≥ 2`,
`a(n) = a(n-1) + a(n-2)` if `A030190(n-2) = 1`, otherwise `a(n) = a(n-1) - a(n-2)`.
Jwalin Bhatt conjectured (Sep 2026) that `lim |a(n)|^(1/n) = 1.1319882487943...` (A078416),
Viswanath's constant.

Conventions: Viswanath's constant is pinned down by its decimal expansion as given: we state that
`|a(n)|^(1/n)` (real power) converges to some `c` with `1.1319882487943 ≤ c < 1.1319882487944`.
-/

namespace OMA.S_oeis_a400370

/-- The binary Champernowne word A030190 (offset 0): the base-2 digits of `0, 1, 2, ...`
juxtaposed. The first `i + 1` numbers contribute at least `i + 1` digits. -/
def signDigit (i : ℕ) : ℕ :=
  ((List.range (i + 1)).flatMap
    (fun m => if m = 0 then [0] else (Nat.digits 2 m).reverse)).getD i 0

/-- A400370(n). -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => a (n + 1) + (if signDigit n = 1 then a n else -a n)

theorem main :
    ∃ c : ℝ, 1.1319882487943 ≤ c ∧ c < 1.1319882487944 ∧
      Filter.Tendsto (fun n : ℕ => (|(a n : ℝ)|) ^ ((1 : ℝ) / n)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a400370
