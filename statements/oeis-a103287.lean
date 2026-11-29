import Mathlib

/-!
# OEIS A103287: Main diagonal of triangle A103286

Source: https://oeis.org/A103287
Credit: Sudharsan Rajendiran

Triangle A103286 has row 0 equal to `[1]`, and row `n+1` is obtained by convolving row `n` with
`{2,1}` and sorting the result in ascending order; row `n` has `n + 1` entries. A103287(n), offset 0,
is the last (largest) entry of row `n`. The entry conjectures `a(n) ~ 3^n * log_3(n) / (18 n)`, which
we state as an asymptotic equivalence over `ℝ` along `n → ∞`.

Conventions: the convolution of `[r_0, ..., r_k]` with `{2,1}` is
`[2 r_0, 2 r_1 + r_0, ..., 2 r_k + r_(k-1), r_k]`; `log_3` is `Real.logb 3`.
-/

namespace OMA.S_oeis_a103287

/-- Convolution of a row with `{2,1}`: entry `i` is `2 r_i + r_(i-1)` (missing entries are `0`). -/
def conv (l : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (l.map (2 * ·) ++ [0]) (0 :: l)

/-- Row `n` of triangle A103286. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (conv (row n)).insertionSort (· ≤ ·)

/-- A103287(n): entry `n` (the last entry) of row `n` of A103286. -/
def a (n : ℕ) : ℕ := (row n).getD n 0

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 : ℝ) ^ n * Real.logb 3 n / (18 * n)) := by
  sorry

end OMA.S_oeis_a103287
