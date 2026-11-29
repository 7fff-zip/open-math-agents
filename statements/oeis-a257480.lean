import Mathlib

/-!
# OEIS A257480: a reformulation of the `3x + 1` problem

Source: https://oeis.org/A257480
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`S(n) = (3 + (3/2)^v(1 + F(4n - 3)) · (1 + F(4n - 3)))/6` for `n ≥ 1`, where
`F(x) = (3x + 1)/2^v(3x + 1)` for odd `x` and `v(y)` is the `2`-adic valuation of `y` (offset 1:
`1, 1, 5, 2, 4, 1, 8, 5, 7, 5, 41, …`). With `S^(k)` the `k`-fold iterate (`S^(0)(n) = n`), the
entry states Conjecture 1: for each `n` there exists a `k` such that `S^(k)(n) = 1`. (It also
records, as Theorem 3, that Conjecture 1 is equivalent to the `3x + 1` conjecture.)

Conventions:
* With `y = 1 + F(4n - 3)` and `v = v(y)`, `(3/2)^v · y = 3^v · (y / 2^v)` is an integer, so
  `S(n) = (3 + 3^v · (y / 2^v)) / 6` (the entry's values are integers; the division by `6` is
  exact for `n ≥ 1`).
* `F` is applied to the odd number `4n - 3`; `S^k` is the iterate `S^[k]`. Each `n` means each
  `n ≥ 1`.
-/

namespace OMA.S_oeis_a257480

/-- `F(x) = (3x + 1) / 2^v(3x + 1)`, the odd part of `3x + 1`. -/
def F (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ (3 * x + 1).factorization 2

/-- `S(n) = (3 + 3^v · (y / 2^v)) / 6` with `y = 1 + F(4n - 3)` and `v = v₂(y)`. -/
def S (n : ℕ) : ℕ :=
  let y := 1 + F (4 * n - 3)
  (3 + 3 ^ y.factorization 2 * (y / 2 ^ y.factorization 2)) / 6

/-- The conjecture stated in the entry: for every `n ≥ 1` some iterate `S^[k] n` equals `1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, S^[k] n = 1 := by
  sorry

end OMA.S_oeis_a257480
