import Mathlib

/-!
# OEIS A358691: Gilbreath transform of the odd-indexed primes

Source: https://oeis.org/A358691
Credit: Sudharsan Rajendiran

For a sequence `S = (s(k))`, `k ≥ 1`, let `g(1, n) = |s(n+1) - s(n)|` and
`g(k, n) = |g(k-1, n+1) - g(k-1, n)|` for `k ≥ 2`; the Gilbreath transform of `S` is `(g(n, 1))`.
A358691 is the Gilbreath transform of the odd-indexed primes `p(2k-1)` (A031368:
`2, 5, 11, 17, 23, ...`). Clark Kimberling (Nov 2022) conjectures that it is
`(3, 3, 3, 3, 1, 1, 1, ...)`; we state this: `a(n) = 3` for `1 ≤ n ≤ 4` and `a(n) = 1` for `n ≥ 5`.

Conventions: everything is 0-indexed internally: `s j = p(2j+1) = Nat.nth Nat.Prime (2 * j)`
(so `s 0 = 2`), `g 0 j = s j` is the initial row, `g (k+1) j = |g k (j+1) - g k j|`, and
`A358691(n) = g n 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a358691

/-- `s j = p(2j+1)`, the odd-indexed primes `2, 5, 11, 17, ...` (0-indexed). -/
noncomputable def s (j : ℕ) : ℤ := (Nat.nth Nat.Prime (2 * j) : ℤ)

/-- The Gilbreath array: row `0` is `s`, row `k + 1` is the absolute differences of row `k`. -/
noncomputable def g : ℕ → ℕ → ℤ
  | 0, j => s j
  | k + 1, j => |g k (j + 1) - g k j|

theorem main : (∀ n : ℕ, 1 ≤ n → n ≤ 4 → g n 0 = 3) ∧ (∀ n : ℕ, 5 ≤ n → g n 0 = 1) := by
  sorry

end OMA.S_oeis_a358691
