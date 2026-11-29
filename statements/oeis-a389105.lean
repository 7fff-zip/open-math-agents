import Mathlib

/-!
# OEIS A389105: first index at which n is the divisor in A381466

Source: https://oeis.org/A389105
Credit: Sudharsan Rajendiran

A389105(n) (offset 1) is the smallest `k` such that `gcd(A381466(k-1), k) = n`, where A381466 is
given by `b(0) = 4` and, for `k > 0`, `b(k) = b(k-1) + k` if `g = 1`, otherwise `b(k) = k / g`,
with `g = gcd(b(k-1), k)`. The entry conjectures that `a(n) > 0` for all `n`, i.e. every positive
integer occurs as `gcd(A381466(k-1), k)` for some `k ≥ 1`, and that `a(n) > 1.2^(n-1)` always.
We state both parts (the second for `n ≥ 2`, since `a(1) = 1 = 1.2^0`; it is stated for every `k`
with `gcd(A381466(k-1), k) = n`, which is equivalent to the claim for the least such `k`). The
stronger conjecture that every positive integer occurs infinitely many times is not included.
-/

namespace OMA.S_oeis_a389105

/-- A381466: `b 0 = 4`, `b k = b (k-1) + k` if `gcd(b (k-1), k) = 1`, else `k / gcd(b (k-1), k)`. -/
def b : ℕ → ℕ
  | 0 => 4
  | k + 1 =>
    if Nat.gcd (b k) (k + 1) = 1 then b k + (k + 1) else (k + 1) / Nat.gcd (b k) (k + 1)

/-- Conjecture: every `n ≥ 1` is `gcd(A381466(k-1), k)` for some `k ≥ 1`, and whenever
`gcd(A381466(k-1), k) = n ≥ 2` we have `k > 1.2^(n-1)`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ Nat.gcd (b (k - 1)) k = n) ∧
      ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → Nat.gcd (b (k - 1)) k = n → ((6 : ℝ) / 5) ^ (n - 1) < k := by
  sorry

end OMA.S_oeis_a389105
