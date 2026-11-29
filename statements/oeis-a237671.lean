import Mathlib

/-!
# OEIS A237671: Periods of the sorted-digit Fibonacci recurrence in base n

Source: https://oeis.org/A237671
Credit: Sudharsan Rajendiran

Let `m_n` denote the number obtained from the base-`n` representation of `m` by writing its digits
in nondecreasing order. Define `b(0) = 0`, `b(1) = 1`, `b(k) = (b(k-1) + b(k-2))_n` for `k ≥ 2`.
A237671(n) (offset 2) is the smallest period of `b`, or 0 if there is no period. The entry
conjectures that `b` is always eventually periodic (so `a(n) > 0`). We state: for every base
`n ≥ 2`, the sequence `b` is eventually periodic, i.e. there are `p > 0` and `N` with
`b(k + p) = b(k)` for all `k ≥ N`.

Conventions: writing the digits in nondecreasing order (most significant first) is the same as
listing them in nonincreasing order from the least significant one, so `m_n` is
`Nat.ofDigits n` of the base-`n` digit list sorted in nonincreasing order (leading zeros vanish).
The definitions reproduce the listed periods of A237671 for `n = 2..35` (checked numerically).
-/

namespace OMA.S_oeis_a237671

/-- `m_n`: the base-`n` digits of `m` rearranged in nondecreasing order (most significant first). -/
def sortDigits (n m : ℕ) : ℕ :=
  Nat.ofDigits n (List.insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits n m))

/-- The sequence `b` for base `n`: `b 0 = 0`, `b 1 = 1`, `b (k+2) = (b (k+1) + b k)_n`. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => sortDigits n (b n (k + 1) + b n k)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b n (k + p) = b n k := by
  sorry

end OMA.S_oeis_a237671
