import Mathlib

/-!
# OEIS A280052: the values b for the eventually linear sequences c_n of A278743

Source: https://oeis.org/A280052
Credit: Sudharsan Rajendiran

For a base `n > 1`, `c_n` is the lexicographically least strictly increasing sequence of positive
integers such that every partial sum `c_n(1) + ... + c_n(m)` can be computed without carries in
base `n`. It is conjectured (A278743, A280052) that there are `k0` and `b` with
`c_n(k + A278743(n)) = c_n(k) * n^b` for all `k > k0`; A280052(n) gives the values of `b`.

We state the sequence-specific claim for the listed data `n = 2..88`: with `b = A280052(n)`,
there is `k0` such that `c_n(k + A278743(n)) = c_n(k) * n^b` for all `k > k0`.

Conventions: `c n k` for `k ≥ 1` is the greedy sequence: `c_n(1)` is the least positive integer, and
`c_n(k+1)` is the least integer greater than `c_n(k)` whose base-`n` digits added to those of
`c_n(1) + ... + c_n(k)` never reach `n` (no carry). Since a large power of `n` always works, every
greedy prefix extends, so the greedy sequence is the lexicographically least one. The order `ord n`
(A278743(n)) is the least `p > 0` with `c_n(k + p) = c_n(k) * n^b` for all `k > k0`, for some `k0, b`
(for `n = 4`, `c_4(k) = 2^(k-1)` has ratio `2` at step 1, which is not a power of `4`, so the order is 2).
-/

namespace OMA.S_oeis_a280052

/-- `NoCarry n s x`: adding `x` to `s` in base `n` produces no carry, i.e. every pair of
corresponding base-`n` digits sums to less than `n`. -/
def NoCarry (n s x : ℕ) : Prop :=
  ∀ i : ℕ, (Nat.digits n s).getD i 0 + (Nat.digits n x).getD i 0 < n

/-- `st n k = (c_n(k), c_n(1) + ... + c_n(k))`, built greedily: `c_n(k+1)` is the least `x > c_n(k)`
whose addition to the current partial sum produces no carry in base `n`. -/
noncomputable def st (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let x := sInf {x : ℕ | (st n k).1 < x ∧ NoCarry n (st n k).2 x}
    (x, (st n k).2 + x)

/-- `c n k = c_n(k)` for `k ≥ 1` (the value at `k = 0` is a dummy `0`). -/
noncomputable def c (n k : ℕ) : ℕ := (st n k).1

/-- The order of `c_n` (A278743(n)): the least `p > 0` such that eventually
`c_n(k + p) = c_n(k) * n^b` for some `b`. -/
noncomputable def ord (n : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∃ k0 b : ℕ, ∀ k, k0 < k → c n (k + p) = c n k * n ^ b}

/-- The listed terms of A280052, for `n = 2, 3, ..., 88` (offset 2). -/
def bData : List ℕ :=
  [1, 2, 1, 2, 3, 1, 2, 1, 4, 1, 2, 3, 4, 2, 1, 2, 4, 4, 2, 1, 1, 2, 1, 4, 2, 2, 3, 1, 2, 1,
    4, 2, 1, 3, 6, 1, 2, 5, 4, 2, 1, 3, 6, 2, 1, 2, 4, 4, 2, 3, 3, 6, 2, 1, 1, 2, 1, 4, 2, 4,
    3, 6, 2, 1, 5, 1, 2, 3, 4, 2, 1, 3, 6, 2, 1, 5, 6, 1, 2, 3, 4, 2, 2, 3, 6, 2, 1]

theorem main :
    ∀ n : ℕ, 2 ≤ n → n < 89 →
      ∃ k0 : ℕ, ∀ k, k0 < k → c n (k + ord n) = c n k * n ^ bData.getD (n - 2) 0 := by
  sorry

end OMA.S_oeis_a280052
