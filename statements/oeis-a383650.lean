import Mathlib

/-!
# OEIS A383650: twin prime averages k with 3*k*2^d a twin prime average for some d dividing 3*k

Source: https://oeis.org/A383650
Credit: Sudharsan Rajendiran

A383650 lists, in increasing order, the averages `k` of a twin prime pair (`k - 1`, `k + 1` both prime)
such that `3*k*2^d` is also the average of a twin prime pair for some divisor `d` of `3*k`. Jakub Buczak
conjectured (May 2025) that `a(n) ~ b*n^c` for some constants `b` and `c` as `n` tends to infinity;
we state this as the existence of real `b`, `c` with `a(n)` asymptotically equivalent to `b * n^c`.

Conventions: `a n = Nat.nth InSeq (n - 1)` for `n ≥ 1` (offset 1); the value at `n = 0` does not matter
for the asymptotic statement.
-/

namespace OMA.S_oeis_a383650

/-- `k` is the average of a twin prime pair. -/
def TwinAvg (k : ℕ) : Prop := (k - 1).Prime ∧ (k + 1).Prime ∧ 2 ≤ k

/-- `k` is in A383650. -/
def InSeq (k : ℕ) : Prop := TwinAvg k ∧ ∃ d ∈ Nat.divisors (3 * k), TwinAvg (3 * k * 2 ^ d)

/-- A383650(n), the `n`-th term (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth InSeq (n - 1)

theorem main :
    ∃ b c : ℝ, Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => b * (n : ℝ) ^ c) := by
  sorry

end OMA.S_oeis_a383650
