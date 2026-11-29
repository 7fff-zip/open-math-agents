import Mathlib

/-!
# OEIS A057811: Numbers k such that pi(k) is even

Source: https://oeis.org/A057811
Credit: Sudharsan Rajendiran

A057811 lists the positive integers `k` with `pi(k)` even, offset 1 (`a(1) = 1`). Charles R Greathouse IV
(Dec 19 2014) records that Chang and Li show `a(n) < 64 n + o(1)`. We state this with the `o(1)` term
as an explicit function `f` tending to `0`: `a(n) < 64 n + f(n)` for all `n ≥ 1`. The further claim
`a(n) < 8 n + o(1)`, which holds only under the Hardy-Littlewood prime tuples conjecture, is not
stated.

Conventions: `pi` is `Nat.primeCounting`; `a(n) = Nat.nth P (n - 1)` where `P k` is `1 ≤ k` and
`pi(k)` even (so `k = 0`, with `pi(0) = 0`, is excluded).
-/

namespace OMA.S_oeis_a057811

/-- The defining property: `k ≥ 1` and `pi(k)` is even. -/
def P (k : ℕ) : Prop := 1 ≤ k ∧ Even (Nat.primeCounting k)

/-- A057811(n), offset 1: the `n`-th positive integer `k` with `pi(k)` even. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n → (a n : ℝ) < 64 * n + f n := by
  sorry

end OMA.S_oeis_a057811
