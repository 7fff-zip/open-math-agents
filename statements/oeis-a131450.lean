import Mathlib

/-!
# OEIS A131450: integers of a 3x+1 backward form with leading exponent n

Source: https://oeis.org/A131450
Credit: Sudharsan Rajendiran

A131450(n) (offset 1) is the number of integers `x` that can be written
`x = (2^c(1) - 2^c(2) - 3*2^c(3) - 3^2*2^c(4) - ... - 3^(m-2)*2^c(m) - 3^(m-1)) / 3^m`
for integers `n = c(1) > c(2) > ... > c(m) > 0` with `c(1) - c(2) != 2` if `m >= 2`.
The entry states the conjecture that `a(n)/a(n-1)` tends to `4/3`. We state this limit as
`a(n+1)/a(n) → 4/3` (the same limit; real division, and `a(n) > 0` for all large `n`).

Conventions: the exponents are `c : Fin (m+1) → ℕ` (so the number of exponents is `m+1 >= 1`),
with `c 0 = n`, strictly decreasing and all positive; the formula is multiplied out as
`3^(m+1) * x = 2^(c 0) - Σ_{i < m} 3^i * 2^(c (i+1)) - 3^m` over `ℤ`. `a(n)` counts the distinct
integers `x` obtained (`Set.ncard`; the set is finite since `m < n`).
-/

namespace OMA.S_oeis_a131450

/-- The set of integers `x` representable with leading exponent `n`. -/
def S (n : ℕ) : Set ℤ :=
  {x | ∃ m : ℕ, ∃ c : Fin (m + 1) → ℕ, c 0 = n ∧ StrictAnti c ∧ (∀ i, 0 < c i) ∧
    (1 ≤ m → c 0 - c 1 ≠ 2) ∧
    (3 : ℤ) ^ (m + 1) * x = 2 ^ (c 0) - (∑ i : Fin m, (3 : ℤ) ^ (i : ℕ) * 2 ^ (c i.succ)) - 3 ^ m}

/-- A131450(n): the number of such integers `x`. -/
noncomputable def a (n : ℕ) : ℕ := (S n).ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) Filter.atTop (nhds (4 / 3)) := by
  sorry

end OMA.S_oeis_a131450
