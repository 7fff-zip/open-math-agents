import Mathlib

/-!
# OEIS A195101: solid numbers (integer complexity)

Source: https://oeis.org/A195101
Credit: Sudharsan Rajendiran

Let `||n||` = A005245(n) be the integer complexity of `n`: the least number of `1`s needed to
write `n` using `+`, `*` and parentheses. The solid numbers (A195101) are the numbers `m ≥ 1`
with `||m|| < ||k|| + ||m - k||` for all `1 ≤ k < m`. The entry conjectures that for every solid
number `m > 1` there is some number `n` such that `||n|| = ||m|| + ||n - m||` and such that for every
representation `n = u * v` with `u, v ≥ 2` we have `||n|| < ||u|| + ||v||`, and for every `1 ≤ k < m`
we have `||n|| < ||k|| + ||n - k||`. (The entry notes that the first `n` needing `k = 6`, the
smallest solid number `> 1`, is `21080618`.)

Conventions: we require `m < n` so that `n - m` is a positive number, as intended. The complexity is
computed by the standard recursion `||1|| = 1` and, for `n ≥ 2`, `||n||` is the least value of
`||a|| + ||n - a||` (`1 ≤ a < n`) and `||u|| + ||v||` (`u * v = n`, `u, v ≥ 2`), built as a list
table: `cTab N` lists `||0||, ..., ||N+1||` (with junk value `||0|| = 0`).
-/

namespace OMA.S_oeis_a195101

/-- `cTab N` is the list of complexities of `0, 1, ..., N + 1` (junk value `0` at `0`). -/
noncomputable def cTab : ℕ → List ℕ
  | 0 => [0, 1]
  | N + 1 =>
    cTab N ++ [sInf {s | (∃ a, 1 ≤ a ∧ a < N + 2 ∧
        s = (cTab N).getD a 0 + (cTab N).getD (N + 2 - a) 0) ∨
      (∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ u * v = N + 2 ∧ s = (cTab N).getD u 0 + (cTab N).getD v 0)}]

/-- The integer complexity A005245(n) (junk value `0` at `n = 0`). -/
noncomputable def cpx (n : ℕ) : ℕ :=
  (cTab n).getD n 0

/-- `m` is a solid number (A195101). -/
def Solid (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ k, 1 ≤ k → k < m → cpx m < cpx k + cpx (m - k)

theorem main :
    ∀ m : ℕ, Solid m → 1 < m →
      ∃ n, m < n ∧ cpx n = cpx m + cpx (n - m) ∧
        (∀ u v, 2 ≤ u → 2 ≤ v → u * v = n → cpx n < cpx u + cpx v) ∧
        ∀ k, 1 ≤ k → k < m → cpx n < cpx k + cpx (n - k) := by
  sorry

end OMA.S_oeis_a195101
