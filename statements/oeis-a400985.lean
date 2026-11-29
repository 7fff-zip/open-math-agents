import Mathlib

/-!
# OEIS A400985: longest run below 2^n of integers with the same Collatz step count

Source: https://oeis.org/A400985
Credit: Sudharsan Rajendiran

A400985(n) (offset 1) is the length of the longest run of consecutive positive integers `< 2^n`
that take the same number of Collatz steps to reach `1`, for the map `x -> x/2` (`x` even),
`x -> 3x + 1` (`x` odd). Wu (1992) conjectured that the length of the longest such run in
`[1, M)` tends to infinity with `M` (Garner's conjecture that there are arbitrarily long runs of
consecutive integers with the same height). Since the longest run in `[1, M)` is nondecreasing in
`M`, this is equivalent to `a(n) -> oo`, which we state.

Conventions: `col` is the Collatz map; `m` reaches `1` when `col^[k] m = 1` for some `k`, and
`steps m` is the least such `k` (defined with `sInf`). A run of length `L` starting at `s >= 1`
with `s + L <= 2^n` consists of `s, ..., s + L - 1`, all reaching `1` with the same number of steps
as `s`; `a n` is the `sSup` of such `L` (the set is bounded by `2^n`). The definitions reproduce the
listed data (checked numerically for `n <= 14`).
-/

namespace OMA.S_oeis_a400985

/-- The Collatz map. -/
def col (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- `m` reaches `1` under the Collatz map. -/
def Reaches (m : ℕ) : Prop := ∃ k : ℕ, col^[k] m = 1

/-- The number of Collatz steps of `m` to reach `1` (A006577). -/
noncomputable def steps (m : ℕ) : ℕ := sInf {k : ℕ | col^[k] m = 1}

/-- A400985(n): the longest run of consecutive positive integers `< 2^n` with equal step counts. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {L : ℕ | ∃ s : ℕ, 1 ≤ s ∧ s + L ≤ 2 ^ n ∧
    ∀ i < L, Reaches (s + i) ∧ steps (s + i) = steps s}

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a400985
