import Mathlib

/-!
# A037000: positions of the digit '1' in the decimal expansion of Pi

Source: https://oeis.org/A037000
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A037000 (offset 1) lists the positions of the digit 1 in the decimal expansion of Pi, where
positions are the indices `n` of the digits `d(n)` such that `Pi = Sum_{n >= 0} d(n)/10^n`
(so the initial digit 3 is at position 0): 1, 3, 37, 40, 49, 68, 94, 95, 103, 110, ...

Conjecture (formula section of the entry): `a(n) ~ 10n`.

Formalization notes:
* The digit at position `i` is `floor(Pi * 10^i) mod 10`. With this convention the positions
  of the digit 1 below 400 are exactly the first 43 terms of the entry.
* `a n` for `n >= 1` is `Nat.nth` of the predicate at index `n - 1` (`Nat.nth` counts from 0).
-/

namespace OMA.S_oeis_a037000

/-- The digit of `π` at position `i`, the leading 3 being at position 0. -/
noncomputable def digit (i : ℕ) : ℕ :=
  ⌊Real.pi * (10 : ℝ) ^ i⌋₊ % 10

/-- A037000(n) for `n ≥ 1`: the position of the `n`-th digit 1 of `π`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun i : ℕ => digit i = 1) (n - 1)

/-- `a(n) ~ 10 n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 10 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a037000
