import Mathlib

/-!
# OEIS A225064: the decimal digits of `frac (e^e^e^e)`

Source: https://oeis.org/A225064 (OEIS Foundation, CC BY-SA 4.0).

The entry gives the decimal expansion of the fractional part of `e^(e^(e^e))`
(offset 0, `frac (e^e^e^e) = 0.2212029997921176538924919342...`), and its comment
states, verbatim: `It was conjectured (but remains unproved) that this sequence is
infinite and aperiodic`.

As a function `ℕ → ℕ` a digit sequence is always infinite, so the content of the
conjecture is aperiodicity: the digit string is not eventually periodic.  Since an
eventually periodic expansion (in particular an eventually vanishing one) defines a
rational number, the conjecture is the statement that `frac (e^e^e^e)` is not the
fractional part of a rational; no power tower `e, e^e, e^e^e, ...` is known to be
rational - even the irrationality of `e^e` is open - so this is a genuine open
conjecture, not a classical theorem.

Digits are the standard ones, `digit n = floor (frac * 10 ^ (n+1)) mod 10`, which is
what `RealDigits[FractionalPart[E^E^E^E]]` of the entry computes; the first 120 of
them (the whole b-file) were checked against the entry by an independent
high-precision evaluation of `e^e^e^e`.

Credit: @trnorga
-/

namespace OMA.S_oeis_a225064

/-- `e^(e^(e^e))`, the number whose fractional part A225064 expands. -/
noncomputable def tower : ℝ := Real.exp (Real.exp (Real.exp (Real.exp 1)))

/-- The fractional part of `e^e^e^e`. -/
noncomputable def fracTower : ℝ := Int.fract tower

/-- The `n`-th decimal digit of the fractional part of `e^e^e^e`, offset 0. -/
noncomputable def digit (n : ℕ) : ℕ := ⌊fracTower * (10 : ℝ) ^ (n + 1)⌋₊ % 10

/-- A225064 is aperiodic: its decimal expansion is not eventually periodic. -/
theorem main : ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → digit (n + p) = digit n := by
  sorry

end OMA.S_oeis_a225064
