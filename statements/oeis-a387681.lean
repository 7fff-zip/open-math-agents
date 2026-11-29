import Mathlib

/-!
# OEIS A387681: Numbers with exactly seven representations s_1^x_1 + ... + s_t^x_t

Source: https://oeis.org/A387681
Credit: Sudharsan Rajendiran

A387681 lists the numbers that can be written in exactly seven ways as
`s_1^x_1 + ... + s_t^x_t` with `1 < s_1 < ... < s_t` and `{s_1, ..., s_t} = {x_1, ..., x_t}` for
some `t > 0`. The entry conjectures that the sequence is infinite.

Conventions: a way is a triple `(t, s, x)` with `t > 0`, `s, x : Fin t → ℕ`, `s` strictly
increasing with all values `> 1`, the value sets of `s` and `x` equal, and
`∑ i, s i ^ x i = n`. (The same definition with exactly one or two ways reproduces the data of
A385969 and A386966.)
-/

namespace OMA.S_oeis_a387681

/-- The number of ways to write `n` as `s_1^x_1 + ... + s_t^x_t` with `t > 0`,
`1 < s_1 < ... < s_t` and `{s_1, ..., s_t} = {x_1, ..., x_t}`. -/
noncomputable def ways (n : ℕ) : ℕ :=
  {w : Σ t : ℕ, (Fin t → ℕ) × (Fin t → ℕ) |
    0 < w.1 ∧ StrictMono w.2.1 ∧ (∀ i, 1 < w.2.1 i) ∧ Set.range w.2.1 = Set.range w.2.2 ∧
      ∑ i, w.2.1 i ^ w.2.2 i = n}.ncard

/-- Conjecture: there are infinitely many numbers with exactly seven such representations. -/
theorem main : Set.Infinite {n : ℕ | ways n = 7} := by
  sorry

end OMA.S_oeis_a387681
