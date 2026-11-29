import FormalConjectures.ErdosProblems.«264»

-- Reduction Erdos264.erdos_264.parts.ii.R1 of Erdős Problem 264 (Part ii)
-- Credit: @Oceanswave

/-!
# Rational Tail-Shift & Positive-Denominator Reduction of Erdős Problem 264 (Part ii)

Reduces Erdős Problem 264(ii) (`IsIrrationalitySequence Nat.factorial`, i.e. irrationality of
`∑' n, 1 / (n! + b n)` for every bounded nonzero integer perturbation `b` with `n! + b n ≠ 0`) into
two exact, lossless components:
1. `H1`: **Summability & Rational Prefix-Splitting Bridge** — establishes absolute summability of
   `1 / (n! + b n)` by comparison with `2 / n!`, peels off the finite rational prefix `n < N0`
   where `|b n| ≤ B < N0!`, and reduces irrationality of the full series to the strictly positive
   tail series starting at `N0`.
2. `H2`: **Positive-Denominator Tail Irrationality Core** — irrationality of
   `∑' n, 1 / ((n + N0)! + b n)` whenever `1 ≤ B < N0!` and `0 < |b n| ≤ B` for all `n`.
-/

namespace OMA.R_Erdos264_erdos_264_parts_ii_R1

open scoped Classical

/-- Summability and rational prefix-splitting bridge: irrationality of every strictly-positive-denominator
tail Ahmes series `∑' n, 1 / ((n + N0)! + b n)` with `1 ≤ B < N0!` and `0 < |b n| ≤ B` implies
`Erdos264.IsIrrationalitySequence Nat.factorial`. -/
def H1 : Prop :=
  (∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))) →
  Erdos264.IsIrrationalitySequence Nat.factorial

/-- Positive-denominator tail irrationality core: for every `1 ≤ B < N0!` and every sequence
`b : ℕ → ℤ` with `0 < |b n| ≤ B`, the shifted series `∑' n, 1 / ((n + N0)! + b n)` is irrational. -/
def H2 : Prop :=
  ∀ (B N0 : ℕ) (b : ℕ → ℤ),
    1 ≤ B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

theorem main : H1 → H2 → type_of% @Erdos264.erdos_264.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos264_erdos_264_parts_ii_R1
