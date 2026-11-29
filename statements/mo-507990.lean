import Mathlib

/-!
# Lacunary sequences with ratio 3 and fractional parts avoiding small values

Source: https://mathoverflow.net/questions/507990
Credit: Sudharsan Rajendiran

For a sequence of positive integers `(x_n)` consider the property: there exist `α ∈ [0, 1]` and
`ε > 0` with `{α x_n} ∈ [ε, 1/2]` for all `n` (`{t}` the fractional part). Dubickas showed this
holds whenever `liminf x_(n+1)/x_n > 3`; it fails for `x_n = 2^n`, and the asker found a failing
example with `liminf x_(n+1)/x_n = 1 + sqrt 2`. The question: is there a sequence of positive
integers with `liminf x_(n+1)/x_n = 3` for which the property fails? We state the affirmative
answer.

Conventions: the sequence is indexed from `0` (`x : ℕ → ℕ`), which is the same as indexing from
`1`; the liminf is `Filter.liminf` over `atTop` of the real ratios (the ratios are positive, so
it is the genuine liminf whenever it is finite; for ratios tending to infinity the Mathlib value is
`0`, so the equation with `3` is faithful); the fractional part is `Int.fract`.
-/

namespace OMA.S_mo_507990

/-- The property: some `α ∈ [0, 1]` and `ε > 0` keep every `{α x_n}` inside `[ε, 1/2]`. -/
def Star (x : ℕ → ℕ) : Prop :=
  ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, Int.fract (α * (x n : ℝ)) ∈ Set.Icc ε (1 / 2)

theorem main :
    ∃ x : ℕ → ℕ, (∀ n, 0 < x n) ∧
      Filter.liminf (fun n => (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop = 3 ∧ ¬ Star x := by
  sorry

end OMA.S_mo_507990
