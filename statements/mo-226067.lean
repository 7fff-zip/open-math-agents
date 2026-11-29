import Mathlib

/-!
# The value `L(χ, 1)` for the nontrivial character modulo `4`

Source: https://mathoverflow.net/questions/226067

Question (MathOverflow 226067, 2015). Let `χ` be the Dirichlet character modulo `4` with
`χ(-1) = -1`. How does one see that `L(χ, 1) = π / (2√2)`? (The question asks the same for a
quadratic character modulo `5`.)

`main` states the correction made in the comments: the series
`L(χ, 1) = 1 - 1/3 + 1/5 - 1/7 + ⋯` converges to `π / 4` (Leibniz), so the claimed value
`π / (2√2)` is wrong.

Conventions:
* `χ` is any `DirichletCharacter ℂ 4` with `χ(-1) = -1`.
* `L(χ, 1)` is the limit of the partial sums `∑_{n < N} χ(n) / n` (the term `n = 0` is `0`),
  which is how the conditionally convergent value at `s = 1` is defined by its series.
-/

namespace OMA.S_mo_226067

open Filter Topology

/-- Partial sums `∑_{n < N} χ(n) / n` of the series of `L(χ, 1)`. -/
noncomputable def partialL (χ : DirichletCharacter ℂ 4) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, χ (n : ZMod 4) / n

/-- For the odd character `χ` modulo `4`, `L(χ, 1) = π / 4`, and in particular
`L(χ, 1) ≠ π / (2√2)`. -/
theorem main :
    ∀ χ : DirichletCharacter ℂ 4, χ (-1) = -1 →
      Tendsto (partialL χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) ∧
        ¬ Tendsto (partialL χ) atTop (𝓝 ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_226067
