import Mathlib

/-!
# OEIS A361190: Lattice paths between the x-axis and the diagonal with steps (1,1), (1,-1), (-1,0)

Source: https://oeis.org/A361190
Credit: Sudharsan Rajendiran

A361190(n) is the number of `4n`-step lattice paths starting and ending at `(0,0)` that do not go
above the diagonal `x = y` or below the x-axis, using steps in `{(1,1), (1,-1), (-1,0)}`.
Vaclav Kotesovec (Feb 17 2026) gives `a(n) ~ c * 2^(6*n) / n^alpha` with numerically determined
`alpha = 4.28853554307...` and `c = 0.1818192...`, and conjectures `alpha = 1 + Pi/arctan(sqrt(2))`.
We state: there is a real constant `c` with `a(n) ~ c * 2^(6*n) / n^(1 + Pi/arctan(sqrt 2))`.

Conventions: a path of length `L` is a word `w : Fin L → Fin 3` of step indices; `pos w k` is the
point reached after the first `k` steps. The path is counted when every visited point `(x, y)`
(for `k = 0, ..., L`) satisfies `0 ≤ y ≤ x` and the endpoint is `(0, 0)`. Asymptotic equivalence is
`Asymptotics.IsEquivalent Filter.atTop`.
-/

namespace OMA.S_oeis_a361190

/-- The three steps `(1,1)`, `(1,-1)`, `(-1,0)`. -/
def step : Fin 3 → ℤ × ℤ := ![(1, 1), (1, -1), (-1, 0)]

/-- The point reached after the first `k` steps of `w`. -/
def pos {L : ℕ} (w : Fin L → Fin 3) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin L, if (i : ℕ) < k then step (w i) else 0

/-- A361190(n): the number of valid paths with `4n` steps. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
    (∀ k ≤ 4 * n, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧ pos w (4 * n) = (0, 0))).card

theorem main : ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => c * (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))) := by
  sorry

end OMA.S_oeis_a361190
