import Mathlib

/-!
# Relative density of Carmichael numbers in OEIS A231569

José María Grau Ribas conjectured that the Carmichael numbers have relative natural density
strictly between zero and one among the composite integers `n` for which the Carmichael
function divides `2(n−1)`. The counts in the quotient include both endpoints.

Source: https://oeis.org/A231569
-/

namespace OMA.S_oeis_a231569

/-- Composite numbers in A231569. -/
def terms : Set ℕ :=
  {n | 1 < n ∧ ¬ n.Prime ∧ ArithmeticFunction.carmichael n ∣ 2 * (n - 1)}

/-- For a composite `n`, the exponent of the unit group modulo `n` divides `n−1` exactly
when `n` is a Carmichael number. -/
def carmichaelNumbers : Set ℕ :=
  {n | 1 < n ∧ ¬ n.Prime ∧ ArithmeticFunction.carmichael n ∣ n - 1}

noncomputable def countThrough (s : Set ℕ) (N : ℕ) : ℕ := (s ∩ Set.Icc 1 N).ncard

theorem main : ∃ d : ℝ, 0 < d ∧ d < 1 ∧
    Filter.Tendsto (fun N : ℕ => (countThrough (terms ∩ carmichaelNumbers) N : ℝ) /
      (countThrough terms N : ℝ)) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a231569
