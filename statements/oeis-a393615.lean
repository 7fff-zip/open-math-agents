import Mathlib

/-!
# OEIS A393615: every integer up to a(n) is a sum of at most n squares from {1^2, ..., n^2}

Source: https://oeis.org/A393615
Credit: Sudharsan Rajendiran

A393615(n) (offset 1) is the largest integer `m` such that every integer from `1` to `m` can be
represented as a sum of at most `n` squares from the set `{1^2, 2^2, ..., n^2}`. The formula
section records the conjecture (based on empirical data up to `n = 100`) that
`n^3 - a(n) ~ C n^(3/2)` with `C` approximately `5.3`. We state: there is a constant `C > 0` with
`n^3 - a(n)` asymptotically equivalent to `C n^(3/2)`; the approximate value `5.3` is empirical
and is not part of the statement.

Conventions: a representation of `k` is a multiplicity vector `c : Fin n → ℕ` (with `c i` copies of
`(i+1)^2`) with `Sum c i <= n` and `Sum c i (i+1)^2 = k`; `a n` is the `sSup` of the `m` such that
every `k` with `1 <= k <= m` is representable (the set is bounded by `n^3`, as no larger number is
representable). The difference `n^3 - a(n)` is taken in `ℝ`, and the equivalence is
`Asymptotics.IsEquivalent` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a393615

/-- `k` is a sum of at most `n` squares from `{1^2, ..., n^2}`. -/
def Rep (n k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, ∑ i, c i ≤ n ∧ ∑ i, c i * ((i : ℕ) + 1) ^ 2 = k

/-- A393615(n): the largest `m` such that every integer from `1` to `m` is representable. -/
noncomputable def a (n : ℕ) : ℕ := sSup {m : ℕ | ∀ k, 1 ≤ k → k ≤ m → Rep n k}

theorem main :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (n : ℝ) ^ 3 - (a n : ℝ))
        (fun n : ℕ => C * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a393615
