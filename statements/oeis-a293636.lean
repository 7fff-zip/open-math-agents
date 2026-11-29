import Mathlib

/-!
# OEIS A293636: a(n) = sum of a(i) over i | n-1 plus sum of a(j) over j | n-2

Source: https://oeis.org/A293636
Credit: Sudharsan Rajendiran

A293636 is defined by `a(1) = a(2) = 1` and, for `n ≥ 3`,
`a(n) = (Sum_{i | n-1} a(i)) + Sum_{j | n-2} a(j)`: `1, 1, 3, 6, 12, 21, 39, 66, ...` (offset 1).
Ilya Gutkovskiy conjectured (Oct 2017) that `a(n) ~ c * phi^n`, where `phi` is the golden ratio
and `c = 1.83226227102725...`. We state: there is `c` with
`1.83226227102725 ≤ c < 1.83226227102726` such that `a(n) ~ c * phi^n` as `n → ∞`.

Conventions: the values are computed by structural recursion as a list `tab N = [a 0, ..., a (N-1)]`
(with the unused value `a 0 = 0`); divisors of `n - 1` and `n - 2` are all `< n` for `n ≥ 3`, so the
list lookups are in range. `phi = (1 + sqrt 5)/2`.
-/

namespace OMA.S_oeis_a293636

/-- The value at index `n` computed from the list `t` of the earlier values. -/
def step (t : List ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n ≤ 2 then 1
  else (∑ i ∈ (n - 1).divisors, t.getD i 0) + ∑ j ∈ (n - 2).divisors, t.getD j 0

/-- `tab N` is the list `[a 0, a 1, ..., a (N-1)]`. -/
def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [step (tab N) N]

/-- A293636(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  (tab (n + 1)).getD n 0

theorem main :
    ∃ c : ℝ, (1.83226227102725 : ℝ) ≤ c ∧ c < 1.83226227102726 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => c * ((1 + Real.sqrt 5) / 2) ^ n) := by
  sorry

end OMA.S_oeis_a293636
