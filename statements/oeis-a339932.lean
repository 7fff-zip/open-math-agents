import Mathlib

/-!
# A339932: `a(n+1) = a(n-4-a(n)^2) + 1`, starting with `a(1) = ... = a(5) = 0`

Source: https://oeis.org/A339932
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 1) is defined by `a(1) = a(2) = a(3) = a(4) = a(5) = 0` and
`a(n+1) = a(n-4-a(n)^2) + 1`. It starts 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, ...

Conjecture (formula section of the entry): `a(n) ~ (3*n)^(1/3)`.

Formalization notes:
* The sequence is built as a list: `table k = [a(1), ..., a(k+5)]`, each step appending the
  next term; `a(m)` is the entry of index `m - 1` (lists are indexed from 0).
* The back-reference `n - 4 - a(n)^2` is computed with natural-number subtraction. In the
  first 200000 terms it is always at least 1, so no truncation occurs there; the entry itself
  takes the recursion to be well defined for all `n`.
* `a n` is the term `a(n)` for `n >= 1` (the value at `n = 0` is irrelevant to the
  asymptotic statement).
-/

namespace OMA.S_oeis_a339932

/-- From `[a(1), ..., a(n)]` build `[a(1), ..., a(n+1)]`, where `a(n+1) = a(n-4-a(n)^2) + 1`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length
  let x := l.getLastD 0
  l ++ [l.getD (n - 4 - x ^ 2 - 1) 0 + 1]

/-- `table k = [a(1), ..., a(k+5)]`. -/
def table : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 0]
  | (k + 1) => extend (table k)

/-- A339932(n) for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  (table n).getD (n - 1) 0

/-- `a(n) ~ (3n)^(1/3)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a339932
