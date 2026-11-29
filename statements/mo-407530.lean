import Mathlib

/-!
# MathOverflow 407530: a recurrence for block sums of a 2-regular sequence

Source: https://mathoverflow.net/questions/407530
Credit: Sudharsan Rajendiran

Fix an integer `m ≥ 2` and let `f(n)` be the 2-adic valuation of `n`. Define `a(0) = a(1) = 1`,
`a(2n) = a(n) + a(n - 2^f(n)) + a(2n - 2^f(n))` and `a(2n+1) = m a(n)`, and put
`s(n, m) = ∑_{k=0}^{2^n - 1} a(k)`. The asker conjectures that for every `m ≥ 2`,
`s(0, m) = 1` and
`s(n, m) = (n+m) s(n-1, m) + ((m+1)^2 - 4) (n+m-1) (g(n+m-2) - g(m+1)) / ((m+3) (m+1)!)`,
where `g(n) = ∑_{k=0}^{n-1} k!` is the left factorial.

Conventions: the recurrence is stated for all `n ≥ 1` and computed in `ℚ`. The sequence `a`
(for a fixed `m`) is computed as a list of its first values, built term by term (all indices
used for `a(k)` are below `k`). We checked numerically that the recurrence holds for
`2 ≤ m ≤ 6`, `n ≤ 13`.
-/

namespace OMA.S_mo_407530

/-- The value `a(k)` computed from the list `L` of the values `a(0), ..., a(k-1)`. -/
def step (m k : ℕ) (L : List ℕ) : ℕ :=
  if k ≤ 1 then 1
  else if k % 2 = 1 then m * L.getD (k / 2) 0
  else
    let n := k / 2
    let f := padicValNat 2 n
    L.getD n 0 + L.getD (n - 2 ^ f) 0 + L.getD (k - 2 ^ f) 0

/-- The list `[a(0), ..., a(N-1)]`. -/
def table (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | N + 1 => table m N ++ [step m N (table m N)]

/-- The sequence `a(k)` (depending on the fixed `m`). -/
def a (m k : ℕ) : ℕ := (table m (k + 1)).getD k 0

/-- `s(n, m) = ∑_{k=0}^{2^n - 1} a(k)`. -/
def s (n m : ℕ) : ℕ := ∑ k ∈ Finset.range (2 ^ n), a m k

/-- The left factorial `g(n) = ∑_{k=0}^{n-1} k!`. -/
def g (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, k.factorial

theorem main :
    ∀ m : ℕ, 2 ≤ m → s 0 m = 1 ∧ ∀ n : ℕ, 1 ≤ n →
      (s n m : ℚ) = ((n : ℚ) + m) * s (n - 1) m +
        (((m : ℚ) + 1) ^ 2 - 4) * (((n : ℚ) + m - 1) * ((g (n + m - 2) : ℚ) - g (m + 1))) /
          (((m : ℚ) + 3) * (m + 1).factorial) := by
  sorry

end OMA.S_mo_407530
