import Mathlib

/-!
# OEIS A290633: earliest sequence with noncoprime neighbors and distinct consecutive pairs

Source: https://oeis.org/A290633
Credit: Sudharsan Rajendiran

A290633 is the lexicographically earliest sequence of positive integers such that, for all
`n > 0`, `gcd(a(n), a(n+1)) > 1` and `a(n) ≠ a(n+2)`, and for `m < n`,
`a(m) ≠ a(n)` or `a(m+1) ≠ a(n+1)`. The entry conjectures that `(a(n), a(n+1))` runs over all
pairs of noncoprime positive integers. We state: for all positive `x, y` with `gcd(x, y) > 1`
there is `n ≥ 1` with `a(n) = x` and `a(n+1) = y`.

Conventions: every admissible prefix can be extended (e.g. by a fresh large multiple of the last
term), so the lexicographically earliest sequence is the greedy one. `a(1) = 2`, since `a(1) = 1`
would force `gcd(a(1), a(2)) = 1`. `tab N = [a(1), ..., a(N+1)]`, and `a n = (tab n).getD (n-1) 0`.
-/

namespace OMA.S_oeis_a290633

/-- `m` may be appended to the prefix `l`: positive, not coprime to the last term, different
from the term two places back, and the new consecutive pair does not occur earlier. -/
def Ok (l : List ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ 1 < Nat.gcd (l.getLastD 0) m ∧ (2 ≤ l.length → m ≠ l.getD (l.length - 2) 0) ∧
    ∀ i : ℕ, i + 1 < l.length → (l.getD i 0, l.getD (i + 1) 0) ≠ (l.getLastD 0, m)

/-- `tab N = [a(1), ..., a(N+1)]`, built greedily. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [2]
  | N + 1 => tab N ++ [sInf {m : ℕ | Ok (tab N) m}]

/-- A290633(n), 1-indexed. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main :
    ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 1 < Nat.gcd x y → ∃ n : ℕ, 1 ≤ n ∧ a n = x ∧ a (n + 1) = y := by
  sorry

end OMA.S_oeis_a290633
