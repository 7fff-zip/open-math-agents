import Mathlib

/-!
# OEIS A374612: coprime to the previous term, sharing a factor with an earlier term coprime to it

Source: https://oeis.org/A374612
Credit: Sudharsan Rajendiran

A374612 is defined by `a(n) = n` for `n ≤ 3` and, for `n > 3`, `a(n)` is the smallest unused positive
number that is coprime to `a(n-1)` but has a common factor with any other previous term that is
also coprime to `a(n-1)`. Here any is read existentially (some such earlier term), as the
example `a(11) = 25` in the entry and the data show.
The sequence is conjectured to be a permutation of the positive integers. We state: the map
`n ↦ a(n)` on `n ≥ 1` is injective and hits every positive integer.

Conventions: `tab N = [a(1), ..., a(N+3)]` is built greedily from the initial terms, each
new term being the least positive `m` not in the list satisfying `Ok`. The sequence is
1-indexed: `a n = (tab (n-1)).getD (n-1) 0`.
-/

namespace OMA.S_oeis_a374612

/-- `m` is coprime to the last term `x` of `l` and shares a factor with some earlier term
(before `x`) that is coprime to `x`. -/
def Ok (l : List ℕ) (m : ℕ) : Prop :=
  Nat.Coprime (l.getLastD 0) m ∧
    ∃ t ∈ l.dropLast, Nat.Coprime t (l.getLastD 0) ∧ 1 < Nat.gcd m t

/-- `tab N = [a(1), ..., a(N+3)]`. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | N + 1 => tab N ++ [sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}]

/-- A374612(n), 1-indexed. -/
noncomputable def a (n : ℕ) : ℕ := (tab (n - 1)).getD (n - 1) 0

theorem main :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a374612
