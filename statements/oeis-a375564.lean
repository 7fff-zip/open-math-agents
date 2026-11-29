import Mathlib

/-!
# OEIS A375564: coprime to a prime predecessor, sharing a factor with a composite one

Source: https://oeis.org/A375564
Credit: Sudharsan Rajendiran

A375564 is defined by `a(1) = 1`, `a(2) = 2` and, for `n > 2`, `a(n)` is the smallest unused
positive number that is coprime to `a(n-1)` if `a(n-1)` is prime, and otherwise shares a factor
with `a(n-1)`. The entry also observes fixed points and that infinitely many are likely; only
the permutation conjecture is stated here.
The sequence is conjectured to be a permutation of the positive integers. We state: the map
`n ↦ a(n)` on `n ≥ 1` is injective and hits every positive integer.

Conventions: `tab N = [a(1), ..., a(N+2)]` is built greedily from the initial terms, each
new term being the least positive `m` not in the list satisfying `Ok`. The sequence is
1-indexed: `a n = (tab (n-1)).getD (n-1) 0`.
-/

namespace OMA.S_oeis_a375564

/-- If the last term `x` of `l` is prime, `m` is coprime to `x`; otherwise `gcd(m, x) > 1`. -/
def Ok (l : List ℕ) (m : ℕ) : Prop :=
  if (l.getLastD 0).Prime then Nat.Coprime (l.getLastD 0) m else 1 < Nat.gcd (l.getLastD 0) m

/-- `tab N = [a(1), ..., a(N+2)]`. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2]
  | N + 1 => tab N ++ [sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}]

/-- A375564(n), 1-indexed. -/
noncomputable def a (n : ℕ) : ℕ := (tab (n - 1)).getD (n - 1) 0

theorem main :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a375564
