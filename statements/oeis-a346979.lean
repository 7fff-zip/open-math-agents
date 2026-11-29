import Mathlib

/-!
# OEIS A346979: count of the prime decimal descendants of n

Source: https://oeis.org/A346979
Credit: Sudharsan Rajendiran

A346979(n) is the number of prime decimal descendants of `n`: the prime decimal children of `n`
(primes obtained by appending one decimal digit to `n`), their prime decimal children, and so on.
Ya-Ping Lu conjectured (Aug 2021):
1. `a(n) ≤ 83` for all `n`;
2. `lim_{n->oo} n0/n = 1`, where `n0` is the number of `k ≤ n` with `a(k) = 0`.

Conventions: `m` is a prime decimal descendant of `n` when, for some `j ≥ 1`, deleting the last `j`
digits of `m` gives `n` (that is, `m / 10^j = n`) and every intermediate number `m / 10^i` with
`i < j` is prime. For `n = 0` these are exactly the right-truncatable primes, giving `a(0) = 83`.
We count with `Set.encard` (a value in `ℕ∞`), so conjecture 1 also asserts that each set of
descendants is finite. The offset is 0.
-/

namespace OMA.S_oeis_a346979

/-- `m` is a prime decimal descendant of `n`. -/
def IsDesc (n m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ m / 10 ^ j = n ∧ ∀ i < j, (m / 10 ^ i).Prime

/-- A346979(n): the number of prime decimal descendants of `n` (as an element of `ℕ∞`). -/
noncomputable def a (n : ℕ) : ℕ∞ :=
  {m : ℕ | IsDesc n m}.encard

theorem main :
    (∀ n : ℕ, a n ≤ 83) ∧
    Filter.Tendsto
      (fun N : ℕ => (Set.ncard {k : ℕ | k ≤ N ∧ a k = 0} : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a346979
