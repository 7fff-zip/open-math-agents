import Mathlib

/-!
# OEIS A382655: symmetric non-coprimality chain

Source: https://oeis.org/A382655
Credit: Sudharsan Rajendiran

A382655 is the lexicographically earliest sequence of distinct positive integers such that if
`m = a(n-1)`, then `a(n)` is the smallest novel number `k` such that, with `g = gcd(m, k)`:
`g > 1`, `m/g > 1`, `k/g > 1` and `gcd(m/g, k) = gcd(k/g, m) = 1`. It starts with `a(1) = 6`, the
smallest number admitting such a `k`, and continues 10, 14, 18, 22, 26, 30, 21, 12, ... The OEIS entry
conjectures that the sequence is a permutation of A024619, the numbers that are not prime powers
(A024619 does not contain 1, since `1 = p^0` is a prime power).

Conventions: `terms k = [a(1), ..., a(k+1)]`; each new term is the `sInf` of the positive numbers
not yet used that are related to the previous term. The conjecture is stated as `Set.BijOn a`
from the indices `n ≥ 1` onto `{m | 1 < m ∧ ¬ IsPrimePow m}`.
-/

namespace OMA.S_oeis_a382655

/-- The relation `m # k` of A382655. -/
def Rel (m k : ℕ) : Prop :=
  1 < Nat.gcd m k ∧ 1 < m / Nat.gcd m k ∧ 1 < k / Nat.gcd m k ∧
    Nat.gcd (m / Nat.gcd m k) k = 1 ∧ Nat.gcd (k / Nat.gcd m k) m = 1

/-- `terms k = [a(1), ..., a(k+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [6]
  | k + 1 => terms k ++
      [sInf {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Rel ((terms k).getLast?.getD 0) v}]

/-- A382655(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 < m ∧ ¬ IsPrimePow m} := by
  sorry

end OMA.S_oeis_a382655
