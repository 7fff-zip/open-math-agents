import Mathlib

/-!
# A324669: a square that takes a lesser twin prime to another one

Source: https://oeis.org/A324669
Credit: @R-Dson

`a(n)` is the least `k > 0` such that `A001359(n) + k ^ 2` is again in A001359, the sequence of
the lesser members of the twin prime pairs. The generalized Bunyakovsky conjecture implies that
`a(n)` exists for every `n ≥ 2`; the conjecture is that it does.

Conventions.
- A001359 lists `3, 5, 11, 17, 29, 41, ...`, the primes `p` such that `p + 2` is also prime.
  `A001359 n` is its n-th term, 1-indexed.
- `a(n)` is the infimum in `ℕ` of the set of positive such `k`, so it is `0` exactly when the
  set is empty.
- The offset of the entry is `2`: `3 + k ^ 2` is never a lesser twin prime, so nothing is claimed
  for `n = 1`.
- Example of the entry: `a(3) = 114`, since `A001359(3) = 11` and `11 + 114 ^ 2 = 13007` is the
  lesser member of the twin pair `13007, 13009`, and no smaller `k` works.
-/

namespace OMA.S_oeis_a324669

/-- `p` is the lesser member of a twin prime pair: `p` and `p + 2` are prime. -/
def IsLesserTwin (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

/-- A001359: the n-th lesser member of a twin prime pair, 1-indexed. -/
noncomputable def A001359 (n : ℕ) : ℕ := Nat.nth IsLesserTwin (n - 1)

/-- Least `k > 0` such that `A001359 n + k ^ 2` is the lesser member of a twin prime pair, or
`0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ IsLesserTwin (A001359 n + k ^ 2)}

theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a324669
