import Mathlib

/-!
# OEIS A118122: Least prime of level 2n-1

Source: https://oeis.org/A118122
Credit: Sudharsan Rajendiran

For the `i`-th prime `p` with gap `g` to the next prime, the weight (A117078) is the smallest `k`
with `p mod k = g` and A118534 is the largest such `k` (both `0` if there is none); the level of `p`
(A117563) is their quotient, or `0` if there is no such `k`. A118122(n) is the least prime of level
`2n - 1`. The entry conjectures that there are infinitely many primes at each level; following the
sequence, we state this for every odd level `2n - 1` with `n ≥ 1`.

Conventions: primes are indexed from `0` by `Nat.nth Nat.Prime`; any `k` with `p mod k = g`
satisfies `g < k ≤ p`, so the largest one is `Nat.findGreatest` below `p`; the smallest is an
`sInf` (equal to `0` when there is none, and then the level is `0 / 0 = 0`).
-/

namespace OMA.S_oeis_a118122

/-- The `i`-th prime, indexed from `0`. -/
noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- The gap from the `i`-th prime to the next prime. -/
noncomputable def gap (i : ℕ) : ℕ := pr (i + 1) - pr i

/-- The weight (A117078): the smallest `k` with `pr i mod k = gap i`, or `0` if none. -/
noncomputable def weight (i : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ pr i % k = gap i}

/-- A118534: the largest `k` with `pr i mod k = gap i`, or `0` if none. -/
noncomputable def top (i : ℕ) : ℕ := Nat.findGreatest (fun k => pr i % k = gap i) (pr i)

/-- The level of the `i`-th prime (A117563): `top / weight`, which is `0` when no `k` exists. -/
noncomputable def level (i : ℕ) : ℕ := top i / weight i

theorem main :
    ∀ n : ℕ, 1 ≤ n → Set.Infinite {i : ℕ | level i = 2 * n - 1} := by
  sorry

end OMA.S_oeis_a118122
