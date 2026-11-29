import Mathlib

/-!
# OEIS A255617: smallest even Yellowstone term below 2 prime(n) occurring after 2 prime(n)

Source: https://oeis.org/A255617
Credit: Sudharsan Rajendiran

A255617(n) is the smallest even term in A098550 (the Yellowstone permutation) less than
`2 prime(n)` but occurring after `2 prime(n)`; `a(n) = 0` if no such term exists. The entry
(Vladimir Shevelev, Feb 2015) conjectures: for `n ≥ 5`, positive `a(n) > prime(n)`.

Conventions: A098550 has `a(n) = n` for `n ≤ 3`, and for `n > 3`, `a(n)` is the smallest positive
number not already in the sequence that shares a factor with `a(n-2)` and is coprime to `a(n-1)`.
We build it as a growing list `ysList k` holding the first `k + 3` terms; `yellowstone n` is the
`n`-th term (1-indexed). The position of `2 prime(n)` is the least index `k ≥ 1` with
`yellowstone k = 2 prime(n)`, and `a(n)` is the infimum of the set of even values `v < 2 prime(n)`
taken at a later index; `sInf` of the empty set is `0`, matching `a(n) = 0` when there is no such
term. `prime(n) = Nat.nth Nat.Prime (n - 1)`.
-/

namespace OMA.S_oeis_a255617

/-- The first `k + 3` terms of the Yellowstone permutation A098550. -/
noncomputable def ysList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 =>
    ysList k ++
      [sInf {m : ℕ | 0 < m ∧ m ∉ ysList k ∧
        Nat.Coprime m ((ysList k).getD ((ysList k).length - 1) 0) ∧
        1 < Nat.gcd m ((ysList k).getD ((ysList k).length - 2) 0)}]

/-- A098550(n), the Yellowstone permutation, for `n ≥ 1`. -/
noncomputable def yellowstone (n : ℕ) : ℕ :=
  (ysList n).getD (n - 1) 0

/-- The `n`-th prime, 1-indexed. -/
noncomputable def prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

/-- The index at which `2 prime(n)` occurs in A098550. -/
noncomputable def posTwoP (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ yellowstone k = 2 * prime n}

/-- A255617(n): the smallest even term of A098550 below `2 prime(n)` occurring after `2 prime(n)`,
or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v : ℕ | Even v ∧ v < 2 * prime n ∧ ∃ k : ℕ, posTwoP n < k ∧ yellowstone k = v}

theorem main : ∀ n : ℕ, 5 ≤ n → 0 < a n → prime n < a n := by
  sorry

end OMA.S_oeis_a255617
