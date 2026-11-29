import Mathlib

/-!
# OEIS A253049: numbers in the Yellowstone permutation which appear immediately after a prime

Source: https://oeis.org/A253049
Credit: Sudharsan Rajendiran

A253049 lists the numbers in A098550 (the Yellowstone permutation) which appear immediately after
a prime. It is conjectured that this is the same as A253048 (the composite numbers in A098550
which appear immediately after a prime) except for the addition of `3, 13, 31` and `43` (the upper
members of the twin primes in A098550). Equivalently: the primes occurring in A098550 immediately
after a prime are exactly `3, 13, 31, 43`. We state both directions: every term immediately after a
prime term that is itself prime lies in `{3, 13, 31, 43}`, and each of these four does occur
immediately after a prime.

Conventions: A098550 has `a(n) = n` for `n ≤ 3`, and for `n > 3`, `a(n)` is the smallest positive
number not already in the sequence that shares a factor with `a(n-2)` and is coprime to `a(n-1)`.
We build it as a growing list `ysList k` holding the first `k + 3` terms; `yellowstone n` is the
`n`-th term (1-indexed). Terms after a prime are never `1`, so non-prime ones are composite.
-/

namespace OMA.S_oeis_a253049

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

theorem main :
    (∀ k : ℕ, 1 ≤ k → Nat.Prime (yellowstone k) → Nat.Prime (yellowstone (k + 1)) →
      yellowstone (k + 1) ∈ ({3, 13, 31, 43} : Finset ℕ)) ∧
    (∀ q ∈ ({3, 13, 31, 43} : Finset ℕ),
      ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (yellowstone k) ∧ yellowstone (k + 1) = q) := by
  sorry

end OMA.S_oeis_a253049
