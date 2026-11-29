import Mathlib

/-!
# OEIS A372974: smallest unused number coprime to the previous term with a different omega

Source: https://oeis.org/A372974
Credit: Sudharsan Rajendiran

A372974 is defined by `a(1) = 1`, `a(2) = 2`, and for `n > 2`, `a(n)` is the smallest unused
positive number such that `a(n)` is coprime to `a(n-1)` and `omega(a(n)) ≠ omega(a(n-1))`, where
`omega` is the number of distinct prime factors. The entry states that the sequence is conjectured to
be a permutation of the positive integers.

Conventions: the sequence is built as a list of its terms (`terms k` holds `a(1), ..., a(k+2)`);
`a n` reads the `n`-th term (offset 1), with junk value `0` at `n = 0`. `omega` is
`ArithmeticFunction.cardDistinctFactors` (so `omega 1 = 0`). Being a permutation of the positive
integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a372974

open ArithmeticFunction

/-- The next term after the list `L` of terms so far: the least positive `k` not in `L` that is
coprime to the last term of `L` and has a different number of distinct prime factors. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {k | 0 < k ∧ k ∉ L ∧ Nat.Coprime (L.getLastD 0) k ∧
    cardDistinctFactors k ≠ cardDistinctFactors (L.getLastD 0)}

/-- `terms k` is the list `[a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A372974(n), offset 1 (junk value `0` at `n = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a372974
