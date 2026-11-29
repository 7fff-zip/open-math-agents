import Mathlib

/-!
# OEIS A277997: nonprimes with distinct prime absolute first differences

Source: https://oeis.org/A277997
Credit: Sudharsan Rajendiran

A277997 is the lexicographically first sequence of nonprimes (with no duplicates) whose absolute
first differences are prime (with no duplicates). It starts with `a(1) = 1` and is always extended
with the smallest positive integer not yet present that does not lead to a contradiction:
`a(n+1)` is the least nonprime `c ≥ 1` not among the earlier terms such that `|c - a(n)|` is a prime
not among the earlier absolute differences. Eric Angelini and Jean-Marc Falcoz (Nov 2016) conjecture
that the sequence together with its first absolute differences is a permutation of the positive
integers, i.e. every positive integer occurs exactly once among the terms `a(n)` (`n ≥ 1`) and the
differences `|a(n+1) - a(n)|` (`n ≥ 1`).

Conventions: `terms k` is the list `[a(k+1), ..., a(1)]`, newest first; the differences used so far
are read off consecutive pairs of this list. `a` has offset 1 (`a 0 = 0` is a placeholder). The
greedy rule reproduces the 74 listed terms (checked numerically). The conjecture is stated as
`Set.BijOn` of the map on `ℕ ⊕ ℕ` sending `inl n` to `a(n+1)` and `inr n` to `|a(n+2) - a(n+1)|`
onto the positive integers.
-/

namespace OMA.S_oeis_a277997

/-- The absolute difference `|x - y|` of natural numbers. -/
def absDiff (x y : ℕ) : ℕ := Int.natAbs ((x : ℤ) - y)

/-- The absolute first differences of a list of terms. -/
def diffs (l : List ℕ) : List ℕ := (l.zip l.tail).map fun q => absDiff q.1 q.2

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ l ∧ (absDiff c (l.headD 0)).Prime ∧
    absDiff c (l.headD 0) ∉ diffs l}

/-- The list `[a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A277997(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- The terms followed by the absolute first differences, as one family indexed by `ℕ ⊕ ℕ`. -/
noncomputable def termsAndDiffs : ℕ ⊕ ℕ → ℕ
  | Sum.inl n => a (n + 1)
  | Sum.inr n => absDiff (a (n + 2)) (a (n + 1))

theorem main : Set.BijOn termsAndDiffs Set.univ {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a277997
