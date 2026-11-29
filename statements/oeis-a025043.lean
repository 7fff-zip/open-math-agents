import Mathlib

/-!
# OEIS A025043: a(n) is not of the form prime + a(k), k < n

Source: https://oeis.org/A025043
Credit: Sudharsan Rajendiran

A025043 is the increasing sequence 0, 1, 9, 10, 25, 34, ... in which each term is the least number
greater than the previous term that is not of the form prime + a(k) with k < n; equivalently it is
the lexicographically earliest sequence of distinct natural numbers no two of which differ by a prime.
Peter Munn conjectured (Jun 30 2017) that there are only finitely many even terms
(the only even terms up to a(10000) are 0, 10, 34, 100, 310).

Conventions: the set `T` of terms is characterized by: `m ∈ T` iff no smaller element `k ∈ T` has
`m - k` prime. This determines `T` uniquely by strong induction on `m` (membership of `m` depends
only on smaller elements), and the greedy construction produces exactly this set. The theorem says
that for the (unique) set satisfying this characterization, its even elements form a finite set.
-/

namespace OMA.S_oeis_a025043

/-- `IsTermSet T` says that `T` is the set of terms of A025043: a natural number `m` belongs to `T`
exactly when `m - k` is not prime for every smaller `k ∈ T`. -/
def IsTermSet (T : Set ℕ) : Prop :=
  ∀ m : ℕ, m ∈ T ↔ ∀ k ∈ T, k < m → ¬ (m - k).Prime

theorem main : ∀ T : Set ℕ, IsTermSet T → {m | m ∈ T ∧ Even m}.Finite := by
  sorry

end OMA.S_oeis_a025043
