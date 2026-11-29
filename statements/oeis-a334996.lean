import Mathlib

/-!
# OEIS A334996: row sums of the triangle equal A002033(n-1)

Source: https://oeis.org/A334996
Credit: @max-otc

Claim: for n > 1, Sum_{m=0..Omega(n)} T(n, m) = A002033(n-1).
Conventions: T(n, m) is taken from the OEIS comment as the number of ordered factorizations of n
into m factors, each at least 2 (for n > 1). A002033(k) (offset 0) is taken as the number of ordered
factorizations of k+1 into factors at least 2, also from the OEIS comment. Omega is the length of
the prime factor list with multiplicity.
Not stated here: the 'distribute objects into boxes' definition and the tau-formula for T. Their
tau indexing is not pinned down in the source text.
-/

namespace OMA.S_oeis_a334996

/-- Number of ordered factorizations of `n` into exactly `m` factors, each at least 2. -/
noncomputable def T (n m : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | l.length = m ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.prod = n}

/-- A002033 (offset 0): number of ordered factorizations of `k+1` into factors at least 2
(the number of perfect partitions of `k`). -/
noncomputable def A002033 (k : ℕ) : ℕ :=
  Set.ncard {l : List ℕ | (∀ x ∈ l, 2 ≤ x) ∧ l.prod = k + 1}

theorem main : ∀ n : ℕ, 1 < n →
    ∑ m ∈ Finset.range (n.primeFactorsList.length + 1), T n m = A002033 (n - 1) := by
  sorry

end OMA.S_oeis_a334996
