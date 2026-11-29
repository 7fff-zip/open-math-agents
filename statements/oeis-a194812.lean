import Mathlib

/-!
# A194812: parts of size k in the last section of the set of partitions of n

Source: https://oeis.org/A194812
Credit: Omar E. Pol

Conjecture (formula section of A194812): A000041(n) = Sum_{j=1..k} T(n+j, k) for n >= 0 and
k >= 1. (The comment line states the same thing with n shifted by one: in column k, starting in
row n, the sum of k successive terms is A000041(n-1).)

Conventions:
* T(n, k) (n >= 1, k >= 1) is the number of parts of size k in the last section of the set of
  partitions of n. Following A135010, the last section of the set of partitions of n is the
  collection of all parts of all partitions of n with all parts of all partitions of n-1 removed
  (a partition of n-1 sits inside the partitions of n by adjoining a part 1). Counting with
  multiplicity, the number of parts of size k in it is F(k, n) - F(k, n-1), where F(k, m) is the
  total number of parts equal to k over all partitions of m. This is how T is defined below;
  for example T(n, 1) = A000041(n-1), and for k >= 2, T(n, k) is the number of parts k in the
  partitions of n without a part 1 (see A182703).
* Partitions are `Nat.Partition m`, and A000041(n) is `Fintype.card (Nat.Partition n)`.
-/

namespace OMA.S_oeis_a194812

/-- F(k, m): the total number of parts equal to `k` over all partitions of `m`. -/
def F (k m : ℕ) : ℕ := ∑ μ : Nat.Partition m, μ.parts.count k

/-- A194812: T(n, k), the number of parts of size `k` in the last section of the set of
partitions of `n` (used for `n >= 1`). -/
def T (n k : ℕ) : ℤ := (F k n : ℤ) - F k (n - 1)

/-- The conjecture: `A000041(n) = Sum_{j=1..k} T(n+j, k)` for all `n >= 0`, `k >= 1`. -/
theorem main : ∀ n k : ℕ, 1 ≤ k →
    (Fintype.card (Nat.Partition n) : ℤ) = ∑ j ∈ Finset.Icc 1 k, T (n + j) k := by
  sorry

end OMA.S_oeis_a194812
