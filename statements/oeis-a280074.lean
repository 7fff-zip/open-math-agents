import Mathlib

/-!
# OEIS A280074: numbers k with Sum_{d|k} tau(d) = Sum_{d|k+1} tau(d)

Source: https://oeis.org/A280074
Credit: Sudharsan Rajendiran

A280074 lists the numbers k such that A007425(k) = A007425(k+1), where
A007425(k) = Sum_{d|k} tau(d). The entry (comment section) considers the sequence of the smallest
numbers k such that A007425(k) = A007425(k+1) = ... = A007425(k+n-1), n ≥ 1, which begins
1, 2, 33, 19940, 204323, 380480345, 440738966073, ..., and conjectures that this sequence is
different from A034173, where A034173(n) is the least m such that m, m+1, ..., m+n-1 all have the
same prime signature (same multiset of exponents in their prime factorizations).

Formalization: both minima are taken as `sInf` over positive integers; the conjecture that the two
sequences are different is stated as: there exists n ≥ 1 at which the two minima differ.
-/

namespace OMA.S_oeis_a280074

/-- A007425(k) = Sum_{d|k} tau(d). -/
def sd (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d.divisors.card

/-- The prime signature of k: the multiset of exponents in its prime factorization. -/
noncomputable def sig (k : ℕ) : Multiset ℕ := k.primeFactors.val.map (fun p => k.factorization p)

/-- The least k ≥ 1 such that sd(k) = sd(k+1) = ... = sd(k+n-1). -/
noncomputable def leastRunSd (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ ∀ i < n, sd (k + i) = sd k}

/-- A034173(n): the least m ≥ 1 such that m, ..., m+n-1 all have the same prime signature. -/
noncomputable def A034173 (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ ∀ i < n, sig (m + i) = sig m}

/-- Conjecture: the sequence of least starts of runs of n equal values of A007425 differs from
A034173. -/
theorem main : ∃ n : ℕ, 1 ≤ n ∧ leastRunSd n ≠ A034173 n := by
  sorry

end OMA.S_oeis_a280074
