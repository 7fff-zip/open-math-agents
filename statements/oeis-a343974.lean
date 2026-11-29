import Mathlib

/-!
# OEIS A343974: even k whose Goldbach primes and those of k+2 are disjoint

Source: https://oeis.org/A343974
Credit: Sudharsan Rajendiran

A343974 lists the even numbers `k` such that the set of primes occurring in the Goldbach
representations of `k` as a sum of two odd primes does not intersect the corresponding set for
`k + 2`. The entry conjectures that every term is congruent to 2 mod 6 with `a(n) - 3` not prime, and
(Hugo Pfoertner, Jun 09 2021) that `a(n) = 6 * A046953(n) + 2`, where A046953 lists the numbers `m`
such that `6m - 1` is composite. As both sequences are increasing, the second conjecture is the set
equality below; we state both conjectures as a conjunction.

Conventions: following the Mathematica program, `k` ranges over even numbers `k ≥ 6`. The Goldbach
primes of `k` are the odd primes `p` with `k - p` an odd prime (`p < k`). A046953 starts at `m = 1`;
for `m ≥ 1`, `6m - 1 ≥ 5`, so not prime means composite.
-/

namespace OMA.S_oeis_a343974

/-- The primes occurring in the representations of `k` as a sum of two odd primes. -/
def goldbachPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun p => p.Prime ∧ Odd p ∧ (k - p).Prime ∧ Odd (k - p)

/-- The terms of A343974. -/
def S : Set ℕ :=
  {k | 6 ≤ k ∧ Even k ∧ Disjoint (goldbachPrimes k) (goldbachPrimes (k + 2))}

theorem main : (∀ k ∈ S, k % 6 = 2 ∧ ¬ (k - 3).Prime) ∧
    S = {k | ∃ m : ℕ, 1 ≤ m ∧ ¬ (6 * m - 1).Prime ∧ k = 6 * m + 2} := by
  sorry

end OMA.S_oeis_a343974
