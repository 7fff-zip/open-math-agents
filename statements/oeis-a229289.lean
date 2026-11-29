import Mathlib

/-!
# OEIS A229289: primes 2^k m + 1 with k ≤ 2, m odd squarefree, all prime factors of m in the sequence

Source: https://oeis.org/A229289
Credit: Sudharsan Rajendiran

A229289 lists the primes `p` of the form `p = 2^k * m + 1` where (i) `m` is squarefree and odd,
(ii) all primes dividing `m` are in the sequence, and (iii) `k` is `0`, `1` or `2`. Jianing Song
(Feb 22 2021) notes that it is conjectured that this sequence is infinite. We state: the set of
terms is infinite.

Conventions: the definition is recursive (the prime factors of `m` are smaller than `p`), so we
characterize the set of terms `S` by its defining property `IsTermSet S` (a set of naturals
satisfying it exists and is unique, by strong induction on `p`) and state that every such `S` is
infinite. Taking `m = 1` gives the terms `2`, `3`, `5`.
-/

namespace OMA.S_oeis_a229289

/-- `S` is the set of terms of A229289: `p ∈ S` iff `p` is prime and `p = 2^k * m + 1` with
`k ≤ 2`, `m` odd and squarefree, and every prime factor of `m` in `S`. -/
def IsTermSet (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ ∃ k ≤ 2, ∃ m : ℕ, Odd m ∧ Squarefree m ∧ p = 2 ^ k * m + 1 ∧
    ∀ q ∈ m.primeFactors, q ∈ S

theorem main : ∀ S : Set ℕ, IsTermSet S → S.Infinite := by
  sorry

end OMA.S_oeis_a229289
