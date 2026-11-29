import Mathlib

/-!
# A078334: Primes in A005728, which counts the terms in the Farey sequence of order n.

Source: https://oeis.org/A078334
Credit: @luciusacarr

The entry (data 2, 3, 5, 7, 11, 13, 19, 23, 29, 43, ...) records (Jonathan Vos Post, Sep 06 2010,
citing Guy, Example 8, after Leo Moser): the first 9 values of
A005728(n) = 1 + Sum_{i=1..n} phi(i) are all primes, but the pattern breaks down at
A005728(10) = 33 = 3*11 (Capricious coincidences cause careless conjectures).

Reading of the source:
* A005728(n) = 1 + Sum_{i=1..n} phi(i) for n >= 1, phi being Euler's totient function.
* The conjecture the paragraph refers to is the extrapolation of the observed pattern:
  A005728(n) is prime for every n >= 1 (so that A078334 would coincide with A005728).
  It is stated here as that universal claim.
-/

namespace OMA.S_oeis_a078334

/-- A005728(n) = 1 + Sum_{i=1..n} phi(i), the number of terms of the Farey sequence of order n. -/
def A005728 (n : ℕ) : ℕ := 1 + ∑ i ∈ Finset.Icc 1 n, Nat.totient i

theorem main : ∀ n : ℕ, 1 ≤ n → (A005728 n).Prime := by
  sorry

end OMA.S_oeis_a078334
