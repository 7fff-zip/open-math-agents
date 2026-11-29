import Mathlib

/-!
# OEIS A334810: even numbers in [4, 2p] not a sum of two primes ≤ p

Source: https://oeis.org/A334810

Credit: @max-otc

Claim (from the comment, via A301776): a(n) = 0 exactly when the n-th prime is one of the seven primes 2, 3, 5, 7, 13, 19, 109 (the list in A301776).
Conventions: offset 1; the n-th prime is `Nat.nth Nat.Prime (n-1)`; the even m range over 4 ≤ m ≤ 2p (the endpoint 2p is always p+p, so including it does not matter).
Not stated here: nothing beyond the quoted claim.
-/

namespace OMA.S_oeis_a334810

/-- Number of even m with 4 ≤ m ≤ 2p that are not a sum of two primes both ≤ p. -/
noncomputable def cnt (p : ℕ) : ℕ :=
  {m : ℕ | 4 ≤ m ∧ m ≤ 2 * p ∧ Even m ∧
    ¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ p ∧ r ≤ p ∧ q + r = m}.ncard

/-- A334810 with offset 1: a n = cnt of the n-th prime. -/
noncomputable def a (n : ℕ) : ℕ := cnt (Nat.nth Nat.Prime (n - 1))

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n = 0 ↔ Nat.nth Nat.Prime (n - 1) ∈ ({2, 3, 5, 7, 13, 19, 109} : Set ℕ)) := by
  sorry

end OMA.S_oeis_a334810
