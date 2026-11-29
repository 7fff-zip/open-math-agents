import Mathlib

/-!
# A336317: terms after 1 lie in A102750 (equivalent to Ore's conjecture)

Source: https://oeis.org/A336317

Credit: @max-otc

Claim: every k > 1 such that A122111(k) is a harmonic number (A001599) is in A102750, i.e. the square of the largest prime dividing k does not divide k.
Conventions: A122111(n) takes the prime indices of n as a partition, conjugates it, and maps back to the product of the corresponding primes. A harmonic number n satisfies sigma(n) ∣ n * d(n).
Not stated here: the remark that all terms after 1 appear to be even.
-/

namespace OMA.S_oeis_a336317

/-- A122111: conjugate the partition given by the prime indices of n, then multiply the corresponding primes. -/
noncomputable def conj (n : ℕ) : ℕ :=
  let L := n.primeFactorsList.map Nat.primeCounting
  ∏ j ∈ Finset.Icc 1 (L.foldr max 0),
    Nat.nth Nat.Prime (L.countP (fun a => decide (j ≤ a)) - 1)

/-- Ore's harmonic numbers (A001599): sigma(n) divides n * d(n). -/
def IsHarmonic (n : ℕ) : Prop :=
  0 < n ∧ (ArithmeticFunction.sigma 1 n) ∣ n * (ArithmeticFunction.sigma 0 n)

theorem main : ∀ k : ℕ, 1 < k → IsHarmonic (conj k) →
    ¬ ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ (∀ q : ℕ, q.Prime → q ∣ k → q ≤ p) ∧ p ^ 2 ∣ k := by
  sorry

end OMA.S_oeis_a336317
