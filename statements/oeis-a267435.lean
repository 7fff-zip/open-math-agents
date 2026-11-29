import Mathlib

/-!
# A267435: infinitely many Collatz trajectories that are complete residue systems mod p

Source: https://oeis.org/A267435
Credit: @max-otc

Claim: the set of n such that the Collatz trajectory n, T(n), ..., 1 has p steps with p an odd prime, and its residues mod p are exactly {1, ..., p-1}, is infinite (the site's conjecture, a corollary of Artin's conjecture).
Conventions: T(n) = n/2 for even n and 3n+1 for odd n. p is the least k with T^k(n) = 1. n ≥ 1, offset 1.
Not stated here: the remark linking the sequence to Artin's conjecture on primitive roots, which is not a precise claim.
-/

namespace OMA.S_oeis_a267435

/-- The standard Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- n is in the sequence: the number of steps p to first reach 1 is an odd prime, and the
residues mod p of the p+1 trajectory values form exactly the set {1, ..., p-1}. -/
def InSeq (n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ T^[p] n = 1 ∧ (∀ k < p, T^[k] n ≠ 1) ∧
    (Finset.range (p + 1)).image (fun k => T^[k] n % p) = Finset.Icc 1 (p - 1)

theorem main : Set.Infinite {n : ℕ | InSeq n} := by
  sorry

end OMA.S_oeis_a267435
