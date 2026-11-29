import Mathlib

/-!
# A290078: record values of A235027(n)/n are products of 11, 19, 67, 71, 263, 271

Source: https://oeis.org/A290078
Credit: @max-otc

Claim: every term a(k) with k ≥ 8 is a product of some of the six primes 11, 19, 67, 71, 263, 271 (repetition allowed, e.g. 5041 = 71*71).
Conventions: offset 1. a(k) is the k-th (1-indexed) n ≥ 1 with A235027(n)/n strictly greater than A235027(m)/m for all 1 ≤ m < n (so a(1) = 1).
A235027(n) for n ≥ 1 is the product over prime factors with multiplicity of revbits(p), with 2 mapped to 2.
-/

namespace OMA.S_oeis_a290078

/-- Bit reversal of a prime, with 2 mapped to 2. -/
def revP (p : ℕ) : ℕ :=
  if p = 2 then 2 else Nat.ofDigits 2 (Nat.digits 2 p).reverse

/-- A235027 for n ≥ 1: multiply the bit reversals of the prime factors (with multiplicity). -/
def A235027 (n : ℕ) : ℕ := ((Nat.primeFactorsList n).map revP).prod

/-- n is a strict record position of A235027(n)/n among positive integers. -/
def IsRec (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → (A235027 m : ℚ) / m < (A235027 n : ℚ) / n

/-- The sequence A290078 with offset 1. -/
noncomputable def a (k : ℕ) : ℕ := Nat.nth IsRec (k - 1)

theorem main : ∀ k : ℕ, 8 ≤ k →
    a k ∈ Submonoid.closure ({11, 19, 67, 71, 263, 271} : Set ℕ) := by
  sorry

end OMA.S_oeis_a290078
