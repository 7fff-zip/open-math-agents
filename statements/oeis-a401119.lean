import Mathlib

/-!
# OEIS A401119: power maps on GF(2^n) with differential uniformity 4

Source: https://oeis.org/A401119
Credit: @max-otc

Claim: for even n ≥ 12, a(n) = 2*φ(n/2) + 1 if n ≡ 2 (mod 4); a(n) = 3 if n ≡ 4 (mod 8); a(n) = 1 if n ≡ 0 (mod 8).
Here a(n) is the number of orbits, under d ↦ 2d mod (2^n-1), of exponents d in [1, 2^n-2] with gcd(d, 2^n-1) = 1 such that x ↦ x^d on GF(2^n) has differential uniformity 4.
Differential uniformity is the maximum over a ≠ 0 and b of the number of x with (x+a)^d + x^d = b.
Conventions: offset 3. Orbits are represented as the finset {2^k * d mod (2^n-1) : k < n}, and a(n) counts the distinct such finsets.
-/

namespace OMA.S_oeis_a401119

open Classical

/-- Differential uniformity of x ↦ x^d on GF(2^n). -/
noncomputable def diffUnif (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
    m = Set.ncard {x : GaloisField 2 n | (x + a) ^ d + x ^ d = b}}

/-- The orbit of d under multiplication by 2 modulo 2^n - 1. -/
def orbit (n d : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun k => 2 ^ k * d % (2 ^ n - 1))

/-- A401119: number of orbits of admissible exponents with differential uniformity 4. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)).card

theorem main : ∀ n : ℕ, 12 ≤ n → Even n →
    (n % 4 = 2 → a n = 2 * Nat.totient (n / 2) + 1) ∧
    (n % 8 = 4 → a n = 3) ∧
    (n % 8 = 0 → a n = 1) := by
  sorry

end OMA.S_oeis_a401119
