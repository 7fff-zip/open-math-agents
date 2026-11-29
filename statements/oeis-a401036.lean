import Mathlib

/-!
# OEIS A401036: orbits of almost bent power-map exponents

Source: https://oeis.org/A401036
Credit: @max-otc

Claim: for n ≥ 5, a(n) = 2*φ(2n+1) + 2, where a(n) is the number of orbits of exponents d in [1, 2^(2n+1)-2]
under multiplication by 2 modulo 2^(2n+1)-1 for which x ↦ x^d on GF(2^(2n+1)) is almost bent.
Conventions: offset 1, N = 2n+1. Orbits are counted via their least element (d is minimal among all d*2^k mod (2^N-1)).
Almost bent: |∑_x (-1)^Tr(b x^d + a x)| ≤ 2^((N+1)/2) for all a and all b ≠ 0.
-/

namespace OMA.S_oeis_a401036

open Polynomial

/-- Sign `(-1)^Tr(y)` for the absolute trace from GF(2^N) to GF(2). -/
noncomputable def sgn (N : ℕ) (y : GaloisField 2 N) : ℤ :=
  if Algebra.trace (ZMod 2) (GaloisField 2 N) y = 0 then 1 else -1

/-- The power map `x ↦ x^d` on GF(2^N) is almost bent. -/
def IsAB (N d : ℕ) : Prop :=
  ∀ a : GaloisField 2 N, ∀ b : GaloisField 2 N, b ≠ 0 →
    |∑ᶠ x : GaloisField 2 N, sgn N (b * x ^ d + a * x)| ≤ (2 : ℤ) ^ ((N + 1) / 2)

/-- Number of orbits of almost bent exponents for `N = 2n+1`, counted by orbit minima. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ (2 * n + 1) - 2 ∧ IsAB (2 * n + 1) d ∧
    ∀ k : ℕ, d ≤ (d * 2 ^ k) % (2 ^ (2 * n + 1) - 1)}

theorem main : ∀ n : ℕ, 5 ≤ n → a n = 2 * Nat.totient (2 * n + 1) + 2 := by
  sorry

end OMA.S_oeis_a401036
