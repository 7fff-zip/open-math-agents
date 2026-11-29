import Mathlib

/-!
# OEIS A400802: APN power-map orbits

Source: https://oeis.org/A400802

Credit: @max-otc

Claim: for even n >= 2, a(n) = phi(n) - 1 + [5 | n]; for odd n >= 11, a(n) = 2*phi(n) + 3 + 2*[5 | n].
Here a(n) counts orbits of exponents d in [1, 2^n-2] under multiplication by 2 mod 2^n-1 with x -> x^d APN on GF(2^n).
Conventions: offset n = 2; each orbit is counted once via its least element; APN means every b has at most 2 solutions x of (x+1)^d + x^d = b.
The even-n formula is stated for all even n >= 2 and the odd formula for odd n >= 11.
-/

namespace OMA.S_oeis_a400802

/-- The power map x -> x^d on GF(2^n) is APN. -/
def IsAPN (n d : ℕ) : Prop :=
  ∀ b : GaloisField 2 n, Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b} ≤ 2

/-- Number of orbits of APN exponents, each orbit counted by its least element. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {d : ℕ | 1 ≤ d ∧ d ≤ 2 ^ n - 2 ∧ IsAPN n d ∧ ∀ k : ℕ, d ≤ d * 2 ^ k % (2 ^ n - 1)}

theorem main :
    (∀ n : ℕ, 2 ≤ n → Even n →
      a n = Nat.totient n - 1 + (if 5 ∣ n then 1 else 0)) ∧
    (∀ n : ℕ, 11 ≤ n → Odd n →
      a n = 2 * Nat.totient n + 3 + 2 * (if 5 ∣ n then 1 else 0)) := by
  sorry

end OMA.S_oeis_a400802
