import Mathlib

/-!
# A279683: primes p with p^4 ∣ a(p) are the Wolstenholme primes

Source: https://oeis.org/A279683

Credit: @max-otc

Claim: a prime p satisfies p^4 ∣ a(p) if and only if p is a Wolstenholme prime, i.e. choose(2p-1,p-1) ≡ 1 (mod p^4) (A088164).
Conventions: a has offset 0, with a(0)=0 and a(n+1) = a(n)*(n+1) + n!*(2^n - 1), the OEIS recurrence a(n) = a(n-1)*n + (n-1)!*(2^(n-1)-1).
The conjecture is stated as an iff over all primes p.
-/

namespace OMA.S_oeis_a279683

/-- OEIS A279683 via the recurrence a(n) = a(n-1)*n + (n-1)!*(2^(n-1)-1), a(0)=0. -/
def a : ℕ → ℕ
  | 0 => 0
  | (n+1) => a n * (n+1) + n.factorial * (2^n - 1)

theorem main : ∀ p : ℕ, p.Prime →
    (p^4 ∣ a p ↔ Nat.choose (2*p-1) (p-1) ≡ 1 [MOD p^4]) := by
  sorry

end OMA.S_oeis_a279683
