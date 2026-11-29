import Mathlib

/-!
# Safe primes in (n, 2n) for n ≥ 24 (strengthened Bertrand postulate)

Source: https://oeis.org/A259788

Credit: @max-otc

Claim: for every n ≥ 24, the open interval (n, 2n) contains a safe prime (A005385), i.e. a prime p with (p-1)/2 also prime.
Convention: a safe prime is written p = 2*q + 1 with q and 2*q+1 both prime.
Not stated here: the three conjectures about A259788 that the source says follow from this claim.
-/

namespace OMA.S_oeis_a259788

/-- `p` is a safe prime: `p = 2*q+1` with `q` and `p` both prime (A005385). -/
def IsSafePrime (p : ℕ) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ p = 2 * q + 1 ∧ Nat.Prime p

theorem main : ∀ n : ℕ, 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  sorry

end OMA.S_oeis_a259788
