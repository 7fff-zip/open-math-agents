import Mathlib

/-!
# OEIS A378980: k such that A003961(k) - 2k divides A003961(k) - sigma(k)

Source: https://oeis.org/A378980
Credit: Sudharsan Rajendiran

A003961 is the fully multiplicative function with A003961(prime(i)) = prime(i+1) (each prime
replaced by the next prime). A378980 lists the numbers `k ≥ 1` such that A003961(k) - 2k divides
A003961(k) - sigma(k). The entry conjectures that, apart from a(5) = 6, the sequence is a
subsequence of A319630, i.e. every term `k ≠ 6` satisfies gcd(k, A003961(k)) = 1. We state this.

Conventions: the differences are taken in `ℤ` and divisibility is `Int` divisibility (so a zero
divisor would require a zero dividend; numerically A003961(k) ≠ 2k for all `k` checked). The next prime
after the prime `p` is `Nat.nth Nat.Prime (Nat.primeCounting p)` (with `Nat.nth Nat.Prime 0 = 2`).
The definitions reproduce the listed data up to 40000 (checked numerically).
-/

namespace OMA.S_oeis_a378980

/-- A003961(k): replace each prime `p` in the factorization of `k` by the next prime. -/
noncomputable def A003961 (k : ℕ) : ℕ :=
  k.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.primeCounting p) ^ e

/-- `k` is a term of A378980. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ ((A003961 k : ℤ) - 2 * k) ∣ ((A003961 k : ℤ) - (ArithmeticFunction.sigma 1 k : ℤ))

theorem main : ∀ k : ℕ, IsTerm k → k ≠ 6 → Nat.gcd k (A003961 k) = 1 := by
  sorry

end OMA.S_oeis_a378980
