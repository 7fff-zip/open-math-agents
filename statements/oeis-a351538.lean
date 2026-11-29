import Mathlib

/-!
# OEIS A351538: k and sigma(k) both 2 mod 4, with 3-adic valuation of sigma(k) exactly 1

Source: https://oeis.org/A351538
Credit: Sudharsan Rajendiran

A351538 lists the numbers `k` such that both `k` and `sigma(k)` are congruent to 2 modulo 4 and the
3-adic valuation of `sigma(k)` is exactly 1 (26, 74, 122, 146, ...). Antti Karttunen (Feb 19 2022)
conjectured that `A351555(a(n))` is nonzero for all `n`, where `A351555(n)` is the number of odd
prime factors `p` of `sigma(n)` that do not divide `A003961(n)` and for which the `p`-adic
valuation of `n` differs from that of `sigma(n)`. Here A003961 is completely multiplicative with
`A003961(prime(k)) = prime(k+1)`.

Conventions: `sigma = ArithmeticFunction.sigma 1`; valuations are `Nat.factorization`; the prime
factors of `sigma(n)` are `(sigma n).primeFactors`. The next prime of `p` is
`Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)`. The conjecture is stated as: every term `k` has
`A351555 k ≠ 0`.
-/

namespace OMA.S_oeis_a351538

/-- `sigma(n)`, the sum of divisors. -/
def sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- `k` is a term of A351538. -/
def InSeq (k : ℕ) : Prop :=
  k % 4 = 2 ∧ sigma k % 4 = 2 ∧ (sigma k).factorization 3 = 1

/-- A003961(n): replace each prime `p` of `n` by the next larger prime. -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ^ e

/-- A351555(n): the number of odd prime factors `p` of `sigma(n)` with `p ∤ A003961(n)` and
`v_p(n) ≠ v_p(sigma(n))`. -/
noncomputable def A351555 (n : ℕ) : ℕ :=
  ((sigma n).primeFactors.filter fun p =>
    p ≠ 2 ∧ ¬ p ∣ A003961 n ∧ n.factorization p ≠ (sigma n).factorization p).card

theorem main : ∀ k : ℕ, InSeq k → A351555 k ≠ 0 := by
  sorry

end OMA.S_oeis_a351538
