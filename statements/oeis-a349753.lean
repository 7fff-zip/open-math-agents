import Mathlib

/-!
# OEIS A349753: odd k for which A003961(k) - 2k divides A003961(k) - sigma(k)

Source: https://oeis.org/A349753
Credit: Sudharsan Rajendiran

A349753 lists the odd numbers `k` for which `A003961(k) - 2k` divides `A003961(k) - sigma(k)`,
where A003961 is the prime shift (replace each prime in the factorization by the next prime).
Antti Karttunen conjectures: (1) every term `k` satisfies `gcd(k, A003961(k)) = 1` (the sequence is
a subsequence of A319630); (2) apart from 1, there are no common terms with A349169, the numbers
`k` with `k * gcd(sigma(k), A003961(k))` equal to the odd part of `sigma(k) * gcd(k, A003961(k))`.
We state both.

Conventions: `nextPrime p` is the least prime `> p`; `shift n = ∏ nextPrime(p)^e` over
`n = ∏ p^e`; `sigma k = ∑ d ∈ k.divisors, d`. The divisibility is in `ℤ` (the divisor may be
negative; `0 ∣ x` iff `x = 0`). Terms are positive (`1 ≤ k`). The odd part of `m` is
`m / 2^(v_2(m))`.
-/

namespace OMA.S_oeis_a349753

/-- The least prime strictly greater than `m`. -/
def nextPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (m + 1))

/-- A003961: the prime shift. -/
def shift (n : ℕ) : ℕ := n.factorization.prod fun p e => nextPrime p ^ e

/-- The sum of divisors. -/
def sigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d

/-- The odd part of `m`. -/
def oddPart (m : ℕ) : ℕ := m / 2 ^ (m.factorization 2)

/-- `k` is a term of A349753. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ Odd k ∧ ((shift k : ℤ) - 2 * k) ∣ ((shift k : ℤ) - sigma k)

/-- `k` is a term of A349169. -/
def IsA349169 (k : ℕ) : Prop :=
  1 ≤ k ∧ k * Nat.gcd (sigma k) (shift k) = oddPart (sigma k * Nat.gcd k (shift k))

theorem main :
    (∀ k : ℕ, IsTerm k → Nat.Coprime k (shift k)) ∧
      (∀ k : ℕ, IsTerm k → IsA349169 k → k = 1) := by
  sorry

end OMA.S_oeis_a349753
