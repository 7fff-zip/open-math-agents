import Mathlib

/-!
# OEIS A326042: a(n) = A064989(sigma(A003961(n)))

Source: https://oeis.org/A326042
Credit: Sudharsan Rajendiran

A326042(n) = A064989(sigma(A003961(n))), where A003961 shifts the prime factorization of `n` one
step towards larger primes (each prime `p` replaced by the next prime, exponents kept), and A064989
shifts it one step towards smaller primes (each odd prime `p` replaced by the previous prime, and
factors 2 dropped). Antti Karttunen (Jun 2019) conjectured that there are no fixed points other than
`a(1) = 1`; if true, there are no odd perfect numbers.

Conventions: the primes are indexed by `Nat.nth Nat.Prime`, and the index of a prime `p` is
`Nat.count Nat.Prime p`; so the next prime of `p` is `nth (count p + 1)` and the previous prime of an
odd prime `p` is `nth (count p - 1)`. Both shifts are products over `Nat.factorization`; `sigma` is
`ArithmeticFunction.sigma 1`. The conjecture is: for `n ≥ 1`, `a n = n` implies `n = 1`.
-/

namespace OMA.S_oeis_a326042

/-- A003961(n): replace each prime `p` of `n` by the next larger prime. -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ^ e

/-- A064989(n): replace each odd prime `p` of `n` by the previous prime, and drop factors 2. -/
noncomputable def A064989 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e =>
    if p = 2 then 1 else Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) ^ e

/-- A326042(n) = A064989(sigma(A003961(n))). -/
noncomputable def a (n : ℕ) : ℕ :=
  A064989 (ArithmeticFunction.sigma 1 (A003961 n))

theorem main : ∀ n : ℕ, 1 ≤ n → a n = n → n = 1 := by
  sorry

end OMA.S_oeis_a326042
