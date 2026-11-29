import Mathlib

/-!
# OEIS A290283: primes p such that A215458(p) is prime

Source: https://oeis.org/A290283
Credit: Sudharsan Rajendiran

A215458 is defined by `b(n) = 4*b(n-1) - 7*b(n-2) + 8*b(n-3) - 4*b(n-4)` with initial terms
`0, 1, 4, 7` (offset 0); equivalently `b(n) = (2^n - ((1 - i*sqrt(7))/2)^n - ((1 + i*sqrt(7))/2)^n + 1)/2`.
A290283 lists the primes p such that `b(p)` is prime. It is conjectured (OEIS comment) that there
are infinitely many such primes; we state exactly this.
-/

namespace OMA.S_oeis_a290283

/-- A215458(n): `b 0 = 0, b 1 = 1, b 2 = 4, b 3 = 7` and
`b (n+4) = 4 b (n+3) - 7 b (n+2) + 8 b (n+1) - 4 b n`. -/
def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 7
  | (n + 4) => 4 * b (n + 3) - 7 * b (n + 2) + 8 * b (n + 1) - 4 * b n

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ Prime (b p)} := by
  sorry

end OMA.S_oeis_a290283
