import Mathlib

/-!
# OEIS A193072: Odd N with numerator(sigma(N^2)/N^2) prime but sigma(N^2) composite

Source: https://oeis.org/A193072
Credit: Sudharsan Rajendiran

A193072 lists the odd numbers `N` for which the numerator of `sigma(N^2)/N^2` is prime but
`sigma(N^2)` is composite (39, 507, 2379, ...). Antti Karttunen conjectured (Nov 04 2026) that it
is a subsequence of A401386: numbers `k`, not powers of primes, for which the largest divisor of
`sigma(k^2)` that is coprime with `k^2` is a prime power.

Conventions: the numerator of `sigma(N^2)/N^2` in lowest terms is
`sigma(N^2) / gcd(sigma(N^2), N^2)`; composite means `> 1` and not prime. The largest divisor of
`m` coprime with `k` is `∏ p^(v_p(m))` over the primes `p ∣ m` with `p ∤ k`. In A401386, `k > 1`
and not a prime power, and prime power means `IsPrimePow` (exponent at least 1), which is the
reading used by the PARI program of A401386 (exactly one prime of `sigma(k^2)` does not divide
`k`). With the other reading (1 counted as a prime power) the conjecture would be trivially true.
-/

namespace OMA.S_oeis_a193072

/-- The largest divisor of `m` coprime with `k`. -/
def coprimePart (m k : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ k), p ^ m.factorization p

/-- Membership in A193072. -/
def IsTerm (N : ℕ) : Prop :=
  Odd N ∧
    (ArithmeticFunction.sigma 1 (N ^ 2) / Nat.gcd (ArithmeticFunction.sigma 1 (N ^ 2)) (N ^ 2)).Prime ∧
    1 < ArithmeticFunction.sigma 1 (N ^ 2) ∧ ¬ (ArithmeticFunction.sigma 1 (N ^ 2)).Prime

/-- Membership in A401386. -/
def IsA401386 (k : ℕ) : Prop :=
  1 < k ∧ ¬ IsPrimePow k ∧ IsPrimePow (coprimePart (ArithmeticFunction.sigma 1 (k ^ 2)) (k ^ 2))

theorem main : ∀ N : ℕ, IsTerm N → IsA401386 N := by
  sorry

end OMA.S_oeis_a193072
