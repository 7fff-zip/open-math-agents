import Mathlib

/-!
# OEIS A336485: least k with p q s^k and r s^(2k+1) having equal phi and sigma

Source: https://oeis.org/A336485
Credit: Sudharsan Rajendiran

A336485(n) is the least positive integer `k` for which there exist primes `p, q, r` such that
`phi(p q s^k) = phi(r s^(2k+1))` and `sigma(p q s^k) = sigma(r s^(2k+1))`, where `s` is the `n`-th
prime. In the entry, positive integers `a` and `b` are called similar when `phi(a) = phi(b)`,
`tau(a) = tau(b)` and `sigma(a) = sigma(b)`. Vladimir Letsko conjectured (Jul 2020): for each prime
`s` there are infinitely many positive integers `k` such that `p q s^k` and `r s^(2k+1)` are similar
for some primes `p, q, r`. We state exactly this.

Conventions: `phi` is `Nat.totient`, `tau(m)` is `m.divisors.card` and `sigma(m)` is
`ArithmeticFunction.sigma 1 m`.
-/

namespace OMA.S_oeis_a336485

/-- Positive integers `a` and `b` are similar: equal totient, number of divisors and sum of
divisors. -/
def Similar (a b : ℕ) : Prop :=
  Nat.totient a = Nat.totient b ∧ a.divisors.card = b.divisors.card ∧
    ArithmeticFunction.sigma 1 a = ArithmeticFunction.sigma 1 b

theorem main :
    ∀ s : ℕ, s.Prime →
      Set.Infinite {k : ℕ | 0 < k ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
        Similar (p * q * s ^ k) (r * s ^ (2 * k + 1))} := by
  sorry

end OMA.S_oeis_a336485
