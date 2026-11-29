import Mathlib

/-!
# OEIS A336486: least prime s with p q s^n and r s^(2n+1) having equal phi and sigma

Source: https://oeis.org/A336486
Credit: Sudharsan Rajendiran

A336486(n) is the least prime `s` for which there exist primes `p, q, r` such that
`phi(p q s^n) = phi(r s^(2n+1))` and `sigma(p q s^n) = sigma(r s^(2n+1))`. In the entry, positive
integers `a` and `b` are called similar when `phi(a) = phi(b)`, `tau(a) = tau(b)` and
`sigma(a) = sigma(b)`. Vladimir Letsko conjectured (Jul 2020): for each positive integer `n` there
are infinitely many primes `s` such that `p q s^n` and `r s^(2n+1)` are similar for some primes
`p, q, r`. We state exactly this.

Conventions: `phi` is `Nat.totient`, `tau(m)` is `m.divisors.card` and `sigma(m)` is
`ArithmeticFunction.sigma 1 m`.
-/

namespace OMA.S_oeis_a336486

/-- Positive integers `a` and `b` are similar: equal totient, number of divisors and sum of
divisors. -/
def Similar (a b : ℕ) : Prop :=
  Nat.totient a = Nat.totient b ∧ a.divisors.card = b.divisors.card ∧
    ArithmeticFunction.sigma 1 a = ArithmeticFunction.sigma 1 b

theorem main :
    ∀ n : ℕ, 0 < n →
      Set.Infinite {s : ℕ | s.Prime ∧ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
        Similar (p * q * s ^ n) (r * s ^ (2 * n + 1))} := by
  sorry

end OMA.S_oeis_a336486
