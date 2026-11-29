import Mathlib

/-!
# OEIS A087711: smallest k such that k - n and k + n are both prime

Source: https://oeis.org/A087711
Credit: Sudharsan Rajendiran

A087711(n) (offset 0) is the smallest number `k` such that both `k - n` and `k + n` are primes.
Jahangeer Kholdi and Farideh Firoozbakht conjectured (Sep 2014) that for each positive integer `n`,
`a(n) < A244446(n)`, `a(n) < A244447(n)` and `a(n) < A244448(n)`, where (from those entries)
A244446(n), A244447(n), A244448(n) are the smallest integers `m` such that `m - n` is composite and,
respectively, `phi(m-n) + sigma(m+n) = 2m`, `phi(m+n) + sigma(m-n) = 2m`, and
`phi(m-n) + sigma(m+n) = phi(m+n) + sigma(m-n)`. (This is the precise form the authors give of
their claim that `a(n)` is also the least solution `m` of each of these three equations.)

We state it as: for every `n ≥ 1`, every `m` with `m - n` composite satisfying one of the three
equations is larger than `a(n)`. This is equivalent to the three inequalities whenever the three
minima exist, and avoids junk values of `sInf` when a minimum does not exist.

Conventions: `x` is composite when `1 < x` and `x` is not prime; `m - n` is natural subtraction
(so `m - n` composite forces `m > n`); `phi` is `Nat.totient` and `sigma` is
`ArithmeticFunction.sigma 1`.
-/

namespace OMA.S_oeis_a087711

/-- A087711(n): the smallest `k` such that `k - n` and `k + n` are both prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | (k - n).Prime ∧ (k + n).Prime}

/-- `x` is composite: `1 < x` and `x` is not prime. -/
def Composite (x : ℕ) : Prop := 1 < x ∧ ¬ x.Prime

theorem main :
    ∀ n m : ℕ, 1 ≤ n → Composite (m - n) →
      (Nat.totient (m - n) + ArithmeticFunction.sigma 1 (m + n) = 2 * m ∨
        Nat.totient (m + n) + ArithmeticFunction.sigma 1 (m - n) = 2 * m ∨
        Nat.totient (m - n) + ArithmeticFunction.sigma 1 (m + n) =
          Nat.totient (m + n) + ArithmeticFunction.sigma 1 (m - n)) →
      a n < m := by
  sorry

end OMA.S_oeis_a087711
