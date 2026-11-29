import Mathlib

/-!
# OEIS A181471: Numbers k^2 - 1 with largest prime divisor the n-th prime

Source: https://oeis.org/A181471
Credit: Sudharsan Rajendiran

A181471(n) is the number of numbers of the form `k^2 - 1` having the n-th prime as largest prime
divisor (1, 4, 8, 16, 20, ...). Lucas A. Brown remarked (Oct 01 2022) that an effective abc
conjecture (`c < rad(abc)^2`) would imply that `a(24), ..., a(33)` are
2371, 2734, 3360, 4022, 4637, 5575, 6424, 7268, 8351, 9661. We state this implication.

Conventions: offset 1, the n-th prime is `Nat.nth Nat.Prime (n - 1)`; `k` ranges over `k ≥ 2`
(for `k ≤ 1`, `k^2 - 1` has no prime divisor), so the numbers `k^2 - 1` correspond to the `k`;
the largest prime divisor of `m` is `p` when `p ∣ m` and every prime divisor of `m` is at most
`p`. Each such set is finite (Størmer), and `a n` is its `Set.ncard`. The effective abc
hypothesis: for all positive coprime `a, b` with `a + b = c`, `c < rad(a b c)^2`, where `rad m`
is the product of the distinct primes dividing `m`.
-/

namespace OMA.S_oeis_a181471

/-- The radical of `m`: the product of its distinct prime factors. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The effective abc conjecture in the form `c < rad(abc)^2`. -/
def EffectiveABC : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → c < rad (a * b * c) ^ 2

/-- A181471(n): the number of `k ≥ 2` such that the largest prime divisor of `k^2 - 1` is the
n-th prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {k : ℕ | 2 ≤ k ∧ Nat.nth Nat.Prime (n - 1) ∣ k ^ 2 - 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ k ^ 2 - 1 → q ≤ Nat.nth Nat.Prime (n - 1)}

theorem main :
    EffectiveABC →
      a 24 = 2371 ∧ a 25 = 2734 ∧ a 26 = 3360 ∧ a 27 = 4022 ∧ a 28 = 4637 ∧
        a 29 = 5575 ∧ a 30 = 6424 ∧ a 31 = 7268 ∧ a 32 = 8351 ∧ a 33 = 9661 := by
  sorry

end OMA.S_oeis_a181471
