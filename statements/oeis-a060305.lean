import Mathlib

/-!
# OEIS A060305: Pisano periods for primes

Source: https://oeis.org/A060305
Credit: Sudharsan Rajendiran

A060305(n) (offset 1) is the Pisano period of `prime(n)`, the period of the Fibonacci numbers
modulo `prime(n)`; the Pisano period of `m` is A001175(m). The entry states that assuming Wall's
conjecture (still open), for every `k ≥ 1`, `A001175(prime(n)^k) = a(n) * prime(n)^(k-1)`.
We state this implication exactly.

Conventions: the Pisano period `pisano m` is the least `k > 0` with `F(k) ≡ 0` and
`F(k+1) ≡ 1 (mod m)` (Mathlib `Nat.fib`); `prime(n) = Nat.nth Nat.Prime (n - 1)`.
Wall's conjecture is the assertion that `pisano (p^2) ≠ pisano p` for every prime `p`.
-/

namespace OMA.S_oeis_a060305

/-- The Pisano period A001175(m): the least `k > 0` with `F(k) ≡ 0` and `F(k+1) ≡ 1 (mod m)`. -/
noncomputable def pisano (m : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m}

/-- The `n`-th prime, `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A060305(n): the Pisano period of `prime(n)`. -/
noncomputable def a (n : ℕ) : ℕ := pisano (prime n)

/-- Wall's conjecture: `pisano (p^2) ≠ pisano p` for every prime `p`. -/
def WallConjecture : Prop := ∀ p : ℕ, p.Prime → pisano (p ^ 2) ≠ pisano p

theorem main :
    WallConjecture →
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → pisano (prime n ^ k) = a n * prime n ^ (k - 1) := by
  sorry

end OMA.S_oeis_a060305
