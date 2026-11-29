import Mathlib

/-!
# OEIS A228098: primes p > prime(n) with prime(n) * p < prime(n+1)^2

Source: https://oeis.org/A228098
Credit: Sudharsan Rajendiran

A228098(n) is the number of primes p > prime(n) such that prime(n) * p < prime(n+1)^2. The entry
compares it with a'(n), the number of primes between prime(n+1) and prime(n+1) + gap(n) (both
inclusive), where gap(n) = prime(n+1) - prime(n). It notes the exception prime(4) = 7, where
a(4) = 3 but a'(4) = 2, and says that 7 is probably the only one; it also says that 7 is probably
the only prime for which gap(n)/sqrt(prime(n)) exceeds sqrt(2). We state both claims as a
conjunction:
* for every n >= 1 with n /= 4, a(n) = a'(n);
* for every n >= 1 with prime(n) /= 7, gap(n) < sqrt(2 * prime(n)), written as
  gap(n)^2 < 2 * prime(n).

Conventions: the offset is 1 and prime(n) = `Nat.nth Nat.Prime (n - 1)`, so prime(1) = 2.
-/

namespace OMA.S_oeis_a228098

/-- prime(n), the n-th prime (1-indexed). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- gap(n) = prime(n+1) - prime(n) (A001223). -/
noncomputable def gap (n : ℕ) : ℕ := prime (n + 1) - prime n

/-- A228098(n): the number of primes r > prime(n) with prime(n) * r < prime(n+1)^2. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (prime n) (prime (n + 1) ^ 2)).filter
    (fun r => r.Prime ∧ prime n * r < prime (n + 1) ^ 2)).card

/-- a'(n): the number of primes r with prime(n+1) <= r <= prime(n+1) + gap(n). -/
noncomputable def a' (n : ℕ) : ℕ :=
  ((Finset.Icc (prime (n + 1)) (prime (n + 1) + gap n)).filter Nat.Prime).card

theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≠ 4 → a n = a' n) ∧
      (∀ n : ℕ, 1 ≤ n → prime n ≠ 7 → gap n ^ 2 < 2 * prime n) := by
  sorry

end OMA.S_oeis_a228098
