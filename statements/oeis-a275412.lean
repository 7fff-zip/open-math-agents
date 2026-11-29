import Mathlib

/-!
# OEIS A275412: least k with phi(k*n) = phi(k*n+1)

Source: https://oeis.org/A275412
Credit: @max-otc

Claim: for n ≥ 1, (1) if a(n) = 0 then a(m*n) = 0 for all m > 0; (2) if c > 0 divides a(n)
then a(c*n) = a(n)/c; (3) (conjecture) if A275337(n) = 0 then a(n) = 0.
Conventions: offset 1, k ranges over positive integers, value 0 means no such k exists.
A275337 n is the least k ≥ 1 with sigma(k*n) = sigma(k*n+1), or 0 if none.
The statement is the conjunction of (1), (2), (3) as in the site's text; m, c, n are positive.
-/

namespace OMA.S_oeis_a275412

open Classical in
/-- Least k ≥ 1 with f (k*n) = f (k*n+1), or 0 if there is none. -/
noncomputable def leastK (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, 0 < k ∧ f (k * n) = f (k * n + 1) then Nat.find h else 0

/-- A275412 using Euler's totient. -/
noncomputable def a (n : ℕ) : ℕ := leastK Nat.totient n

/-- A275337 using the sum of divisors sigma. -/
noncomputable def b (n : ℕ) : ℕ := leastK (fun x => ArithmeticFunction.sigma 1 x) n

theorem main :
    (∀ n : ℕ, 0 < n → a n = 0 → ∀ m : ℕ, 0 < m → a (m * n) = 0) ∧
    (∀ n : ℕ, 0 < n → ∀ c : ℕ, 0 < c → c ∣ a n → a (c * n) = a n / c) ∧
    (∀ n : ℕ, 0 < n → b n = 0 → a n = 0) := by
  sorry

end OMA.S_oeis_a275412
