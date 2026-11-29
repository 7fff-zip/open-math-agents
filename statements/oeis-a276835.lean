import Mathlib

/-!
# A276835 conjecture: ratio equals n iff n is the greater of twin primes

Source: https://oeis.org/A276835
Credit: @max-otc

Claim: for n > 3, the ratio A276835(n)/A276836(n) = T(n,1) equals n if and only if n is the greater of a twin prime pair (n and n-2 both prime).
Conventions: x = 1. T(1,1) = 1. For k ≥ 2, T(n,k) = T(n/k,1) if k ∣ n, else 1.
T(n,1) = n / ∏_{i=1..n-2} T(n-2,1+i) / ∏_{i=1..n-1} T(n,1+i) for n ≥ 2 (empty products are 1).
T(n,1) is computed as a rational via an auxiliary table built by recursion on n.
-/

namespace OMA.S_oeis_a276835

/-- `g f m k` is `T(m,k)` for `k ≥ 2`, given `f` holding the values `T(·,1)`. -/
def g (f : ℕ → ℚ) (m k : ℕ) : ℚ := if k ∣ m then f (m / k) else 1

/-- The value `T(n,1)` computed from the table `f` of earlier values. -/
def step (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  if n = 1 then 1 else
    (n : ℚ) / (∏ i ∈ Finset.Icc 1 (n - 2), g f (n - 2) (i + 1))
      / ∏ i ∈ Finset.Icc 1 (n - 1), g f n (i + 1)

/-- Table of values: `H n` agrees with `T(m,1)` for `1 ≤ m ≤ n`. -/
def H : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | n + 1 => fun m => Function.update (H n) (n + 1) (step (n + 1) (H n)) m

/-- `T(n,1)`, equal to A276835(n)/A276836(n). -/
def F (n : ℕ) : ℚ := H n n

theorem main : ∀ n : ℕ, 3 < n → (F n = (n : ℚ) ↔ (n.Prime ∧ (n - 2).Prime)) := by
  sorry

end OMA.S_oeis_a276835
