import Mathlib

/-!
# Products x·y over primes p = x^2 + y^2 (OEIS A330487)

Source: https://oeis.org/A330487
Credit: @jarrettbranch

`a(n)` is the sum of `x(p)·y(p)` over the primes `p ≤ n` with `p ≡ 1 (mod 4)`, where
`p = x(p)^2 + y(p)^2` with `1 ≤ x(p) ≤ y(p)`. The comments: *Conjecture: Let b(n) be the sum of all
primes p <= n with p == 1 (mod 4). Then a(n)/b(n) = 1/Pi + O(1/sqrt(n)).*

Conventions:
* Every prime `p ≡ 1 (mod 4)` is uniquely `x^2 + y^2` with `1 ≤ x ≤ y` (Fermat), and conversely
  `x^2 + y^2` prime with `x ≤ y` forces `p ≡ 1 (mod 4)` unless `p = 2`. So `a(n)` is the sum of
  `x·y` over pairs `1 ≤ x ≤ y` with `x^2 + y^2 ≤ n` an odd prime.
* The `O(1/√n)` is stated with an explicit constant `C` for all `n ≥ 5` (where `b(n) > 0`).
-/

namespace OMA.S_oeis_a330487

/-- `a(n)`. -/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1),
    if 1 ≤ x ∧ x ≤ y ∧ x ^ 2 + y ^ 2 ≤ n ∧ (x ^ 2 + y ^ 2).Prime ∧ x ^ 2 + y ^ 2 ≠ 2
    then x * y else 0

/-- `b(n)`: the sum of the primes `p ≤ n` with `p ≡ 1 (mod 4)`. -/
def b (n : ℕ) : ℕ := ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), p

/-- The conjecture of A330487. -/
theorem main : ∃ C : ℝ, ∀ n : ℕ, 5 ≤ n →
    |(a n : ℝ) / b n - 1 / Real.pi| ≤ C / Real.sqrt n := by
  sorry

end OMA.S_oeis_a330487
