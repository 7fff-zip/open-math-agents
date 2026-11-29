import Mathlib

/-!
# Irreducible factors of Lucas-type polynomial sequences

Source: https://mathoverflow.net/questions/504604
Credit: @jarrettbranch

The question states: *Conjecture A. Assume the sequence a_n is such that a_0 = 0, a_1 = 1, and
a_n = f(x)a_{n-1} + g(x)a_{n-2} if n ≥ 2 and f(x), g(x) ∈ ℤ[x] where gcd(f(x), g(x)) = 1 and
f(x)g(x) is not constant. Then the number of irreducible factors (without multiplicity) in ℤ[x] of
a_n is at least τ(n) - 2.*

Conventions:
* `gcd(f, g) = 1` in `ℤ[x]` is `IsRelPrime f g` (no common non-unit factor); `fg` not constant means
  `natDegree (f g) ≠ 0`. `n ≥ 1`, and `τ(n)` is the number of divisors of `n`.
* The irreducible factors without multiplicity are the distinct elements of
  `normalizedFactors (a_n)` (integer primes dividing the content count as irreducible elements of
  `ℤ[x]`). The bound is stated in `ℤ` (so it is vacuous when `τ(n) ≤ 2`).
-/

namespace OMA.S_mo_504604

open Polynomial

/-- The sequence `a_n`. -/
noncomputable def a (f g : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => f * a f g (n + 1) + g * a f g n

/-- Conjecture A of mo-504604. -/
theorem main : ∀ (f g : ℤ[X]), IsRelPrime f g → (f * g).natDegree ≠ 0 → ∀ n : ℕ, 1 ≤ n →
    (n.divisors.card : ℤ) - 2 ≤ (UniqueFactorizationMonoid.normalizedFactors (a f g n)).toFinset.card := by
  sorry

end OMA.S_mo_504604
