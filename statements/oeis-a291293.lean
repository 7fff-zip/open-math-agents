import Mathlib

/-!
# Iterating k ↦ σ(k) - 1 reaches a prime (from OEIS A291293)

Source: https://oeis.org/A291293
Credit: @jarrettbranch

A291293 is defined through the Baldini–Eschgfäller dynamical system with `f(k) = σ(k) - 1`. The
comments note: *This sequence assumes that the Erdos conjecture is true, that iterating
k -> sigma(k)-1 always reaches a prime (cf. A039654).*

Conventions:
* `σ = σ_1`; `k ≥ 2` (for `k = 1`, `σ(1) - 1 = 0`). The trajectory includes `k` itself (`j = 0`),
  so primes reach a prime trivially.
* `main` states the conjecture quoted above.
-/

namespace OMA.S_oeis_a291293

/-- The map `k ↦ σ(k) - 1`. -/
def f (k : ℕ) : ℕ := ArithmeticFunction.sigma 1 k - 1

/-- Iterating `k ↦ σ(k) - 1` from any `k ≥ 2` reaches a prime. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ j : ℕ, (f^[j] k).Prime := by
  sorry

end OMA.S_oeis_a291293
