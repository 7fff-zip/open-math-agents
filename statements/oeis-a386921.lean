import Mathlib

/-!
# OEIS A386921: Partial sums of 1/d(prime(k)+1)

Source: https://oeis.org/A386921
Credit: Sudharsan Rajendiran

A386921(n) is the numerator (and A386922(n) the denominator) of
`S(n) = Sum_{k=1..n} 1/d(prime(k)+1)`, where `d` is the number of divisors function.
With `K = (1/sqrt(Pi)) * Product_{p prime} sqrt(p/(p-1)) * (p * log(p/(p-1)) - 1/(p-1))
= 0.2532011150...`, Gabdullin et al. (2023) conjectured that `S(n) ~ K * n/log(n)^(3/2)`.
We state this conjecture for `S(n) = a(n)/A386922(n)`.

Conventions: `prime(k) = Nat.nth Nat.Prime (k - 1)` for `k ≥ 1`; `d(m) = m.divisors.card`.
The sum `S n` is computed in `ℚ` and cast to `ℝ`. The product over all primes is the unconditional
infinite product `∏'` over `Nat.Primes` (its factors are `1 + O(1/p^2)`, so it converges).
Asymptotic equivalence is `Asymptotics.IsEquivalent Filter.atTop`.
-/

namespace OMA.S_oeis_a386921

/-- `S(n) = Sum_{k=1..n} 1/d(prime(k)+1)`, so that `A386921(n) = S(n).num`. -/
noncomputable def S (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / ((Nat.nth Nat.Prime k + 1).divisors.card : ℚ)

/-- The constant `K = (1/sqrt(Pi)) * Product_p sqrt(p/(p-1)) * (p * log(p/(p-1)) - 1/(p-1))`. -/
noncomputable def K : ℝ :=
  (1 / Real.sqrt Real.pi) * ∏' p : Nat.Primes,
    Real.sqrt ((p : ℝ) / ((p : ℝ) - 1)) *
      ((p : ℝ) * Real.log ((p : ℝ) / ((p : ℝ) - 1)) - 1 / ((p : ℝ) - 1))

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => ((S n : ℚ) : ℝ))
    (fun n : ℕ => K * (n : ℝ) / Real.log n ^ ((3 : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a386921
