import Mathlib

/-!
# OEIS A342877: indicator that the average gap of the first n primes increases

Source: https://oeis.org/A342877

Credit: @max-otc

Claim: the Cesàro mean (1/n) * sum_{i=3..n} a(i) converges to a limit L with L < 1/2.
Conventions: offset 3. The average distance of the first n primes is (p_n - p_1)/(n-1). a(n) = 1 if it is strictly larger than the same quantity for the first n-1 primes, else 0.
The sum starts at i = 3, the first index where a is defined.
Not stated here: the Poisson heuristic (0.367879 = 1/e) that is offered as support.
-/

namespace OMA.S_oeis_a342877

/-- Average distance between consecutive primes among the first n primes (n ≥ 2). -/
noncomputable def avg (n : ℕ) : ℚ :=
  ((Nat.nth Nat.Prime (n - 1) : ℚ) - (Nat.nth Nat.Prime 0 : ℚ)) / ((n : ℚ) - 1)

/-- a(n) = 1 if avg n > avg (n-1), else 0 (for n ≥ 3). -/
noncomputable def a (n : ℕ) : ℕ :=
  if avg (n - 1) < avg n then 1 else 0

theorem main : ∃ L : ℝ, Filter.Tendsto
    (fun n : ℕ => (∑ i ∈ Finset.Icc 3 n, (a i : ℝ)) / (n : ℝ)) Filter.atTop (nhds L)
    ∧ L < 1 / 2 := by
  sorry

end OMA.S_oeis_a342877
