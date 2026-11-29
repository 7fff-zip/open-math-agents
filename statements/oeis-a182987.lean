import Mathlib

/-!
# OEIS A182987: limit conjecture of Rocchelli

Source: https://oeis.org/A182987
Credit: @max-otc

a(n) is the least a + b with a * b = prime(1) * ... * prime(n), where a and b are positive integers. The offset is 0, so a(0) = 2.
Conjecture: (sum_{n=1..N} log(a(n) - 2*sqrt(prime(n)#))) / (sum_{n=1..N} prime(n)) tends to 2/e - 1/2 as N tends to infinity.
Conventions: prime(n) is Nat.nth Nat.Prime (n-1) for n ≥ 1, and the sums run over n = 1..N.
-/

namespace OMA.S_oeis_a182987

/-- The primorial prime(n)#: the product of the first n primes (1 for n = 0). -/
noncomputable def P (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- A182987: the least d + P(n)/d over divisors d of P(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (P n).divisors.fold min (P n + 1) (fun d => d + P n / d)

/-- Rocchelli's conjecture: the limit of the ratio of the two sums is 2/e - 1/2. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, Real.log ((a n : ℝ) - 2 * Real.sqrt (P n : ℝ))) /
        (∑ n ∈ Finset.Icc 1 N, (Nat.nth Nat.Prime (n - 1) : ℝ)))
      Filter.atTop (nhds (2 / Real.exp 1 - 1 / 2)) := by
  sorry

end OMA.S_oeis_a182987
