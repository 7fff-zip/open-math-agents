import Mathlib

/-!
# OEIS A242133: smallest k, not divisible by 3, with (2k3^n+1)2k3^n + 1 prime

Source: https://oeis.org/A242133
Credit: Sudharsan Rajendiran

A242133(n), for n >= 1, is the smallest k not divisible by 3 such that
(2*k*3^n+1)*2*k*3^n + 1 is prime. Pierre Cami conjectured (May 2014) that the ratio a(n)/n is
always < 10 and that (1/N) * sum_{n=1..N} a(n)/n tends to 1 as N tends to infinity.
We state both conjectures as a conjunction, over all n >= 1 (the OEIS offset is 1).

Conventions: a(n) is defined as sInf of the set of admissible k (k = 0 is excluded automatically since
3 divides 0); the ratio bound is stated over ℝ; the average is the Cesaro mean of a(n)/n over
n in Finset.Icc 1 N, divided by N.
-/

namespace OMA.S_oeis_a242133

/-- A242133(n): the smallest k with 3 not dividing k such that (2*k*3^n+1)*2*k*3^n + 1 is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ¬ 3 ∣ k ∧ ((2 * k * 3 ^ n + 1) * (2 * k * 3 ^ n) + 1).Prime}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) / n < 10) ∧
      Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / n) / N) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a242133
