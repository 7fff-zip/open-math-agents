import Mathlib

/-!
# OEIS A307823: number of nonunitary abundant numbers below 10^n

Source: https://oeis.org/A307823
Credit: Sudharsan Rajendiran

A307823(n) (offset 1) is the number of nonunitary abundant numbers below 10^n, i.e. of k < 10^n
whose sum of nonunitary divisors exceeds k. Amiram Eldar conjectured (Apr 2019) that
lim a(n)/10^n = 0.0809..., the density of nonunitary abundant numbers.

Conventions: a divisor d of k is unitary iff gcd(d, k/d) = 1, and nonunitary otherwise. The limit
value 0.0809... is read as: the limit exists and lies in [0.0809, 0.0810).
-/

namespace OMA.S_oeis_a307823

/-- The sum of the nonunitary divisors of `k`. -/
def nusigma (k : ℕ) : ℕ := ∑ d ∈ k.divisors.filter (fun d => ¬ Nat.Coprime d (k / d)), d

/-- A307823(n): the number of nonunitary abundant numbers below 10^n. -/
def a (n : ℕ) : ℕ := ((Finset.range (10 ^ n)).filter (fun k => k < nusigma k)).card

theorem main : ∃ d : ℝ, (809 : ℝ) / 10000 ≤ d ∧ d < (810 : ℝ) / 10000 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a307823
