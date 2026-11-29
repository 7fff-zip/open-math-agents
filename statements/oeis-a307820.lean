import Mathlib

/-!
# OEIS A307820: number of infinitary abundant numbers below 10^n

Source: https://oeis.org/A307820
Credit: Sudharsan Rajendiran

A307820(n) (offset 1) is the number of infinitary abundant numbers below 10^n, i.e. of k < 10^n
whose sum of infinitary divisors exceeds 2k. Amiram Eldar conjectured (Apr 2019) that
lim a(n)/10^n = 0.125..., the density of infinitary abundant numbers.

Conventions: d is an infinitary divisor of k iff d | k and, for every prime p, the binary digits of
the exponent of p in d are a subset of those of the exponent of p in k (bitwise and). The limit
value 0.125... is read as: the limit exists and lies in [0.125, 0.126).
-/

namespace OMA.S_oeis_a307820

/-- `d` is an infinitary divisor of `k`. -/
def IsInfDiv (d k : ℕ) : Prop :=
  d ∣ k ∧ ∀ p : ℕ, (d.factorization p &&& k.factorization p) = d.factorization p

/-- The sum of the infinitary divisors of `k`. -/
noncomputable def isigma (k : ℕ) : ℕ :=
  by classical exact ∑ d ∈ k.divisors.filter (fun d => IsInfDiv d k), d

/-- A307820(n): the number of infinitary abundant numbers below 10^n. -/
noncomputable def a (n : ℕ) : ℕ :=
  by classical exact ((Finset.range (10 ^ n)).filter (fun k => 2 * k < isigma k)).card

theorem main : ∃ d : ℝ, (125 : ℝ) / 1000 ≤ d ∧ d < (126 : ℝ) / 1000 ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a307820
