import Mathlib

/-!
# OEIS A290506: decimal expansion of 1 - 1/e^(1/2)

Source: https://oeis.org/A290506
Credit: Sudharsan Rajendiran

Siegel's conjecture (OEIS comment by Stefano Spezia, Apr 22 2025; see Ribenboim and Siegel): the
constant `1 - 1/e^(1/2)` is the density of irregular primes among all primes.

Conventions: an odd prime p is irregular when p divides the numerator of some Bernoulli number
`B_k` with k even and `2 <= k <= p - 3` (Mathlib `bernoulli`); 2 is not irregular. The density is
the limit of (number of irregular primes `<= x`) / (number of primes `<= x`) as `x -> ∞`.
-/

namespace OMA.S_oeis_a290506

/-- `p` is an irregular prime. -/
def IsIrregular (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∃ k, Even k ∧ 2 ≤ k ∧ k + 3 ≤ p ∧ (p : ℤ) ∣ (bernoulli k).num

theorem main :
    Filter.Tendsto
      (fun x : ℕ => (Set.ncard {p : ℕ | p ≤ x ∧ IsIrregular p} : ℝ) / (Nat.primeCounting x : ℝ))
      Filter.atTop (nhds (1 - 1 / Real.exp (1 / 2))) := by
  sorry

end OMA.S_oeis_a290506
