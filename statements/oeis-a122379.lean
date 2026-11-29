import Mathlib

/-!
# A122379: n^2 < P(n)! for almost all n

Source: https://oeis.org/A122379

Credit: @max-otc

Claim: it is conjectured that n^2 < P(n)! for almost all n, where P(n) is the greatest prime factor of n.
Conventions: 'almost all' means natural density 1, i.e. the proportion of n in [1, N] with P(n)! ≤ n^2 tends to 0 as N → ∞.
P(1) is taken to be 0 (empty sup), which affects only the single value n = 1.
Not stated here: the remarks that S(n) = P(n) for almost all n and that S(n) ≥ P(n) for n > 1.
-/

namespace OMA.S_oeis_a122379

/-- Greatest prime factor of n (0 for n = 1). -/
def P (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The set of n in [1, N] failing n^2 < P(n)! has density tending to 0. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ¬ (n ^ 2 < (P n).factorial))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a122379
