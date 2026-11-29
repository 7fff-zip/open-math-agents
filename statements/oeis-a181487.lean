import Mathlib

/-!
# OEIS A181487: S-abundant numbers

Source: https://oeis.org/A181487
Credit: Sudharsan Rajendiran

A181487 lists the numbers `k` such that the sum of the divisors `d` of `k` with `d < k` that do not
occur earlier in the sequence exceeds `k` (12, 18, 20, 30, 42, ...). De Koninck and Ivić
conjectured that this sequence has an asymptotic density. We state: the limit of
`#{k ≤ x : k in the sequence} / x` as `x → ∞` exists.

Conventions: the sequence is defined greedily, so its set `T` of terms is characterized by
`k ∈ T ↔ (sum of d ∈ k.properDivisors with d ∉ T) > k`; whether `k ∈ T` depends only on `T`
below `k`, so this determines `T` uniquely by strong induction, and we state the conjecture for
every such `T`. Asymptotic density existence is `∃ δ : ℝ` with the count ratio tending to `δ`.
-/

namespace OMA.S_oeis_a181487

open Classical in
/-- `T` is the set of terms of A181487: `k ∈ T` iff the divisors `d < k` of `k` not in `T` sum to
more than `k`. -/
def IsSAbundantSet (T : Set ℕ) : Prop :=
  ∀ k : ℕ, k ∈ T ↔ k < ∑ d ∈ k.properDivisors.filter (fun d => d ∉ T), d

theorem main :
    ∀ T : Set ℕ, IsSAbundantSet T →
      ∃ δ : ℝ, Filter.Tendsto (fun x : ℕ => (Set.ncard {k : ℕ | k ≤ x ∧ k ∈ T} : ℝ) / x)
        Filter.atTop (nhds δ) := by
  sorry

end OMA.S_oeis_a181487
