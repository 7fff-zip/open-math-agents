import Mathlib

namespace OMA.S_mo_273733

/-- The alternating sum `∑ {a/pᵢ} - ∑ {a/(pᵢpⱼ)} + ⋯ ± {a/(p₁⋯pₘ)}` over the nonempty sets
`T` of distinct prime factors of `N`, where `{x}` is the fractional part. -/
noncomputable def S (N a : ℕ) : ℝ :=
  ∑ T ∈ N.primeFactors.powerset.filter (fun T => T.Nonempty),
    (-1 : ℝ) ^ (T.card + 1) * Int.fract ((a : ℝ) / ∏ p ∈ T, (p : ℝ))

/-- The asker's guess: for `0 < a < N`, `|S| ≤ m - 1`, where `m` is the number of distinct
prime factors of `N`. -/
theorem main :
    ∀ N a : ℕ, 0 < a → a < N → |S N a| ≤ (N.primeFactors.card : ℝ) - 1 := by
  sorry

end OMA.S_mo_273733
