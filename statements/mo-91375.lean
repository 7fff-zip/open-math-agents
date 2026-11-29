import Mathlib

/-!
# Growth of the least `n` with a non-trivial solution to `x₁ᵏ + ⋯ + xₙᵏ = yᵏ`

Source: https://mathoverflow.net/questions/91375
Credit: @petepp2

For an integer `k ≥ 1`, let `n(k) ≥ 2` be the least `n` for which `x₁ᵏ + ⋯ + xₙᵏ = yᵏ` has a
solution in positive integers. Waring's problem gives `n(k) ≤ G(k) + 1 = O(k log k)`
(Hayman's observation reported in the source). The question is whether one can do any better.

We state the improvement `n(k) = o(k log k)` (the Lander–Parkin–Selfridge heuristics predict
`n(k)` of order `k`). For every `k ≥ 1` the set is non-empty (`2ᵏ` copies of `1ᵏ` sum to `2ᵏ`), so
the infimum is attained.
-/

namespace OMA.S_mo_91375

/-- `n(k)`: the least `n ≥ 2` such that `x₁ᵏ + ⋯ + xₙᵏ = yᵏ` has a solution in positive
integers. -/
noncomputable def leastTerms (k : ℕ) : ℕ :=
  sInf {n : ℕ | 2 ≤ n ∧ ∃ x : Fin n → ℕ, ∃ y : ℕ, (∀ i, 0 < x i) ∧ 0 < y ∧
    ∑ i, x i ^ k = y ^ k}

/-- MathOverflow 91375: `n(k) = o(k log k)`. -/
theorem main : (fun k : ℕ => (leastTerms k : ℝ)) =o[Filter.atTop]
    fun k : ℕ => (k : ℝ) * Real.log k := by
  sorry

end OMA.S_mo_91375
