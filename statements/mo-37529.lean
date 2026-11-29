import Mathlib

/-!
# Covers of `ℤ^k` by a bounded number of families of separated bounded sets

Source: https://mathoverflow.net/questions/37529
Credit: @petepp2

Is it possible to cover `ℤ^k` (`k > 1`, `l₁` metric) by a constant number `c + 1` (independent of
`k`) of collections `U⁰, …, U^c`, where each `Uⁱ` consists of uniformly bounded, `λ`-disjoint sets
(distinct sets of the same collection are at distance `≥ λ`), for a fixed `λ > 1`? The poser shows
that for `k < 2^{λ-1}` the minimal `c` is `k`; the case `k ≥ 2^{λ-1}` is open, even for `λ = 3`.

We state the positive answer for every integer `λ ≥ 2` (the metric is integer-valued, so real
`λ ∈ (1, 2]` is the case `λ = 2`). A cover is encoded by choosing for each point one collection
`col x` containing it and one set `piece x` of that collection containing it; shrinking the sets
of a cover to such a choice keeps them bounded and `λ`-disjoint, so this is equivalent.
-/

namespace OMA.S_mo_37529

/-- The `l₁` distance on `ℤ^k`. -/
def l1Dist {k : ℕ} (x y : Fin k → ℤ) : ℕ := ∑ i, (x i - y i).natAbs

/-- MathOverflow 37529: for every `λ ≥ 2` there is `c` such that for every `k`, `ℤ^k` is covered
by `c + 1` collections of uniformly bounded, pairwise `λ`-separated sets. -/
theorem main : ∀ lam : ℕ, 2 ≤ lam → ∃ c : ℕ, ∀ k : ℕ, ∃ D : ℕ,
    ∃ col : (Fin k → ℤ) → Fin (c + 1), ∃ piece : (Fin k → ℤ) → ℕ,
      ∀ x y, col x = col y →
        (piece x = piece y → l1Dist x y ≤ D) ∧ (piece x ≠ piece y → lam ≤ l1Dist x y) := by
  sorry

end OMA.S_mo_37529
