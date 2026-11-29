import Mathlib

/-!
# Consecutive averages of a sequence always square

Source: https://mathoverflow.net/questions/152689
Credit: @petepp2

A 2013 USA IMO TST problem says: if every average `(a_n + ⋯ + a_{n+k-1})/k` (for all `n, k ≥ 1`) of
an integer sequence is the square of an integer, then the sequence is constant. The question asks
about harder variants where only short windows are used. Variant (2): is there `K > 0` such that
any integer sequence `a₁, a₂, …` whose consecutive averages over `k` terms are perfect squares for
`k = 1, 2, …, K` must be constant?

We state the positive answer to variant (2). The sequence is indexed from `0`, and "the average
over `k` consecutive terms is the square of an integer" is written as `∑ = k * m²` for some
integer `m`.
-/

namespace OMA.S_mo_152689

/-- MathOverflow 152689, variant (2): for some `K > 0`, every integer sequence whose averages over
`k` consecutive terms are perfect squares for all `1 ≤ k ≤ K` is constant. -/
theorem main : ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
      ∀ n, a n = a 0 := by
  sorry

end OMA.S_mo_152689
