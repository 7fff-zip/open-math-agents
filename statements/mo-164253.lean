import Mathlib

/-!
# A bound on the second difference of a convolution

Source: https://mathoverflow.net/questions/164253
Credit: @marcusbuffett

The question asks for a bound on the second difference of the self-convolution
of a sequence with pointwise growth exponent α and interval-sum growth exponent β.
It proposes the exponent 2 max(α, β). The first clause gives a uniform bound
with exponent 1 + 2 min(α, β); the second refutes the proposed exponent using
α = β = 1/4 and a sequence taking values in {−1, 1}.

We sum over nonnegative indices and write n + 1 in the power bounds to include
the index zero. This has the same large-index growth as n.
-/

open scoped BigOperators

namespace OMA.S_mo_164253

noncomputable def convolution (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * f p.2

noncomputable def secondDifference (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  convolution f (n - 2) - 2 * convolution f (n - 1) + convolution f n

theorem main : (∀ (α β : ℝ), 0 < α → 0 < β → ∀ f : ℕ → ℝ,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * ((n : ℝ) + 1) ^ α) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ i n, ‖∑ j ∈ Finset.Icc i n, f j‖ ≤ D * ((n : ℝ) + 1) ^ β) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      ‖secondDifference f n‖ ≤ K * ((n : ℝ) + 1) ^ (2 * min α β + 1)) ∧
  (∃ f : ℕ → ℝ,
    (∀ n, ‖f n‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
    (∀ i n, ‖∑ j ∈ Finset.Icc i n, f j‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
    ¬ ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ‖secondDifference f n‖ ≤ K * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
  sorry

end OMA.S_mo_164253
