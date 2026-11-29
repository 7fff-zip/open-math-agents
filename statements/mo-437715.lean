import Mathlib

/-!
# Spectral variation upper bound for real symmetric `{0, 1, -1}` matrices with zero diagonal

Source: https://mathoverflow.net/questions/437715

For `n ≥ 3` and two `n × n` real symmetric matrices `A, B` with zero diagonal and entries in
`{0, 1, -1}`, let `λ₁ ≥ ⋯ ≥ λₙ` and `μ₁ ≥ ⋯ ≥ μₙ` be their eigenvalues in nonincreasing order.
Then `∑ᵢ (λᵢ - μᵢ)² ≤ 2 n (n - 2)`.
Equality is attained for every `n ≥ 3` by `A = J - I` and `B = -(J - I)` (while for `n = 2`
the bound `2 n (n - 2) = 0` fails for `A = !![0, 1; 1, 0], B = 0`).
-/

namespace OMA.S_mo_437715

theorem main : ∀ (n : ℕ), 3 ≤ n →
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      (∀ i, A i i = 0) → (∀ i, B i i = 0) →
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1) →
      (∀ i j, B i j = 0 ∨ B i j = 1 ∨ B i j = -1) →
      ∑ i : Fin (Fintype.card (Fin n)), (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 ≤
        2 * (n : ℝ) * ((n : ℝ) - 2) := by
  sorry

end OMA.S_mo_437715
