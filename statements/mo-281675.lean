import Mathlib

/-!
# Cone construction for Birkhoff Hopf theorem

Source: https://mathoverflow.net/questions/281675 (RaphaelB4, 21 September 2017).
Credit: @Aryan-Poonacha

The question: let `M` be a matrix with `M i j ≥ 0` for all `i, j`, and suppose `M` is
irreducible. Is there a change of basis such that the new matrix is strictly positive,
`M' i j > 0` for all `i, j`? In a comment the asker fixes the meaning of a change of basis:
`M' = G M G⁻¹`. This is stated for every real square matrix size `n`, with Mathlib's
`Matrix.IsIrreducible` (nonnegative entries and a strongly connected graph of positive
entries; equivalently, every entry is positive in some positive power), and with `G` any
invertible real matrix. The word natural in the question adds no condition here; if no
invertible `G` works, no natural one does.

Not stated here: the second question, about non-negative operators in infinite dimension.
-/

namespace OMA.S_mo_281675

/-- Every irreducible entrywise nonnegative real square matrix `M` has an invertible `G`
with every entry of `G * M * G⁻¹` strictly positive. -/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ M i j) → M.IsIrreducible →
      ∃ G : Matrix (Fin n) (Fin n) ℝ, IsUnit G ∧ ∀ i j, 0 < (G * M * G⁻¹) i j := by
  sorry

end OMA.S_mo_281675
