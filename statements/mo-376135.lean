import Mathlib

/-!
# Non-singular symmetric matrices with restricted entries

Source: https://mathoverflow.net/questions/376135
Credit: Sudharsan Rajendiran

For a set `S` of integers with `1 ∉ S`, consider all symmetric integer matrices (of every size)
whose diagonal entries are `1` and whose off-diagonal entries lie in `S`. If every element of `S` is
divisible by a fixed prime `p`, all such matrices are non-singular (reduce modulo `p`). The question
asks whether the converse holds: if all such matrices are non-singular, must `S` be contained in
`pℤ` for some prime `p`? (Answers show that `S` cannot contain two distinct coprime integers, but
this does not settle sets such as `{6, 10, 15}`.) We state the affirmative answer.

Conventions: matrices are `Matrix (Fin n) (Fin n) ℤ` for every `n : ℕ`; non-singular means nonzero
determinant.
-/

namespace OMA.S_mo_376135

/-- The admissible matrices: symmetric, diagonal entries `1`, off-diagonal entries in `S`. -/
def Admissible (S : Set ℤ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  M.IsSymm ∧ (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → M i j ∈ S

theorem main :
    ∀ S : Set ℤ, 1 ∉ S →
      (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), Admissible S M → M.det ≠ 0) →
        ∃ p : ℕ, p.Prime ∧ ∀ s ∈ S, (p : ℤ) ∣ s := by
  sorry

end OMA.S_mo_376135
