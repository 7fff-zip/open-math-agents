import Mathlib

/-!
# MathOverflow 349074: an absolute value eigenvalue question

Source: https://mathoverflow.net/questions/349074
Credit: Sudharsan Rajendiran

Problem 1 of the question: let `A` be a real `n × n` matrix, `n > 1`, with `(A ∘ A) e = (n - 1) e`,
where `e` is the all-ones vector. Then there exists `x ≠ 0` with `|A x| ≥ |x|` entrywise.

Reading chosen: the question calls `∘` the Kronecker product, but the hypothesis is only
consistent with the entrywise (Hadamard) product, i.e. every row of `A` has sum of squares `n - 1`:
this is what the extremal example of the question (zero diagonal, `+1` above and `-1` below)
satisfies, while under the Kronecker reading `(A ⊗ A) e = (Ae) ⊗ (Ae)` that example would not.
The weaker Problem 2 of the question, with hypothesis `|A e| = n e`, is trivially true as written
(take `x = e`), so only Problem 1 is stated.

Conventions: vectors are `Fin n → ℝ`, `A x` is `A.mulVec x`, and `|A x| ≥ |x|` means
`|x i| ≤ |(A x) i|` for every `i`.
-/

namespace OMA.S_mo_349074

/-- Every row of `A` has sum of squares `n - 1`, i.e. `(A ∘ A) e = (n - 1) e` for the Hadamard
product `∘` and the all-ones vector `e`. -/
def RowSquareSums (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, ∑ j, A i j ^ 2 = (n : ℝ) - 1

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 < n → RowSquareSums n A →
      ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, |x i| ≤ |A.mulVec x i| := by
  sorry

end OMA.S_mo_349074
