import Mathlib

/-!
# Quantum inspired matrix inequality

Source: https://mathoverflow.net/questions/338936

Credit: @max-otc

Claim (asked as a question, stated in the direction expected): if the pairs (I_t, J_t), 1 ≤ t ≤ k, cover every entry position (i, j), then the operator 2-norm of A is at most the sum of the operator norms of the restrictions A|_{I_t,J_t}.
Conventions: indices are Fin n, Fin m, Fin k, and the matrix is complex. The operator norm is the supremum of the Euclidean norm of A x over x with Euclidean norm at most 1.
-/

namespace OMA.S_mo_338936

/-- Operator 2-norm of a complex matrix, as the supremum of `‖A x‖₂` over `‖x‖₂ ≤ 1`. -/
noncomputable def opNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin m → ℂ, ∑ j, ‖x j‖ ^ 2 ≤ 1 ∧
    r = Real.sqrt (∑ i, ‖(A.mulVec x) i‖ ^ 2)}

/-- The sub-matrix `A|_{I,J}`: entries outside `I × J` are replaced by zero. -/
def restrict {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (I : Finset (Fin n)) (J : Finset (Fin m)) :
    Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if i ∈ I ∧ j ∈ J then A i j else 0

theorem main : ∀ (n m k : ℕ) (A : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin k → Finset (Fin n)) (J : Fin k → Finset (Fin m)),
    (∀ i j, ∃ t, i ∈ I t ∧ j ∈ J t) →
    opNorm A ≤ ∑ t, opNorm (restrict A (I t) (J t)) := by
  sorry

end OMA.S_mo_338936
