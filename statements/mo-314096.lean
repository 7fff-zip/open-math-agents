import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The effect of random projections on matrices

Source: https://mathoverflow.net/questions/314096 (neverevernever, 29 October 2018)

Credit: @yhay81

Let `A` be a real normal `n × n` matrix (`Aᵀ A = A Aᵀ`) whose symmetric part `(A + Aᵀ)/2` is
positive semidefinite, and let `P` be the orthogonal projection onto a random subspace. The
question asks whether `(P A + Aᵀ P)/2` is still positive semidefinite.

Stated here: the deterministic form of that question, that `P A + Aᵀ P` is positive semidefinite
for every orthogonal projection `P` (`P * P = P` and `Pᵀ = P`). The factor `1/2` is dropped
since it does not change positive semidefiniteness. The rank conditions and the questions about
the distribution of eigenvalues and the expectation of their product are not stated.
-/

namespace OMA.S_mo_314096

theorem main :
    ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A.transpose * A = A * A.transpose → (A + A.transpose).PosSemidef →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, P * P = P → P.transpose = P →
        (P * A + A.transpose * P).PosSemidef := by
  sorry

end OMA.S_mo_314096
