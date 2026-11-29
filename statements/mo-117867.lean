import Mathlib

/-!
Even arbitrarily many distinct, spanning inputs cannot determine the common
eigendirections. Two families of real orthogonal matrices give exactly the
same measurements, although a matrix from one fails to commute with a matrix
from the other. A single basis cannot diagonalize both families.
Source: https://mathoverflow.net/q/117867
-/

namespace OMA.S_mo_117867

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def input (z : ℕ) : Fin 2 → ℝ := ![1, (z : ℝ)]

def fits {m : ℕ} (Q : Fin (m+2) → M) : Prop :=
  (∀ i, (Q i).transpose * Q i = 1 ∧ (Q i).mulVec (input i.val) = -(input i.val)) ∧
  ∃ U : M, U.det ≠ 0 ∧ ∀ i, ∃ d : Fin 2 → ℝ, Q i * U = U * Matrix.diagonal d

theorem main : ∀ m : ℕ, ∃ Q R : Fin (m+2) → M,
    fits Q ∧ fits R ∧ Q 0 * R 1 ≠ R 1 * Q 0 := by sorry

end OMA.S_mo_117867
