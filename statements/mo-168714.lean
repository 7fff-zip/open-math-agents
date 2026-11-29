import Mathlib

/-!
# Diagonal scaling toward the all-ones matrix

Source: https://mathoverflow.net/questions/168714

The source permits the Frobenius norm, which has the same minimizers as
its square. The diagonal entries of the two scalings are represented
by vectors. The reduced objective uses only the second scaling vector.
-/

open scoped BigOperators

namespace OMA.S_mo_168714

def rowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, A i j * y j

def rowSquareSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (A i j * y j) ^ 2

noncomputable def firstScaling {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => rowSum A y i / rowSquareSum A y i

noncomputable def score {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, (rowSum A y i) ^ 2 / rowSquareSum A y i

def loss {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (x i * A i j * y j - 1) ^ 2

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    (∀ i j, 0 < A i j) →
      ∃ y : Fin (n + 1) → ℝ, ‖y‖ = 1 ∧
        (∀ z : Fin (n + 1) → ℝ, ‖z‖ = 1 → score A z ≤ score A y) ∧
        (∀ x z : Fin (n + 1) → ℝ, loss A (firstScaling A y) y ≤ loss A x z) := by sorry

end OMA.S_mo_168714
