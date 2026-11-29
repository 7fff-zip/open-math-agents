import Mathlib

/-!
# The commutator of entrywise ReLU and matrix multiplication

Source: https://mathoverflow.net/questions/301314

The three conclusions describe the zero set, give two entrywise
representations, and bound the squared Frobenius norm. The latter fixes a
norm since the source leaves the choice open.
-/

open scoped BigOperators

namespace OMA.S_mo_301314

def positivePart {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin a) (Fin b) ℝ :=
  M.map (fun x => max x 0)

def negativePart {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin a) (Fin b) ℝ :=
  M.map (fun x => max (-x) 0)

def commutator {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  positivePart (U * X) - U * positivePart X

theorem main :
    ∀ (r m n : ℕ) (U : Matrix (Fin r) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n) ℝ),
      let P := U * positivePart X
      let N := U * negativePart X
      let C := commutator U X
      (C = 0 ↔ ∀ i j, 0 ≤ P i j ∧ 0 ≤ N i j ∧ (P i j = 0 ∨ N i j = 0)) ∧
      (∀ i j, C i j = -min (P i j) (N i j)) ∧
      (∀ i j, 2 * C i j = |(U * X) i j| - (U * X.map (fun x => |x|)) i j) ∧
      (∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
        (∀ i k, |U i k| ≤ A) → (∀ k j, |X k j| ≤ B) →
        (∑ i, ∑ j, (C i j) ^ 2) ≤ (r : ℝ) * n * ((m : ℝ) * A * B) ^ 2) := by sorry

end OMA.S_mo_301314
