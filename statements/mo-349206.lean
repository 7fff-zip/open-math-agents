import Mathlib

/-!
# Cone test for a positive diagonal Lyapunov solution

For each diagonal matrix unit Eᵢ form AᵀEᵢA−Eᵢ, and include −bbᵀ as one extra generator. A positive diagonal solution exists exactly when the negative sum of these generators is in their finitely generated nonnegative cone. This gives a non-strict cone membership test on the input matrices, including singular cases.

Source: https://mathoverflow.net/questions/349206
Credit: @marcusbuffett
-/

namespace OMA.S_mo_349206

open Matrix
open scoped NNReal

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def generator {n : ℕ} (A : Sq n) (b : Fin n → ℝ) : Option (Fin n) → Sq n
  | none => -Matrix.vecMulVec b b
  | some i => let E := Matrix.diagonal (Pi.single i (1:ℝ))
              A.transpose * E * A - E

theorem main : ∀ (n : ℕ) (A : Sq n) (b : Fin n → ℝ),
    (∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧
      A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) ↔
    -(∑ i, generator A b i) ∈ Submodule.span ℝ≥0 (Set.range (generator A b)) := by sorry

end OMA.S_mo_349206
