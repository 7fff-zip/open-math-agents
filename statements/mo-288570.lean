import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Source: https://mathoverflow.net/questions/288570

The inequality uses the Löwner order. A matrix absolute value is the positive
semidefinite square root of the conjugate transpose times the matrix.
-/
namespace OMA.S_mo_288570

open scoped Matrix ComplexOrder

def IsAbsoluteValue {n : ℕ} (M S : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  S.PosSemidef ∧ S * S = Mᴴ * M

theorem main : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ A B AA BB AB : Matrix (Fin n) (Fin n) ℂ,
      A.IsHermitian → B.IsHermitian →
      IsAbsoluteValue A AA → IsAbsoluteValue B BB →
      IsAbsoluteValue (A + Complex.I • B) AB →
      (c • (AA + BB) - AB).PosSemidef := by sorry

end OMA.S_mo_288570
