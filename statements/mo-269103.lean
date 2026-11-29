import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/269103

The hypothesis that the second parenthesis is always positive is imposed
on the entire nonnegative orthant.
-/
namespace OMA.S_mo_269103

noncomputable def factor {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  1 - ∑ j, x j / (1 + ∑ i, A i j * x i)

noncomputable def objective {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ j, x j) * factor A x

theorem main : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ),
    (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 < factor A x) →
    (∀ i j, A i j = 1) ∧ ConcaveOn ℝ (Set.Ici (0 : Fin n → ℝ)) (objective A) := by sorry

end OMA.S_mo_269103
