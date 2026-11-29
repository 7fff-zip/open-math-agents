import Mathlib

/-! Source: https://mathoverflow.net/questions/352752 -/

open Metric

namespace OMA.S_mo_352752

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (A : Set (StrongDual ℝ X)),
      IsClosed A → Convex ℝ A → Balanced ℝ A → A ⊆ closedBall 0 1 →
      ∃ M : Submodule ℝ X, IsClosed (M : Set X) ∧
        (fun g : StrongDual ℝ (X ⧸ M) => g.comp M.mkQL) '' {g | ‖g‖ ≤ 1} = A := by sorry

end OMA.S_mo_352752
