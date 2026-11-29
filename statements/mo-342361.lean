import Mathlib

/-!
# Sequential strong and norm convergence on an infinite-dimensional subalgebra
Source: https://mathoverflow.net/questions/342361
-/

open Filter

namespace OMA.S_mo_342361

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H], ¬ FiniteDimensional ℂ H →
    ∃ A : Subalgebra ℂ (H →L[ℂ] H), ¬ FiniteDimensional ℂ A ∧
      ∀ (u : ℕ → A) (T : H →L[ℂ] H),
        (∀ x : H, Tendsto (fun n ↦ (u n : H →L[ℂ] H) x) atTop (nhds (T x))) →
        Tendsto (fun n ↦ (u n : H →L[ℂ] H)) atTop (nhds T) := by sorry

end OMA.S_mo_342361
