import Mathlib

/-!
# Increasing sequences of compactly supported cutoff functions

Source: https://mathoverflow.net/questions/218261
Credit: @marcusbuffett

In a Hausdorff space, local compactness and sigma-compactness exactly characterize when the requested sequence exists.
-/

namespace OMA.S_mo_218261

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X],
      (LocallyCompactSpace X ∧ SigmaCompactSpace X) ↔
      ∃ f : ℕ → C(X, ℝ), (∀ n, HasCompactSupport (f n)) ∧
        (∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, Monotone (fun n => f n x)) ∧
        ∀ x, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds 1) := by sorry

end OMA.S_mo_218261
