import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# A surjective homogeneous map without a bounded right inverse

Source: https://mathoverflow.net/questions/506619 (Natalia Agarkowa, 3 January 2026).
Credit: @yhay81

The question asks for an example of a surjective homogeneous map `f : X → Y` between (real)
Banach spaces that has a set-theoretic right inverse but no bounded right inverse. Here
homogeneous means `f (t • x) = t • f x` for every real `t`; a set-theoretic right inverse exists
exactly when `f` is surjective; and a right inverse `g` (so `f (g y) = y`) is bounded when
`‖g y‖ ≤ C * ‖y‖` for some constant `C` and all `y`, the usual notion of boundedness for
homogeneous maps. No continuity of `f` is asked for. The statement asserts that such an example
exists.
-/

namespace OMA.S_mo_506619

/-- There are real Banach spaces `X`, `Y` and a surjective homogeneous map `f : X → Y` none of
whose right inverses is bounded. -/
theorem main :
    ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y) (f : X → Y),
      (∀ (t : ℝ) (x : X), f (t • x) = t • f x) ∧ Function.Surjective f ∧
      ¬ ∃ (g : Y → X) (C : ℝ), (∀ y, f (g y) = y) ∧ ∀ y, ‖g y‖ ≤ C * ‖y‖ := by
  sorry

end OMA.S_mo_506619
