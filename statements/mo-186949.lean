import Mathlib

/-!
# A question about Skorokhod metric

Source: https://mathoverflow.net/questions/186949
Credit: @Aryan-Poonacha

The time changes are continuous nondecreasing surjections of the closed unit
interval, so they may have flat portions. The two suprema are uniform distances,
written with extended nonnegative reals to take suprema and infima directly.
-/

namespace OMA.S_mo_186949

open Filter Set
open scoped Topology ENNReal

def Cadlag (x : unitInterval → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt x (Ici t) t) ∧
    ∀ t : unitInterval, 0 < t → ∃ a : ℝ, Tendsto x (𝓝[<] t) (𝓝 a)

noncomputable def rho (x y : unitInterval → ℝ) : ℝ≥0∞ :=
  ⨅ l : {l : unitInterval → unitInterval // Monotone l ∧ Continuous l ∧ Function.Surjective l},
    max (⨆ t, edist (x (l.val t)) (y t)) (⨆ t, edist (l.val t) t)

theorem main :
    ∀ x y : unitInterval → ℝ, Cadlag x → Cadlag y → rho x y = 0 → x = y := by
  sorry

end OMA.S_mo_186949
