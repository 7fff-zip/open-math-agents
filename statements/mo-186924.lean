import Mathlib

/-!
# Skorokhod distance between a path and its two time changes

Source: https://mathoverflow.net/questions/186924
Credit: @Aryan-Poonacha

The source motivates its question with the Skorokhod metric, then asks about
a displayed limit of uniform norms. We follow that formula and its answer.
The parameter tends to zero from above. Paths are represented by real functions
whose values are used only on the closed unit interval for 0 < ε < 1.
-/

namespace OMA.S_mo_186924

open Filter Set
open scoped Topology ENNReal

def CadlagOnUnit (x : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ContinuousWithinAt x (Icc t 1) t) ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∃ a : ℝ, Tendsto x (𝓝[Ico 0 t] t) (𝓝 a)

noncomputable def forward (ε t : ℝ) : ℝ := max (t - ε) 0 / (1 - ε)

noncomputable def backward (ε t : ℝ) : ℝ := 1 - max (1 - t / (1 - ε)) 0

noncomputable def uniformError (x : ℝ → ℝ) (l : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : unitInterval, edist (x (l t)) (x t)

theorem main :
    ∀ x : ℝ → ℝ, CadlagOnUnit x →
      Tendsto (fun ε => uniformError x (forward ε) + uniformError x (backward ε))
        (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_186924
