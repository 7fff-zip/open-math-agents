import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Smoothness along rays sufficient for global smoothness

Source: https://mathoverflow.net/questions/73551 (Bart, 24 August 2011).
Credit: @yhay81

Let `f : ℝ^d → ℝ` be such that for every direction `v ∈ ℝ^d` the function `t ↦ f (t v)` is
smooth (`C^∞`) on `[-ε, ε]`. The question asks whether `f` is then smooth (`C^∞`) as a
function of several variables on some neighbourhood of `0`. This is stated here for every
dimension `d` and every `ε > 0`, with `ℝ^d` modelled as `Fin d → ℝ` (smoothness does not depend
on the choice of norm) and "smooth on a neighbourhood of `0`" meaning `ContDiffOn ℝ ∞ f U` for
some neighbourhood `U` of `0`.
-/

namespace OMA.S_mo_73551

/-- Smoothness of `f` along every line through the origin (on `[-ε, ε]`) implies smoothness of
`f` near `0`. -/
theorem main :
    ∀ (d : ℕ) (f : (Fin d → ℝ) → ℝ) (ε : ℝ), 0 < ε →
      (∀ v : Fin d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => f (t • v)) (Set.Icc (-ε) ε)) →
        ∃ U ∈ nhds (0 : Fin d → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  sorry

end OMA.S_mo_73551
