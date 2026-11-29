import Mathlib

/-!
# Separability of $R_+\times\mathcal{C}(R_+)$

Source: https://mathoverflow.net/questions/180114
Credit: @Aryan-Poonacha

`𝒞(R₊)` is the space of continuous functions `f : [0, ∞) → ℝ` with `f 0 = 0`, and
`Ω = R₊ × 𝒞(R₊)`. For `(t, f), (t', f') ∈ Ω` the source defines
`d((t, f), (t', f')) = |t - t'| + ‖f_t - f'_{t'}‖`, where `‖g‖ = sup_{u ∈ R₊} |g u|` and
`g_t u = g (min t u)`. The question asks whether `Ω` is separable for `d`.

As the source notes, `d` is only a pseudometric; separability is meant in the usual sense:
some countable subset `D ⊆ Ω` has a point `d`-closer than `ε` to every point, for every `ε > 0`.

`R₊ = [0, ∞)` is `NNReal`. The function `u ↦ |f (min t u) - f' (min t' u)|` is bounded (it is
continuous on `[0, max t t']` and constant after), so the real supremum below is the true supremum.
-/

namespace OMA.S_mo_180114

/-- `Ω = R₊ × 𝒞(R₊)`, where `𝒞(R₊)` is the continuous functions on `[0, ∞)` vanishing at `0`. -/
abbrev Omega : Type := NNReal × {f : C(NNReal, ℝ) // f 0 = 0}

/-- The source's distance `d((t, f), (t', f')) = |t - t'| + sup_{u ≥ 0} |f (min t u) - f' (min t' u)|`. -/
noncomputable def d (x y : Omega) : ℝ :=
  |(x.1 : ℝ) - (y.1 : ℝ)| + ⨆ u : NNReal, |x.2.1 (min x.1 u) - y.2.1 (min y.1 u)|

/-- `Ω` is separable for `d`. -/
theorem main : ∃ D : Set Omega, D.Countable ∧ ∀ x : Omega, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, d x y < ε := by
  sorry

end OMA.S_mo_180114
