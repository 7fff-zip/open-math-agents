import Mathlib

/-!
# Are injective analytic maps between non-archimedean spaces open?

Source: https://mathoverflow.net/questions/370696 (joaopa, 2 Sep 2020).
Credit: @yhay81

Let `Ω` be a complete non-archimedean field, `n ∈ ℕ`, and `f : Ωⁿ → Ωⁿ` an injective analytic
map. Is `f` necessarily an open map? (Over `ℂ` this follows from a theorem of Remmert.)

Here `Ω` is a nontrivially normed field that is complete and whose norm is ultrametric,
`Ωⁿ` is `Fin n → Ω` with its sup norm, and analytic means analytic at every point.
-/

namespace OMA.S_mo_370696

/-- Every injective analytic self-map of `Ωⁿ`, for a complete non-archimedean field `Ω`, is an
open map. -/
theorem main :
    ∀ (Ω : Type) [NontriviallyNormedField Ω] [CompleteSpace Ω] [IsUltrametricDist Ω]
      (n : ℕ) (f : (Fin n → Ω) → (Fin n → Ω)),
      AnalyticOnNhd Ω f Set.univ → Function.Injective f → IsOpenMap f := by
  sorry

end OMA.S_mo_370696
