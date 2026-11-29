import Mathlib

/-!
# Copies of ℝ in ℂ using the axiom of choice

Source: https://mathoverflow.net/questions/501281

The question asks whether `ℂ` has subfields `F` isomorphic to `ℝ` with `[ℂ : F] = 2` that are
not conjugate to the standard copy of `ℝ`, that is, not of the form `f(ℝ)` for a field
automorphism `f` of `ℂ`. This file states that the answer is no: every such `F` is the image
of `ℝ` under some automorphism of `ℂ`.
-/

namespace OMA.S_mo_501281

theorem main : ∀ F : Subfield ℂ, Nonempty (F ≃+* ℝ) → Module.finrank F ℂ = 2 →
    ∃ f : ℂ ≃+* ℂ, F = Complex.ofRealHom.fieldRange.map (f : ℂ →+* ℂ) := by
  sorry

end OMA.S_mo_501281
