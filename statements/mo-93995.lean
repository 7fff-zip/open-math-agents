import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# Approximate point spectrum

Source: https://mathoverflow.net/questions/93995 (Đức Anh, 13 April 2012).
Credit: @yhay81

For a bounded linear operator `T` on a complex Hilbert space `H`, the approximate point
spectrum `σ_ap(T)` is the set of `λ ∈ ℂ` for which there is a sequence of unit vectors `u n`
with `‖(T - λ) (u n)‖ → 0`. The question recalls that `σ_ap(T)` contains the topological
boundary `∂σ(T)` of the spectrum, and asks: can we have `σ_ap(T) ⊂ ∂σ(T)`?

Stated here as asked, with `⊂` read as inclusion (a proper inclusion is impossible because of
the recalled fact): on every nonzero complex Hilbert space there is a bounded operator `T` with
`σ_ap(T) ⊆ ∂σ(T)`, where `σ(T)` is the spectrum of `T` in the algebra `H →L[ℂ] H`.
-/

namespace OMA.S_mo_93995

/-- The approximate point spectrum of `T`. -/
def approxPointSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Set ℂ :=
  {μ | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
    Filter.Tendsto (fun n => ‖T (u n) - μ • u n‖) Filter.atTop (nhds 0)}

/-- On every nonzero complex Hilbert space some bounded operator has its approximate point
spectrum contained in the boundary of its spectrum. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Nontrivial H], ∃ T : H →L[ℂ] H, approxPointSpectrum T ⊆ frontier (spectrum ℂ T) := by
  sorry

end OMA.S_mo_93995
