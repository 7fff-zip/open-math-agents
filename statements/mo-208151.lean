import Mathlib

/-!
# Dominated convergence to characteristic function

Source: https://mathoverflow.net/questions/208151
Credit: @Aryan-Poonacha

-/

namespace OMA.S_mo_208151

open MeasureTheory Filter
open scoped Topology

/-- Fourier transform of the unit interval indicator, with its continuous value at zero. -/
noncomputable def boxResponse (x : ℝ) : ℂ :=
  if x = 0 then 1 else
    (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1) / (Complex.I * ((-x : ℝ) : ℂ))

noncomputable def phiHat (m : ℕ) (x : ℝ) : ℂ := boxResponse x ^ (m + 1)

noncomputable def periodizedEnergy (m : ℕ) (x : ℝ) : ℝ :=
  ∑' l : ℤ, ‖phiHat m (x + 2 * Real.pi * l)‖ ^ 2

noncomputable def fHat (m : ℕ) (x : ℝ) : ℂ :=
  phiHat m x / (periodizedEnergy m x : ℂ)

noncomputable def band : ℝ → ℂ :=
  (Set.Icc (-Real.pi) Real.pi).indicator (fun _ => 1)

theorem main : Tendsto (fun m => eLpNorm (fHat m - band) 2 volume) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_208151
