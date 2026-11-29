import Mathlib

/-!
# OEIS A335263: conjectured integral formula for the constant

Source: https://oeis.org/A335263

Credit: @max-otc

Claim: -(1/π) ∫_{t=0..∞} log(|ζ(1/2 + i t)/ζ(1/2)|) / t^2 dt equals the constant
-(π/8 + γ/4 + log(8π)/4 - 2) = 0.6569541451935836...
The integral is the Lean Bochner integral over Set.Ioi 0 (the value is 0 if it is not integrable).
Not stated here: the remark that the Riemann hypothesis is equivalent to this conjecture.
-/

namespace OMA.S_oeis_a335263

open Complex

/-- The constant -(π/8 + γ/4 + log(8π)/4 - 2). -/
noncomputable def constA : ℝ :=
  -(Real.pi / 8 + Real.eulerMascheroniConstant / 4 + Real.log (8 * Real.pi) / 4 - 2)

theorem main :
    -(1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
      Real.log (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ / ‖riemannZeta (1 / 2 : ℂ)‖)
        * (1 / t ^ 2) = constA := by
  sorry

end OMA.S_oeis_a335263
