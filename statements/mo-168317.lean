import Mathlib

/-!
# Growth of the fractional parts of integer multiples of an irrational number
Source: https://mathoverflow.net/questions/168317

Divergence here means tending to positive infinity, as in the
equivalent question about growth of the reciprocals.
-/

open Filter

namespace OMA.S_mo_168317

theorem main : ¬ ∀ a b : ℝ, Irrational a → 1 < b →
    Tendsto (fun n : ℕ ↦ b ^ n * Int.fract ((n : ℝ) * a)) atTop atTop := by sorry

end OMA.S_mo_168317
