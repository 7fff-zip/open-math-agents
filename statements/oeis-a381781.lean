import Mathlib

/-!
# OEIS A381781: Multiple of π reached by Newton's method for sin(x) = 0 from x = n

Source: https://oeis.org/A381781
Credit: Sudharsan Rajendiran

A381781(n) = `k`, where `k π` is the solution of `sin(x) = 0` obtained by Newton's method started
at `x = n` (offset 0). Each Newton step is `x ↦ x - tan x`, and `a(n) = (1/π) lim_j f^j(n)`.
Simcha Z. Katzoff conjectured (Mar 2025) that infinitely many negative integers appear in the
sequence.

Conventions: we state that the set of negative integers `k` for which some starting value
`n : ℕ` has Newton iterates converging to `k π` is infinite. The step uses Mathlib's `Real.tan`
(which is `0` where `cos x = 0`).
-/

namespace OMA.S_oeis_a381781

/-- One step of Newton's method for `sin x = 0`. -/
noncomputable def newton (x : ℝ) : ℝ := x - Real.tan x

/-- Newton's method started at `n` converges to `k π`, i.e. A381781(n) = k. -/
def ConvergesTo (n : ℕ) (k : ℤ) : Prop :=
  Filter.Tendsto (fun j : ℕ => newton^[j] (n : ℝ)) Filter.atTop (nhds ((k : ℝ) * Real.pi))

theorem main : Set.Infinite {k : ℤ | k < 0 ∧ ∃ n : ℕ, ConvergesTo n k} := by
  sorry

end OMA.S_oeis_a381781
