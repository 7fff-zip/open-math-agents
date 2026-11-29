import Mathlib

/-!
# A197171: Radicands k with gcd(k,y) = 2 for the fundamental quadratic unit.

Source: https://oeis.org/A197171
Credit: @Aryan-Poonacha

For nonsquare k, write a field element as t/2 + b*sqrt(k), with trace t and
rational coefficient b. It is a unit of the ring of integers precisely when
its trace is integral and its norm is 1 or -1, by its quadratic polynomial.
The fundamental unit is the least such real number greater than 1. The OEIS
program takes y to be the reduced numerator of b, also for nonsquarefree k.
-/

namespace OMA.S_oeis_a197171

def unitNorm (k : ℕ) (t : ℤ) (b : ℚ) : Prop :=
  (t : ℚ)^2 - 4 * k * b^2 = 4 ∨ (t : ℚ)^2 - 4 * k * b^2 = -4

noncomputable def value (k : ℕ) (t : ℤ) (b : ℚ) : ℝ :=
  (t : ℝ) / 2 + (b : ℝ) * Real.sqrt k

def fundamental (k : ℕ) (t : ℤ) (b : ℚ) : Prop :=
  unitNorm k t b ∧ 1 < value k t b ∧
    ∀ u : ℤ, ∀ z : ℚ, unitNorm k u z → 1 < value k u z → value k t b ≤ value k u z

theorem main : {k : ℕ | 0 < k ∧ ¬ IsSquare k ∧
    ∃ t : ℤ, ∃ b : ℚ, fundamental k t b ∧ k.gcd b.num.natAbs = 2}.Infinite := by
  sorry

end OMA.S_oeis_a197171
