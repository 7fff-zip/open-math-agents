import Mathlib

/-!
# OEIS A329077: constant term of ((Sum_{k=-3..3} x^k)(Sum_{k=-3..3} y^k) - (Sum_{k=-2..2} x^k)(Sum_{k=-2..2} y^k))^n

Source: https://oeis.org/A329077
Credit: @nijv

Claim (Vaclav Kotesovec's conjecture): a(n) ~ 6 * 24^n / (73 * Pi * n) as n tends to infinity.
Conventions: offset 0. After cancellation, the Laurent polynomial is the sum of x^a * y^b over the
24 boundary lattice points (a, b) in [-3, 3]^2 with max(|a|, |b|) = 3, each with coefficient 1.
Thus a(n) is the number of n-step closed walks from (0, 0) in ℤ^2 using these 24 steps.
-/

namespace OMA.S_oeis_a329077

/-- The 24 boundary steps (a, b) in [-3, 3]^2 with |a| = 3 or |b| = 3. -/
noncomputable def steps : Finset (ℤ × ℤ) :=
  (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).filter
    (fun p => p.1.natAbs = 3 ∨ p.2.natAbs = 3)

/-- a(n): number of n-step closed walks from the origin using the 24 steps above. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → steps // ∑ i, ((w i : steps) : ℤ × ℤ) = 0}

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => 6 * (24 : ℝ) ^ n / (73 * Real.pi * (n : ℝ))) := by
  sorry

end OMA.S_oeis_a329077
