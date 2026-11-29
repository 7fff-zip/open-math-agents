import Mathlib

/-!
# OEIS A329076: constant term of ((Sum_{k=-n..n} x^k)(Sum_{k=-n..n} y^k) - (Sum_{k=-n+1..n-1} x^k)(Sum_{k=-n+1..n-1} y^k))^n

Source: https://oeis.org/A329076
Credit: @nijv

Claim (Vaclav Kotesovec's conjecture): a(n) ~ 3 * 2^(3*n - 2) * n^(n - 3) / Pi as n tends to infinity.
Conventions: offset 0. For n ≥ 1, after cancellation the Laurent polynomial is the sum of x^a * y^b
over the 8*n boundary lattice points (a, b) in [-n, n]^2 with max(|a|, |b|) = n, each with
coefficient 1. Thus a(n) is the number of n-step closed walks from (0, 0) in ℤ^2 using these 8*n steps.
-/

namespace OMA.S_oeis_a329076

/-- The 8*n boundary steps (a, b) in [-n, n]^2 with |a| = n or |b| = n (for n ≥ 1). -/
noncomputable def steps (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    (fun p => p.1.natAbs = n ∨ p.2.natAbs = n)

/-- a(n): number of n-step closed walks from the origin using the boundary steps of [-n, n]^2. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → steps n // ∑ i, ((w i : steps n) : ℤ × ℤ) = 0}

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => 3 * (2 : ℝ) ^ (3 * (n : ℝ) - 2) * (n : ℝ) ^ ((n : ℝ) - 3) / Real.pi) := by
  sorry

end OMA.S_oeis_a329076
