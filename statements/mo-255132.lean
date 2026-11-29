import Mathlib

/-!
# Bykovskii's constant 4 for Fourier coefficients of nonnegative functions is not optimal

Source: https://mathoverflow.net/questions/255132
Credit: @max-otc

Claim: Bykovskii proved that, for F ≥ 0 integrable on [0,1] with all Fourier coefficients real and nonnegative,
the sum of c(λ+μ) over |λ| ≤ N is at most 4 times the sum of c(λ) over |λ| ≤ N. The question asks whether 4 is best possible.
The edit says fedja's comment gives a constant ≤ 3, so the stated answer is that 4 is NOT best possible:
there is C < 4 such that the inequality holds for all N, μ, F.
Conventions: N : ℕ, μ : ℤ, λ ranges over integers in [-N, N]; c(λ) is a complex integral; the sums are of real parts, and the hypothesis makes c(λ) real and nonnegative.
Not stated here: the exact optimal constant (between 2 and 3 per the edit).
-/

namespace OMA.S_mo_255132

/-- Fourier coefficient of F on [0,1]. -/
noncomputable def c (F : ℝ → ℝ) (l : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, (F x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) * (x : ℂ)))

theorem main : ∃ C : ℝ, C < 4 ∧ ∀ (N : ℕ) (μ : ℤ) (F : ℝ → ℝ),
    MeasureTheory.IntegrableOn F (Set.Icc (0:ℝ) 1) →
    (∀ x, 0 ≤ F x) →
    (∀ l : ℤ, (c F l).im = 0 ∧ 0 ≤ (c F l).re) →
    ∑ l ∈ Finset.Icc (-(N:ℤ)) N, (c F (l + μ)).re ≤ C * ∑ l ∈ Finset.Icc (-(N:ℤ)) N, (c F l).re := by
  sorry

end OMA.S_mo_255132
