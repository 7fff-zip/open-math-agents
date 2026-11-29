import Mathlib

/-!
# OEIS A125054: conjectured continued-fraction g.f. (Peter Bala, Dec 2025)

Source: https://oeis.org/A125054
Credit: @max-otc

Claim: sum_{n>=0} a(n) x^n = 1/(1-x) * (1 + 2x/(1 - 9x/(1 - 8x/(1 - 25x/(1 - 24x/(1 - 49x/(1 - 48x/ ...))))))).
Conventions: offset 0. a(n) is the binomial transform of the tangent numbers 1,2,16,272,... (A000182),
taken as zigzag numbers A(2k+1) via Entringer numbers. The partial numerators are 9,8,25,24,49,48,...
i.e. (2m+1)^2 and (2m+1)^2-1 for m>=1. The continued fraction is read as a formal power series:
the depth-d truncations have x^n coefficient equal to a(n) for all sufficiently large d.
-/

namespace OMA.S_oeis_a125054

/-- Entringer numbers E(n,k): E(0,_)=1, E(n+1,0)=0, E(n+1,k+1)=E(n+1,k)+E(n,n-k). -/
def entringer : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => 0
  | n + 1, k + 1 => entringer (n + 1) k + entringer n (n - k)

/-- Tangent numbers 1,2,16,272,... (A000182, shifted to start at index 0): A(2k+1) zigzag. -/
def tangent (k : ℕ) : ℕ := entringer (2 * k + 1) (2 * k + 1)

/-- a(n) = sum_k C(n,k) * tangent k, binomial transform of A000182. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * tangent k

/-- Partial numerators 9,8,25,24,49,48,... -/
def c (j : ℕ) : ℕ := (2 * (j / 2) + 3) ^ 2 - (j % 2)

/-- Truncated tail of the continued fraction at depth d, starting at numerator index j. -/
noncomputable def T : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | d + 1, j => 1 - PowerSeries.C (c j : ℚ) * PowerSeries.X * (T d (j + 1))⁻¹

/-- The conjectured g.f. truncated at depth d. -/
noncomputable def G (d : ℕ) : PowerSeries ℚ :=
  (1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X * (T d 0)⁻¹)

theorem main : ∀ n : ℕ, ∃ N : ℕ, ∀ d ≥ N,
    PowerSeries.coeff (R := ℚ) n (G d) = (a n : ℚ) := by
  sorry

end OMA.S_oeis_a125054
