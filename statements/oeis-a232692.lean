import Mathlib

/-!
# A232692: Hanna's positivity conjecture for G = exp(1/G^n * Integral G^k dx)

Source: https://oeis.org/A232692
OEIS name: E.g.f. satisfies: A(x) = exp( 1/A(x)^3 * Integral A(x)^8 dx ).

Conjecture (Paul D. Hanna, in the entry):
Given G(x,n,k) = G such that G = exp( 1/G^n * Integral G^k dx ) then G(x,n,k) consists
solely of positive coefficients when k >= A047399(n) where A047399 lists numbers that are
congruent to {0,3,6} mod 8.

Reading. G is a formal power series over the rationals with G(0) = 1; Integral is the
formal antiderivative vanishing at 0 (intformal in the entry's PARI program); exp( ) is
substitution into the exponential series; 1/G^n is the multiplicative inverse of G^n.
Consisting solely of positive coefficients means: the coefficient of x^m in G is
positive for every m >= 0. The claim is stated for every power series G satisfying the
equation (the equation determines the coefficients of G one by one).

Index of A047399. A047399 has OEIS offset 1: A047399(1), A047399(2), A047399(3), ... =
0, 3, 6, 8, 11, 14, 16, ... Read with that offset the threshold would make the conjecture
false at once (already n = 1, k = 0: G = exp(x/G) has coefficient -1/2 at x^2), and it
would contradict Hanna's own remark in the entry that G(x) = exp(1/G(x)^3 * Integral
G(x)^7 dx) has negative coefficients. The data support the shifted index: for n = 1, ..., 8
the first 30 coefficients of G(x,n,k) are all positive for k = A047399(n+1), ...,
A047399(n+1) + 5, while for k = A047399(n+1) - 2 one of them is negative. So the
threshold for n is A047399(n+1), that is
3, 6, 8, 11, 14, ... for n = 1, 2, 3, 4, 5, ...; the sequence itself, A232692 = G(x,3,8),
sits exactly at the threshold for n = 3.

Status: refuted in the source. Lien-Hung Su (Nov 25 2026) shows that the coefficient of
x^430 of A232692's e.g.f. G(x,3,8) is negative (a(430) < 0, while a(m) > 0 for m <= 429),
and 8 >= 8 = A047399(4), so the case n = 3, k = 8 is covered by the threshold used here.
-/

namespace OMA.S_oeis_a232692

open PowerSeries

/-- A047399(i), offset 1: the i-th natural number congruent to 0, 3 or 6 mod 8, so
A047399(1), A047399(2), A047399(3), A047399(4), ... = 0, 3, 6, 8, 11, 14, 16, ... -/
noncomputable def A047399 (i : ℕ) : ℕ :=
  Nat.nth (fun m => m % 8 = 0 ∨ m % 8 = 3 ∨ m % 8 = 6) (i - 1)

/-- Formal integral from 0 (Integral F dx): constant term 0, and the coefficient of
x^m is (coefficient of x^(m-1) in F)/m for m >= 1. -/
noncomputable def integral (F : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun m => if m = 0 then 0 else coeff (m - 1) F / m

/-- G(0) = 1 and G = exp( 1/G^n * Integral G^k dx ). -/
def SatisfiesEq (n k : ℕ) (G : PowerSeries ℚ) : Prop :=
  constantCoeff G = 1 ∧ G = (exp ℚ).subst ((G ^ n)⁻¹ * integral (G ^ k))

/-- Positivity for every n >= 1 and every k >= A047399(n+1). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, A047399 (n + 1) ≤ k →
    ∀ G : PowerSeries ℚ, SatisfiesEq n k G → ∀ m : ℕ, 0 < coeff m G := by
  sorry

end OMA.S_oeis_a232692
