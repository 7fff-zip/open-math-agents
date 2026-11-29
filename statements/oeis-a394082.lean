import Mathlib

/-!
# OEIS A394082: the four-dimensional Geode diagonal

Source: https://oeis.org/A394082

Steven Kotlarz's entry gives an empirical equivalent of the form
K (14^14/10^10)^n / n^3 for the diagonal G(n,n,n,n), with positive constant K.
The four variables have arities 2, 3, 4 and 5, in that order. The generating
series satisfy S - 1 = (t₂ + t₃ + t₄ + t₅) G. Comparing coefficients at
(a+1,b,c,d) gives the recursion below, with negative-index terms taken as zero.
The starting value of the diagonal is G(0,0,0,0) = 1.

Wildberger and Rubine, "A Hyper-Catalan Series Solution to Polynomial Equations,
and the Geode", American Mathematical Monthly 132 (2025), 420–437,
https://doi.org/10.1080/00029890.2025.2460966, give the factorial formula
for the coefficients of S. All coefficient arithmetic below is exact in ℚ.
-/

namespace OMA.S_oeis_a394082

/-- The coefficient of the hyper-Catalan series at the profile (a,b,c,d). -/
def hyperCatalan (a b c d : ℕ) : ℚ :=
  ((2*a+3*b+4*c+5*d).factorial : ℚ) /
    ((a.factorial * b.factorial * c.factorial * d.factorial *
      (1+a+2*b+3*c+4*d).factorial : ℕ) : ℚ)

/-- Coefficient recursion obtained from the defining product for the Geode. -/
def geode (a b c d : ℕ) : ℚ :=
  hyperCatalan (a+1) b c d -
    (if 0 < b then geode (a+1) (b-1) c d else 0) -
    (if 0 < c then geode (a+1) b (c-1) d else 0) -
    (if 0 < d then geode (a+1) b c (d-1) else 0)
termination_by b+c+d
decreasing_by all_goals omega

/-- The main diagonal of the four-dimensional Geode array, with offset zero. -/
def a (n : ℕ) : ℚ := geode n n n n

/-- The conjectured asymptotic, with the exponential base and polynomial exponent fixed. -/
theorem main : ∃ K : ℝ, 0 < K ∧ Filter.Tendsto
    (fun n : ℕ => (n : ℝ)^3 * (a n : ℝ) / ((14 : ℝ)^14 / 10^10)^n)
    Filter.atTop (nhds K) := by
  sorry

end OMA.S_oeis_a394082
