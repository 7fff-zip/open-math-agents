import Mathlib

/-!
# OEIS A321966: Negative and simple real roots of orthogonal polynomials

OEIS A321966 (offset 0, 4):
  Name: Triangle read by rows, coefficients of a family of orthogonal polynomials,
  T(n, k) for 0 <= k <= n.
  Comment: The polynomials represent a family of orthogonal polynomials which obey a recurrence
  of the form p(n, x) = (x + alpha(n))*p(n-1, x) - beta(n)*p(n-2, x) + gamma(n)*p(n-3, x),
  where alpha(n) = 3*n - 2, beta(n) = (n - 1)*(3*n - 4), gamma(n) = (n - 2)^2*(n - 1),
  with initial polynomials p(0, x) = 1, p(1, x) = x + 1, p(2, x) = x^2 + 5*x + 2.
  Data (rows):
    n = 0: 1
    n = 1: 1, 1
    n = 2: 2, 5, 1
    n = 3: 6, 27, 12, 1
    n = 4: 24, 168, 123, 22, 1
    n = 5: 120, 1200, 1275, 365, 35, 1
    n = 6: 720, 9720, 13950, 5655, 855, 51, 1

Conjecture (Peter Luschny, Dec 20 2018):
  We conjecture that the polynomials have only negative and simple real roots.
-/

namespace OMA.S_oeis_a321966

/-- The family of polynomials p(n, x) of OEIS A321966, defined by the 4-term recurrence
p(0, x) = 1, p(1, x) = x + 1, p(2, x) = x^2 + 5*x + 2, and for n >= 3:
p(n, x) = (x + (3*n - 2)) * p(n - 1, x) - (n - 1)*(3*n - 4) * p(n - 2, x)
          + (n - 2)^2*(n - 1) * p(n - 3, x). -/
noncomputable def polyP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | 2 => Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 2
  | n + 3 =>
      let m : ℕ := n + 3
      (Polynomial.X + Polynomial.C ((3 * m - 2 : ℕ) : ℝ)) * polyP (n + 2) -
        Polynomial.C (((m - 1) * (3 * m - 4) : ℕ) : ℝ) * polyP (n + 1) +
        Polynomial.C (((m - 2) ^ 2 * (m - 1) : ℕ) : ℝ) * polyP n

theorem main : ∀ n : ℕ,
    (∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      polyP n = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))) ∧
    (∀ z : ℂ, (Polynomial.map (algebraMap ℝ ℂ) (polyP n)).eval z = 0 →
      z.im = 0 ∧ z.re < 0) ∧
    (polyP n).Separable := by
  sorry

end OMA.S_oeis_a321966
