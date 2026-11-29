import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Maximum of a function

Source: https://mathoverflow.net/questions/450305

The value is given by a finite algebraic formula. For the difference P of the
two Chebyshev polynomials, evaluate |P| at −1, 1 and the real roots of P′ in
(−1, 1), and take the largest result.
-/
namespace OMA.S_mo_450305

open Polynomial Set

noncomputable def difference (p q : ℕ) : ℝ[X] :=
  Chebyshev.T ℝ (p : ℤ) - Chebyshev.T ℝ (q : ℤ)

def candidates (p q : ℕ) : Set ℝ :=
  {-1, 1} ∪ {y ∈ Ioo (-1 : ℝ) 1 | (difference p q).derivative.eval y = 0}

theorem main : ∀ p q : ℕ, p ≠ q →
    (candidates p q).Finite ∧
    sSup ((fun x : ℝ => |Real.cos (2 * p * Real.pi * x) -
        Real.cos (2 * q * Real.pi * x)|) '' Icc 0 1) =
    sSup ((fun y : ℝ => |(difference p q).eval y|) '' candidates p q) := by sorry

end OMA.S_mo_450305
