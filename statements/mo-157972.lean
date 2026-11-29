import Mathlib

open MeasureTheory

/-!
# Tightness of a strict convex polynomial majorant

Source: https://mathoverflow.net/questions/157972
Credit: @marcusbuffett

The question asks whether every real polynomial of even degree admits a strict
convex polynomial majorant that beats every competing majorant under an
integral comparison. Even a convex quadratic has no such optimum. For a
convex input, every strict convex polynomial majorant has another strict
convex polynomial majorant pointwise between it and the input.

The counterexample allows the candidate to be compared only with distinct
convex competitors. Such a competitor still makes the integrand nonpositive
everywhere, so it cannot give the strictly positive integral required by the
question. This obstruction applies regardless of the allowed degree.
-/

namespace OMA.S_mo_157972

theorem main : (∀ (n : ℕ) (f g : MvPolynomial (Fin n) ℝ),
    ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x f) →
    ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x g) →
    (∀ x, MvPolynomial.eval x f < MvPolynomial.eval x g) →
    ∃ h : MvPolynomial (Fin n) ℝ,
      ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x h) ∧
      ∀ x, MvPolynomial.eval x f < MvPolynomial.eval x h ∧
        MvPolynomial.eval x h < MvPolynomial.eval x g) ∧
  ¬ (∀ (n d : ℕ) (f : MvPolynomial (Fin n) ℝ), f.totalDegree = 2 * d →
    ∃ g : MvPolynomial (Fin n) ℝ,
      ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x g) ∧
      (∀ x, MvPolynomial.eval x f < MvPolynomial.eval x g) ∧
      (∀ h : MvPolynomial (Fin n) ℝ, h ≠ g →
        ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x h) →
        (∀ x, MvPolynomial.eval x f < MvPolynomial.eval x h) →
        0 < ∫ x : Fin n → ℝ, MvPolynomial.eval x h - MvPolynomial.eval x g)) := by
  sorry

end OMA.S_mo_157972
