import Mathlib

open MeasureTheory
open scoped ContDiff ENNReal

namespace OMA.S_arxiv_2609_34958

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

noncomputable def surface (n : ℕ) : Measure (Sphere n) :=
  (volume : Measure (Space n)).toSphere

noncomputable def tangentialGradient {n : ℕ} (f : Space n → ℝ) (x : Sphere n) :
    Space n :=
  let g := gradient f x.val
  g - (inner ℝ g x.val) • x.val

def SobolevGraph {n : ℕ} (u : Sphere n → ℝ) (g : Sphere n → Space n) : Prop :=
  MemLp u 2 (surface n) ∧ MemLp g 2 (surface n) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧
        (∫ x : Sphere n, (f x.val - u x) ^ 2 ∂(surface n)) +
          (∫ x : Sphere n, ‖tangentialGradient f x - g x‖ ^ 2 ∂(surface n)) < ε

noncomputable def exponent (n : ℕ) : ℝ :=
  2 * (n : ℝ) / ((n : ℝ) - 2)

noncomputable def defect {n : ℕ} (u : Sphere n → ℝ) : ℝ :=
  ((surface n) Set.univ).toReal ^ (2 / (n : ℝ)) *
      (∫ x : Sphere n, |u x| ^ exponent n ∂(surface n)) ^ (2 / exponent n) -
    (∫ x : Sphere n, (u x) ^ 2 ∂(surface n))

noncomputable def quotients (n : ℕ) : Set ℝ :=
  {a | ∃ (u : Sphere n → ℝ) (g : Sphere n → Space n),
    SobolevGraph u g ∧ MemLp u (ENNReal.ofReal (exponent n)) (surface n) ∧
    (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 ∧
      0 < defect u ∧
      a = ((∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)) -
        ((n : ℝ) * ((n : ℝ) - 2) / 4) * defect u) / defect u}

/-- Theorem 1.3, the improved Sobolev quotient under the barycenter constraint. -/
theorem main :
    ∀ n : ℕ, 5 ≤ n →
      (n : ℝ) * ((n : ℝ) - 2) /
        (4 * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1)) < sInf (quotients n) := by
  sorry

end OMA.S_arxiv_2609_34958
