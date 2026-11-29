import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_2008_04827

abbrev CorrelationMatrix :=
  {A : Matrix (Fin 4) (Fin 4) ℝ // A.PosSemidef ∧ ∀ i : Fin 4, A i i = 1}

noncomputable def meanMaximum (A : CorrelationMatrix) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 4), (⨆ i : Fin 4, x i) ∂(multivariateGaussian 0 A.val)

/-- Theorem 1.1, the four-dimensional Gaussian maximum and its equality condition. -/
theorem main :
    ∀ A : CorrelationMatrix,
      (∀ B : CorrelationMatrix, meanMaximum B ≤ meanMaximum A) ↔
      ∀ i j : Fin 4, i ≠ j → A.val i j = -(1 / 3 : ℝ) := by
  sorry

end OMA.S_arxiv_2008_04827
