import Mathlib

namespace OMA.S_mo_78936

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem main :
    ∀ (k d : ℕ) (w : Fin k → ℝ≥0), ∑ a, w a = 1 →
    ∀ (m : Fin k → EuclideanSpace ℝ (Fin d)) (S : Fin k → Matrix (Fin d) (Fin d) ℝ),
    (∀ a, (S a).PosSemidef) →
    let ν := ∑ a, w a • multivariateGaussian (m a) (S a)
    let b := fun i => ∑ a, (w a : ℝ) * m a i
    (∀ i, (∫ x, x i ∂ν) = b i) ∧
    ∀ i j, (∫ x, x i * x j ∂ν) - (∫ x, x i ∂ν) * (∫ x, x j ∂ν) =
      (∑ a, (w a : ℝ) * (S a i j + m a i * m a j)) - b i * b j := by
  sorry

end OMA.S_mo_78936
