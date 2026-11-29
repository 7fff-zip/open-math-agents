import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2603_19824

abbrev unitInterval : Set ℝ := Set.Icc 0 1

noncomputable def unitMeasure : Measure ℝ := volume.restrict unitInterval

/-- The normalized Dirichlet solution in integral form, for an integrable potential. -/
def IsDirichletEigenvalue (q : ℝ → ℝ) (eigenvalue : ℝ) : Prop :=
  ∃ y z : ℝ → ℝ, ContinuousOn y unitInterval ∧ ContinuousOn z unitInterval ∧ y 1 = 0 ∧
    ∀ x ∈ unitInterval,
      y x = (∫ t in 0..x, z t) ∧
      z x = 1 + ∫ t in 0..x, (q t - eigenvalue) * y t

def IsNthDirichletEigenvalue (q : ℝ → ℝ) (m : ℕ) (eigenvalue : ℝ) : Prop :=
  let below := {t : ℝ | t < eigenvalue ∧ IsDirichletEigenvalue q t}
  IsDirichletEigenvalue q eigenvalue ∧ below.Finite ∧ below.ncard = m - 1

/-- Theorem 2.1, existence of a nearest potential with a prescribed Dirichlet eigenvalue. -/
theorem main :
    ∀ (p : ℝ≥0∞) (m : ℕ) (q₀ : ℝ → ℝ) (eigenvalue : ℝ),
      1 < p → 0 < m → MemLp q₀ p unitMeasure →
      ∃ q : ℝ → ℝ, MemLp q p unitMeasure ∧ IsNthDirichletEigenvalue q m eigenvalue ∧
        ∀ r : ℝ → ℝ, MemLp r p unitMeasure → IsNthDirichletEigenvalue r m eigenvalue →
          eLpNorm (q - q₀) p unitMeasure ≤ eLpNorm (r - q₀) p unitMeasure := by
  sorry

end OMA.S_arxiv_2603_19824
