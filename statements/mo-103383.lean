import Mathlib

namespace OMA.S_mo_103383

noncomputable def denominators (d : ℕ) (x : Fin d → ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N ^ d)).filter fun q =>
    ∀ i, |(q : ℝ) * x i - round ((q : ℝ) * x i)| < 1 / (N : ℝ)

theorem main : ∀ (d : ℕ) (x : Fin d → ℝ) (N : ℕ), 0 < N →
    (denominators d x N).Nonempty := by sorry

end OMA.S_mo_103383
