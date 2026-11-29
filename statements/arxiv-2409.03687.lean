import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_arxiv_2409_03687

abbrev UGroup (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

noncomputable local instance (n : ℕ) : MeasurableSpace (UGroup n) :=
  borel (UGroup n)

noncomputable def characteristic {n : ℕ} (U : UGroup n) (z : ℂ) : ℂ :=
  (1 - z • star U.val).det

noncomputable def kummerAtOne (a w : ℂ) : ℂ :=
  ∑' k : ℕ, (ascPochhammer ℂ k).eval a * w ^ k / ((k.factorial : ℂ) ^ 2)

noncomputable def derivativePower {n : ℕ} (z s : ℂ) (U : UGroup n) : ℂ :=
  Complex.cpow (‖deriv (characteristic U) z‖ : ℂ) (2 * s)

/-- Theorem 1.1, complex moments of the derivative inside the unit disk. -/
theorem main :
    ∀ (μ : (n : ℕ) → Measure (UGroup n)),
      (∀ n, IsProbabilityMeasure (μ n)) →
      (∀ n, Measure.IsMulLeftInvariant (μ n)) →
      ∀ (z s : ℂ), ‖z‖ < 1 → -1 < s.re →
        let t : ℂ := (‖z‖ : ℂ) ^ 2
        (∀ᶠ n : ℕ in atTop, Integrable (derivativePower z s) (μ n)) ∧
        Tendsto (fun n : ℕ => ∫ U : UGroup n, derivativePower z s U ∂(μ n)) atTop
          (𝓝 (Complex.exp (-(s ^ 2 * t)) * Complex.Gamma (s + 1) /
            Complex.cpow (1 - t) (s ^ 2 + 2 * s) * kummerAtOne (s + 1) (s ^ 2 * t))) := by
  sorry

end OMA.S_arxiv_2409_03687
