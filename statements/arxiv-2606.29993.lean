import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2606_29993

abbrev Space (d : ℕ) := Fin d → ℝ

/-- The Lebesgue Lp norm of a nonnegative extended-valued function. -/
noncomputable def positiveLp {α : Type*} [MeasurableSpace α]
    (p : ℝ≥0∞) (g : α → ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p = ∞ then essSup g μ
  else (∫⁻ x, g x ^ p.toReal ∂μ) ^ (1 / p.toReal)

noncomputable def velocityAverage {d : ℕ} (f : Space d × Space d → ℝ≥0∞) :
    ℝ × Space d → ℝ≥0∞ :=
  fun z => ∫⁻ v : Space d, f (z.2 - z.1 • v, v)

noncomputable def mixedNorm {d : ℕ} (a b : ℝ≥0∞)
    (f : Space d × Space d → ℝ≥0∞) : ℝ≥0∞ :=
  positiveLp a (fun v : Space d => positiveLp b (fun x : Space d => f (x, v)) volume) volume

/-- Conjecture A, the Euclidean Liouville velocity-averaging estimate. -/
theorem main :
    ∀ (d : ℕ) (p : ℝ≥0∞), 0 < d → ((d : ℝ≥0∞) + 1) / d < p →
      let a : ℝ≥0∞ := (1 - ((d : ℝ≥0∞) * p)⁻¹)⁻¹
      let b : ℝ≥0∞ := (d : ℝ≥0∞) * p / ((d : ℝ≥0∞) + 1)
      ∃ C : ℝ, 0 < C ∧ ∀ f : Space d × Space d → ℝ≥0∞,
        Measurable f → positiveLp p (velocityAverage f) volume ≤
          ENNReal.ofReal C * mixedNorm a b f := by
  sorry

end OMA.S_arxiv_2606_29993
