import Mathlib

open scoped ENNReal Topology

namespace OMA.S_arxiv_2409_15480

noncomputable def approximationQuality (n : ℕ) (x : ℝ) (r : ℚ) : ℝ≥0∞ :=
  (r.den.gcd n : ℝ≥0∞) /
    ENNReal.ofReal ((r.den : ℝ) ^ 2 * |(r : ℝ) - x|)

noncomputable def approximability (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  Filter.limsup (approximationQuality n x)
    (Filter.comap (fun r : ℚ => (r : ℝ)) (𝓝 x))

def lagrangeSpectrum (n : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ x : ℝ, Irrational x ∧ approximability n x = ENNReal.ofReal a}

/-- The lowest point of each n-Lagrange spectrum is isolated and quadratic irrational. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ a : ℝ, IsLeast (lagrangeSpectrum n) a ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ lagrangeSpectrum n, |b - a| < ε → b = a) ∧
        Irrational a ∧ ∃ q : ℚ, 0 < q ∧ a = Real.sqrt (q : ℝ) := by
  sorry

end OMA.S_arxiv_2409_15480
