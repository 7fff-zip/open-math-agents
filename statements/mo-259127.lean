import Mathlib

/-! MathOverflow 259127. An asymptotic transfer theorem for the binomial
transform on every positive exponential scale. The function can change
sign and the limiting coefficient can vanish. -/
namespace OMA.S_mo_259127
open Filter
open scoped Topology

def transform (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * f k

theorem main : ∀ (f : ℕ → ℝ) (a L : ℝ), 0 < a →
    Tendsto (fun n => f n / a^n) atTop (𝓝 L) →
    Tendsto (fun n => transform f n / (1+a)^n) atTop (𝓝 L) := by sorry

end OMA.S_mo_259127
