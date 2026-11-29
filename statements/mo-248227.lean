import Mathlib

namespace OMA.S_mo_248227

open MeasureTheory Filter Topology

/-- MathOverflow 248227, "Showing convergence in probability of martingale with bounded
increments" https://mathoverflow.net/questions/248227

Let `M_n` be a martingale with bounded increments with respect to its natural filtration
`𝓕_n`, with `M_0 = 0`. Let `Y_n = M_n - M_{n-1}`, `V_n² = ∑_{j=1}^n 𝔼[Y_j² | 𝓕_{j-1}]` and
`s_n² = 𝔼[M_n²]`. The asker wants to show that `V_n² / s_n² → 1` in probability.

We state that claim for real-valued processes on a probability space: for every `ε > 0`,
`P(|V_n²/s_n² - 1| > ε) → 0`. The natural filtration is Mathlib's `Filtration.natural`
(`𝓕_n = σ(M_0, …, M_n)`), and the conditional expectations are Mathlib's `condExp`. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : ℕ → Ω → ℝ) (hM : ∀ n, StronglyMeasurable (M n)),
    (∀ ω, M 0 ω = 0) → (∃ C : ℝ, ∀ n ω, |M (n + 1) ω - M n ω| ≤ C) →
    Martingale M (Filtration.natural M hM) P →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => P {ω | ε < |(∑ j ∈ Finset.Icc 1 n,
          condExp (Filtration.natural M hM (j - 1)) P (fun ω => (M j ω - M (j - 1) ω) ^ 2) ω) /
          (∫ ω, (M n ω) ^ 2 ∂P) - 1|}) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_248227
