import Mathlib

/-!
# Converse of the Weyl criterion

Source: https://mathoverflow.net/questions/147406
Credit: @max-otc

Claim: let f be Lebesgue integrable on [0,1) (a genuine function, not an a.e.-class). Suppose that for every equidistributed sequence a in [0,1), (1/N) * sum_{k=1}^N f(a_k) tends to the integral of f over [0,1). Then f is Riemann integrable.
Conventions: f : ℝ → ℝ, only its values on [0,1) matter. Sequences are indexed from 1, with a : ℕ → ℝ (the value a 0 is unused). Equidistributed means that for all 0 ≤ c ≤ d ≤ 1 the proportion of k ≤ N with a k in [c,d) tends to d - c.
Riemann integrability of f on [0,1) is stated via the Lebesgue criterion: f is bounded on [0,1) and continuous at almost every point of [0,1).
-/

namespace OMA.S_mo_147406

/-- `a` (indexed from 1) is equidistributed in `[0,1)`. -/
def EquiDistrib (a : ℕ → ℝ) : Prop :=
  (∀ k, 1 ≤ k → a k ∈ Set.Ico (0:ℝ) 1) ∧
  ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ => ({k : ℕ | k ∈ Finset.Icc 1 N ∧ a k ∈ Set.Ico c d}.ncard : ℝ) / N)
      Filter.atTop (nhds (d - c))

/-- Riemann integrability on `[0,1)` via the Lebesgue criterion: bounded and a.e. continuous. -/
def RiemannIntOn01 (f : ℝ → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x ∈ Set.Ico (0:ℝ) 1, |f x| ≤ M) ∧
  ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ico (0:ℝ) 1)), ContinuousAt f x

theorem main : ∀ f : ℝ → ℝ,
    MeasureTheory.IntegrableOn f (Set.Ico (0:ℝ) 1) →
    (∀ a : ℕ → ℝ, EquiDistrib a →
      Filter.Tendsto
        (fun N : ℕ => (1 / (N:ℝ)) * ∑ k ∈ Finset.Icc 1 N, f (a k))
        Filter.atTop (nhds (∫ x in Set.Ico (0:ℝ) 1, f x))) →
    RiemannIntOn01 f := by
  sorry

end OMA.S_mo_147406
