import Mathlib

/-!
# Is the conditional expectation a contraction in weak $\mathbb L^p$ spaces?

Source: https://mathoverflow.net/questions/194987
Credit: @Aryan-Poonacha

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The question (MathOverflow 194987, Davide Giraudo, 2015): let `(Ω, F, μ)` be a probability space.
For `p > 1` the weak `L^p` space `L^{p,∞}` consists of the real valued random variables `X` for
which `‖X‖*_{p,∞} := (sup_{t > 0} t^p μ{|X| > t})^{1/p}` is finite, and one defines

  `‖X‖_{p,∞} := sup { μ(A)^{1/p - 1} E[|X| 1_A] : A ∈ F, μ(A) > 0 }`.

First question of the source: for a sub-σ-algebra `𝒜` of `F`, does the inequality
`‖E[X | 𝒜]‖_{p,∞} ≤ ‖X‖_{p,∞}` hold in general? The second question of the source is asked only
in case the answer is no (it starts with the words: If not). The answer on the page says yes, so
`main` states the inequality for every probability space, every sub-σ-algebra, every `p > 1` and
every `X` in `L^{p,∞}`.

Modelling choices:
* Both quantities are extended nonnegative reals (`ℝ≥0∞`); `E[|X| 1_A]` is the lower Lebesgue
  integral of `|X|` over `A`, which is the expectation of the nonnegative variable `|X| 1_A`.
* `X` in `L^{p,∞}` is rendered exactly as in the source: `X` is `F`-measurable and
  `‖X‖*_{p,∞}` is finite.
* `E[X | 𝒜]` is Mathlib's conditional expectation `μ[X | 𝒜]`; it is defined up to almost
  everywhere equality and `‖·‖_{p,∞}` does not depend on the chosen version.
* `F` is the σ-algebra of the probability space and `𝒜 ≤ F` the sub-σ-algebra. `𝒜` is bound
  before `F` only so that `F` is the instance used by `Measurable X`, by `μ` and by the sets `A`
  in both norms; `𝒜` enters through `μ[X | 𝒜]` alone.
-/

namespace OMA.S_mo_194987

open MeasureTheory
open scoped ENNReal

/-- `‖X‖*_{p,∞} = (sup_{t > 0} t^p μ{|X| > t})^{1/p}`, the weak `L^p` quasi-norm of the source. -/
noncomputable def weakQuasiNorm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (X : Ω → ℝ) : ℝ≥0∞ :=
  (⨆ (t : ℝ) (_ : 0 < t), ENNReal.ofReal (t ^ p) * μ {ω | t < |X ω|}) ^ (1 / p)

/-- `‖X‖_{p,∞} = sup { μ(A)^{1/p - 1} E[|X| 1_A] : A measurable, μ(A) > 0 }`, the norm of the
source. -/
noncomputable def weakNorm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (A : Set Ω) (_ : MeasurableSet A) (_ : 0 < μ A),
    μ A ^ (1 / p - 1) * ∫⁻ ω in A, ENNReal.ofReal |X ω| ∂μ

/-- **Conditional expectation is a contraction for the weak `L^p` norm (MathOverflow 194987).** -/
theorem main :
    ∀ (Ω : Type) (𝒜 : MeasurableSpace Ω) [F : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ], 𝒜 ≤ F →
      ∀ (p : ℝ), 1 < p →
      ∀ (X : Ω → ℝ), Measurable X → weakQuasiNorm μ p X < ⊤ →
        weakNorm μ p (μ[X | 𝒜]) ≤ weakNorm μ p X := by
  sorry

end OMA.S_mo_194987
