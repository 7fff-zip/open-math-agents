import Mathlib

/-!
# Stochastic processes and continuity of expectation

Source: https://mathoverflow.net/questions/337473
Credit: @koolkao

## The problem (as the source states it)

Let $X$ be a stochastic process with a.s. continuous sample paths on $[0, 1]$ such that
$\mathbb E [X_t]$ is finite for all $t \in [0, 1]$. Given any non null subset $Y$ of the
probability space, define $\mathbb Q_Y$ to be the restricted probability measure
$\mathbb Q_Y [E] = P(E \cap Y)/P(Y)$.

Does it follow there exists some non null $Y$ such that the function $f : [0, 1] \to \mathbb R$
defined $f(t) = \mathbb E_{\mathbb Q_Y} [X_t]$ is continuous a.e.?

## Formalization notes

* The probability space is `(Ω, P)`. The process is `X : ℝ → Ω → ℝ`; only the times
  `t ∈ [0, 1]` matter, and for each such `t` the random variable `X t` is measurable and has
  finite expectation (`Integrable (X t) P`).
* "a.s. continuous sample paths on `[0, 1]`": for `P`-almost every `ω`, the path
  `t ↦ X t ω` is continuous on `[0, 1]`.
* A "non null subset" `Y` is a measurable set with `P Y ≠ 0`, and `𝐐_Y` is the conditional
  measure `P[|Y] = (P Y)⁻¹ • P.restrict Y`, i.e. `𝐐_Y E = P (E ∩ Y) / P Y`.
* `f t = ∫ X t d𝐐_Y`. "Continuous a.e." on `[0, 1]`: for Lebesgue-almost every `t ∈ [0, 1]`,
  `f` (as a function on `[0, 1]`) is continuous at `t`, i.e. `ContinuousWithinAt f [0, 1] t`.
* The question is yes/no; `main` states the answer yes (the answer on MathOverflow).
-/

namespace OMA.S_mo_337473

open MeasureTheory ProbabilityTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (X t) P) →
    (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 1)) →
    ∃ Y : Set Ω, MeasurableSet Y ∧ P Y ≠ 0 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ContinuousWithinAt (fun s => ∫ ω, X s ω ∂(P[|Y])) (Set.Icc 0 1) t := by
  sorry

end OMA.S_mo_337473
