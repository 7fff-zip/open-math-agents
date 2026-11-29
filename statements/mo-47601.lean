import Mathlib

/-!
# Lebesgue measure on Frechet space?

Source: https://mathoverflow.net/questions/47601
Credit: @xor2k

The question reads:
  It is well known that there are no Lebesgue measures on infinite-dimensional Banach spaces
  [...]. However, I couldn't find anything about Lebesgue measures on infinite-dimensional
  Frechet spaces. [...]
  So:
  1. Can an infinite-dimensional Frechet space have a measure which is locally finite, strictly
  positive and translation-invariant?
  2. Can a separable infinite-dimensional Frechet space have a measure which is locally finite,
  non-zero and translation-invariant?

What is stated: `main` is the assertion that the answer to 1 or to 2 is yes, that is
`Q1 ∨ Q2`, where `Q1` and `Q2` are the existence claims of the two questions. (A disproof of
`main` is therefore the answer no to both questions.) The closing request for references is not
a mathematical claim and is not stated.

Conventions:
* A Frechet space is a real vector space with a Hausdorff topology making it a topological
  vector space that is locally convex, metrizable and complete for its translation-invariant
  uniform structure (`IsUniformAddGroup`, `CompleteSpace`). A complex Frechet space is in
  particular a real one, so the real case is the weakest reading of the existence claims.
* Infinite-dimensional: not finite-dimensional over the reals.
* A measure is a (countably additive, `[0, ∞]`-valued) measure on the Borel sets.
* Locally finite: every point has a neighbourhood of finite measure (`IsLocallyFiniteMeasure`).
* Strictly positive: every nonempty open set has positive measure (`IsOpenPosMeasure`).
* Non-zero: `μ ≠ 0`.
* Translation-invariant: `μ (x + A) = μ A` for all `x` and Borel `A`, i.e. the image of `μ`
  under every translation is `μ` (`IsAddLeftInvariant`; the group is commutative).
* Separable: there is a countable dense set (`TopologicalSpace.SeparableSpace`).
-/

namespace OMA.S_mo_47601

open MeasureTheory

/-- `E` (with all the given structure) is a real Frechet space. -/
def IsFrechet (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] : Prop :=
  IsUniformAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧ T2Space E ∧
    TopologicalSpace.MetrizableSpace E ∧ CompleteSpace E

/-- Question 1: some infinite-dimensional Frechet space carries a locally finite, strictly
positive, translation-invariant Borel measure. -/
def Q1 : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : UniformSpace E)
    (_ : MeasurableSpace E) (_ : BorelSpace E) (μ : Measure E),
    IsFrechet E ∧ ¬ FiniteDimensional ℝ E ∧
      IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧ μ.IsAddLeftInvariant

/-- Question 2: some separable infinite-dimensional Frechet space carries a locally finite,
non-zero, translation-invariant Borel measure. -/
def Q2 : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : UniformSpace E)
    (_ : MeasurableSpace E) (_ : BorelSpace E) (μ : Measure E),
    IsFrechet E ∧ TopologicalSpace.SeparableSpace E ∧ ¬ FiniteDimensional ℝ E ∧
      IsLocallyFiniteMeasure μ ∧ μ ≠ 0 ∧ μ.IsAddLeftInvariant

/-- The answer to question 1 or to question 2 is yes. -/
theorem main : Q1 ∨ Q2 := by
  sorry

end OMA.S_mo_47601
