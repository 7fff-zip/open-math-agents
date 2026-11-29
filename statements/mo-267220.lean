import Mathlib

/-!
# The set of ergodic measures being G_delta: about a theorem of K. R. Parthasarathy

Source: https://mathoverflow.net/questions/267220
Credit: @xor2k

The question (MathOverflow 267220) asks about Theorem 2.1 of K. R. Parthasarathy, On the
category of ergodic measures, Illinois J. Math. 5 (1961), 648-656:
  Does this theorem states, as a particular case, that for any self-homeomorphism of a compact
  metric space, the set of ergodic invariant measures is dense in the set of all invariant
  measures?
  If not, please can someone explain me what my mistake is in trying to apply that theorem to
  deduce the above statement?
  If yes, please can you explain how to approximate with ergodic measures the following
  invariant measure in the example below?
  Example in the two-dimensional torus $T: (x,y) \rightarrow (x+y,y)$; $y_1 \neq y_2$ are
  irrational. [...] Take $\mu = (\mu_1 + \mu_2)/2$. It is non-ergodic and invariant, and it
  seems to me that it can not be approached by ergodic measures.

What is stated: the mathematical claim the question asks about, namely that for every
self-homeomorphism `T` of a compact metric space `X`, the set of ergodic `T`-invariant
probability measures is dense in the set of all `T`-invariant probability measures. Whether the
cited paper states this is a question about the paper and is not formalized; if the claim is
false, the paper cannot contain it as a particular case.

Conventions:
* Measures are Borel probability measures (`ProbabilityMeasure X` with `BorelSpace X`).
* The topology on probability measures is the topology of weak convergence (integrals of
  bounded continuous functions), the Mathlib topology on `ProbabilityMeasure X`; on a compact
  metric space it is the weak-star topology. Dense means: every invariant measure lies in the
  closure of the set of ergodic ones.
* `Ergodic T ν` is Mathlib's notion: `T` preserves `ν` and every measurable `T`-invariant set
  has measure 0 or full measure; so an ergodic measure is in particular invariant.
* `X : Type` (universe 0) is enough for the question.
-/

namespace OMA.S_mo_267220

open MeasureTheory

/-- For every self-homeomorphism `T` of a compact metric space `X`, every `T`-invariant Borel
probability measure lies in the closure (topology of weak convergence) of the set of ergodic
`T`-invariant Borel probability measures. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (T : X ≃ₜ X),
      {ν : ProbabilityMeasure X | MeasurePreserving T (ν : Measure X) (ν : Measure X)} ⊆
        closure {ν : ProbabilityMeasure X | Ergodic T (ν : Measure X)} := by
  sorry

end OMA.S_mo_267220
