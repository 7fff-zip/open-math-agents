import Mathlib

/-!
# Product of independent random variables and tail deconvolution

Source: https://mathoverflow.net/questions/320970
Question by random_person (MathOverflow), 15 January 2019.

Suppose `X, Y` are two independent non-negative random variables. The conditions

(i) `P(X > t) = C / t ^ p + o(t ^ (-p))`

(ii) `P(Y > t) = o(t ^ (-q))` for any `q > 0`

imply

(iii) `P(XY > t) = C E[Y ^ p] / t ^ p + o(t ^ (-p))`

(as `t → ∞`, and `p > 0`). The question: if one knows (ii) and (iii), does that imply (i)?
The updates say that `Y` is a given random variable whose law cannot be chosen freely, that
`Y` is not constant, and that one may consider `Y` with a density.

Formalization notes:
* Two independent random variables are represented by their joint law `μ.prod ν`, where the
  probability measures `μ` and `ν` on `ℝ` are the laws of `X` and `Y`; non-negativity is
  `μ (Set.Iio 0) = 0` and `ν (Set.Iio 0) = 0`. Then `P(X > t) = μ (Set.Ioi t)`,
  `P(Y > t) = ν (Set.Ioi t)`, `P(XY > t) = (μ.prod ν) {z | t < z.1 * z.2}` and
  `E[Y ^ p] = ∫ y, y ^ p ∂ν` (real powers).
* `f t = A / t ^ p + o(t ^ (-p))` as `t → ∞` is written `t ^ p * f t → A`, and
  `f t = o(t ^ (-q))` is written `t ^ q * f t → 0`.
* `Y` is required to have a density (`ν ≪ volume`), which the question allows; in particular
  `Y` is not constant. This only adds a hypothesis to the converse.
* The constant `C` in (iii) and in (i) is the same, as in the question.
* The claim formalized is the affirmative reading of the converse: for every `p > 0`, every
  such `Y` and every `X`, (ii) and (iii) imply (i). The follow-up questions (a) (lognormal
  `Y`), (b) (tail of `Y` bounded by a lognormal tail) and Update 2 (how to save the claim by
  strengthening the assumption) are not part of this statement.
-/

namespace OMA.S_mo_320970

open MeasureTheory Filter Topology

/-- The converse: (ii) and (iii) imply (i), for independent non-negative `X` (law `μ`) and
`Y` (law `ν`, with a density). -/
theorem main :
    ∀ p : ℝ, 0 < p → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (Set.Iio 0) = 0 → ν (Set.Iio 0) = 0 → ν ≪ volume →
      (∀ q : ℝ, 0 < q →
        Tendsto (fun t : ℝ => t ^ q * (ν (Set.Ioi t)).toReal) atTop (𝓝 0)) →
      ∀ C : ℝ,
        Tendsto (fun t : ℝ => t ^ p * ((μ.prod ν) {z : ℝ × ℝ | t < z.1 * z.2}).toReal) atTop
          (𝓝 (C * ∫ y, y ^ p ∂ν)) →
        Tendsto (fun t : ℝ => t ^ p * (μ (Set.Ioi t)).toReal) atTop (𝓝 C) := by
  sorry

end OMA.S_mo_320970
