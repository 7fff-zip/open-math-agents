import Mathlib

/-!
# Tensorization of Orlicz norm?

Source: https://mathoverflow.net/questions/215719

For a convex `φ : [0, ∞) → [0, ∞)` with `φ(x)/x → 0` as `x → 0` and `φ(x)/x → ∞` as `x → ∞`,
the norm of a real random variable `X` is `‖X‖_φ = inf {c > 0 : E[φ(|X|/c)] ≤ 1}`. For
independent `Z`, `Y` with values in Polish spaces and a measurable `f` with `‖f(Z,Y)‖_φ < ∞`,
put `g(y) = ‖f(Z,y)‖_φ`. The conjecture is `‖g(Y)‖_φ ≤ ‖f(Z,Y)‖_φ`, and the question is whether
it holds for every such `φ`.

Independence of `Z` and `Y` means that the law of `(Z, Y)` is the product `μ.prod ν` of the laws
`μ` of `Z` and `ν` of `Y`, so the norms are written with respect to these laws. In the definition
of the norm, `c` ranges over the `c > 0` for which `φ(|X|/c)` is integrable with expectation at
most `1`, and `‖f(Z,Y)‖_φ < ∞` means that some `c` qualifies. The statement is the conjecture
for all such `φ`, so a proof answers yes and a disproof answers no.
-/

namespace OMA.S_mo_215719

open MeasureTheory Filter Topology

/-- The norm `‖X‖_φ = inf {c > 0 : E[φ(|X|/c)] ≤ 1}` of `X` under the law `μ`. -/
noncomputable def orliczNorm {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ) (μ : Measure Ω)
    (X : Ω → ℝ) : ℝ :=
  sInf {c : ℝ | 0 < c ∧ Integrable (fun ω => φ (|X ω| / c)) μ ∧ ∫ ω, φ (|X ω| / c) ∂μ ≤ 1}

/-- The admissible functions `φ`: convex and nonnegative on `[0, ∞)`, with `φ(x)/x → 0` at `0`
and `φ(x)/x → ∞` at `∞`. -/
def Admissible (φ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Set.Ici 0) φ ∧ (∀ x, 0 ≤ x → 0 ≤ φ x) ∧
    Tendsto (fun x => φ x / x) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun x => φ x / x) atTop atTop

/-- The conjectured inequality `‖g(Y)‖_φ ≤ ‖f(Z,Y)‖_φ`, for every admissible `φ`, all Polish
spaces, all laws `μ` of `Z` and `ν` of `Y`, and every measurable `f` with `‖f(Z,Y)‖_φ < ∞`. -/
theorem main :
    ∀ (φ : ℝ → ℝ), Admissible φ →
      ∀ (𝒵 𝒴 : Type) [TopologicalSpace 𝒵] [PolishSpace 𝒵] [MeasurableSpace 𝒵] [BorelSpace 𝒵]
        [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
        (μ : Measure 𝒵) (ν : Measure 𝒴), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        ∀ f : 𝒵 × 𝒴 → ℝ, Measurable f →
          (∃ c : ℝ, 0 < c ∧ Integrable (fun p => φ (|f p| / c)) (μ.prod ν) ∧
            ∫ p, φ (|f p| / c) ∂(μ.prod ν) ≤ 1) →
          orliczNorm φ ν (fun y => orliczNorm φ μ (fun z => f (z, y))) ≤
            orliczNorm φ (μ.prod ν) f := by
  sorry

end OMA.S_mo_215719
