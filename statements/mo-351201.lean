import Mathlib

/-!
# A weak definition of second-order differentiability in two variables

Source: https://mathoverflow.net/questions/351201 (CC BY-SA 4.0)

Question. Two definitions of "`f : ℝⁿ → ℝ` is `k` times differentiable at `x₀`":
* Definition 1: all partial derivatives of `f` of order `k - 1` are differentiable at `x₀`;
* Definition 2: `f` is `k - 1` times differentiable in a neighbourhood of `x₀` and all partial
  derivatives of `f` of order `k - 1` are differentiable at `x₀`.
Is there an example of a function (say twice differentiable, of two variables) which satisfies
Definition 1 but not Definition 2?

`main` asserts that such an example exists for `n = 2`, `k = 2`, `x₀ = 0`.

Translation choices.
* `ℝ²` is `ℝ × ℝ`; "differentiable" is Fréchet differentiability (`DifferentiableAt`), which does
  not depend on the choice of norm.
* The first-order partial derivatives are the directional derivatives `lineDeriv ℝ f p v` along
  `v = (1, 0)` and `v = (0, 1)`. For a partial derivative to be differentiable at `x₀` it must
  exist near `x₀`, so Definition 1 also requires both partial derivatives to exist at every point
  of a neighbourhood of `x₀` (`LineDifferentiableAt`), which only strengthens Definition 1.
* Definition 2 with `k = 2` additionally requires `f` itself to be (Fréchet) differentiable at
  every point of a neighbourhood of `x₀`.
-/

namespace OMA.S_mo_351201

open Filter Topology

/-- Definition 1 with `k = 2` at `x₀`: both first partial derivatives exist near `x₀` and are
differentiable at `x₀`. -/
def TwiceDiffDef1 (f : ℝ × ℝ → ℝ) (x₀ : ℝ × ℝ) : Prop :=
  ∀ v ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)),
    (∀ᶠ p in 𝓝 x₀, LineDifferentiableAt ℝ f p v) ∧
      DifferentiableAt ℝ (fun p => lineDeriv ℝ f p v) x₀

/-- Definition 2 with `k = 2` at `x₀`: `f` is differentiable at every point near `x₀`, and both
first partial derivatives are differentiable at `x₀`. -/
def TwiceDiffDef2 (f : ℝ × ℝ → ℝ) (x₀ : ℝ × ℝ) : Prop :=
  (∀ᶠ p in 𝓝 x₀, DifferentiableAt ℝ f p) ∧ TwiceDiffDef1 f x₀

theorem main : ∃ f : ℝ × ℝ → ℝ, TwiceDiffDef1 f 0 ∧ ¬ TwiceDiffDef2 f 0 := by
  sorry

end OMA.S_mo_351201
