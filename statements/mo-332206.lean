import Mathlib

/-!
# A reduction problem from $\mathbb{R}^2$ to $\mathbb{R}$

Source: https://mathoverflow.net/questions/332206
Credit: @Aryan-Poonacha

The source: let `f, g ∈ L¹_loc(ℝ)` with `g ≥ 0`, such that for almost every `(x, y) ∈ ℝ²` at
least one of the four equations `f(x) + f(y) ± g(x) ± g(y) = 0` is true. How to prove that
almost everywhere in `ℝ` one of the equations `f - g = 0`, `f = 0`, `f + g = 0` is true?

Conventions.
* `f, g ∈ L¹_loc(ℝ)` is `LocallyIntegrable` for Lebesgue measure. Elements of `L¹_loc` are
  functions up to null sets, so `g ≥ 0` is read almost everywhere.
* Almost every `(x, y) ∈ ℝ²` refers to Lebesgue measure on `ℝ × ℝ`.
* The conclusion is read pointwise: for almost every `x`, one of `f(x) - g(x) = 0`, `f(x) = 0`,
  `f(x) + g(x) = 0` holds. This is the reading of the source's own argument for continuous
  `f, g`, which ends with `8 f(x)² (f(x) + g(x)) (f(x) - g(x)) = 0`, and of both answers
  (`f(z) ∈ {-g(z), 0, g(z)}` for almost every `z`).
-/

namespace OMA.S_mo_332206

open MeasureTheory

theorem main :
    ∀ f g : ℝ → ℝ, LocallyIntegrable f volume → LocallyIntegrable g volume →
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ g x) →
      (∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
        f p.1 + f p.2 + g p.1 + g p.2 = 0 ∨
        f p.1 + f p.2 + g p.1 - g p.2 = 0 ∨
        f p.1 + f p.2 - g p.1 + g p.2 = 0 ∨
        f p.1 + f p.2 - g p.1 - g p.2 = 0) →
      ∀ᵐ x ∂(volume : Measure ℝ), f x - g x = 0 ∨ f x = 0 ∨ f x + g x = 0 := by
  sorry

end OMA.S_mo_332206
