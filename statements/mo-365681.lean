import Mathlib

/-!
# Have you seen this PDE before?

Source: https://mathoverflow.net/questions/365681
Credit: @xor2k

The question (MathOverflow 365681) reads:
  Consider the second-order nonlinear PDE
  $$(\partial_x\partial_y\varphi)\cdot\varphi = \partial_x\varphi\,\partial_y\varphi.$$
  This PDE is solved by all ('separable') functions $\varphi\in C^2(\Omega)$ of the form
  $\varphi(x,y) = \ell(x)\cdot r(y)$ (any $\Omega\subseteq\mathbb{R}^2$ open).
  I'd like to know whether each (classical) solution of the PDE is of this form.

What is stated: the claim that each classical solution is separable, that is: for every open
set `Ω` of the plane and every `φ` of class `C^2` on `Ω` that satisfies the PDE at every point of
`Ω`, there are functions `ℓ` and `r` of one real variable with `φ (x, y) = ℓ x * r y` for all
`(x, y)` in `Ω`. The follow-up request for references (are you aware of any uniqueness results)
is not a mathematical claim and is not stated.

Reading choices:
* The plane is `ℝ × ℝ`; a point `p` has coordinates `x = p.1` and `y = p.2`.
* Classical solution: `φ` is `C^2` on `Ω` (`ContDiffOn ℝ 2 φ Ω`) and the PDE holds pointwise
  at every point of `Ω`.
* Partial derivatives are directional Frechet derivatives: `dx f p = fderiv ℝ f p (1, 0)` and
  `dy f p = fderiv ℝ f p (0, 1)`; since `Ω` is open these only depend on `f` near `p`. The mixed
  derivative `∂_x ∂_y φ` is read as `dx (dy φ)` (for `C^2` functions the order does not matter).
* In the conclusion `ℓ` and `r` are arbitrary functions `ℝ → ℝ` (no regularity is required);
  this only makes the claim easier to satisfy.
-/

namespace OMA.S_mo_365681

/-- The partial derivative with respect to the first coordinate `x`. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- The partial derivative with respect to the second coordinate `y`. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- Every classical solution of `(∂_x ∂_y φ) φ = ∂_x φ ∂_y φ` on an open set `Ω` of the plane
is separable, `φ (x, y) = ℓ x * r y` on `Ω`. -/
theorem main :
    ∀ Ω : Set (ℝ × ℝ), IsOpen Ω → ∀ φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 φ Ω →
      (∀ p ∈ Ω, dx (dy φ) p * φ p = dx φ p * dy φ p) →
      ∃ ℓ r : ℝ → ℝ, ∀ p ∈ Ω, φ p = ℓ p.1 * r p.2 := by
  sorry

end OMA.S_mo_365681
