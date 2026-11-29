import Mathlib

/-!
# only solution to wave equation under certain restriction?

Source: https://mathoverflow.net/questions/191310
Credit: @xor2k

The question (MathOverflow 191310) reads:
  Suppose $u_1, u_2: \mathbb{R}^2 \rightarrow \mathbb{R}$ are two bounded solutions to the wave
  equation $\partial_t^2u_i = \partial_x^2u_i$ obeying the restriction
  $\partial_x \left(u_1^2 + u_2^2\right) = 0$.
  Is it so that $u_1$ and $u_2$ must be of the form
  $u_1(x,t)=C_1\sin(kz)\sin(kt+\phi_1) + C_2\cos(kz)\sin(kt+\phi_2)$
  $u_2(x,t)=\pm \left( C_1\cos(kz)\sin(kt+\phi_1) - C_2\sin(kz)\sin(kt+\phi_2) \right)?$

`main` is the claim that the answer is yes, in the following reading.

Reading choices:
* The variable `z` in the displayed form is read as `x` (the functions are functions of `(x, t)`;
  no other variable `z` occurs in the post).
* `C_1, C_2, k, \phi_1, \phi_2` are arbitrary real constants (depending on the pair `u_1, u_2`),
  and the sign `\pm` is one fixed sign `s = 1` or `s = -1` for the whole function `u_2`.
* A function `u : ℝ → ℝ → ℝ` is written `u x t`. A solution to the wave equation is read as a
  classical solution; to take the weakest sensible reading of the claim (the most hypotheses),
  `u` is required to be smooth (`C^∞` jointly in `(x, t)`), and the equation
  `∂_t^2 u = ∂_x^2 u` holds at every point, with partial derivatives written via `deriv`.
* Bounded: there is `M` with `|u x t| ≤ M` for all `x, t`.
* The restriction is read as: for every `t`, the derivative in `x` of
  `x ↦ u_1(x,t)^2 + u_2(x,t)^2` vanishes at every `x`.
-/

namespace OMA.S_mo_191310

/-- `u` is a smooth bounded classical solution of the wave equation `∂_t^2 u = ∂_x^2 u`. -/
def IsBoundedWaveSolution (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry u) ∧
  (∃ M : ℝ, ∀ x t : ℝ, |u x t| ≤ M) ∧
  ∀ x t : ℝ, deriv (fun t' => deriv (fun t'' => u x t'') t') t =
    deriv (fun x' => deriv (fun x'' => u x'' t) x') x

/-- The pair `(u₁, u₂)` has the form proposed in the question. -/
def HasProposedForm (u₁ u₂ : ℝ → ℝ → ℝ) : Prop :=
  ∃ C₁ C₂ k φ₁ φ₂ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x t : ℝ,
    u₁ x t = C₁ * Real.sin (k * x) * Real.sin (k * t + φ₁) +
      C₂ * Real.cos (k * x) * Real.sin (k * t + φ₂) ∧
    u₂ x t = s * (C₁ * Real.cos (k * x) * Real.sin (k * t + φ₁) -
      C₂ * Real.sin (k * x) * Real.sin (k * t + φ₂))

/-- The claim of the question: two bounded solutions of the wave equation with
`∂_x (u₁^2 + u₂^2) = 0` must have the proposed form. -/
theorem main : ∀ u₁ u₂ : ℝ → ℝ → ℝ, IsBoundedWaveSolution u₁ → IsBoundedWaveSolution u₂ →
    (∀ x t : ℝ, deriv (fun x' => u₁ x' t ^ 2 + u₂ x' t ^ 2) x = 0) →
    HasProposedForm u₁ u₂ := by
  sorry

end OMA.S_mo_191310
