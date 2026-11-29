import Mathlib

/-!
# If the sum of everywhere linearly independent vector fields are periodic, are the component vector fields periodic?

Source: https://mathoverflow.net/questions/301900
Credit: @xor2k

The question (MathOverflow 301900) reads:
  I feel like the above must be true but embarrassingly cannot seem to prove it. Take linearly
  independent, commuting vector fields $X$ and $Y$ on a manifold and corresponding flows
  $\Phi^t_X$, $\Phi^t_Y$. Suppose that the diffeo associated flow
  $t\rightarrow \Phi^t_X \circ \Phi^t_Y$ is the identity for some $t_1>0$. Does it follow that
  $\Phi^{t_1}_X= \Phi^{t_1}_Y=\text{Id}$? What if $X$ or $Y$ vanish at some isolated points? Does
  the 'result' (which is not currently a result) still hold?

What is stated: the first question (Does it follow that ...?), with X and Y linearly independent
at every point, as in the title (everywhere linearly independent). `main` is the claim that the
answer is yes. The follow-up about vector fields with isolated zeros is a different question and
is not stated.

Reading choices:
* Manifold: an open subset `U` of a finite-dimensional real normed space `E` (every such set is
  a smooth manifold). This restricts the class of manifolds, so `main` is implied by the claim for
  all manifolds; a disproof of `main` therefore also answers the question for manifolds.
* Vector fields: maps `X Y : E → E`, smooth (`ContDiffOn ℝ ∞`) on `U`.
* Linearly independent: for every `p ∈ U`, the vectors `X p` and `Y p` are linearly independent
  over the reals.
* Commuting: the Lie bracket `[X, Y] = DY (X) - DX (Y)` (Mathlib's `VectorField.lieBracket`)
  vanishes on `U`.
* Corresponding flows: `IsFlow U X Φ` says that `Φ t` maps `U` into `U` for every real `t`,
  `Φ 0` is the identity on `U`, and `t ↦ Φ t p` is an integral curve of `X` through `p` for
  every `p ∈ U` (complete flows, defined for all times; the question composes the flows at
  the time `t₁`, so they are assumed to exist there).
* The hypothesis says that `Φ t₁ ∘ Ψ t₁` is the identity on `U`; the conclusion says that
  `Φ t₁` and `Ψ t₁` are both the identity on `U`.
-/

open scoped ContDiff

namespace OMA.S_mo_301900

/-- `Φ` is a complete flow of the vector field `X` on the set `U`: each `Φ t` maps `U` to `U`,
`Φ 0` is the identity on `U`, and `t ↦ Φ t p` solves `d/dt Φ t p = X (Φ t p)`. -/
def IsFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (X : E → E) (Φ : ℝ → E → E) : Prop :=
  (∀ p ∈ U, Φ 0 p = p) ∧ (∀ t : ℝ, ∀ p ∈ U, Φ t p ∈ U) ∧
    ∀ t : ℝ, ∀ p ∈ U, HasDerivAt (fun s : ℝ => Φ s p) (X (Φ t p)) t

/-- If `X` and `Y` are smooth, everywhere linearly independent, commuting vector fields on an
open set `U` with flows `Φ` and `Ψ`, and `Φ t₁ ∘ Ψ t₁` is the identity on `U` for some
`t₁ > 0`, then `Φ t₁` and `Ψ t₁` are both the identity on `U`. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (X Y : E → E) (Φ Ψ : ℝ → E → E) (t₁ : ℝ),
    IsOpen U → ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U →
    (∀ p ∈ U, LinearIndependent ℝ ![X p, Y p]) →
    (∀ p ∈ U, VectorField.lieBracket ℝ X Y p = 0) →
    IsFlow U X Φ → IsFlow U Y Ψ → 0 < t₁ →
    (∀ p ∈ U, Φ t₁ (Ψ t₁ p) = p) →
    (∀ p ∈ U, Φ t₁ p = p) ∧ (∀ p ∈ U, Ψ t₁ p = p) := by
  sorry

end OMA.S_mo_301900
