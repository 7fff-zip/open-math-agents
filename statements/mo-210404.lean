import Mathlib

/-!
# Convergence of a fixed-point iteration of a dependent map

Source: https://mathoverflow.net/questions/210404
Credit: @koolkao

## The problem (as the source states it)

Suppose that we have two mappings $T_1(\cdot): Y \mapsto Y$ and $T_2(\cdot,\cdot) : X \times Y
\mapsto X$ where both $X$ and $Y$ are compact and convex subsets of the same Euclidean space.
Furthermore $T_1(\cdot)$ is nonexpansive, i.e. has Lipschitz constant equal to $1$,
$T_2(\cdot, y)$ is nonexpansive for all fixed $y \in Y$ and $T_2(x,\cdot)$ is uniformly Lipschitz
continuous, i.e. there exists one Lipschitz constant for all $x \in X$.

We know that for any $\lambda \in (0,1)$ and any $y_0 \in Y$ the iteration
$y_{n+1} = (1-\lambda) y_n + \lambda T_1(y_n)$ converges to a fixed point $\bar{y} = T_(\bar{y})$.

We also know that for any $\rho \in (0,1)$ and any $x_0 \in X$ and a fixed $y \in Y$ the iteration
$x_{n+1} = (1-\rho) x_n + \rho T_2(x_n, y)$ converges to a fixed point $\bar{x} = T_(\bar{x}, y)$.

My question is: Does the iteration
$x_{n+1} = (1-\rho) x_n + \rho T_2(x_n, y_n)$
converge to a fixed point $\bar{x} = T_2(\bar{x}, \bar{y})$?

## Formalization notes

* A Euclidean space is a finite-dimensional real inner product space `E` (any type in `Type`);
  `X`, `Y` are compact convex subsets of `E`.
* The maps are functions `T₁ : E → E` and `T₂ : E → E → E` (curried, `T₂ x y` is
  $T_2(x, y)$), with the mapping conditions `T₁ (Y) ⊆ Y` and `T₂ (X × Y) ⊆ X` stated pointwise;
  their values outside `X`, `Y` play no role.
* Nonexpansive means `LipschitzOnWith 1` on the relevant set; uniformly Lipschitz in the second
  variable means one constant `K` with `T₂ x` being `K`-Lipschitz on `Y` for every `x ∈ X`.
* `lam` stands for $\lambda$ (a reserved word in Lean) and `ρ` for $\rho$, both in the open
  interval `(0, 1)`; `x₀ ∈ X`, `y₀ ∈ Y` are arbitrary, and `x`, `y` are the two coupled
  sequences determined by the recurrences.
* The source writes `T_(...)` for the two fixed-point equations; from context these are
  `T₁ ybar = ybar` and `T₂ xbar y = xbar`.
* The question asks whether `x` converges to a fixed point `xbar = T₂ xbar ybar`, where `ybar`
  is the limit of `y`. The positive claim is: for all such data there are `xbar`, `ybar` with
  `y → ybar`, `x → xbar` and `T₂ xbar ybar = xbar`. The answer is no (fedja's answer), so `main`
  is the negation of that claim. The counterexample (in `E = ℂ`) in fact shows that `x` does not
  converge at all.
-/

namespace OMA.S_mo_210404

open Filter Topology

/-- The answer is no: the coupled iteration need not converge to a fixed point. -/
theorem main : ¬ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X Y : Set E) (T₁ : E → E) (T₂ : E → E → E),
    IsCompact X → Convex ℝ X → IsCompact Y → Convex ℝ Y →
    (∀ y ∈ Y, T₁ y ∈ Y) → LipschitzOnWith 1 T₁ Y →
    (∀ x ∈ X, ∀ y ∈ Y, T₂ x y ∈ X) →
    (∀ y ∈ Y, LipschitzOnWith 1 (fun x => T₂ x y) X) →
    (∃ K : NNReal, ∀ x ∈ X, LipschitzOnWith K (T₂ x) Y) →
    ∀ (lam ρ : ℝ), lam ∈ Set.Ioo 0 1 → ρ ∈ Set.Ioo 0 1 →
    ∀ x₀ ∈ X, ∀ y₀ ∈ Y, ∀ (x y : ℕ → E), x 0 = x₀ → y 0 = y₀ →
    (∀ n, y (n + 1) = (1 - lam) • y n + lam • T₁ (y n)) →
    (∀ n, x (n + 1) = (1 - ρ) • x n + ρ • T₂ (x n) (y n)) →
    ∃ xbar ybar : E, Tendsto y atTop (𝓝 ybar) ∧ Tendsto x atTop (𝓝 xbar) ∧ T₂ xbar ybar = xbar := by
  sorry

end OMA.S_mo_210404
