import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# A finite-difference march for the Cauchy–Riemann equations on an open interval

Plemath asks whether exact samples of a real-analytic function on an open
interval recover its holomorphic extension by finite differences. The question
leaves the stencil, mesh refinement and lateral boundary treatment unspecified.
We use forward Euler in the vertical direction, centered differences in the
horizontal direction, and pointwise convergence at a fixed interior target.

For target height `y` and `N` steps, the vertical increment is `y / N` and the
horizontal increment is `ratio * y / N`. This orientation gives the same update
above and below the real axis. At height zero the sampled row is constant.
The `N`-step stencil at node zero reads only initial nodes from `-N` to `N`.
Its entire sampling window must lie in the given interval because the source
prescribes only the real-axis data. Every interior target admits such a
positive fixed ratio by openness of the interval.

Source: https://mathoverflow.net/questions/483989
Credit: @manolosake
-/

namespace OMA.S_mo_483989

/-- One vertical step of the discretization of `∂ᵧ F = i ∂ₓ F`. -/
noncomputable def centeredStep (ratio : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  u j + (Complex.I / (2 * (ratio : ℂ))) * (u (j + 1) - u (j - 1))

/-- The approximation at `x + i y` on the mesh with `n + 1` vertical steps. -/
noncomputable def march (f : ℝ → ℂ) (x y ratio : ℝ) (n : ℕ) : ℂ :=
  ((centeredStep ratio)^[n + 1])
    (fun j : ℤ => f (x + (j : ℝ) * (ratio * (y / (n + 1 : ℕ))))) 0

/-- Pointwise convergence from the exact trace on an arbitrary open interval,
for every fixed mesh ratio whose sampling window fits in that interval. -/
theorem main :
    ∀ (J : Set ℝ), IsOpen J → J.OrdConnected →
    ∀ (ε : ℝ), 0 < ε →
    ∀ (f : ℝ → ℂ), AnalyticOnNhd ℝ f J →
    ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F {z : ℂ | z.re ∈ J ∧ |z.im| < ε} →
    (∀ t ∈ J, F (t : ℂ) = f t) →
    ∀ (x y : ℝ), x ∈ J → |y| < ε →
    ∀ (ratio : ℝ), 0 < ratio → Set.Icc (x - ratio * |y|) (x + ratio * |y|) ⊆ J →
    Filter.Tendsto (march f x y ratio) Filter.atTop (nhds (F ((x : ℂ) + (y : ℂ) * Complex.I))) := by
  sorry

end OMA.S_mo_483989
