import Mathlib

/-!
# Brouwer fixed points via flow

Source: https://mathoverflow.net/questions/179452
Credit: @xor2k

The question (MathOverflow 179452) reads:
  Let B be a closed ball in n-dimensional space, let f be a 'sufficiently smooth' map from B to
  B, and let p be a point on the boundary of B.
  It seems to me that something like the Picard–Lindelöf theorem should ensure that there will be
  a unique maximally defined solution to the differential equation x'(t) = f(x(t)) - x(t) with
  x(0) = p. Is that correct? Must this solution have a limiting value which is a fixed point of f?

The question text was taken from the catalogue copy of the post; the answers on the page were not
available, so no answer is known to have settled it (no disclosure possible).

What is stated: the positive claim asked in the second question ('Must this solution have a
limiting value which is a fixed point of f?'), in its weakest reading. The first question
(existence and uniqueness via Picard-Lindelöf) and the third (proving Brouwer this way) are not
stated.

Reading choices:
* Dimension: the claim is stated for n = 2 only (weaker than for all n). The plane R^2 is
  identified with ℂ via (a, b) ↦ a + b i; this is a linear isometry for the Euclidean norm, so
  balls, boundaries, smoothness, derivatives and limits are those of R^2.
* B is the closed unit ball centred at 0 (any closed ball reduces to it by an affine change, and
  one particular ball gives the weakest claim); its boundary is the unit circle ‖p‖ = 1.
* 'Sufficiently smooth': f is real analytic on the whole plane (`ContDiff ℝ ω f`, the strongest
  smoothness class in Mathlib), and maps B into B. Restricting to such f makes the claim weaker.
* Solution: since f is only meant on B, a solution stays in B. A solution is x : ℝ → ℂ with
  x 0 = p, continuous on [0, ∞), with x'(t) = f(x(t)) - x(t) for every t > 0 and x t ∈ B for
  t ≥ 0. (Such a solution exists and is unique, and it is the maximal solution.)
* 'Must this solution have a limiting value which is a fixed point': there EXISTS such a solution
  x and a point q with f q = q and x t → q as t → ∞. Because the solution is unique this is the
  same as asking it of every solution, and the existential form is the weaker statement.
-/

namespace OMA.S_mo_179452

open Filter Topology Metric Set
open scoped ContDiff

/-- For every analytic f mapping the closed unit disc B into itself and every boundary point p,
some solution of x' = f(x) - x, x(0) = p, staying in B, converges to a fixed point of f. -/
theorem main : ∀ f : ℂ → ℂ, ContDiff ℝ ω f → MapsTo f (closedBall 0 1) (closedBall 0 1) →
    ∀ p : ℂ, ‖p‖ = 1 →
      ∃ x : ℝ → ℂ, x 0 = p ∧ ContinuousOn x (Ici 0) ∧
        (∀ t : ℝ, 0 < t → HasDerivAt x (f (x t) - x t) t) ∧
        (∀ t : ℝ, 0 ≤ t → x t ∈ closedBall (0 : ℂ) 1) ∧
        ∃ q : ℂ, f q = q ∧ Tendsto x atTop (𝓝 q) := by
  sorry

end OMA.S_mo_179452
