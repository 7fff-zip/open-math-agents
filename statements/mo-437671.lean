import Mathlib

/-!
# The essential norm where some Fourier coefficients are fixed

Source: https://mathoverflow.net/questions/437671
Credit: @xor2k

The question (MathOverflow 437671) reads:
  Let us denote $C_{2\pi}$ by the set of all $2\pi$-periodic continuous functions
  $f:\mathbb{R}\to \mathbb{R}$.
  Q. Let $\phi\in C_{2\pi}$. Is the following statement valid?
  $$\|\phi\|_2=\inf_{g\in C_{2\pi}}\Big\{\|\phi+g\|_{\infty} : \phi*g=0 \Big\}$$
  p.s. $\|f\|_{\infty}$ is just the maximum of the absolute value of $f$ and $\phi*g$ means the
  convolution product of $\phi$ and $g$.

What is stated: the identity for every `φ` in `C_{2π}` (the question fixes an arbitrary `φ`),
as `main`.

Conventions and reading choices:
* `C_{2π}`: functions `f : ℝ → ℝ` that are continuous and `2π`-periodic.
* `‖f‖_∞` is the supremum of `|f x|` over all real `x` (for `f` in `C_{2π}` this is the maximum,
  as the question says).
* `‖φ‖_2` is the normalized `L²` norm on the circle,
  `‖φ‖_2 = ((1 / (2π)) ∫_0^{2π} φ(x)^2 dx)^{1/2}`. The question does not fix the normalization;
  with the normalized measure one always has `‖φ‖_2 ≤ ‖φ + g‖_∞` when `φ * g = 0` (then `g` is
  orthogonal to `φ`), so the question is whether this lower bound is attained. (With the
  unnormalized norm `(∫_0^{2π} φ^2)^{1/2}` the identity fails already because `g = 0` is
  admissible, e.g. for `φ = cos`: `‖cos‖_∞ = 1 < √π`.)
* Convolution on the circle: `(φ * g)(x) = ∫_0^{2π} φ(x - y) g(y) dy`; `φ * g = 0` means it
  vanishes for every real `x`. A constant factor such as `1 / (2π)` in the convolution does not
  change the condition.
* The infimum is `sInf` of the set of values `‖φ + g‖_∞` over all admissible `g`; this set is
  nonempty (`g = 0`) and bounded below by `0`.
-/

namespace OMA.S_mo_437671

open Real

/-- Membership in `C_{2π}`: continuous and `2π`-periodic. -/
def InC2pi (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Function.Periodic f (2 * π)

/-- The sup norm `‖f‖_∞ = sup_x |f x|`. -/
noncomputable def supNorm (f : ℝ → ℝ) : ℝ :=
  ⨆ x : ℝ, |f x|

/-- The normalized `L²` norm on the circle, `((1/(2π)) ∫_0^{2π} f^2)^{1/2}`. -/
noncomputable def l2Norm (f : ℝ → ℝ) : ℝ :=
  Real.sqrt ((1 / (2 * π)) * ∫ x in (0 : ℝ)..2 * π, f x ^ 2)

/-- Convolution on the circle, `(φ * g)(x) = ∫_0^{2π} φ(x - y) g(y) dy`. -/
noncomputable def conv (φ g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..2 * π, φ (x - y) * g y

/-- For every `φ ∈ C_{2π}`, `‖φ‖_2 = inf { ‖φ + g‖_∞ : g ∈ C_{2π}, φ * g = 0 }`. -/
theorem main :
    ∀ φ : ℝ → ℝ, InC2pi φ →
      l2Norm φ =
        sInf {r : ℝ | ∃ g : ℝ → ℝ, InC2pi g ∧ (∀ x : ℝ, conv φ g x = 0) ∧
          r = supNorm (fun x => φ x + g x)} := by
  sorry

end OMA.S_mo_437671
