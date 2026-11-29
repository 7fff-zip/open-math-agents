import Mathlib

/-!
# Boundedness of Calderon-Zygmund type operator

Source: https://mathoverflow.net/questions/371151
Credit: @xor2k

The question (MathOverflow 371151) reads:
  I am trying to prove the following fact.
  Suppose $\varphi\in C_c^\infty(\mathbb{R}^1)$. Define
  $$T(u)(x):=P.V.\int_{\mathbb{R}^1}\frac{\varphi(x)-\varphi(y)}{|x-y|^{\frac32}}u(y)dy$$
  where P.V. means principle value. Then (I guess)
  $$||T(u)||_{L^2{(\mathbb{R}^1)}}\leq C||u||_{L^2(\mathbb{R}^1)}.$$
  [...]
  Does anyone know the references study this type of operator? Or any idea how to prove the
  fact. Or my guess is wrong? Any comment is welcome.

What is stated: the guessed inequality, for every smooth compactly supported `φ`: there is a
constant `C` (depending on `φ` only) such that `‖T u‖_{L²} ≤ C ‖u‖_{L²}` for every `u ∈ L²(ℝ)`.
The request for references is not stated.

Reading choices:
* `φ` and `u` are complex valued (`ℝ → ℂ`); this contains the real valued case. `φ ∈ C_c^∞` is
  `ContDiff ℝ ∞ φ` (smooth, written with `(⊤ : ℕ∞)`) together with `HasCompactSupport φ`.
* The principal value is replaced by the ordinary (Lebesgue, Bochner) integral over `ℝ`. Since
  `|φ(x) - φ(y)| ≤ L |x - y|` the kernel is `O(|x - y|^(-1/2))` near the diagonal, so for
  `u ∈ L²` the integral converges absolutely for almost every `x` and agrees there with the
  principal value; elsewhere the Bochner integral takes the junk value `0`, which can only
  decrease the left side. On the diagonal `x = y` (a null set) Lean gives the kernel the value 0.
* `‖·‖_{L²}` is `eLpNorm · 2 volume` (an extended nonnegative real, possibly infinite), `u ∈ L²`
  is `MemLp u 2`, and `C` is a nonnegative real.
-/

namespace OMA.S_mo_371151

open MeasureTheory

/-- The operator `T(u)(x) = ∫ (φ(x) - φ(y)) / |x - y|^(3/2) u(y) dy`. -/
noncomputable def T (φ u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, (φ x - φ y) / ((|x - y| ^ (3 / 2 : ℝ) : ℝ) : ℂ) * u y

/-- The guess of the question: `T` is bounded on `L²(ℝ)`. -/
theorem main : ∀ φ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    ∃ C : NNReal, ∀ u : ℝ → ℂ, MemLp u 2 →
      eLpNorm (T φ u) 2 volume ≤ (C : ENNReal) * eLpNorm u 2 volume := by
  sorry

end OMA.S_mo_371151
