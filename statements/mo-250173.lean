import Mathlib

/-!
# The convolution of an L^1 function and an approximate identity

Source: https://mathoverflow.net/questions/250173
Credit: @xor2k

The question (Mr.right, MathOverflow 250173, 18 September 2016) reads:
  Let f in L^1(R^n) and phi in S(R^n), where phi is nonnegative, radial, and radially
  decreasing. Set phi_epsilon(x) = epsilon^(-n) phi(x/epsilon). My question is, whether the
  supremum of this convolution sup_{epsilon>0} |f * phi_epsilon| in L^1(R^n) ?

What is stated: the positive claim as asked, i.e. for every dimension n, every f in L^1(R^n)
and every nonnegative, radial, radially decreasing Schwartz function phi, the maximal function
x -> sup_{epsilon>0} |(f * phi_epsilon)(x)| is integrable on R^n.

Reading choices:
* R^n is `EuclideanSpace ℝ (Fin n)` (Euclidean norm, so radial means a function of the
  Euclidean norm) with Lebesgue measure `volume`; n ranges over all natural numbers.
* f is real valued and integrable (`Integrable f`); complex valued f would only make the
  claim stronger.
* S(R^n) is Mathlib's Schwartz space `𝓢(EuclideanSpace ℝ (Fin n), ℝ)` of real functions.
* nonnegative: phi x >= 0 for all x; radial: phi x = phi y whenever the norms of x and y
  agree; radially decreasing (nonincreasing in the norm, the usual convention):
  phi y <= phi x whenever the norm of x is at most the norm of y.
* phi_epsilon x = epsilon^(-n) phi(x / epsilon), written `ε⁻¹ ^ n * φ (ε⁻¹ • x)`.
* (f * g)(x) is the Lebesgue integral of y -> f y * g (x - y) (Bochner integral).
* The supremum is taken in [0, oo] (extended nonnegative reals) over all real epsilon > 0, and
  'in L^1' is read as: its lower Lebesgue integral is finite. No measurability is demanded,
  which makes the claim as weak as possible.

Disclosure: an answer on the page (Mizar) already settles it: the integral of f = 0 is
a necessary condition (the functions with integrable maximal function form the real Hardy space
H^1), so the answer is NO for e.g. the indicator function of an interval.
-/

namespace OMA.S_mo_250173

open MeasureTheory

/-- The dilate phi_epsilon(x) = epsilon^(-n) phi(x / epsilon). -/
noncomputable def dilate {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ε⁻¹ ^ n * φ (ε⁻¹ • x)

/-- The convolution (f * g)(x) = integral of f(y) g(x - y) dy. -/
noncomputable def conv {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, f y * g (x - y)

/-- The maximal function sup over epsilon > 0 of |f * phi_epsilon|, with values in [0, oo]. -/
noncomputable def maxConv {n : ℕ} (f φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ⨆ ε : ℝ, ⨆ (_ : 0 < ε), ENNReal.ofReal |conv f (dilate φ ε) x|

/-- phi is radial: its value depends only on the Euclidean norm. -/
def IsRadial {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → φ x = φ y

/-- phi is radially decreasing: nonincreasing as the norm grows. -/
def IsRadiallyDecreasing {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ ‖y‖ → φ y ≤ φ x

/-- The claim asked: sup over epsilon > 0 of |f * phi_epsilon| is in L^1(R^n). -/
theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ), Integrable f →
    ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ, (∀ x, 0 ≤ φ x) → IsRadial φ →
      IsRadiallyDecreasing φ → ∫⁻ x, maxConv f φ x < ⊤ := by
  sorry

end OMA.S_mo_250173
