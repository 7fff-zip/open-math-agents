import Mathlib

/-!
# Korovkin subset of C(T)

Source: https://mathoverflow.net/questions/332033
Credit: @xor2k

The question (Tanmoy Paul, MathOverflow 332033, 20 May 2019) reads:
  Let K be a compact Hausdorff space and A be a subset of C(K). A is said to be a Korovkin set
  if for every sequence (T_n) of positive linear operators on C(K), the condition
  ||T_n(f) - f||_infty -> 0 for all f in A ensures that ||T_n(g) - g||_infty -> 0 for all
  g in C(K).
  The famous Korovkin Theorem says {1,x,x^2} is a Korovkin set for C_R[0,1].
  My question is is it true that {1,z,z^2} is Korovkin set for C_C(T)?. Here T is the unit
  circle in the complex plane.

What is stated: the answer YES, i.e. the set {1, z, z^2} is a Korovkin set for the space of
continuous complex valued functions on the unit circle, with the definition of the post.

Reading choices:
* The unit circle is Mathlib's `Circle` (the complex numbers of norm 1, with the subspace
  topology); C_C(T) is `C(Circle, ℂ)` and z is the inclusion function `zfun`, z^2 its square.
* A linear operator on C_C(T) is a ℂ-linear map `C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)` (no
  continuity is assumed; a positive operator is automatically bounded anyway).
* Positive means: it maps every function with values in [0, oo) (real part nonnegative and
  imaginary part zero at every point) to a function with values in [0, oo).
* ||.||_infty is the sup norm, which is Mathlib's norm on `C(Circle, ℂ)` (the circle is
  compact), and the sequences are indexed by the natural numbers.

Disclosure: the source page has no answers.
-/

namespace OMA.S_mo_332033

open Filter Topology

/-- The function z on the unit circle (the inclusion of the circle into ℂ). -/
noncomputable def zfun : C(Circle, ℂ) := ⟨fun w => (w : ℂ), continuous_subtype_val⟩

/-- A positive linear operator on C(T, ℂ): nonnegative functions go to nonnegative functions. -/
def IsPositiveOp (T : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)) : Prop :=
  ∀ f : C(Circle, ℂ), (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    ∀ x, 0 ≤ (T f x).re ∧ (T f x).im = 0

/-- `A` is a Korovkin set for C(T, ℂ), with the definition of the post. -/
def IsKorovkinSet (A : Set C(Circle, ℂ)) : Prop :=
  ∀ T : ℕ → (C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)), (∀ n, IsPositiveOp (T n)) →
    (∀ f ∈ A, Tendsto (fun n => ‖T n f - f‖) atTop (𝓝 0)) →
      ∀ g : C(Circle, ℂ), Tendsto (fun n => ‖T n g - g‖) atTop (𝓝 0)

/-- {1, z, z^2} is a Korovkin set for C(T, ℂ). -/
theorem main : IsKorovkinSet {1, zfun, zfun ^ 2} := by
  sorry

end OMA.S_mo_332033
