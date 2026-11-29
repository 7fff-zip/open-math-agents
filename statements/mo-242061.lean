import Mathlib

/-!
Both proposed simplifications fail even for positive convex quadratic functions
that decrease pointwise to zero. In each example the unperturbed minimizer stays
at zero, while the ratio or sum has unique minimizer one for every n.

Source: https://mathoverflow.net/questions/242061
-/

namespace OMA.S_mo_242061

open Filter
open scoped Topology

def Regular (f : ℕ → ℝ → ℝ) : Prop :=
  (∀ n x, 0 < f n x) ∧ (∀ x, Antitone (fun n => f n x)) ∧
  (∀ n, ConvexOn ℝ Set.univ (f n)) ∧
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)

def UniqueMin (f : ℝ → ℝ) (a : ℝ) : Prop := ∀ x, x ≠ a → f a < f x

theorem main : (∃ f g : ℕ → ℝ → ℝ, Regular f ∧ Regular g ∧
    (∀ x, Tendsto (fun n => f n x / g n x) atTop (𝓝 0)) ∧
    ∀ n, UniqueMin (f n) 0 ∧ UniqueMin (fun x => f n x / g n x) 1) ∧
    (∃ f g : ℕ → ℝ → ℝ, Regular f ∧ Regular g ∧
    (∀ x, Tendsto (fun n => g n x / f n x) atTop (𝓝 0)) ∧
    ∀ n, UniqueMin (f n) 0 ∧ UniqueMin (fun x => f n x + g n x) 1) := by sorry

end OMA.S_mo_242061
