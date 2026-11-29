import Mathlib

/-!
# Thomson problem

Source: https://en.wikipedia.org/wiki/Thomson_problem
Credit: @PieLord757

The Thomson problem asks for the minimum electrostatic potential energy of `N` unit point charges
on the unit sphere of `ℝ³`, where the energy of a configuration is `∑_{i<j} 1 / ‖xᵢ - xⱼ‖`.
The general problem is open. The source says exact minimum configurations are rigorously known
only in a handful of cases (N = 1 to 6, 8 and 12). The smallest are `N = 2` (energy `1/2`,
antipodal points), `N = 3` (energy `√3 ≈ 1.732050808`, an equilateral triangle on a great circle)
and `N = 4` (energy `3√6/2 ≈ 3.674234614`, a regular tetrahedron), matching the energies in the
source's table. This file states those three solved values.

Conventions:
* A configuration is an injective map `Fin N → EuclideanSpace ℝ (Fin 3)` with every point of norm
  `1`; distinct points are required, since coincident charges have infinite energy (and Lean's
  `1 / 0 = 0` would otherwise make them cost nothing).
* `IsMinEnergy N E` says that `E` is attained by some configuration and that every configuration
  has energy at least `E`, i.e. `E` is the minimum energy for `N` charges.
-/

namespace OMA.S_wp_thomson_problem

/-- `x` is a configuration of `N` distinct points on the unit sphere of `ℝ³`. -/
def IsConfig {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧ ∀ i, ‖x i‖ = 1

/-- The Coulomb energy `∑_{i<j} 1 / ‖xᵢ - xⱼ‖` of a configuration. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

/-- `E` is the minimum energy of `N` unit charges on the unit sphere: it is attained by some
configuration and no configuration has smaller energy. -/
def IsMinEnergy (N : ℕ) (E : ℝ) : Prop :=
  (∃ x : Fin N → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = E) ∧
  ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsConfig x → E ≤ energy x

/-- The solved cases `N = 2, 3, 4` of the Thomson problem: the minimum energies are `1/2`, `√3`
and `3√6/2`. -/
theorem main : IsMinEnergy 2 (1 / 2) ∧ IsMinEnergy 3 (Real.sqrt 3) ∧
    IsMinEnergy 4 (3 * Real.sqrt 6 / 2) := by
  sorry

end OMA.S_wp_thomson_problem
