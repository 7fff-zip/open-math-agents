import Mathlib

/-!
# Null controllability of the heat equation with an interior control, keeping the state nonnegative

Source: https://mathoverflow.net/questions/253734 (kitaextraire, 2 November 2016)
Credit: @tyluh

The question. Let `Ω` be a bounded open regular subset of `ℝᴺ`, `ω ⊂ Ω` an open subset, `T > 0` and
`y₀ ∈ L²(Ω)`. It is classical that there is a control `u ∈ L²((0,T) × Ω)` such that the solution of
`∂ₜy − Δy = u·1_ω`, `y(0,·) = y₀` (Dirichlet or Neumann conditions, for example) satisfies
`y(T,·) = 0`. The question: if moreover `y₀ ≥ 0` almost everywhere, can one find
`h ∈ L²((0,T) × Ω)` such that the solution of `∂ₜy − Δy = h·1_ω`, `y(0,·) = y₀` satisfies `y ≥ 0`
almost everywhere and `y(T,·) = 0`?

The statement below is the affirmative answer for all data: for every `N ≥ 1`, every regular bounded
`Ω`, every open `ω ⊆ Ω`, every `T > 0` and every nonnegative `y₀ ∈ L²(Ω)` such a control exists.
The question has no answer on MathOverflow (checked 29 November 2026); one comment there suggests the
answer is negative.

Modelling choices (conventions the source leaves implicit, or where a choice had to be made):
* Boundary condition: the source says "Dirichlet conditions or Neumann conditions for example".
  Homogeneous Dirichlet conditions are used.
* "Regular": `Ω` has a boundary of class `C²`, written with a defining function: `Ω = {ρ < 0}` for a
  `C²` function `ρ` whose derivative does not vanish where `ρ = 0`.
* "The solution": `L²` data give a weak solution. It is written in the transposition (very weak) form:
  `y(s,·) ∈ L²(Ω)` for every `s ∈ [0,T]`, `y ∈ L²((0,T) × Ω)`, and for every `s ∈ [0,T]` and every
  test function `φ` of class `C²` on `ℝ × ℝᴺ` that vanishes on `[0,T] × ∂Ω`,
  `∫_Ω y(s)φ(s) − ∫_Ω y₀φ(0) = ∫₀ˢ∫_Ω y(∂ₜφ + Δφ) + ∫₀ˢ∫_ω hφ`.
  Requiring this for every final time `s` encodes the initial condition and the meaning of `y(T,·)`.
  For a regular `Ω` the usual weak solution in `C([0,T];L²) ∩ L²(0,T;H¹₀)` satisfies this identity,
  and the identity determines the solution. Existence of the solution is part of the claim (the
  statement asks for `h` and `y` together).
* The Laplacian of a test function is the sum of its second derivatives along the coordinate axes.
* `ω ⊂ Ω` is read as inclusion, not necessarily strict.
-/

namespace OMA.S_mo_253734

open MeasureTheory Set

/-- `ℝᴺ`. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Bounded open set with boundary of class `C²`, given by a defining function. -/
def IsRegularDomain {N : ℕ} (Ω : Set (E N)) : Prop :=
  Bornology.IsBounded Ω ∧ ∃ ρ : E N → ℝ, ContDiff ℝ 2 ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- Laplacian in the space variable: sum of the second derivatives along the coordinate axes. -/
noncomputable def laplacian {N : ℕ} (f : E N → ℝ) (x : E N) : ℝ :=
  ∑ i : Fin N, iteratedDeriv 2 (fun r : ℝ => f (x + r • EuclideanSpace.single i (1 : ℝ))) 0

/-- Test functions: `C²` on `ℝ × ℝᴺ`, vanishing on the lateral boundary `[0,T] × ∂Ω`. -/
def IsTest {N : ℕ} (Ω : Set (E N)) (T : ℝ) (φ : ℝ → E N → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × E N => φ p.1 p.2) ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, φ t x = 0

/-- `y` is the (transposition) solution on `[0,T]` of `∂ₜy − Δy = h·1_ω` in `Ω`, `y = 0` on `∂Ω`,
`y(0,·) = y₀`. -/
def IsSolution {N : ℕ} (Ω ω : Set (E N)) (T : ℝ) (y₀ : E N → ℝ) (h y : ℝ → E N → ℝ) : Prop :=
  MemLp (fun p : ℝ × E N => y p.1 p.2) 2 (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ω)) ∧
  (∀ s ∈ Icc (0 : ℝ) T, MemLp (y s) 2 (volume.restrict Ω)) ∧
  ∀ φ : ℝ → E N → ℝ, IsTest Ω T φ → ∀ s ∈ Icc (0 : ℝ) T,
    (∫ x in Ω, y s x * φ s x) - ∫ x in Ω, y₀ x * φ 0 x
      = (∫ p in Ioo (0 : ℝ) s ×ˢ Ω,
            y p.1 p.2 * (deriv (fun τ => φ τ p.2) p.1 + laplacian (φ p.1) p.2))
        + ∫ p in Ioo (0 : ℝ) s ×ˢ ω, h p.1 p.2 * φ p.1 p.2

/-- **MathOverflow 253734.** Null controllability with an interior control and a nonnegative state. -/
theorem main :
    ∀ (N : ℕ) (Ω ω : Set (E N)) (T : ℝ) (y₀ : E N → ℝ),
      1 ≤ N → IsRegularDomain Ω → IsOpen ω → ω ⊆ Ω → 0 < T →
      MemLp y₀ 2 (volume.restrict Ω) → (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ y₀ x) →
      ∃ h y : ℝ → E N → ℝ,
        MemLp (fun p : ℝ × E N => h p.1 p.2) 2 (volume.restrict (Ioo (0 : ℝ) T ×ˢ Ω)) ∧
        IsSolution Ω ω T y₀ h y ∧
        (∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ Ω)), 0 ≤ y p.1 p.2) ∧
        (∀ᵐ x ∂(volume.restrict Ω), y T x = 0) := by
  sorry

end OMA.S_mo_253734
